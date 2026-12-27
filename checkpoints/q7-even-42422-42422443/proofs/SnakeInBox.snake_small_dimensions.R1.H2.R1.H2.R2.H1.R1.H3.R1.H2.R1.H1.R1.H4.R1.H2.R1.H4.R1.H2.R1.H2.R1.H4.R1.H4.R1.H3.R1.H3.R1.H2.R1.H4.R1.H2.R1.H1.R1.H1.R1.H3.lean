import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s41399 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 14020088513050675216444) (lf 8191327230915257237530) (lf 90117)) (node (lf 88255274414894044227608580) (lf 1135009369739460666) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 13490512067) (lf 119859250413626) (lf 13490512067) (lf 13490512067)) (node (lf 53332555800609) (lf 1022425978070679588) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 1384601) (lf 3375405) (lf 114360350015526) (lf 1384601)) (node (lf 33538393350157) (lf 1035953267547095140) (lf 33538393350157) (lf 33538393350157)) (node (lf 121509793849485) (lf 9372081008709192351820) (lf 121509793849485) (lf 121509793849485)) (node (lf 62129454243941) (lf 16845946950) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 12013707411) (lf 3539291) (lf 8560226107782356140102) (lf 12013707411)) (node (lf 837768498751226002) (lf 8043744281021662281772) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 14698602707) (lf 9372063002007264231514) (lf 14698602707) (lf 14698602707)) (node (lf 8389501029) (lf 7010438366023221690382) (lf 8389501029) (lf 8389501029))) (node (node (lf 10805747853) (lf 810742499986800684) (lf 10805747853) (lf 10805747853)) (node (lf 102816351084699) (lf 8855464075059188760628) (lf 102816351084699) (lf 102816351084699)) (node (lf 52233044189211) (lf 1022418280415428628) (lf 52233044189211) (lf 52233044189211)) (node (lf 8121131061) (lf 7010456384819777716246) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 1335431) (lf 140204511576254) (lf 7010591498306157215776) (lf 1335431)) (node (lf 56628540137507) (lf 1144026464464650316) (lf 56628540137507) (lf 56628540137507)) (node (lf 7047028805) (lf 8855419042361449857082) (lf 7047028805) (lf 7047028805)) (node (lf 123709890896033) (lf 1044959919260631078) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 13624369291) (lf 3211577) (lf 118759067680816) (lf 13624369291)) (node (lf 1062946280693907596) (lf 1144046255808168048) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8707854109071898083468) (lf 125359358771296) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 136904835916005) (lf 15235514460) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 47832447000599) (lf 3359079) (lf 127558113624156) (lf 47832447000599)) (node (lf 134702322458773) (lf 9298194935630231552044) (lf 134702322458773) (lf 134702322458773)) (node (lf 103367511405016791359471638) (lf 9298240003512342544486) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 9298240007367613317292) (lf 8191093037137563779086) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 6375612439) (lf 1144008871808172039) (lf 6375612439) (lf 6375612439)) (node (lf 69823216705591) (lf 1008908577555300406) (lf 69823216705591) (lf 69823216705591)) (node (lf 9224371956382669815962) (lf 1022418280549646358) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8523800679) (lf 7305658333195195957270) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1613957) (lf 3244301) (lf 127554087092256) (lf 1613957)) (node (lf 3825606697) (lf 15436144742) (lf 3825606697) (lf 3825606697)) (node (lf 5167996995) (lf 9298276008120105762874) (lf 5167996995) (lf 5167996995)) (node (lf 59930430971941) (lf 1022435875017654328) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 1187983) (lf 3195205) (lf 122058139484216) (lf 1187983)) (node (lf 104465014505614) (lf 981879282806997036) (lf 104465014505614) (lf 104465014505614)) (node (lf 53331750395977) (lf 138554572243056) (lf 53331750395977) (lf 53331750395977)) (node (lf 9150666052579048063144) (lf 5903633720499123699724) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 3825475609) (lf 3359091) (lf 3825475609) (lf 3825475609)) (node (lf 93696104730988573316399126) (lf 7896044232040197341236) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9076798002144061571270) (lf 1022418279878557708) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 132506990739664) (lf 122055320911886) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 10551960982613844475918) (lf 1135006071204577332) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 12349472928) (lf 16912449590) (lf 12349472928) (lf 12349472928)) (node (lf 16980353229) (lf 1022421579353014298) (lf 16980353229) (lf 16980353229)) (node (lf 66527500640313) (lf 104463671476246) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 335897) (lf 3490079) (lf 104464611000356) (lf 335897)) (node (lf 3959775243) (lf 1035945570965700694) (lf 3959775243) (lf 3959775243)) (node (lf 51132727140427) (lf 8412724216084984234060) (lf 51132727140427) (lf 51132727140427)) (node (lf 1892455) (lf 1022431477373730878) (lf 1892455) (lf 1892455))) (node (node (lf 14026940559) (lf 3162451) (lf 108864402407486) (lf 14026940559)) (node (lf 132503030833321) (lf 8265060173910305767468) (lf 132503030833321) (lf 132503030833321)) (node (lf 16174948497) (lf 9298194958719975735382) (lf 16174948497) (lf 16174948497)) (node (lf 109412288176133264657432618) (lf 999876089398919180) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 6107127819) (lf 3416479) (lf 6107127819) (lf 6107127819)) (node (lf 136901614280873) (lf 131953475846196) (lf 136901614280873) (lf 136901614280873)) (node (lf 12691900407449987383320) (lf 1022413881966198798) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 2007251) (lf 855765297222090772) (lf 2007251) (lf 2007251))) (node (node (lf 87650737709102135901454371) (lf 138546787041287) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 11953940559313576148996) (lf 1117019159478976566) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15101321431) (lf 1130507970812559392) (lf 15101321431) (lf 15101321431)) (node (lf 1121531562716496056) (lf 87971265249306) (lf 1121531562716496056) (lf 1121531562716496056))))) (node (node (node (node (lf 155659) (lf 139105000128748) (lf 122056126218266) (lf 155659)) (node (lf 125906229436579) (lf 13691297868) (lf 125906229436579) (lf 125906229436579)) (node (lf 14430036163) (lf 131953878499386) (lf 14430036163) (lf 14430036163)) (node (lf 106389051217826615441096736) (lf 1022439172210409508) (lf 106389051217826615441096736) (lf 106389051217826615441096736))) (node (node (lf 1138699) (lf 3211569) (lf 122056931524646) (lf 1138699)) (node (lf 90673421184014633310388236) (lf 1117018060974129252) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 130306960662733) (lf 126458199326806) (lf 130306960662733) (lf 130306960662733)) (node (lf 62129454243913) (lf 1044959922079203408) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 14161207443) (lf 3318163) (lf 120959567364166) (lf 14161207443)) (node (lf 33538930286613) (lf 8265123224305089069100) (lf 33538930286613) (lf 33538930286613)) (node (lf 14698569875) (lf 9371972933313251541088) (lf 14698569875) (lf 14698569875)) (node (lf 8389500973) (lf 5903651735997144842254) (lf 8389500973) (lf 8389500973))) (node (node (lf 87971266199692) (lf 918828887084204039) (lf 87971266199692) (lf 87971266199692)) (node (lf 1126002723126591642) (lf 8855473082258443518004) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 104576584825608357357961242) (lf 1022431474555158548) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980582645) (lf 6051252714582900473878) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 1597579) (lf 3227907) (lf 990879885126238240) (lf 1597579)) (node (lf 10847144912192706764806) (lf 14630469637) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 13490512069) (lf 8855446063959214129210) (lf 13490512069) (lf 13490512069)) (node (lf 1013431976714698912) (lf 1022425978875985968) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 9887652990688889487364) (lf 3359035) (lf 127555160834096) (lf 9887652990688889487364)) (node (lf 12819243179) (lf 7527082324569524437036) (lf 12819243179) (lf 12819243179)) (node (lf 14966988999) (lf 138553498501216) (lf 14966988999) (lf 14966988999)) (node (lf 132506789404873) (lf 15235530846) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 83573018345606) (lf 3539303) (lf 83573018345606) (lf 83573018345606)) (node (lf 9002839869819446395028) (lf 9298276000423524368428) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441748167) (lf 9372081023002843512934) (lf 119311441748167) (lf 119311441748167)) (node (lf 1974385) (lf 101164599672846) (lf 1974385) (lf 1974385))) (node (node (lf 1812127759) (lf 837768490630152199) (lf 1812127759) (lf 1812127759)) (node (lf 17114325179) (lf 13690830902) (lf 17114325179) (lf 17114325179)) (node (lf 68725718605901) (lf 1022435872735952918) (lf 68725718605901) (lf 68725718605901)) (node (lf 7986798647) (lf 8191147084731138834454) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 319495) (lf 3162383) (lf 96768029491236) (lf 319495)) (node (lf 11879653543) (lf 16643981319) (lf 11879653543) (lf 11879653543)) (node (lf 12175256454401242972170) (lf 119860458373196) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 107598678076771388835266596) (lf 15235219512) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 2214731791) (lf 3162439) (lf 1044942872669356092) (lf 2214731791)) (node (lf 1369121227708629008) (lf 7527109346167288709164) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 62128917192777) (lf 139654889193596) (lf 62128917192777) (lf 62128917192777)) (node (lf 9150666052578913616040) (lf 6493974566855176880140) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 10805780631) (lf 3506547) (lf 10805780631) (lf 10805780631)) (node (lf 66524279136309) (lf 8855274923874838855732) (lf 66524279136309) (lf 66524279136309)) (node (lf 9076798002144061472918) (lf 1022435872064864268) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 132506722107568) (lf 82473304375316) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 6509830161) (lf 1144013270459334708) (lf 6509830161) (lf 6509830161)) (node (lf 5033746499) (lf 1135024762163740726) (lf 5033746499) (lf 5033746499)) (node (lf 69825498701915) (lf 1022435873004388378) (lf 69825498701915) (lf 69825498701915)) (node (lf 113643491687329514818043960) (lf 108861718052886) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 1106053) (lf 3277089) (lf 120957285662756) (lf 1106053)) (node (lf 11611234443) (lf 1008926172358901850) (lf 11611234443) (lf 11611234443)) (node (lf 51132727140365) (lf 8486529206778466173004) (lf 51132727140365) (lf 51132727140365)) (node (lf 57731273252903) (lf 1022425980218163268) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 11879587985) (lf 3490135) (lf 8191345265104976052286) (lf 11879587985)) (node (lf 16174686377) (lf 9150503889449974857772) (lf 16174686377) (lf 16174686377)) (node (lf 123709085556881) (lf 9298167939321234718810) (lf 123709085556881) (lf 123709085556881)) (node (lf 1941675) (lf 107761535320076) (lf 1941675) (lf 1941675))) (node (node (lf 12550627475) (lf 3539325) (lf 12550627475) (lf 12550627475)) (node (lf 1116994424494424216) (lf 8043744285419708792884) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 136903762043081) (lf 1022431474152505358) (lf 136903762043081) (lf 136903762043081)) (node (lf 2023635) (lf 8191237155624174780436) (lf 2023635) (lf 2023635))) (node (node (lf 11476983971) (lf 918836587491065914) (lf 11476983971) (lf 11476983971)) (node (lf 125907840344261) (lf 1144046255204073526) (lf 125907840344261) (lf 125907840344261)) (node (lf 140202699612375) (lf 1022435873407041568) (lf 140202699612375) (lf 140202699612375)) (node (lf 1040507) (lf 96767358402586) (lf 1040507) (lf 1040507))))) (node (node (node (node (lf 548883) (lf 2089087) (lf 8191093047033168429088) (lf 548883)) (node (lf 125906229502117) (lf 981896878013235276) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486466154191170060422) (lf 8043744288718243676218) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 123710025212121) (lf 1022413883576811558) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 5033271307) (lf 3375413) (lf 999895880608219184) (lf 5033271307)) (node (lf 95119232770189) (lf 1144039658604183652) (lf 95119232770189) (lf 95119232770189)) (node (lf 121509793800333) (lf 139652339056726) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129454227497) (lf 1022439175700070488) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1243006692703223812) (lf 3490145) (lf 120960238452816) (lf 1243006692703223812)) (node (lf 93091568007182266614972436) (lf 9298140892434703007788) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 48934106587159) (lf 9150621013826612281444) (lf 48934106587159) (lf 48934106587159)) (node (lf 16175177933) (lf 84671925010446) (lf 16175177933) (lf 16175177933))) (node (node (lf 120956615032972) (lf 11543830572) (lf 120956615032972) (lf 120956615032972)) (node (lf 68723570860077) (lf 9150666023434607001652) (lf 68723570860077) (lf 68723570860077)) (node (lf 122610379350171) (lf 1044959918052671508) (lf 122610379350171) (lf 122610379350171)) (node (lf 16980549813) (lf 7231844335302459260950) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 7158066364012550996100) (lf 3383707) (lf 104464342564896) (lf 7158066364012550996100)) (node (lf 1384489) (lf 15033171973) (lf 1384489) (lf 1384489)) (node (lf 14027399365) (lf 8855464078357723643962) (lf 14027399365) (lf 14027399365)) (node (lf 843875) (lf 1022439173015715888) (lf 843875) (lf 843875))) (node (node (lf 11610988683) (lf 3506491) (lf 1044936275599523896) (lf 11610988683)) (node (lf 12819243151) (lf 8264952087519248678956) (lf 12819243151) (lf 12819243151)) (node (lf 14966939791) (lf 136354743648356) (lf 14966939791) (lf 14966939791)) (node (lf 136905372803301) (lf 16846225512) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1253401) (lf 3391851) (lf 1253401) (lf 1253401)) (node (lf 34638441930791) (lf 918833285130797108) (lf 34638441930791) (lf 34638441930791)) (node (lf 122610110881943) (lf 1022395190134030348) (lf 122610110881943) (lf 122610110881943)) (node (lf 13577312605488510992432) (lf 104463134605326) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 6375563279) (lf 12080701492) (lf 6375563279) (lf 6375563279)) (node (lf 12819308705) (lf 1117004865827602486) (lf 12819308705) (lf 12819308705)) (node (lf 139103322218715) (lf 15234940950) (lf 139103322218715) (lf 139103322218715)) (node (lf 16712130775) (lf 8117396137233185439766) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 1368199) (lf 3277077) (lf 101166076067876) (lf 1368199)) (node (lf 12416524453) (lf 16912449543) (lf 12416524453) (lf 12416524453)) (node (lf 13758980235) (lf 131955086458956) (lf 13758980235) (lf 13758980235)) (node (lf 134705812644005) (lf 124807857881148) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 3288473613) (lf 3342663) (lf 999913472794427452) (lf 3288473613)) (node (lf 1450157) (lf 8264979109117012951084) (lf 1450157) (lf 1450157)) (node (lf 14027432137) (lf 9298140915524447191126) (lf 14027432137) (lf 14027432137)) (node (lf 892971) (lf 7231862344203410636812) (lf 892971) (lf 892971))) (node (node (lf 12416393365) (lf 3424633) (lf 12416393365) (lf 12416393365)) (node (lf 66524279119897) (lf 8043699249423435006004) (lf 66524279119897) (lf 66524279119897)) (node (lf 66526963769431) (lf 15234859020) (lf 66526963769431) (lf 66526963769431)) (node (lf 974931) (lf 7010501419716539875348) (lf 974931) (lf 974931))) (node (node (lf 1319057) (lf 117656670355510) (lf 1319057) (lf 1319057)) (node (lf 14161584323) (lf 1135026961187029046) (lf 14161584323) (lf 14161584323)) (node (lf 8523620447) (lf 1044959918455324698) (lf 8523620447) (lf 8523620447)) (node (lf 136905641238745) (lf 8191345243114743496726) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 1646727) (lf 3195173) (lf 8191147093527231856678) (lf 1646727)) (node (lf 12550758563) (lf 1135026961187028999) (lf 12550758563) (lf 12550758563)) (node (lf 100344827885064449117683724) (lf 9371972922318135263308) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 135805324288167) (lf 15235317828) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1204243) (lf 3277145) (lf 8117459212916736180292) (lf 1204243)) (node (lf 3959857203) (lf 119858310889516) (lf 3959857203) (lf 3959857203)) (node (lf 8855446076609772716176) (lf 9298185953719744233562) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2056363) (lf 120955675049996) (lf 2056363) (lf 2056363))) (node (node (lf 14698373275) (lf 3441023) (lf 14698373275) (lf 14698373275)) (node (lf 94905178124558541550665770) (lf 8265123228703135580212) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1117015867454570696) (lf 1044959917650018318) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 2056371) (lf 114359142055956) (lf 2056371) (lf 2056371))) (node (node (lf 55528357404707) (lf 12483354682) (lf 55528357404707) (lf 55528357404707)) (node (lf 1026932878448541828) (lf 112162668904506) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1843297) (lf 1044959918857977888) (lf 1843297) (lf 1843297)) (node (lf 2089211) (lf 999883785980313626) (lf 2089211) (lf 2089211))))) (node (node (node (node (lf 1204357) (lf 14093884496544365527102) (lf 91270202834976) (lf 1204357)) (node (lf 8412526040113556504708) (lf 1035940073407561804) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5973286983) (lf 9298122885732774887482) (lf 5973286983) (lf 5973286983)) (node (lf 123710025179297) (lf 1022425978204897318) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 11476770955) (lf 3408183) (lf 107763951239216) (lf 11476770955)) (node (lf 130303739076749) (lf 1144040758115811430) (lf 130303739076749) (lf 130303739076749)) (node (lf 8117504253868195217548) (lf 131956025983066) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 66528037642281) (lf 16846094424) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 12147957909) (lf 3424613) (lf 120960775323736) (lf 12147957909)) (node (lf 99517816152213) (lf 9371954890327439704108) (lf 99517816152213) (lf 99517816152213)) (node (lf 65427317907527) (lf 9298276031209849946212) (lf 65427317907527) (lf 65427317907527)) (node (lf 15906676909) (lf 7010483402019495477262) (lf 15906676909) (lf 15906676909))) (node (node (lf 4228128795) (lf 1035922481355735084) (lf 4228128795) (lf 4228128795)) (node (lf 1423205656064114732) (lf 9372080995515052818484) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 9224371956933029675210) (lf 1022405086409916438) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8523817079) (lf 8560009908611962896406) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 565253) (lf 3260681) (lf 118757993938976) (lf 565253)) (node (lf 7046766631) (lf 15301910628) (lf 7046766631) (lf 7046766631)) (node (lf 15638077641) (lf 8855473085556978401338) (lf 15638077641) (lf 15638077641)) (node (lf 1892579) (lf 124806918275128) (lf 1892579) (lf 1892579))) (node (node (lf 13758734477) (lf 3309885) (lf 108863999754296) (lf 13758734477)) (node (lf 104465417191590) (lf 9371756731943835041836) (lf 104465417191590) (lf 104465417191590)) (node (lf 122059750981774) (lf 136354877866086) (lf 122059750981774) (lf 122059750981774)) (node (lf 136904835899561) (lf 666609714691473420) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 5972893719) (lf 3408241) (lf 5972893719) (lf 5972893719)) (node (lf 34638307581975) (lf 1135006070465806388) (lf 34638307581975) (lf 34638307581975)) (node (lf 118211661586583) (lf 1022405085738827788) (lf 118211661586583) (lf 118211661586583)) (node (lf 132507057856721) (lf 114358739402766) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 6375858199) (lf 1026919680147488820) (lf 6375858199) (lf 6375858199)) (node (lf 12752191664) (lf 15033172022) (lf 12752191664) (lf 12752191664)) (node (lf 16980353243) (lf 1022407285701640218) (lf 16980353243) (lf 16980353243)) (node (lf 1144050661371723990) (lf 7969849206241004863510) (lf 1144050661371723990) (lf 1144050661371723990)))) (node (node (node (lf 598023) (lf 3211543) (lf 999889283538452516) (lf 598023)) (node (lf 15637881001) (lf 17046683655) (lf 15637881001) (lf 15637881001)) (node (lf 14698504387) (lf 8486466156383682871372) (lf 14698504387) (lf 14698504387)) (node (lf 9003074085041039229092) (lf 124809468690492) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 5436219409) (lf 3490125) (lf 14764703804) (lf 5436219409)) (node (lf 1450129) (lf 9297996777246626889772) (lf 1450129) (lf 1450129)) (node (lf 15101206729) (lf 9298167937122211463254) (lf 15101206729) (lf 15101206729)) (node (lf 909355) (lf 7674638245168773726220) (lf 909355) (lf 909355))) (node (node (lf 14564139161) (lf 3187075) (lf 14564139161) (lf 14564139161)) (node (lf 11511308765289616048152) (lf 117659824472116) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 66526963769369) (lf 1022401787338113038) (lf 66526963769369) (lf 66526963769369)) (node (lf 111830139851395718072385586) (lf 96766955749396) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 15100813457) (lf 126452763508790) (lf 15100813457) (lf 15100813457)) (node (lf 55530505150531) (lf 1144037459110920246) (lf 55530505150531) (lf 55530505150531)) (node (lf 8523604055) (lf 1022413883174158368) (lf 8523604055) (lf 8523604055)) (node (lf 1121531563521933528) (lf 6789122479731647971354) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 1646725) (lf 3162407) (lf 8191210143922015158310) (lf 1646725)) (node (lf 26941055131661) (lf 1080987064931844192) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724082885) (lf 9371981929517390020684) (lf 114912724082885) (lf 114912724082885)) (node (lf 1108013067185963174) (lf 1022438074980466758) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 1812127763) (lf 3391835) (lf 114362363281476) (lf 1812127763)) (node (lf 12148170915) (lf 131952938975276) (lf 12148170915) (lf 12148170915)) (node (lf 5839151123) (lf 9371981937213971415130) (lf 5839151123) (lf 5839151123)) (node (lf 7584194661) (lf 5682272792713718054926) (lf 7584194661) (lf 7584194661))) (node (node (lf 14832378011) (lf 9060139013) (lf 14832378011) (lf 14832378011)) (node (lf 94905178124557991190806554) (lf 9371927873127721943092) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9150593986187843141784) (lf 1022405086275698708) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 9224480056518695862450) (lf 122055723565076) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 55528894341157) (lf 1026922978682372154) (lf 55528894341157) (lf 55528894341157)) (node (lf 12027664485213765386246) (lf 8412634134196832010298) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 53332690018385) (lf 1022413883442593828) (lf 53332690018385) (lf 53332690018385)) (node (lf 68727329366109) (lf 104463939911706) (lf 68727329366109) (lf 68727329366109)))))) (node (node (node (node (node (lf 90119) (lf 14020088513050138345532) (lf 118757591285786) (lf 90119)) (node (lf 125905424130211) (lf 1144016568389681157) (lf 125905424130211) (lf 125905424130211)) (node (lf 14430052551) (lf 123157785346106) (lf 14430052551) (lf 14430052551)) (node (lf 53332555735073) (lf 1022431475628900388) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 1646745) (lf 3440941) (lf 8560262118987189125158) (lf 1646745)) (node (lf 33538124849165) (lf 1035953267681312868) (lf 33538124849165) (lf 33538124849165)) (node (lf 121510062301381) (lf 119861129461846) (lf 121510062301381) (lf 121510062301381)) (node (lf 66527500755045) (lf 1022435876628267088) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 14161191059) (lf 3244381) (lf 114362497499206) (lf 14161191059)) (node (lf 1482805) (lf 8265105209906579554348) (lf 1482805) (lf 1482805)) (node (lf 14430134467) (lf 9372081016405773746266) (lf 14430134467) (lf 14430134467)) (node (lf 7315693645) (lf 8117243010447808053262) (lf 7315693645) (lf 7315693645))) (node (node (lf 14832378005) (lf 837764097616855084) (lf 14832378005) (lf 14832378005)) (node (lf 1126004372998078634) (lf 9150611980239078457396) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 51133398278171) (lf 124804502355988) (lf 51133398278171) (lf 51133398278171)) (node (lf 8389566565) (lf 8117261029244364079126) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 1597575) (lf 1148555360443547838) (lf 7674674284960909033504) (lf 1597575)) (node (lf 10846928731713944436742) (lf 14362386518) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 5973352521) (lf 9150566947541339553850) (lf 5973352521) (lf 5973352521)) (node (lf 123709622460577) (lf 15235072038) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 7453250302387237781643) (lf 3227961) (lf 120958090969136) (lf 7453250302387237781643)) (node (lf 1062944631225090188) (lf 1144050653854679160) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14027415751) (lf 126458870415456) (lf 14027415751) (lf 14027415751)) (node (lf 128108608659657) (lf 16846127196) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 3691175955) (lf 3408231) (lf 127558247841886) (lf 3691175955)) (node (lf 828761849185206420) (lf 9371981911925203976236) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 103367511432038939215052822) (lf 9372026979807314968678) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7584211047) (lf 90169483231246) (lf 7584211047) (lf 7584211047))) (node (node (lf 4228128783) (lf 1144008872412823596) (lf 4228128783) (lf 4228128783)) (node (lf 8523341883) (lf 1116994970222805046) (lf 8523341883) (lf 8523341883)) (node (lf 1810525) (lf 124804636573718) (lf 1810525) (lf 1810525)) (node (lf 8523800663) (lf 7969741119849947774998) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1105927) (lf 3260685) (lf 8560036937906308562980) (lf 1105927)) (node (lf 7046832169) (lf 16107217008) (lf 7046832169) (lf 7046832169)) (node (lf 6107537483) (lf 9372062984415078187066) (lf 6107537483) (lf 6107537483)) (node (lf 57731139018789) (lf 1022438074040942648) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1171595) (lf 3227973) (lf 127555697705016) (lf 1171595)) (node (lf 1450033) (lf 1008900880973873196) (lf 1450033) (lf 1450033)) (node (lf 62128917192781) (lf 139654083887216) (lf 62128917192781) (lf 62128917192781)) (node (lf 8855486620552901755048) (lf 8191029985643268849676) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 5972959257) (lf 3391859) (lf 5972959257) (lf 5972959257)) (node (lf 1515577) (lf 8043618184630142189620) (lf 1515577) (lf 1515577)) (node (lf 8191327264458147414166) (lf 124803965485068) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 132506990739632) (lf 127552879132686) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 10551960982613441822734) (lf 1144013269854748677) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 1597507) (lf 17046683702) (lf 1597507) (lf 1597507)) (node (lf 1135030266232520908) (lf 1130507970409906202) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 13872496543863466164312) (lf 107762206408726) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 598041) (lf 3178785) (lf 108862657576996) (lf 598041)) (node (lf 1417387) (lf 1035945571099918422) (lf 1417387) (lf 1417387)) (node (lf 42336231399437) (lf 8486511192379956658252) (lf 42336231399437) (lf 42336231399437)) (node (lf 65428391796839) (lf 1022439173955239998) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 10805715085) (lf 3359063) (lf 114361960628286) (lf 10805715085)) (node (lf 11879686289) (lf 8412634126500250615852) (lf 11879686289) (lf 11879686289)) (node (lf 123709085556937) (lf 9298239994716249522262) (lf 123709085556937) (lf 123709085556937)) (node (lf 1941731) (lf 9395732492) (lf 1941731) (lf 1941731))) (node (node (lf 6107389979) (lf 3441021) (lf 6107389979) (lf 6107389979)) (node (lf 136901614280857) (lf 136351522422836) (lf 136901614280857) (lf 136901614280857)) (node (lf 123709622509769) (lf 1022418280012775438) (lf 123709622509769) (lf 123709622509769)) (node (lf 2007219) (lf 999880487445430292) (lf 2007219) (lf 2007219))) (node (node (lf 11208532131) (lf 138547525812278) (lf 11208532131) (lf 11208532131)) (node (lf 11953940561512800755716) (lf 1135033558256894006) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 140202833862871) (lf 1022424878290599968) (lf 140202833862871) (lf 140202833862871)) (node (lf 1121530463204868280) (lf 90170288537626) (lf 1121530463204868280) (lf 1121530463204868280))))) (node (node (node (node (lf 286731) (lf 139105000128732) (lf 127553684439066) (lf 286731)) (node (lf 99517413531813) (lf 13690830855) (lf 99517413531813) (lf 99517413531813)) (node (lf 15503777987) (lf 136351925076026) (lf 15503777987) (lf 15503777987)) (node (lf 12986944728738600517664) (lf 1044959919126413348) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 1006739467) (lf 3244337) (lf 127554489745446) (lf 1006739467)) (node (lf 90673421238057828838834188) (lf 1135032458745249797) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 121510062301325) (lf 131955757547606) (lf 121510062301325) (lf 121510062301325)) (node (lf 62129454243881) (lf 15235416144) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 12013756563) (lf 3375457) (lf 122059079008326) (lf 12013756563)) (node (lf 31339638464533) (lf 8412697176895033917484) (lf 31339638464533) (lf 31339638464533)) (node (lf 981902380672499858) (lf 8855473106447699329120) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7315497005) (lf 6789095451536813932558) (lf 7315497005) (lf 7315497005))) (node (node (lf 990879889287708812) (lf 11543085061) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 9224227823600260169882) (lf 9150620987438333214772) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 104576584825608357357895706) (lf 1022435872601735188) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16712114405) (lf 6789122477532624715798) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 1335443) (lf 3260675) (lf 999887084515196960) (lf 1335443)) (node (lf 15503532199) (lf 14630821978) (lf 15503532199) (lf 15503532199)) (node (lf 14027399367) (lf 9150593969139103825978) (lf 14027399367) (lf 14027399367)) (node (lf 1013431976446263456) (lf 1022431476434206768) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 9887797105876965343236) (lf 3391803) (lf 855785088431390776) (lf 9887797105876965343236)) (node (lf 11879669903) (lf 98967589650476) (lf 11879669903) (lf 11879669903)) (node (lf 14027382927) (lf 139653010145376) (lf 14027382927) (lf 14027382927)) (node (lf 132506789404841) (lf 14899175518) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 963853893275631750) (lf 3178857) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1098977826827436180) (lf 9372062976718496792620) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 119311441748119) (lf 9298276037806919712880) (lf 119311441748119) (lf 119311441748119)) (node (lf 62129856913457) (lf 999877188910546958) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 4228079639) (lf 918833289090400308) (lf 4228079639) (lf 4228079639)) (node (lf 2089151) (lf 981896874993221686) (lf 2089151) (lf 2089151)) (node (lf 68725987057741) (lf 1022438071759241238) (lf 68725987057741) (lf 68725987057741)) (node (lf 7986667575) (lf 96767089967126) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 581639) (lf 3178773) (lf 828752495416639524) (lf 581639)) (node (lf 12416524455) (lf 16644104312) (lf 12416524455) (lf 12416524455)) (node (lf 1679563) (lf 123158993305676) (lf 1679563) (lf 1679563)) (node (lf 130307766132933) (lf 16845832248) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 3288473615) (lf 3211591) (lf 13153894460) (lf 3288473615)) (node (lf 11216124826914660876304) (lf 102266124582956) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 62128917192721) (lf 8265123247394833252438) (lf 62128917192721) (lf 62128917192721)) (node (lf 909421) (lf 7674566187574735667212) (lf 909421) (lf 909421))) (node (node (lf 12416393367) (lf 3252619) (lf 12416393367) (lf 12416393367)) (node (lf 66524279136297) (lf 9297996781644673400884) (lf 66524279136297) (lf 66524279136297)) (node (lf 9076798001593970114710) (lf 1022438071088152588) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 974965) (lf 84672327663636) (lf 974965) (lf 974965))) (node (node (lf 1297089471455625232) (lf 112159246352438) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 97322144410151951708749891) (lf 1144031961552699446) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 6510338139) (lf 1022438072027676698) (lf 6510338139) (lf 6510338139)) (node (lf 136905775456473) (lf 114359276273686) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 1187975) (lf 3359011) (lf 122056797306916) (lf 1187975)) (node (lf 1400995) (lf 1035947770123173978) (lf 1400995) (lf 1400995)) (node (lf 51132458639373) (lf 8855464088253328293964) (lf 51132458639373) (lf 51132458639373)) (node (lf 108203214782563847118798918) (lf 1022431477776384068) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 14027071633) (lf 3178841) (lf 120959030493246) (lf 14027071633)) (node (lf 16174686353) (lf 9298077842039919706156) (lf 16174686353) (lf 16174686353)) (node (lf 132505178579089) (lf 9371954915616207143002) (lf 132505178579089) (lf 132505178579089)) (node (lf 1859787) (lf 108861046964236) (lf 1859787) (lf 1859787))) (node (node (lf 14698111123) (lf 3359103) (lf 14698111123) (lf 14698111123)) (node (lf 1531963) (lf 8265105214304626065460) (lf 1531963) (lf 1531963)) (node (lf 136903762043033) (lf 1022435872199081998) (lf 136903762043033) (lf 136903762043033)) (node (lf 2023603) (lf 107762072190996) (lf 2023603) (lf 2023603))) (node (node (lf 12013854883) (lf 918836587625283642) (lf 12013854883) (lf 12013854883)) (node (lf 918844288368394372) (lf 1135043453861691446) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 17114587355) (lf 1022438072430329888) (lf 17114587355) (lf 17114587355)) (node (lf 1007707) (lf 7674674281662374150170) (lf 1007707) (lf 1007707))))) (node (node (node (node (lf 548899) (lf 14093884496544902529118) (lf 90170691190816) (lf 548899)) (node (lf 6641602578041397330052) (lf 1008918475643289676) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1646665) (lf 8265105217603160948794) (lf 1646665) (lf 1646665)) (node (lf 123710025212113) (lf 1022418281623388198) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 1812062219) (lf 3424565) (lf 11811651632) (lf 1812062219)) (node (lf 97318390243469) (lf 1144039658738401380) (lf 97318390243469) (lf 97318390243469)) (node (lf 130305886822541) (lf 123159932829786) (lf 130305886822541) (lf 130305886822541)) (node (lf 66527500738633) (lf 1044959922616074328) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10182836929063844724740) (lf 3514795) (lf 122059750096976) (lf 10182836929063844724740)) (node (lf 93091568025196665124454420) (lf 9371927868729675431980) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 52232775721031) (lf 9298194966416557129828) (lf 52232775721031) (lf 52232775721031)) (node (lf 16175177901) (lf 6493974567954688507918) (lf 16175177901) (lf 16175177901))) (node (node (lf 120957017686156) (lf 1026915281966759980) (lf 120957017686156) (lf 120957017686156)) (node (lf 68723570810925) (lf 9298239976024551850036) (lf 68723570810925) (lf 68723570810925)) (node (lf 121510733439131) (lf 15234924564) (lf 121510733439131) (lf 121510733439131)) (node (lf 16443547829) (lf 7969714098252183502870) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 106501) (lf 3178761) (lf 107762877497376) (lf 106501)) (node (lf 2751782949) (lf 15033475168) (lf 2751782949) (lf 2751782949)) (node (lf 14564270277) (lf 9150611983537613340730) (lf 14564270277) (lf 14564270277)) (node (lf 811075) (lf 1044959919931719728) (lf 811075) (lf 811075))) (node (node (lf 13758472331) (lf 3522875) (lf 12348522552) (lf 13758472331)) (node (lf 11476983951) (lf 8412526040109193527340) (lf 11476983951) (lf 11476983951)) (node (lf 14966907023) (lf 138553766936676) (lf 14966907023) (lf 14966907023)) (node (lf 132506789388489) (lf 5903597691702104670220) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1677910037) (lf 3457387) (lf 1677910037) (lf 1677910037)) (node (lf 34638441930775) (lf 12080037940) (lf 34638441930775) (lf 34638441930775)) (node (lf 119311441649815) (lf 1022398488668962828) (lf 119311441649815) (lf 119311441649815)) (node (lf 13577312605488510795824) (lf 107761669537806) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 6375858203) (lf 1008905281637974068) (lf 6375858203) (lf 6375858203)) (node (lf 12819243169) (lf 1144026463994478646) (lf 12819243169) (lf 12819243169)) (node (lf 15101305051) (lf 16845553686) (lf 15101305051) (lf 15101305051)) (node (lf 17114783975) (lf 101165136543766) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1630343) (lf 3293461) (lf 855774093315112996) (lf 1630343)) (node (lf 15637749925) (lf 16912539772) (lf 15637749925) (lf 15637749925)) (node (lf 1663171) (lf 136353133035596) (lf 1663171) (lf 1663171)) (node (lf 128108474179749) (lf 124808529051708) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 5435957261) (lf 3195211) (lf 13959299132) (lf 5435957261)) (node (lf 11879686289) (lf 8412553061706957799468) (lf 11879686289) (lf 11879686289)) (node (lf 15101206733) (lf 9371927891819419615318) (lf 15101206733) (lf 15101206733)) (node (lf 909411) (lf 8191093036038052151308) (lf 909411) (lf 909411))) (node (node (lf 14563877013) (lf 3449251) (lf 14563877013) (lf 14563877013)) (node (lf 11511025036863824265240) (lf 8265060178308352278580) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 53332287348761) (lf 16845471756) (lf 53332287348761) (lf 53332287348761)) (node (lf 974899) (lf 7231862348601457147924) (lf 974899) (lf 974899))) (node (node (lf 15100813457) (lf 119855693643830) (lf 15100813457) (lf 15100813457)) (node (lf 14161633475) (lf 1144034160575987766) (lf 14161633475) (lf 14161633475)) (node (lf 69825364451415) (lf 15234973722) (lf 69825364451415) (lf 69825364451415)) (node (lf 136905641238713) (lf 120956346138646) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1187973) (lf 3227941) (lf 96768163708966) (lf 1187973)) (node (lf 12550758539) (lf 1135026961925505114) (lf 12550758539) (lf 12550758539)) (node (lf 100344827939109294114947084) (lf 8855473095452583051340) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 128108608413863) (lf 16845930564) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1543675923) (lf 3293529) (lf 8560181070686570725444) (lf 1543675923)) (node (lf 3959873587) (lf 123156845821996) (lf 3959873587) (lf 3959873587)) (node (lf 1728595) (lf 9371972930014716657754) (lf 1728595) (lf 1728595)) (node (lf 1663147) (lf 122055186694156) (lf 1663147) (lf 1663147))) (node (node (lf 981886983751221386) (lf 3473791) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 94905178124558541550665754) (lf 8412697181293080428596) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1008925627905540248) (lf 15234875406) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1859795) (lf 118757188632596) (lf 1859795) (lf 1859795))) (node (node (lf 55528894275619) (lf 981886982408585274) (lf 55528894275619) (lf 55528894275619)) (node (lf 1026932878649892996) (lf 7896125300132025040954) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 53332690051161) (lf 15235022880) (lf 53332690051161) (lf 53332690051161)) (node (lf 2056411) (lf 10335256602) (lf 2056411) (lf 2056411))))) (node (node (node (node (lf 1335429) (lf 115457101795695841518534718) (lf 7674638256163890004000) (lf 1335429)) (node (lf 8412526040113757855876) (lf 1035940073541779532) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 7047028807) (lf 9371909862027747311674) (lf 7047028807) (lf 7047028807)) (node (lf 123710025113761) (lf 1022431475763118118) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 13624254603) (lf 3424567) (lf 108863462883376) (lf 13624254603)) (node (lf 792728653582860428) (lf 1144040758250029158) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8707800064226900869260) (lf 136354072559706) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 108807751456828358694338600) (lf 1022439175968505948) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 810731505810817156) (lf 3457381) (lf 122060286967896) (lf 810731505810817156)) (node (lf 101716973625493) (lf 9298185928430976794668) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232641372183) (lf 9372063007504822370404) (lf 52232641372183) (lf 52232641372183)) (node (lf 16980484301) (lf 8117288046444081840142) (lf 16980484301) (lf 16980484301))) (node (node (lf 6375612443) (lf 1080958477629521964) (lf 6375612443) (lf 6375612443)) (node (lf 1423205656064065580) (lf 918836583665713206) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 9224371956933029675162) (lf 1022407285433204758) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8121147495) (lf 87970996813846) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1155205) (lf 3293449) (lf 8191345248612301635616) (lf 1155205)) (node (lf 3288670245) (lf 15301640199) (lf 3288670245) (lf 3288670245)) (node (lf 15638143177) (lf 9150666026733141884986) (lf 15638143177) (lf 15638143177)) (node (lf 1859779) (lf 1022421581366280248) (lf 1859779) (lf 1859779))) (node (node (lf 7527046280383705464964) (lf 3350935) (lf 114361557975096) (lf 7527046280383705464964)) (node (lf 96768433111182) (lf 837764092583657516) (lf 96768433111182) (lf 96768433111182)) (node (lf 122059750949006) (lf 138553901154406) (lf 122059750949006) (lf 122059750949006)) (node (lf 136905372803273) (lf 7231790286609372577804) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 2214797333) (lf 3441009) (lf 2214797333) (lf 2214797333)) (node (lf 93696104730989123407855654) (lf 1144013269854765108) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 122609976533143) (lf 1022407284762116108) (lf 122609976533143) (lf 122609976533143)) (node (lf 132507057856689) (lf 118756785979406) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 6375858191) (lf 1035926879268028468) (lf 6375858191) (lf 6375858191)) (node (lf 12752191648) (lf 15301640246) (lf 12752191648) (lf 12752191648)) (node (lf 139103322218701) (lf 1022408385213284378) (lf 139103322218701) (lf 139103322218701)) (node (lf 2039929) (lf 8117423158830949711894) (lf 2039929) (lf 2039929)))) (node (node (node (lf 204817) (lf 3293463) (lf 11006345252) (lf 204817)) (node (lf 1400875) (lf 17046757502) (lf 1400875) (lf 1400875)) (node (lf 14698504331) (lf 8265123241897275113548) (lf 14698504331) (lf 14698504331)) (node (lf 8707908163813707907236) (lf 127558583386172) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 9731956877) (lf 3244369) (lf 14898937916) (lf 9731956877)) (node (lf 1974449) (lf 9371783753541599313964) (lf 1974449) (lf 1974449)) (node (lf 16174948553) (lf 9371954913417183887446) (lf 16174948553) (lf 16174948553)) (node (lf 811083) (lf 8191147079233580695564) (lf 811083) (lf 811083))) (node (node (lf 1269787) (lf 3219847) (lf 1269787) (lf 1269787)) (node (lf 12416622761) (lf 119858847760436) (lf 12416622761) (lf 12416622761)) (node (lf 12691792317210438467608) (lf 1022405085873045518) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2023669) (lf 7010591491709087449108) (lf 2023669) (lf 2023669))) (node (node (lf 1335331) (lf 126452897726518) (lf 1335331) (lf 1335331)) (node (lf 55530505183301) (lf 1035953265466703926) (lf 55530505183301) (lf 55530505183301)) (node (lf 123710025195735) (lf 1022418281220735008) (lf 123710025195735) (lf 123710025195735)) (node (lf 1121531563521933496) (lf 7010483408616565243930) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 1253521) (lf 3260711) (lf 104464745218086) (lf 1253521)) (node (lf 33538124898341) (lf 1117015861816655968) (lf 33538124898341) (lf 33538124898341)) (node (lf 121510062301387) (lf 9298239989218691383372) (lf 121510062301387) (lf 121510062301387)) (node (lf 1044962122311188646) (lf 1022439174492110918) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 5570256915) (lf 3440987) (lf 120959433146436) (lf 5570256915)) (node (lf 12148170899) (lf 136350985551916) (lf 12148170899) (lf 12148170899)) (node (lf 6107586627) (lf 9298239996915272777818) (lf 6107586627) (lf 6107586627)) (node (lf 8389533805) (lf 5903633721598635327502) (lf 8389533805) (lf 8389533805))) (node (node (lf 10403094669) (lf 1105925) (lf 10403094669) (lf 10403094669)) (node (lf 105015911276715) (lf 9298167918430513791028) (lf 105015911276715) (lf 105015911276715)) (node (lf 1117015867454455960) (lf 1022407285298987028) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 2007157) (lf 127553281785876) (lf 2007157) (lf 2007157))) (node (node (lf 88253503491431971867082756) (lf 1035930177802911802) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12027736542807803314182) (lf 8855355991966666555450) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 53332690018337) (lf 1022418281489170468) (lf 53332690018337) (lf 53332690018337)) (node (lf 68726792364093) (lf 107762474844186) (lf 68726792364093) (lf 68726792364093)))))) (node (node (node (node (node (lf 155655) (lf 114852565098911132447113276) (lf 8191345245313766752282) (lf 155655)) (node (lf 99517413499043) (lf 1144016568860000314) (lf 99517413499043) (lf 99517413499043)) (node (lf 15503794375) (lf 125356808634426) (lf 15503794375) (lf 15503794375)) (node (lf 53332287299617) (lf 1022435873675477028) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1646761) (lf 3457325) (lf 118758396592166) (lf 1646761)) (node (lf 59927477723173) (lf 1080989263955099748) (lf 59927477723173) (lf 59927477723173)) (node (lf 130306155323589) (lf 123159664394326) (lf 130306155323589) (lf 130306155323589)) (node (lf 57731273498697) (lf 1022438075651555408) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 10403111059) (lf 3277149) (lf 8560262136579375169606) (lf 10403111059)) (node (lf 31339638579237) (lf 9298122878036193493036) (lf 31339638579237) (lf 31339638579237)) (node (lf 14430134419) (lf 8486529217773582450784) (lf 14430134419) (lf 14430134419)) (node (lf 7315693613) (lf 8191029986742780477454) (lf 7315693613) (lf 7315693613))) (node (node (lf 14832377997) (lf 918828887084204037) (lf 14832377997) (lf 14832377997)) (node (lf 1126004372998078618) (lf 9298185932829023305780) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 52232909905947) (lf 1022421578950361108) (lf 52232909905947) (lf 52232909905947)) (node (lf 8389566517) (lf 8191048005539336503318) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 1204363) (lf 3162371) (lf 8191183119025716002848) (lf 1204363)) (node (lf 10847144904496058220550) (lf 14362001415) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 7047094345) (lf 9298140900131284402234) (lf 7047094345) (lf 7047094345)) (node (lf 8302034753247350751392) (lf 16845684774) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 1155085) (lf 3277113) (lf 8560289146082511536176) (lf 1155085)) (node (lf 1062946280693858444) (lf 810742494550982700) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14966989003) (lf 131956428636256) (lf 14966989003) (lf 14966989003)) (node (lf 128108608659625) (lf 1044959923018727518) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 5838921751) (lf 3424615) (lf 5838921751) (lf 5838921751)) (node (lf 1098979476296319140) (lf 9298239971626505338924) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 103367511432038389123694614) (lf 9298276032309361573990) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8523751535) (lf 91268994875406) (lf 8523751535) (lf 8523751535))) (node (node (lf 6375612431) (lf 98964972421172) (lf 6375612431) (lf 6375612431)) (node (lf 8523341879) (lf 1135009369000722486) (lf 8523341879) (lf 8523341879)) (node (lf 53332555817037) (lf 1022425977131155478) (lf 53332555817037) (lf 53332555817037)) (node (lf 8523800631) (lf 8191102048734865047574) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 122887) (lf 3293453) (lf 91270471270436) (lf 122887)) (node (lf 7046897705) (lf 16107233392) (lf 7046897705) (lf 7046897705)) (node (lf 6107521091) (lf 9372080998813587701818) (lf 6107521091) (lf 6107521091)) (node (lf 107598678076773038304280644) (lf 1022439173552586808) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1187857) (lf 3260741) (lf 999903577189630012) (lf 1187857)) (node (lf 62125695672361) (lf 1135001672419295276) (lf 62125695672361) (lf 62125695672361)) (node (lf 53331750395921) (lf 138555109113976) (lf 53331750395921) (lf 53331750395921)) (node (lf 9150634525732254580904) (lf 82472767504396) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 5973155865) (lf 3424627) (lf 5973155865) (lf 5973155865)) (node (lf 31339772813353) (lf 8264979113515059462196) (lf 31339772813353) (lf 31339772813353)) (node (lf 9076798002144061571222) (lf 1022425976460066828) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1085497268139327664) (lf 5903633724897170210836) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1318945) (lf 1144013270325116980) (lf 1318945) (lf 1318945)) (node (lf 4765294659) (lf 1035945568885194806) (lf 4765294659) (lf 4765294659)) (node (lf 1826911) (lf 1022425977399590938) (lf 1826911) (lf 1826911)) (node (lf 13872496543863466164280) (lf 8117459187627968741398) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 598057) (lf 3211553) (lf 114360215797796) (lf 598057)) (node (lf 11611234467) (lf 1080981567373705302) (lf 11611234467) (lf 11611234467)) (node (lf 51132727140421) (lf 8855446073854818779212) (lf 51132727140421) (lf 51132727140421)) (node (lf 61029942616103) (lf 1130525565012131902) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 11879456909) (lf 3408215) (lf 8191327250706466537534) (lf 11879456909)) (node (lf 16174686381) (lf 8486421102795223040044) (lf 16174686381) (lf 16174686381)) (node (lf 132505178579145) (lf 9372081014206750490710) (lf 132505178579145) (lf 132505178579145)) (node (lf 2056429) (lf 8191210129628363997196) (lf 2056429) (lf 2056429))) (node (node (lf 50031738707987) (lf 3473789) (lf 50031738707987) (lf 50031738707987)) (node (lf 16711622825) (lf 138550545711156) (lf 16711622825) (lf 16711622825)) (node (lf 136904298930391) (lf 124804099702798) (lf 136904298930391) (lf 136904298930391)) (node (lf 2056439) (lf 9932603412) (lf 2056439) (lf 2056439))) (node (node (lf 11476967587) (lf 139646903238710) (lf 11476967587) (lf 11476967587)) (node (lf 112713432342723) (lf 1144040757645852726) (lf 112713432342723) (lf 112713432342723)) (node (lf 17114603743) (lf 1022425977802244128) (lf 17114603743) (lf 17114603743)) (node (lf 2056315) (lf 8191102050933888303130) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 548875) (lf 139105000063196) (lf 6125057710773940551712) (lf 548875)) (node (lf 125905692598437) (lf 13691314252) (lf 125905692598437) (lf 125905692598437)) (node (lf 127008023044291) (lf 138550948364346) (lf 127008023044291) (lf 127008023044291)) (node (lf 12986944728738600452128) (lf 15235055652) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 1812045835) (lf 3260721) (lf 101166881374256) (lf 1812045835)) (node (lf 97318390292645) (lf 1135032459349426276) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306155323533) (lf 136353804124246) (lf 130306155323533) (lf 130306155323533)) (node (lf 66528037642341) (lf 16846028880) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 14161240211) (lf 3408225) (lf 127556637229126) (lf 14161240211)) (node (lf 33538661720085) (lf 8486484153190006341676) (lf 33538661720085) (lf 33538661720085)) (node (lf 1761367) (lf 9371981940512506298464) (lf 1761367) (lf 1761367)) (node (lf 16175177957) (lf 7010456380421731205134) (lf 16175177957) (lf 16175177957))) (node (node (lf 120957017735316) (lf 11543814188) (lf 120957017735316) (lf 120957017735316)) (node (lf 33539064504365) (lf 9298194940028278063156) (lf 33539064504365) (lf 33539064504365)) (node (lf 104576584816600607743361050) (lf 1022438071625023508) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 16712114357) (lf 720658407778156566) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 1597587) (lf 3416479) (lf 10737909792) (lf 1597587)) (node (lf 15503515811) (lf 14630469639) (lf 15503515811) (lf 15503515811)) (node (lf 14564270279) (lf 9298167921729048674362) (lf 14564270279) (lf 14564270279)) (node (lf 1013430876934635680) (lf 1022435874480783408) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 9887797121270128132100) (lf 3440955) (lf 990893079265771576) (lf 9887797121270128132100)) (node (lf 12819243175) (lf 7896017206044386557996) (lf 12819243175) (lf 12819243175)) (node (lf 14966988943) (lf 126459138850916) (lf 14966988943) (lf 14966988943)) (node (lf 136904835915977) (lf 16846143582) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 117657945956486) (lf 3309929) (lf 117657945956486) (lf 117657945956486)) (node (lf 1098979476296204436) (lf 9372080991117006307372) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 122610110881991) (lf 9372081028500401651824) (lf 122610110881991) (lf 122610110881991)) (node (lf 62129454063665) (lf 9529950222) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 6375563287) (lf 12080685108) (lf 6375563287) (lf 6375563287)) (node (lf 17114325179) (lf 1008918473160097846) (lf 17114325179) (lf 17114325179)) (node (lf 1567305453124927564) (lf 1022439171270885398) (lf 1567305453124927564) (lf 1567305453124927564)) (node (lf 17114800375) (lf 7010591492808599076886) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 1171591) (lf 3195157) (lf 7010591500505180471332) (lf 1171591)) (node (lf 15637749927) (lf 16912449541) (lf 15637749927) (lf 15637749927)) (node (lf 13758980291) (lf 125358016593996) (lf 13758980291) (lf 13758980291)) (node (lf 130307766132901) (lf 124807320944700) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 5435957263) (lf 3227975) (lf 999907975236206652) (lf 5435957263)) (node (lf 1369155862660448272) (lf 7896044227642150830124) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 12396644407632368042000) (lf 8855419057754612645974) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 893027) (lf 8191075021639542636556) (lf 893027) (lf 893027))) (node (node (lf 14563877015) (lf 3375481) (lf 14563877015) (lf 14563877015)) (node (lf 66524279136281) (lf 9371783757939645825076) (lf 66524279136281) (lf 66524279136281)) (node (lf 1777753) (lf 1022439170599796748) (lf 1777753) (lf 1777753)) (node (lf 958547) (lf 7969714097152671875092) (lf 958547) (lf 958547))) (node (node (lf 1319065) (lf 1089590) (lf 1319065) (lf 1319065)) (node (lf 13356277955) (lf 1080983764853276726) (lf 13356277955) (lf 13356277955)) (node (lf 69825498701911) (lf 1022439171539320858) (lf 69825498701911) (lf 69825498701911)) (node (lf 136905775456441) (lf 8191327228716233981974) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 1253511) (lf 3457315) (lf 127554355527716) (lf 1253511)) (node (lf 1532075) (lf 1080983766396960858) (lf 1532075) (lf 1532075)) (node (lf 100344827939109294114947140) (lf 9150611993433217990732) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 108203214782563847118798886) (lf 1022438074846249028) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 14027202705) (lf 3211609) (lf 122058542137406) (lf 14027202705)) (node (lf 1466419) (lf 9371864818334892130348) (lf 1466419) (lf 1466419)) (node (lf 132506252353737) (lf 8486529214475047567450) (lf 132506252353737) (lf 132506252353737)) (node (lf 1859755) (lf 114358605185036) (lf 1859755) (lf 1859755))) (node (node (lf 12550627467) (lf 3383707) (lf 12550627467) (lf 12550627467)) (node (lf 34638710399003) (lf 9298122882434240004148) (lf 34638710399003) (lf 34638710399003)) (node (lf 136904298930377) (lf 1022438071222370318) (lf 136904298930377) (lf 136904298930377)) (node (lf 2056419) (lf 7969885233938512265236) (lf 2056419) (lf 2056419))) (node (node (lf 8338730055520019054755) (lf 12482723845) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8412634141899923931268) (lf 1144050653250650166) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 17114587351) (lf 1022439171941974048) (lf 17114587351) (lf 17114587351)) (node (lf 1007675) (lf 8191183115727181119514) (lf 1007675) (lf 1007675))))) (node (node (node (node (lf 77978150488493595035746308) (lf 14093884496544902529086) (lf 6494001599448057430048) (lf 77978150488493595035746308)) (node (lf 8412490009117514285188) (lf 1008918475777507404) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4899528773) (lf 8412679170193105797178) (lf 4899528773) (lf 4899528773)) (node (lf 123710025212065) (lf 124805710315558) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 9597722763) (lf 3473717) (lf 104465416306736) (lf 9597722763)) (node (lf 130304007577765) (lf 1080990363466727526) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306960629901) (lf 125358956118106) (lf 130306960629901) (lf 130306960629901)) (node (lf 66527500738601) (lf 14496325720) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1243022086067363844) (lf 3375461) (lf 127557308317776) (lf 1243022086067363844)) (node (lf 101716973740197) (lf 9150593961442522431532) (lf 101716973740197) (lf 101716973740197)) (node (lf 52232775720983) (lf 9371981942711529554020) (lf 52232775720983) (lf 52232775720983)) (node (lf 16980484325) (lf 6789122473134578204686) (lf 16980484325) (lf 16980484325))) (node (node (lf 2214813719) (lf 1026915282100977708) (lf 2214813719) (lf 2214813719)) (node (lf 1423171021246464044) (lf 9372026952319524274228) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 122610245066907) (lf 16845537300) (lf 122610245066907) (lf 122610245066907)) (node (lf 1135043461982748852) (lf 8117288050842128351254) (lf 1135043461982748852) (lf 1135043461982748852)))) (node (node (node (lf 172037) (lf 3211529) (lf 108862389141536) (lf 172037)) (node (lf 3288670247) (lf 15033171975) (lf 3288670247) (lf 3288670247)) (node (lf 15638012101) (lf 9298185936127558189114) (lf 15638012101) (lf 15638012101)) (node (lf 811043) (lf 15235153968) (lf 811043) (lf 811043))) (node (node (lf 11611021453) (lf 3244349) (lf 8191210153817619808312) (lf 11611021453)) (node (lf 12819193999) (lf 8855247897879028072492) (lf 12819193999) (lf 12819193999)) (node (lf 122059750981830) (lf 139653278580836) (lf 122059750981830) (lf 122059750981830)) (node (lf 132506789388457) (lf 6493893502061884063756) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 2214797335) (lf 3285391) (lf 2214797335) (lf 2214797335)) (node (lf 31339772698647) (lf 981883680853508148) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804250415255) (lf 1022399588180606988) (lf 135804250415255) (lf 135804250415255)) (node (lf 13577312605488242360368) (lf 8117459183229922230286) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 4228046863) (lf 1026919680013271092) (lf 4228046863) (lf 4228046863)) (node (lf 12416589985) (lf 14362001462) (lf 12416589985) (lf 12416589985)) (node (lf 139103053766861) (lf 1022405086678351898) (lf 139103053766861) (lf 139103053766861)) (node (lf 17114783959) (lf 999881586957058070) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 139271) (lf 3326229) (lf 882795691481989156) (lf 139271)) (node (lf 12416589993) (lf 17046683653) (lf 12416589993) (lf 12416589993)) (node (lf 1794251) (lf 138552156323916) (lf 1794251) (lf 1794251)) (node (lf 130307497435301) (lf 124809065988156) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 3288604689) (lf 3375437) (lf 999917870841004092) (lf 3288604689)) (node (lf 16174686381) (lf 8855274919476792344620) (lf 16174686381) (lf 16174686381)) (node (lf 16174948557) (lf 8855446079352376918102) (lf 16174948557) (lf 16174948557)) (node (lf 1007727) (lf 90169349013516) (lf 1007727) (lf 1007727))) (node (node (lf 12416458905) (lf 3473785) (lf 12416458905) (lf 12416458905)) (node (lf 94300641405253634983526424) (lf 9298077846437966217268) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 66526426882073) (lf 1022398488803180558) (lf 66526426882073) (lf 66526426882073)) (node (lf 811091) (lf 90169885884436) (lf 811091) (lf 811091))) (node (node (lf 1843361) (lf 123154362794038) (lf 1843361) (lf 1843361)) (node (lf 8338874188302428700867) (lf 1117015860944044086) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6376087639) (lf 1022407286104293408) (lf 6376087639) (lf 6376087639)) (node (lf 136905641107641) (lf 122055857782806) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 1253509) (lf 3260709) (lf 101166210285606) (lf 1253509)) (node (lf 1417261) (lf 1144034161046044762) (lf 1417261) (lf 1417261)) (node (lf 100344827939107644646129676) (lf 9150621000632472748108) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 135805189808295) (lf 1022431477910601798) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1812111379) (lf 3342681) (lf 108864805060676) (lf 1812111379)) (node (lf 3959840803) (lf 125355869110316) (lf 3959840803) (lf 3959840803)) (node (lf 6107619411) (lf 9150621008329054142554) (lf 6107619411) (lf 6107619411)) (node (lf 1126029664382959786) (lf 127552744914956) (lf 1126029664382959786) (lf 1126029664382959786))) (node (node (lf 10805797013) (lf 3506559) (lf 10805797013) (lf 10805797013)) (node (lf 94905178124558541550600218) (lf 8855419039062914973748) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1117015867454570648) (lf 16845488142) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 1859763) (lf 120956211920916) (lf 1859763) (lf 1859763))) (node (node (lf 55528357437477) (lf 1008908580038639674) (lf 55528357437477) (lf 55528357437477)) (node (lf 1630279) (lf 8043699252721969889338) (lf 1630279) (lf 1630279)) (node (lf 53332690051153) (lf 16845635616) (lf 53332690051153) (lf 53332690051153)) (node (lf 2056379) (lf 8117423161029972967450) (lf 2056379) (lf 2056379))))) (node (node (node (node (lf 1138823) (lf 140204511772894) (lf 8191147090228696973344) (lf 1138823)) (node (lf 1368103) (lf 1135019265209892940) (lf 1368103) (lf 1368103)) (node (lf 5436416069) (lf 8265123232001670463546) (lf 5436416069) (lf 5436416069)) (node (lf 123709890961617) (lf 1022435873809694758) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 10403045515) (lf 3522871) (lf 114361021104176) (lf 10403045515)) (node (lf 1062946280693907620) (lf 1135039056553410672) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8707854109071898132620) (lf 138553095848026) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 108807751488355205487591464) (lf 1044959922884509788) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1237015) (lf 3506533) (lf 127557845188696) (lf 1237015)) (node (lf 134702591025317) (lf 9371972904725949218860) (lf 134702591025317) (lf 134702591025317)) (node (lf 103367511432038939215151174) (lf 9372081021903331885156) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16980484269) (lf 8191075022739054264334) (lf 16980484269) (lf 16980484269))) (node (node (lf 2214780943) (lf 1135001673158066220) (lf 2214780943) (lf 2214780943)) (node (lf 1564735) (lf 12482723894) (lf 1564735) (lf 1564735)) (node (lf 9224371956933029609626) (lf 1022408384944848918) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8121147479) (lf 8191093041535610290198) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1220741) (lf 3326217) (lf 120957017227296) (lf 1220741)) (node (lf 3825541157) (lf 15301927012) (lf 3825541157) (lf 3825541157)) (node (lf 8560262142083443769540) (lf 9298239979323086733370) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1859747) (lf 1022425979412856888) (lf 1859747) (lf 1859747))) (node (node (lf 1171471) (lf 3547567) (lf 118759604551736) (lf 1171471)) (node (lf 104465417191566) (lf 918828887084285996) (lf 104465417191566) (lf 104465417191566)) (node (lf 122059348295822) (lf 139653412798566) (lf 122059348295822) (lf 122059348295822)) (node (lf 136905372803241) (lf 8191020978444014092300) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 3825410069) (lf 3457393) (lf 3825410069) (lf 3825410069)) (node (lf 93696104730989123407855638) (lf 7527109350565335220276) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804653068439) (lf 1022408384273760268) (lf 135804653068439) (lf 135804653068439)) (node (lf 132507057660081) (lf 8191345238716696985614) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10551960982613844508694) (lf 1035926879402246196) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 12752126112) (lf 16107044918) (lf 12752126112) (lf 12752126112)) (node (lf 15101305037) (lf 1022413882771505178) (lf 15101305037) (lf 15101305037)) (node (lf 66528306077785) (lf 8191210135125922136086) (lf 66528306077785) (lf 66528306077785)))) (node (node (node (lf 335889) (lf 3326231) (lf 8117423166527531106340) (lf 335889)) (node (lf 3959791659) (lf 981902375571374166) (lf 3959791659) (lf 3959791659)) (node (lf 1679437) (lf 8855419052257054507084) (lf 1679437) (lf 1679437)) (node (lf 9003056068993060733092) (lf 1859644) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 10805715087) (lf 3260753) (lf 15570108476) (lf 10805715087)) (node (lf 16174686353) (lf 112161729380396) (lf 16174686353) (lf 16174686353)) (node (lf 16175079633) (lf 8486529212276024311894) (lf 16175079633) (lf 16175079633)) (node (lf 811051) (lf 96766418878476) (lf 811051) (lf 811051))) (node (node (lf 6107127827) (lf 3375485) (lf 6107127827) (lf 6107127827)) (node (lf 12416622745) (lf 123157382692916) (lf 12416622745) (lf 12416622745)) (node (lf 12691900403601495359512) (lf 1022407284896333838) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2056437) (lf 8191183112428646236180) (lf 2056437) (lf 2056437))) (node (node (lf 2617548835) (lf 131950455947318) (lf 2617548835) (lf 2617548835)) (node (lf 11953832472922519257092) (lf 1135032458745249846) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15101321435) (lf 124805307662368) (lf 15101321435) (lf 15101321435)) (node (lf 1121531563521802424) (lf 8117288053041151606810) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 1384593) (lf 3309863) (lf 107763280150566) (lf 1384593)) (node (lf 33538393350181) (lf 1117015861950873696) (lf 33538393350181) (lf 33538393350181)) (node (lf 114912724082829) (lf 9372026965513663807564) (lf 114912724082829) (lf 114912724082829)) (node (lf 1108012517094375590) (lf 1044959921408114758) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 10134659219) (lf 3473755) (lf 122058944790596) (lf 10134659219)) (node (lf 12550824099) (lf 138550008840236) (lf 12550824099) (lf 12550824099)) (node (lf 6107586579) (lf 9372026973210245202010) (lf 6107586579) (lf 6107586579)) (node (lf 7584194637) (lf 6789077437138304417806) (lf 7584194637) (lf 7584194637))) (node (node (lf 14832328853) (lf 1089543) (lf 14832328853) (lf 14832328853)) (node (lf 105015911276699) (lf 9371954894725486215220) (lf 105015911276699) (lf 105015911276699)) (node (lf 1794139) (lf 1022408384810631188) (lf 1794139) (lf 1794139)) (node (lf 8389599349) (lf 5903651740395191353366) (lf 8389599349) (lf 8389599349))) (node (node (lf 88255274378863047984037892) (lf 1035930177937129530) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217821732469624815622) (lf 9371864826031473524794) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 53332689952801) (lf 124805576097828) (lf 53332689952801) (lf 53332689952801)) (node (lf 14020088513050675347548) (lf 108861986488346) (lf 14020088513050675347548) (lf 14020088513050675347548)))))) (node (node (node (node (node (lf 548871) (lf 1139548161054703836) (lf 120956614574106) (lf 548871)) (node (lf 125905692565667) (lf 1144016568389681159) (lf 125905692565667) (lf 125905692565667)) (node (lf 127008023060679) (lf 126456320278586) (lf 127008023060679) (lf 127008023060679)) (node (lf 12986944728738600517712) (lf 1022438072698765348) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 7379454317793767374980) (lf 3522861) (lf 120957419880486) (lf 7379454317793767374980)) (node (lf 90673421238059478307651620) (lf 1117018059967332359) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912724033677) (lf 125358687682646) (lf 114912724033677) (lf 114912724033677)) (node (lf 66528037642343) (lf 1022439175163199568) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 12013723795) (lf 3342685) (lf 118760544075846) (lf 12013723795)) (node (lf 33538930286629) (lf 9371909854331165917228) (lf 33538930286629) (lf 33538930286629)) (node (lf 14698569923) (lf 8855464099248444571744) (lf 14698569923) (lf 14698569923)) (node (lf 8389501005) (lf 82472901722126) (lf 8389501005) (lf 8389501005))) (node (node (lf 14832279693) (lf 918828890909671468) (lf 14832279693) (lf 14832279693)) (node (lf 1126004372998013082) (lf 9371972909123995729972) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 104576584825608357357961290) (lf 1022425976996937748) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 7852564533) (lf 84672461881366) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1335435) (lf 3195139) (lf 101165807632416) (lf 1335435)) (node (lf 88859811120682653817520134) (lf 14362402902) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7047159881) (lf 9371927876426256826426) (lf 7047159881) (lf 7047159881)) (node (lf 1013431976714764448) (lf 124806381404208) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 42334217707533) (lf 3309881) (lf 122057602613296) (lf 42334217707533)) (node (lf 11879669927) (lf 6862999537914772619308) (lf 11879669927) (lf 11879669927)) (node (lf 14027415695) (lf 136354475212896) (lf 14027415695) (lf 14027415695)) (node (lf 136905372803303) (lf 14898978910) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 84023517546404981246148614) (lf 3457383) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1098979476296319124) (lf 9372026947921477763116) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 122610110882003) (lf 9372063008604333998182) (lf 122610110882003) (lf 122610110882003)) (node (lf 8523735143) (lf 96766553096206) (lf 8523735143) (lf 8523735143))) (node (node (lf 6375858209) (lf 837768495663366196) (lf 6375858209) (lf 6375858209)) (node (lf 1564859) (lf 1144016568389681206) (lf 1564859) (lf 1564859)) (node (lf 68725987057755) (lf 1022431474689376278) (lf 68725987057755) (lf 68725987057755)) (node (lf 7986798679) (lf 91269531746326) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 188423) (lf 3326221) (lf 8191147092427720228900) (lf 188423)) (node (lf 11342766245) (lf 16644087928) (lf 11342766245) (lf 11342766245)) (node (lf 6107521035) (lf 117661435084876) (lf 6107521035) (lf 6107521035)) (node (lf 107598678076773038304280612) (lf 1044959920468590648) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1140973581) (lf 3342661) (lf 12751192124) (lf 1140973581)) (node (lf 62125695672337) (lf 1144008871808253996) (lf 62125695672337) (lf 62125695672337)) (node (lf 62127843418129) (lf 139654620758136) (lf 62127843418129) (lf 62127843418129)) (node (lf 9150666052579047833768) (lf 84671790792716) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 10268893333) (lf 3473779) (lf 10268893333) (lf 10268893333)) (node (lf 31339772813337) (lf 8412553066105004310580) (lf 31339772813337) (lf 31339772813337)) (node (lf 9076770979996205891734) (lf 1022431474018287628) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 132506990543024) (lf 7969669061156398088212) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 6509830169) (lf 1144013269854748679) (lf 6509830169) (lf 6509830169)) (node (lf 5570601027) (lf 1117010363385823286) (lf 5570601027) (lf 5570601027)) (node (lf 53332690034775) (lf 1022431474957811738) (lf 53332690034775) (lf 53332690034775)) (node (lf 13872496543863466033208) (lf 8191246163922941165590) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 79791760605869320014184452) (lf 3244321) (lf 118758262374436) (lf 79791760605869320014184452)) (node (lf 12550774955) (lf 1135024762902249558) (lf 12550774955) (lf 12550774955)) (node (lf 44535388872717) (lf 9371954907919625748556) (lf 44535388872717) (lf 44535388872717)) (node (lf 65427989127239) (lf 16845881406) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 14026940557) (lf 3424599) (lf 118760007204926) (lf 14026940557)) (node (lf 132503030833297) (lf 8855355984270085161004) (lf 132503030833297) (lf 132503030833297)) (node (lf 132506252353741) (lf 8412724223781565628506) (lf 132506252353741) (lf 132506252353741)) (node (lf 1941707) (lf 104463000387596) (lf 1941707) (lf 1941707))) (node (node (lf 50031738707979) (lf 3506557) (lf 50031738707979) (lf 50031738707979)) (node (lf 16711622809) (lf 139650057355316) (lf 16711622809) (lf 16711622809)) (node (lf 123709622509721) (lf 1022425976594284558) (lf 123709622509721) (lf 123709622509721)) (node (lf 2023651) (lf 104463537258516) (lf 2023651) (lf 2023651))) (node (node (lf 12013838499) (lf 139647037456438) (lf 12013838499) (lf 12013838499)) (node (lf 125907840311491) (lf 1135039055815114806) (lf 125907840311491) (lf 125907840311491)) (node (lf 14967070935) (lf 1022431475360464928) (lf 14967070935) (lf 14967070935)) (node (lf 1024123) (lf 91269800181786) (lf 1024123) (lf 1024123))))) (node (node (node (node (lf 286739) (lf 1139548161054703836) (lf 6493992592248802672672) (lf 286739)) (node (lf 125906229469349) (lf 981896877879017548) (lf 125906229469349) (lf 125906229469349)) (node (lf 15503909063) (lf 139650460008506) (lf 15503909063) (lf 15503909063)) (node (lf 12986944728738332016672) (lf 16845668388) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 2885787659) (lf 3309873) (lf 990888681219260464) (lf 2885787659)) (node (lf 97318390292621) (lf 1135032459483644004) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306960629957) (lf 138552827412566) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129454227529) (lf 1022438076188426328) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 7748434236364146507923) (lf 3473761) (lf 118761215164496) (lf 7748434236364146507923)) (node (lf 93091568025198314593337380) (lf 8855419034664868462636) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48934106587207) (lf 9372081019704308629600) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980517101) (lf 8191048001141289992206) (lf 16980517101) (lf 16980517101))) (node (node (lf 120957017735308) (lf 11543085063) (lf 120957017735308) (lf 120957017735308)) (node (lf 68723570860085) (lf 9371981916323250487348) (lf 68723570860085) (lf 68723570860085)) (node (lf 104576584825607806998102042) (lf 1022439171136667668) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16980549861) (lf 7010483406417541988374) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 1597603) (lf 3514795) (lf 8191210140623480274976) (lf 1597603)) (node (lf 1035920284480454790) (lf 14630838362) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15638012103) (lf 9371954898024021098554) (lf 15638012103) (lf 15638012103)) (node (lf 827491) (lf 1022438073504071728) (lf 827491) (lf 827491))) (node (node (lf 9887797121270329483268) (lf 3473723) (lf 999900278654730296) (lf 9887797121270329483268)) (node (lf 11879637135) (lf 8043591158634331406380) (lf 11879637135) (lf 11879637135)) (node (lf 14966939847) (lf 131956697071716) (lf 14966939847) (lf 14966939847)) (node (lf 136904835915945) (lf 15571116136) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 117657878806662) (lf 3359083) (lf 117657878806662) (lf 117657878806662)) (node (lf 31339772796967) (lf 837768490630168628) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804653084887) (lf 9372081032898448162936) (lf 135804653084887) (lf 135804653084887)) (node (lf 13577312605488510992464) (lf 8191210130727875624974) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 4228079631) (lf 12080021511) (lf 4228079631) (lf 4228079631)) (node (lf 12819308721) (lf 1080976068271767606) (lf 12819308721) (lf 12819308721)) (node (lf 123709890977997) (lf 1044959918186889238) (lf 123709890977997) (lf 123709890977997)) (node (lf 16712130791) (lf 7674674279463350894614) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1237127) (lf 3227925) (lf 8560118002699601379364) (lf 1237127)) (node (lf 11879653541) (lf 16912523388) (lf 11879653541) (lf 11879653541)) (node (lf 14698520779) (lf 126457528238156) (lf 14698520779) (lf 14698520779)) (node (lf 134705812644037) (lf 124807723647036) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 2214731789) (lf 3293511) (lf 13288128572) (lf 2214731789)) (node (lf 11216124826914660876304) (lf 8043618180232095678508) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 101553901350691461164236816) (lf 9150566962934502342742) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 893003) (lf 87970325725196) (lf 893003) (lf 893003))) (node (node (lf 10805780629) (lf 3408249) (lf 10805780629) (lf 10805780629)) (node (lf 66524279119913) (lf 112162266251316) (lf 66524279119913) (lf 66524279119913)) (node (lf 53332287348809) (lf 1044959917515800588) (lf 53332287348809) (lf 53332287348809)) (node (lf 958515) (lf 87970862596116) (lf 958515) (lf 958515))) (node (node (lf 15100813465) (lf 1105974) (lf 15100813465) (lf 15100813465)) (node (lf 13624713411) (lf 1117012562409111606) (lf 13624713411) (lf 13624713411)) (node (lf 6510338135) (lf 1130525562596212762) (lf 6510338135) (lf 6510338135)) (node (lf 136905775325369) (lf 118757322850326) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 1384583) (lf 3178789) (lf 7969786164642314584102) (lf 1384583)) (node (lf 1400971) (lf 1135026961187028997) (lf 1400971) (lf 1400971)) (node (lf 100344237589254090412032012) (lf 9298185946023162839116) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 108203214782563297027211302) (lf 1044959921273897028) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 7674638256168252850316) (lf 3227993) (lf 127556100358206) (lf 7674638256168252850316)) (node (lf 3691421747) (lf 117659287601196) (lf 3691421747) (lf 3691421747)) (node (lf 132506252353681) (lf 8855464095949909688410) (lf 132506252353681) (lf 132506252353681)) (node (lf 2056395) (lf 118756651761676) (lf 2056395) (lf 2056395))) (node (node (lf 14698111115) (lf 3408255) (lf 14698111115) (lf 14698111115)) (node (lf 33539064422427) (lf 9371909858729212428340) (lf 33539064422427) (lf 33539064422427)) (node (lf 136904298930329) (lf 1022439170734014478) (lf 136904298930329) (lf 136904298930329)) (node (lf 2056403) (lf 108861583835156) (lf 2056403) (lf 2056403))) (node (node (lf 1351717) (lf 12483338298) (lf 1351717) (lf 1351717)) (node (lf 1026930679425286276) (lf 1144052852273938486) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1144037465621479638) (lf 1130525562998865952) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 2072827) (lf 101165404979226) (lf 2072827) (lf 2072827))))) (node (node (node (node (lf 1138821) (lf 14093884496544902398014) (lf 8191102054232423186464) (lf 1138821)) (node (lf 8412526037914533249156) (lf 1026932871938015239) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5436416071) (lf 8855401027962940342330) (lf 5436416071) (lf 5436416071)) (node (lf 123710025179345) (lf 1022424878693253158) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 10403029131) (lf 3359031) (lf 7674728336952530599984) (lf 10403029131)) (node (lf 130304007577741) (lf 1135033558995271782) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854109071898132676) (lf 126458467762266) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 66528037642313) (lf 15235481688) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 12147925139) (lf 3391845) (lf 8191345279398627213400) (lf 12147925139)) (node (lf 101716973740181) (lf 9298167914032467279916) (lf 101716973740181) (lf 101716973740181)) (node (lf 48934106488855) (lf 9372026978707803340900) (lf 48934106488855) (lf 48934106488855)) (node (lf 15906676941) (lf 720654009731645454) (lf 15906676941) (lf 15906676941))) (node (node (lf 2214813711) (lf 1035922481221517356) (lf 2214813711) (lf 2214813711)) (node (lf 1423205656064114740) (lf 9298276004821570879540) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 122610245001371) (lf 1022401787874983958) (lf 122610245001371) (lf 122610245001371)) (node (lf 2023543) (lf 8191075027137100775446) (lf 2023543) (lf 2023543)))) (node (node (node (lf 303109) (lf 3227913) (lf 114359947362336) (lf 303109)) (node (lf 3825541159) (lf 15033491552) (lf 3825541159) (lf 3825541159)) (node (lf 14564335817) (lf 9371972912422530613306) (lf 14564335817) (lf 14564335817)) (node (lf 1876195) (lf 16845766704) (lf 1876195) (lf 1876195))) (node (node (lf 13758505101) (lf 3277117) (lf 104465953177656) (lf 13758505101)) (node (lf 12819161231) (lf 9297969755648862617644) (lf 12819161231) (lf 12819161231)) (node (lf 114362766901390) (lf 131956831289446) (lf 114362766901390) (lf 114362766901390)) (node (lf 136904835899593) (lf 78074720927756) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 3825410071) (lf 3375473) (lf 3825410071) (lf 3825410071)) (node (lf 34638307680295) (lf 1008905279020384308) (lf 34638307680295) (lf 34638307680295)) (node (lf 122609976631447) (lf 1022401787203895308) (lf 122609976631447) (lf 122609976631447)) (node (lf 13577312604388730732592) (lf 108861181181966) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 6375530511) (lf 1026919677798285319) (lf 6375530511) (lf 6375530511)) (node (lf 104465954111648) (lf 14630469686) (lf 104465954111648) (lf 104465954111648)) (node (lf 14832853197) (lf 1130491477735243802) (lf 14832853197) (lf 14832853197)) (node (lf 16577781975) (lf 10066821142) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 204807) (lf 3162391) (lf 990882084149493796) (lf 204807)) (node (lf 15637815465) (lf 17046741118) (lf 15637815465) (lf 15637815465)) (node (lf 1663115) (lf 139651667968076) (lf 1663115) (lf 1663115)) (node (lf 9003074085041039229124) (lf 124809334456380) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 5436088337) (lf 3457357) (lf 14496235580) (lf 5436088337)) (node (lf 1450153) (lf 9150422824656682041388) (lf 1450153) (lf 1450153)) (node (lf 14027432081) (lf 9150593984532266614870) (lf 14027432081) (lf 14027432081)) (node (lf 909387) (lf 91268860657676) (lf 909387) (lf 909387))) (node (node (lf 14563942553) (lf 3506553) (lf 14563942553) (lf 14563942553)) (node (lf 11511308765289750265880) (lf 9371864822732938641460) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 66526963769417) (lf 1022399588314824718) (lf 66526963769417) (lf 66526963769417)) (node (lf 679987) (lf 91269397528596) (lf 679987) (lf 679987))) (node (node (lf 15100813465) (lf 125353251864630) (lf 15100813465) (lf 15100813465)) (node (lf 1613893) (lf 1135030259721961526) (lf 1613893) (lf 1613893)) (node (lf 8523604059) (lf 1022408385615937568) (lf 8523604059) (lf 8523604059)) (node (lf 136904835801273) (lf 127553416003606) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1384581) (lf 3309861) (lf 11140562982) (lf 1384581)) (node (lf 26941055131685) (lf 1035951068658057312) (lf 26941055131685) (lf 26941055131685)) (node (lf 100344827939109294114897932) (lf 9298194953222417596492) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1108013067185963206) (lf 1022435875957178438) (lf 1108013067185963206) (lf 1108013067185963206))) (node (node (lf 5570207763) (lf 3359067) (lf 8560226106682844512324) (lf 5570207763)) (node (lf 12550840499) (lf 126455380754476) (lf 12550840499) (lf 12550840499)) (node (lf 5839151171) (lf 9298194960918998990938) (lf 5839151171) (lf 5839151171)) (node (lf 1941613) (lf 81373390077966) (lf 1941613) (lf 1941613))) (node (node (lf 10805797005) (lf 3539327) (lf 10805797005) (lf 10805797005)) (node (lf 94905178115550791936065562) (lf 9298140896832749518900) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1117012018962432152) (lf 1022399588717477908) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1728691) (lf 8560289130689348747284) (lf 1728691) (lf 1728691))) (node (node (lf 55528894308389) (lf 1026922978548154426) (lf 55528894308389) (lf 55528894308389)) (node (lf 56630687899719) (lf 8265060181606887161914) (lf 56630687899719) (lf 56630687899719)) (node (lf 53332690051105) (lf 1022408385884373028) (lf 53332690051105) (lf 53332690051105)) (node (lf 2072701) (lf 8191210137324945391642) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 1204359) (lf 140204511772862) (lf 96767761055776) (lf 1204359)) (node (lf 56628540153895) (lf 1135019265344110668) (lf 56628540153895) (lf 56628540153895)) (node (lf 5973286981) (lf 8412697184591615311930) (lf 5973286981) (lf 5973286981)) (node (lf 123709890961569) (lf 1022438072832983078) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 11476885643) (lf 3178809) (lf 8560262124484747264048) (lf 11476885643)) (node (lf 8707655931444491223180) (lf 1144046255204073479) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854107422429315212) (lf 139652607492186) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132506789404901) (lf 14764761180) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 5838675991) (lf 3539301) (lf 122060555403356) (lf 5838675991)) (node (lf 134702591025301) (lf 8855473077860397006892) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511432038939215151126) (lf 9150666050922397696102) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 15906480301) (lf 87970459942926) (lf 15906480301) (lf 15906480301))) (node (node (lf 4228128791) (lf 1144008872278605868) (lf 4228128791) (lf 4228128791)) (node (lf 4228341815) (lf 981886979388424246) (lf 4228341815) (lf 4228341815)) (node (lf 9224362949183415074970) (lf 1022413882503069718) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 8121147447) (lf 90170020102166) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1351813) (lf 3195149) (lf 122056528871456) (lf 1351813)) (node (lf 7046766629) (lf 15436128358) (lf 7046766629) (lf 7046766629)) (node (lf 1663051) (lf 9372026955618059157562) (lf 1663051) (lf 1663051)) (node (lf 1876069) (lf 1022431476971077688) (lf 1876069) (lf 1876069))) (node (node (lf 1215980696489771014) (lf 3359043) (lf 120958627840056) (lf 1215980696489771014)) (node (lf 104465417158798) (lf 11543167020) (lf 104465417158798) (lf 104465417158798)) (node (lf 1712209) (lf 136355548954736) (lf 1712209) (lf 1712209)) (node (lf 9150666052579048063176) (lf 81373255860236) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 5972893717) (lf 3482023) (lf 5972893717) (lf 5972893717)) (node (lf 93696104703966975552176150) (lf 102266661453876) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 135804116066455) (lf 1022413881831981068) (lf 135804116066455) (lf 135804116066455)) (node (lf 132506789224625) (lf 120955809267726) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10551960982613844508686) (lf 1135006070465789957) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 104465954111648) (lf 16643981366) (lf 104465954111648) (lf 104465954111648)) (node (lf 16980386013) (lf 124804905009178) (lf 16980386013) (lf 16980386013)) (node (lf 66528305946681) (lf 8560145016600784257046) (lf 66528305946681) (lf 66528305946681)))) (node (node (node (lf 598033) (lf 3440927) (lf 8191210142822503530532) (lf 598033)) (node (lf 3959775267) (lf 1008923973335646294) (lf 3959775267) (lf 3959775267)) (node (lf 44535388921925) (lf 9371927886321861476428) (lf 44535388921925) (lf 44535388921925)) (node (lf 9003074083391570215076) (lf 2056252) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 11879456911) (lf 3342673) (lf 107764890763326) (lf 11879456911)) (node (lf 11879686313) (lf 8043699245025388494892) (lf 11879686313) (lf 11879686313)) (node (lf 15101206673) (lf 9298185951520720978006) (lf 15101206673) (lf 15101206673)) (node (lf 614443) (lf 101164465455116) (lf 614443) (lf 614443))) (node (node (lf 3959644171) (lf 3391869) (lf 3959644171) (lf 3959644171)) (node (lf 16711622837) (lf 125356405981236) (lf 16711622837) (lf 16711622837)) (node (lf 103972048137830297584074776) (lf 1022408384407977998) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2007267) (lf 101165002326036) (lf 2007267) (lf 2007267))) (node (node (lf 2885984291) (lf 138546787041285) (lf 2885984291) (lf 2885984291)) (node (lf 97926681079912863791333380) (lf 1144039658134208566) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 140202833862875) (lf 1022421579755667488) (lf 140202833862875) (lf 140202833862875)) (node (lf 9187586568371679461560) (lf 8191075029336124031002) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 1646737) (lf 3326247) (lf 108862791794726) (lf 1646737)) (node (lf 26941055082509) (lf 1135030260460388448) (lf 26941055082509) (lf 26941055082509)) (node (lf 112713566560397) (lf 9298276018015710412876) (lf 112713566560397) (lf 112713566560397)) (node (lf 1908841) (lf 15235334214) (lf 1908841) (lf 1908841))) (node (node (lf 10403094675) (lf 3490139) (lf 127556503011396) (lf 10403094675)) (node (lf 12550824083) (lf 139649520484396) (lf 12550824083) (lf 12550824083)) (node (lf 12470404365078690807826) (lf 9298276025712291807322) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 7584194605) (lf 675618013457858574) (lf 7584194605) (lf 7584194605))) (node (node (lf 14832328845) (lf 810742499852582956) (lf 14832328845) (lf 14832328845)) (node (lf 105015911211163) (lf 8486529193584326639668) (lf 105015911211163) (lf 105015911211163)) (node (lf 52233044189267) (lf 1022413882368851988) (lf 52233044189267) (lf 52233044189267)) (node (lf 8121131109) (lf 6789095455934860443670) (lf 8121131109) (lf 8121131109))) (node (node (lf 88255274414891845003001860) (lf 1080966174210916410) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12027736550504451858438) (lf 117660227125306) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 53332555800657) (lf 1022424878559035428) (lf 53332555800657) (lf 53332555800657)) (node (lf 14020088513050675347516) (lf 114359544709146) (lf 14020088513050675347516) (lf 14020088513050675347516)))))))
set_option maxRecDepth 524288 in
private def p41399 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f6c35e86bb132949a65468a8f24b52e160e283c0932b392c72f9269132a0e341c7830916362e146ca52698fea27e44fb926924e2021a4cac7710de21d745598327007a2654547808724b649c63a380eb078126561c8803d170a2654043925b03a20f025c2c6f105ca0f040c082a0956726e45c289b50722021c92d8ab3016a0a82937c7710eca1fd43ae926d0d62397c1b387dd1c96055c0a983271b2a0c245c28b4707820e441728ab2a4db1d943ae87d902b21f6a569c39315a549ae2708746a4d327e44fb925aa4cf21c441a5265a28e226241cc839022224d442851bb80ce46ec478526385ce021a439c94b10e549860708086a4bf0564043525d85b60efa92dc2eb05d2021a92cc25d07220dd292bc2d5057949561ba92490b1d494e11d81faa4a31fcc22a88230ed21662927d2290b3e1bd4284850704d249361328030a3ef1fc48fb524b8fd60bcc0b1915b0b12492645988bd1201486e3f887b3103d47be3f683a1240d47663d591ee925f486c40f48e792a6239a370c6e10e5e4764497524781da021a922c8bd1165490e16882b8924f24fc49351c78fda0e848e352418fda0bcc1cf837092d7103c33b481592d622a43f488150ea60dc291fc7a30bb2204a91ed17312b948ee39882c3057148e62219234a46f13d42e38586a46b1fb40b185cb0b1548ce485860ca4632584486522f82e24832916c171226d48ae3d08727102548a637587730b3d47be0928340a3c724448f148098e1e20228b4c4d5096d449e21a8086a24b1fd48928389224e0bf417f91ee90171fd4405880d0ec645a2913d1bb00cd44963fa86f304e209cc892522590ce228e4a588a2a44723cc453c909114d488627a851ea43f19cc362521d8e4a20c290dc76b070548663928812a42f05541b4493392661b8290ac7132427115437a52118b62202c3b08598a41f1ed440e51ed8fea1ddc17e82ff23da1682416c82d12bd47563f584430e0e4752906c7f504da0e9c1c3520b84da1bd2418c7eb122220c48f15205a40a239a47bc71f01720a82418c8f7102620c43a5895d0ff948264b688f6a3c71fac2c585890dae478a40cc7e91031481e3d2881692231f9c4b5896f106220b44ae88f9240d20be4178910a37b019c8de8358a40f162c2c486cf0e9a1ff28fcc105025d15d6392917a8ae31c248fc88128a9315c404185748a8715243b48542a40b254c4b8520388ae114c01852018fd21ff48ffd1cb23fb1fa43d08727102919be318866ea3f718e420787b70cf9475e22591d6a3f3472c40151f7875a207a8fac831125e1b828f9c8050dc225744b6892e91ff20bc47f480f8fea203a8f8c96111f147be22d91ed88b200c28f5c451089a00c28b6d16d11f147a638e829ca3cf1a0433651e5924a25c28f1c7511025478631d863d0061477e4b288d7927e235a2ddc5bb0e3620328eec95f12c224e28edd129126d47664b68936a3af1c7c8d351d592de20b447c896b106225742d487fd0e9a161a8e9c72523a31fa440a51cf8c6e1e3c38a8658a39b18dc38c91a6a397470c4b5492592a624928e4c0b90545471e179837090271fa440951c591ee470e4b6895ca38303f408d51bf86ae019c8dec8a5237724d441c432d807e091c0f1821686470c8c3b1832ca37314042cd4101820604043bc51b785ee0e0a8dac76b0eee15028d9c5270a5e1de28d8c10d0b2a142a8d7c03d02a2021a8ccc673085e46628d6c1e3042946ae1248247053946a625791a9082212a41e68496a35310a42158496a34f1fd413386f4a34b112c37a500d846a08ec806519980a246628d1c0510496021a8d0c24106a500060058001047a07ea8cfc5970de9467622786f4a337256c4445199845e00bc208519780a610bc0435195a0821cb481b5193875e407a8c8c1810655463e1d883b5212921c64ad88708037014400d518d848e01440f1822e803708bc00d8086a3170034001800100ce0fe441988c992b223228c4c7f10f5a4612271c4e3010d461e3f388a9116220c4417895d11fe16242c5874d0d9e20128c2c3ab103d460e13382a302fe0e228c0c7ef0e2a1e3c404517f8fde16fc3c4880aa2fb0d941b38086a2f71fa43d283a5103545e621c8086a2ef25144a988aca29b1fcc2ee914ca2eb01ec2b9517392da22a28b8c7e905e61e941bc9149102945be8ac8606a2db20b44b746c18d82168289bc7f5226d45ae38e82a0a28318bc3c38705228145a63748382a2cf0bdc19551658c6e195a8b1c7f3089e167a89ac7f3226945863f7871b089e203c3b0859ea2bf0d7c193515d8f121fbc2dc880aa2b7058c1bc5159a252242a8abc78922ab1fbc405515387ce00c28a8c1cd0416021a8a7c7f30a02179c8a6c4550b31452e3f985010bce11542d051458f0a1c241c987fea27f1fa48a548ab8fd24514418895d227e22ac416896f2297205c40c874b0d961ffa89fc3730e9e44fa8a4c96f228f258445551458fd222a44b583730ea6205a8a1c7ef101145060fc8648a27f0dd436887fea27b1fd41c1513b886a1b1a89cc7e911ee23e4418882d12ba25bc3fe86cb102544de1338386a26b115428085a092631b844b78961126144ce3be87070ffd44c61798376a25f0bf4117512d879a10a43c583eea2571fac0b18374a25325b44b551278b3e1ddc1c451258b3e1b06283850900611afe35f80850d81) (q (ReplayFast.packedGroup 6 0x16863f985a08b331fcc2cc459f8fe6167a8a2c5b522c107b631e81ec87ab18ec1ea467d8c7219f2095c04f025504be027812e825b013c09640bb807602ea08dc03d023504a602781288cb318dc32c465d8c6e197233dc6390cf519e631c86788cef18e433b4213807e084a10dc03f0435085e01f8216843300fc10c43ed80820fb21f5c04107d50fc602083f087df01041f743f380820fca1c2c7f507090e1e3fa838687131fd41c451318fce451232dc6370cb5197e31b865e901b1fbc40648078fde201a4cac7e713290e0e01f83828ae31c342b8512d8fe648a2895c041225941f61c88163230e44aa76ac28104fa3b52412c82500293f9e7f39019032e3c92548c5511f9d2a3685490a10f82423253ac6ed04e609c43bc8a058a06141401849fba05a434c30290d693af1bb44eb49f5827e00e494149d78dd6028c8f049d38326063404b80ba93771c9c33649b98ebe1d9c3ec49a78e0a07e4143499f8ba2175c67449958fd61fa4681496b8f6218e4353896a9327014c2a142e785ce49aa3f1d07d21fd1f863f0875b0fc5260e454862c92ff10b421983d4915315b45464881889612e23ffc56b0a850e0e0378021042d04c626a874680d304c403b803f00d200f452786570d4e0e0c3ff91f313711ffe01e803f23e604c403b80690cae1a9c1c19189149e01042b887ff0e1222044fb89b513ae2a04548825d0f0a0e844c9488180e601dc03a86570d4e01e400d806905b61d1c1c1867f2312265415c825b0de6267c4d38881134a0e844bf48818f0618bc38487e703f20bc44c1864711020e8448c896d13b2254c45489410f42258c1bb8759100a056c2c184f30b46167c4e949a78f0618bc38487e713ca271454c82ef0f5207e43238881123225b44a988a91282258c8988759100a056c2c184f30b46167c53a49958f061c2432b86a70cfe0b6c3a391890fce0e744ca899f89ba1e0c3178709134e27ec50289f503f21744323922b132f44a448a497f8e121f9c3c1897f132b09744c189c51376264e3938814930709740fc82f1132a22024bfc03f2462269a3ffc13100ee01a432b86a707064a2c52780410ae2265c4c9870112fe1e148c4899f13061f9c3ff83a323fd0e0e16d826d074e0ae48978382a46307e4830495fa462257a4dcc03b007e49ec4dc89a70726260a40ac7e710294aae09e91bea5531d8429587dc912318bc48a88910c8e0c3c33f83430fb54a9e3c18701254b1f9c3ff52998c724a62951c7ad103d220631789151102191c143867f05861d0a950c7ad23ed225644a8885927e221294fd05b1eca0c2c859529d807a00fc6c18dfd061638e294dc03d007e1e348b348018fce200294cc6a70f5e19e294bc4dd0e8d4a563538742a38713d42e98588902b1ffc8e18814a527174c40950f58b2205ca83ed07d0cd243d2948c3010ef14a3e01e803f23e54a36187891b923624fc44a528b807600fc93dc2d504c60a7a441c91912a6220a8f9c35f064545de8bb8758944317843154a1d83f237f250cc6431d5d284e1198e20941f49ec03349e980ce49ec057499592da22a41b847e589ba1d023b6c7b10aca1f6232bc2db0e8515c631b878b0d62195a098c131007600fc3b689950de24a1c39f829f09aa1a9c3f987f10fca1fd42b88a4f0e0618bc3f987f10fca1fd43c191f2930f24fc48d4571944228644f48a1d130e283c3d08727072215c426e8a128ae3169c2e48570a3e727bc4c68a0914ae28fc515839104ba1c9c22185a923e54a26393866a906f252c41b8066826304c4943c2db0e8d499e033926703f54a1648c895312c523be4a588ef0ac149d60a5808690af256442b4a8d8ade021a4a1c96112861d62098c9950eda2a3427087650eba04c43ee873f24ea45f241cc83900cd49ce0269272a50749fc088919b91da21364ad884c98cf16a4633483f907e466c1674ad1871e2b42940cab9071e2b6a93fc41f0ac149f603380a924f727f441a527991de252c93bc867039504c627081309ce7169c93b41318fae1cfc35e81309c1f16a42d38a14826318fc3dd84d507e6392c71b8e7324ea090401c8087026205340a98db31b2a03cc088884d12b622841ab8359066a0c0c1858e25065a383a93bc5a9189549d602686f124e7014415d526f993a32a42d28c54a4db053409452698ade3ac627780869d0325c444dc95311352b4e3c3894592a625143ac4ab3929623ba424c95910912a3e3d08727097212dc2e283f51036479433549fd92b620fa4dec15701d2021a4ccc04d00a612da3b6c995151a1db43b2875d0e861d043ed926d04aa03b44cc89bd010e468c0298679151e2a5a4ccc999137b00fc0208eb11c1e190c73949b987220e3c4bf499981da1d743b287db04aa49b43f8876d0fea021c8d1802100a619e41af82e5075e26e454789fd153626f44ed899903f20e3c1d09052951f3ac471286691d012656546876d0eca1d7493789950d621d0c3a086570fb6196412a80ed0082021c01089b984aa0d7c1728212932b2a344ca89b904aa1af43a14a8d8eca1d7435d874113f310dc3ec49b9932a49bc4fc92690fea397c17589b893f3265493786f10fea1d1c5468e5f1372039c150835f13f22b4c5a349f9871e2aca4dcc35f137245f44fb838f136926e64fc838f13712a365468a8f09c2021a938c0eb010d265693787650eba) (ReplayFast.packedGroup 6 0x46243cb87670f6a4dbc225895b0b12096c36e88fb0dea251438f877d15f54dee1d5936318114de63be92b4a6ef0bbc5a4537592b6162436e92f8a6e7058c604515f8f1a457a9b8c6f305414dbe27a8c8aa6db04943d59220a6d70bcc1b95369a30e0dca9b3c14d02593efe0928fbe925f1ba449753658eb6207a9b1c26d125d4d868e2858aa6bf01ec278535d85ee0c9a9adc4550b314d660a48128a6af2134419535584221c6432f53538e2e0fba9a8c44f26654d3e38e8806a69b15341a187c6a697099c89e5349889e16dc2cf534785ee1de29a2c8ff12ea205a9a1c7990efa4cc29a0c96f105a1ff299fc7010f061ff299ec267235916be22785aea65b1ebc996533b881e12d299cc3d107d54cde3d9881ca66b0e9c96453338e3e02e424e5331a272161c36786d70ffa472c4095205a40a147a997c67f0fb14cb63508676a65723fc2c453298cfe15343e15327a3964a92992c1e704254c8e0b89124a6430fd433b531d85e20e3c98e5289a512259a98fc1950a3d4c76952923d06e54c6e0ce8f3e8eb323a43ac5319887619da98bc1951f814c5611d92d2a627259c3fe5311a3e2161a987c1d50c554c361ee88c700cd4c2e38a93098f1e201a983d1810d7d4c16216842f0fb14c0e1af87e0a60340e481a85171f354bfe0ea862ca5fb1c5c1f49164a5f70d0c19252f991fe1d62961c71525854bde3c4925108761f7297ac82d129d4bce0ac8576a5e34b943ec52ef820a4bb60a58128a5d7137c31552e982b215ea973c1d922f94b9612c86c2a5c71dfc34187c4a5c3099c1c452df84b21b1a96ec2bd057e09ac11752db91ce23ea96cc88f10694b5e966858a91670e8c4598374a5ab07e444852d3906a223c16652d184220c92967cfc10a2e439a966d1c510094b2e2de862ca59309b489e52c78b6e125a962c12710ae20aa961c78f22c947263d880810ad61f848e487dca58316fc8aa52bf889612d295ec2d905ae021a499c5a5088624ca95dc5a524d94ae61d58820a56f1e3c38a85b9100d4ad62d592b38e0e1ff2958c71b0b6a201a92cc45524b14abe38385a924f64ab68e287fca553065c30652a38b821c6c406528b8a5a15e2944c82f0c0d4a0e38d85c1100d49ee27a85a924db110c2c345af8b5e1662935c7ad24d3179440e52598b66166292bcf1f033e3c1a92ac7b50bda20728dfc241237d494e127821aa4a31e243ed524f84ae1b0a171c2e305be021a925c02d025148de0828128a423110c2c542cf906a223c16752078a8615042828128a3cf176c2808598970b2e1430551c98f161b0a8e1c701100946c62a887c2a353095c36351938f5a20728c1d0850cd2441a8b8c3cd082122463c38890951f1fa454749e9806627a28adc7f3249d41f63f6925493771fd48c1496d84ba41f24b0c4ed24d1256e1cf924a8d831fcc36049598fe64842497c7f1125d254e02991a892a31fb48ad494b874245c24a4c6311375251e3b492a8928318c4944493f8e2649ea49ec7e9238524d63f6925892671fac91b492d806e494a490c71f239124663f49206922f149c8d849138762464a322c62f0c8919ae318866a83fb00dc0fe41ff806e07fa0fdc03703f50f7e01c83de87bb00e41ee43e180720f82056c033015902a601980a8815700cc05540af806602ba093c047024d044e01a8112817f011405f422580920892113c049044d088e0248222822b00d408a43e380720f8a100c037040108a60248228822300d408843fb80960fea1fec04b07f90fe602583f887ff012c1ff48178fd2205a336c6310cd924264b08916907b25b441e43cb92da0f2a41dc96d1075238e4b6892091bb25b4471489792da225a00ac9350029231649a88c490f724d443d4875926a21d2421c9351085223649a888c919b24d446e4829929620a2461c94b1185213e4a5884e917b252c466489d917a2272443c8bd110d23a648988e891b3244c46c486192262182483c93f1265078649f81e091eb24fc49e48e192a62542449c9531125237e4a98918917722ec48348c79176231a469c8bb11e9234645d88de918322ec46848bf921224b245cc9091171223e484888e90fb242443e4877921221da224c95b0891209e4ad882690f3256c46044ff92b213fa412c959104921b64ac88788eb325243ac486b928e1d6241ec9410eb113fe47084fe8893234c22443cb917e0f2a0f0c86d03c120ee43581e080cf20f403348359076019a419c83500cd20ae4198066802b20ac00a482990520052413c827002922ce45988bd12ee206a47cc7230c62479a1bac5d70746058c1b987570fd20dd436f87530db2206c4b7896111f2163a1b8c7ed06e10de63f6837886e71fb41b943778fda0dda3fec7e70ff920163f3880490071f9c40151338fce44ca40dc7e91035162e3f5858a8b1f1fac2c745878fd6161a2c4c7eb0b1116363f5858c8c8f18bc32346498c5e1922173c71305cd25fe31d897ea453013c936520f8fe24a8a098c711026147fe131925690131fbc40451f98bd649428f9c7f1241d470601e91c0a3d3099c8f451b9809e47e22ddc7ef0b7546de3f991b8a35b1fd48db5199848e46b28c2c24d233145863f89184845f0144117441180a6104240fc7f1103d20863f88820903b1fc440e48238fe2208a10ac03f042944be028912e8b3b1fcc2ce459b8fe6166a1c5c7f50715))) (q (ReplayFast.packedGroup 6 0x10541e2811129060f72a55c669044952a60a5824b06d146961f783eb0e2e4692a53c86d0445192e325848507d952960678033008e03cc41c54a38dd21bcc24e54a1887213c439c86f4a93f0194030805d24f349e42ad549d8636046aa4dc7d728fa1c3436254998c3a1d1a42ec8c110b9525e1e283dca92b181488d549387ba231e4638846a92302042bc548f81da13c28c1d1832239523624584f0a917003c1115489a90604429a8c5b726a1521e57d855115dd521638f93cea907231c42a548182ae15e2a3fc72d224551f63eb86c6a8f7106c41b5479824a504c7e754778dce1bcc14e54758e3a51ce3c88806a8e311f424686f4a8df051ca36c0fd025151ae11e8037008e04dc913546984b210ec3eb86c8a8cf04fc0798517024d50f606d943ca8cb194c1f7546382161de2a30c0f30221517e0f38216a8bb18742b9545b8ca2085aa2cc06300be01940fd887710a62114a2bc113001202a2a2ac8771089514ea028110a8a3120c1f5544f81ea0442a26c109025d512e4268110a89321dc4295447879a45c435083ee817f022c05f5445a3a2510e8a48370a883093c10b543f8b4e17249cd51278082449aa1ec095017550ee22585bd266550e665185a7192d50de47087c4a687174c9a154358f0e1dfc5b154338f3a15442e3851ca8631b2c8e847538ea60dc27a9c035007200dc7a9542f88463a22a16ce771c3a19a4749542b89ea327aa14c7a123fa47944a05171885245c2a13c8e112e150960ee81faa8470a4c10a54218f064802a0fc819283b4564306495b92b61644906541b8cfe1f82a0cc26727c6505e3b18388a82b472c4015413829204b242cc113109a21624adc95b193150460d48f18a81f1e4417b91430dd20e22a06c23f244d502e3be8800a8130ea4a03c3850ed6207aa02c84310a150069139400a8071e6440b5363875a4d8aa00c8f10ab94ffe6458551197d4ff63d18816a7f71c1c40153f9820a04aa9fbc7510dae161a9fac2ef06794fce40c88170d964fc63a587fca7db0d0c91cc125067930e63cc93c092b7256c91c8c38982f240447f924512ea305a91cc5bf24714f8e38e9142a4734fb42d193e30b823024628923919494fbe9f08bbca7db4f8c2d185c118a2110c2c593eb82b648329f4c1ef0c8d4f9e3db840f0ced4f8e9f18bbca7cb07e43c38646a7c723fc4ba8cc327c30e9448c53d785de251261cc57d187134864b7914712a130ee0b18c178746206440b86d90ea60de24adcbbd0afa168c4ad93dd187617b42f28c1702c6348260bcc17185224cc9eb4c3b8afa256c480924518760e7c179895104ba45843ad914327bf1c7457c4c3b91f6239c44d857d12b64f742f685e5182e04943d584f50a3e153461d87ad0f121f749d7881f06864ddc1ce833ca7bb0ea4497d365125e450a9edc79b12894f663c89142a7af17045fd53d5832a48829e9c26305414f4613182bca79f098c37a53cd82c60dda9e5c1f9061d4f26108832aa78f049464553a985e60e7c9d44c39987233029e2d16d0b154f0e90186f4987330e464c52d18f264b429e0c7fd2396205a9d8c35f26e70b441e04c39a7622ef461c83a50f4a168c9b9939aa77329d41c453b19872256c5de83a5074e43b29d1c56527654e7e3db8778a6f7134c225933aa6eb1c5c695c79322c9347e36d858698f71e1438493a29873330c4ad8bbd1a3e464c99b8c7b23e630e2690d36f0b11347e4ad83a9104133ee04a803099c71c243fe4c398fce168c61c4c7b8f521e7c68f4c3b9852154461d4c39a7064dbc9ba8c0892b7168c5de937b276226549dc8c3919f634b467183a50f4a049427a8c7b11f623fc44d88e712ea14948bd83f50db21c9c4ad8d21187a4e3c5c982ef273e47643c0821d1a564efe3d7867c98f713d42d18587088616f463d4c39987232629ddc727274225c48bd4c39a7624ee44ca937b0c2a18445de8cc30b7a168c9b793430f4a4eec61c93bf277a30ec9c19374a77f4dbc3d29377277e4dd49cf8c1724f62fea9dfc78516c130e69b98c38a777168c9a193bb277e32fa9ddd3bb0b0e110c62853bb96c20bbc9dd53bf86be0e9c1dd53bd8f5e4eb29ddc785273d30e62c488ff12ea45ec36c872712b630e29c7c3a7271d4ee62f0937aa76f0e9c9dac2d107794ece3d893aca76317949bd53af8f5a4eb29bbc2f326ed4b3638392cca75b1e341af87dca27344e48f153ab85ee0e229bdd37b19814ea648088ff248a25d44a886d922f54dee9bd8c98a74b084432c539f8f4a23ec47f894512ea1b4c8bd537ba74a4dec2d18bbd273e330c1d287a512324e6c4b7815b02c620b49c18c090ffa44dc3848af8a73f4e949bd85ef177a168c66183a50f4a4e6c5218a4502b6058c604939f226e431c5b0839315f14e969bd93a4a74f1edc33c53a5873a168c5de8cc30f4a4e6c0b183a718114e8e1c98804a74318c43d48944a73f1fd43d8878d06be0bdc53a832702fa0e229cec2f707094e6e4888816a7331b7c2c55397824a154428f539589fe20aa9c9c39f05e64e460b183790dbe48d29c7c26d23594e3612e839124814e2e47087c6a6eb058c1799374a71302e438f938784c60b441505385825e46e40838384a7071df465f5381907a25729bdd37b19314dfe17991d8a6fb0214040857aa6f7168c5de85c326f633040b182f3073e1fac3f8896d22c2) (q (ReplayFast.packedGroup 6 0x2dfc5c18687170139ae7358e6f083a3a22509d5891426382aacec30d2849566e0a1813b1b1546ae8d5822eab3321440885597807e00ec1515595a44e1f044528358ab27033cac8c08d0151510631b863d2881563e0a9857a972303640658d6897172e445c5558d861a2d7aac5d58b1b060c1c6bd558b86120c2c6fe5589847e08e46fb4dff807200dc6ff4e6b884a1084735526783ba499aac1d5831065561e06780d71a8d561641b88331082515e4269456ab07213408a558189220fc2abfc6eb096955f618d8d0aaaf73a243028e92aaf301240228d5e9c23384471982351c41384612182391c21555e2169556aaef55dc6f48ded0bf2379aabbd5771d0617ec74355778c0a17f474855759b1618146c4557382b210b42bd55719b0e145c6bb556f81ea27d2a64c6f9299155b631b8639197e55ae658868119712e463408b90aad3031c9134d0b8c6e18f49114d079a0e34143468d0a9a0f1a0c3438d069bc7190c6f155678c6e18e46448683190d55963b387730a8e12a42a255639d5e3a5c3e08e48aa9b55846f5954d1bd15586ab086050c063a3aab0ce850c023a0aaafc6df0b19557631b863d04a6085aaadc5c709ea1622aacc6370c760fbaaabc6390c7614b420855559d2e3a2c3028df2aaa7120caa8c43107d90b8617082590e85553e19a8d98aa9b17fc6f351bb807a46eaaa5c43107dd552621880e7090e13c2aa0c6370c7201c403786c2a91b039ca4652d9a5b20b22a54c32d05714e9635d874093f31d9c3af843913f14c163b3875f2609488e1288216a43f1e1c321830e9cf7376c6ea830b1af136b673d8e910a2e36b28ddc0ff012e47828d1c6370c72020c04086c2a26b05bc0b58030a2571c943cc91d098271e4c9d24a878ba617246094a3b9822173460e4057808e015c78349b7a376156a4bec35724461572327c6e9057914fe38c91648a7310b42bb40578a72012c79b853f0a663cecaa080571e6644acaa387930c9e26dc7a14057950e3bdcaa0804b1e6e14fc2998f3b0a763d04286853900923c944be8057135e44d451d863f065a3c8c321830b1e863ca43e994a8a26b013c2fd85f91e3e3ce40a480eb010e468c1238f2906163c8a02bcf410a1a001c002805700b20c0c3c8811314a2214442a88c511a60f742ad845d0b5617c42fd8f3f1e3e170c0bc9134950f55040258f370a7e14cc79d853900923c948e08321063e1e343c98f231e52551c7998a871e86093490f4a878f82190c5435547879a0fbaaa0c04b1e6e14fc2998f3b0a763d0428680491e4a101c217842b085246347a18f391e663c8c2fc86431477001c02b80590ab60f8433ac8c511e114fe29f8083025914fe29f8f3b00963cdc0248f25230a3d0c097853900963cdc016802b082219d44db879307de3ccc5248a3b0f82190c794831d1e4526de0248f2529523ca43e08a488ceb012c79b875b0f1a44ac3c595411e66551c791453f80963cdc0248f25230a3d0c29c814d085a04ac2bb80fd0f1a44ac3ea878b1dee3ccc794832d1e460c2c32189b68a730124792804b1e6e35d46b986750a7214fc3bc94bd03d65524117808102515526025840f1e6d19d60248f2500963cdcaa486751ae635d4a5e812eaa930124792804b1e6e45c4799918d230a3c8c32e8f432a8f190c51d5545849608ba8e0c1472381550e0f18212a86713d4a195541842e0cb4129867884e30bf4138913caa7f197c1299164aa7b1c5c1f3865ea9bf1c7c15150918efe537a82cc0eb01da0ef2770cee120b209fc848553b81ca03b424d512582e216dc89255398e7a1bd245fc8bf10a547b63bb91ec8d831bcc13882730d814e2e9c58970aa6f1d241da87e0aa6b45f404386bd0fc154ce1728742aa631e948e8552f8896135499d54cfa99e2532a96c251043554ae3538740aa531c3c9ec55278f4613d4a9352cda4f616a496655278b4e4cc2a92d25b0e91548e38884e70e8154863c48808aa3f0524095551da38a1632a8dc7fd25ea1f0aa8cc14b0259238e471895caa2f259447a872ea3db168422d91ecaa2b14042a05513881e1edc2a052938f464a4a93bc83724ed544638c82a0aa1f1a343e1550d82c63e1aa85c3d70c895426922897723a1541e2ed91b6aa0b537432345af8bb616baa81c0d1059202a44fe8888aa0353743e154ff8f6e19daa7ec69f0e8153ee2b3862a91b3191423688d9123953e62ef881ca9ef094c10d54f5886a0fcaa79c3d708d953c68e28588a9df1d3c3a5874d0ef6226c473833d0a3e0d0c2a687dca9db1c9437e84c30e5d53ae12e8370a9d319fca73c2c30e61532639287990d1a53248e852fb92e625c44c388e10c8e1f140f792faa9cb1dac19254d3a9a625caa71c2110e320a72484c909127150dea1b8970a9c31a3432394dd0f89537e3468644a9bb24244a754db8e5e17fc3e153e9930e4fa2a6cd12923a1535e17d8117064d535615282a1040a09a401854d391ea1cc2a68c7690fbd533e8948812a99b1e141c792a4a997476c40953a58e324e92a64d1db0e5d531e5798af10b4e2bf2034c6bd00d2021aa62c4f101c212f2a61c7d10f961de2a60c30b03f552fe09594bd8212041c3bc548588965212a5dc841117a0fe2a5cc0f302254efe36193bf0d91128625086e7093152de24a84810de952d617e8271071152ce08994b186a652be4538852a95b) (ReplayFast.packedGroup 6 0x2b611980ac863f054418f54b3827a52ca9ddc7e9277529d63fa8a74aa131e94a8448c7883a231ab4cc1452d4957ee2139698950f1fd4afd4a3b950e28eaa52c135294922ce2eb88b2a393020c8e456c785e65b1aa98c7252a615b3e387880cad2b00fcb4a5693884e5a4ab48c13d2d215a3e218968ea4e3013c938567784aa59daaeac13d2ba90fee21083faab3b08ccace42e18e260b82b66c13b0221525e20c9496a98304e4a5c54ab847252aaa4dc23d298151f621d949aa88f0964a3e53a9886a511a4adc5c512b54b8e2e893e08c6b175c9d446338f364b8a1e5c6330795078631a81e0907718d441d53098e2e4c22b55c14d2d555a76129969c8c9710e4325465588621952a2dc25328b557be12895eeabfb051cafe562b84b258aaaf3c4352bcd589e1269626a84b08cca1250918df24242ad5c6e32b5552760a8949ca9fb1c34a7e40bf818e02faa11c24f284525263d0894892831e844a0491787a2245a02bc04500ad551e2149546ad9710ccaac56c98f66208a9aac79326a9466601f9198aa130e84a8491c6ad8f09741d08370926318c449891fca6834d04a98568585f65a12b62d3272a614c262e09308a49b02e431b844f22b6127c37a816b02de0f9c92656c385aa4f4ab60d17306e15afe3c98211124254f4134826500620bec08b832aad77586c33b56b5ad763284b5a8af30e121bfc6548ca50f1e2022b5ad6b519521bec65282e50e0e04c462556bd8f4a2ee2b5ad6bb2d6a3282b5dc6f70e061c046258ca90b822032b5cd24906ed5ade8b6881aad6b1bdc3c788071012329437e85c118955ace4048ca4a88b1b2c3689444ad6310ec2bd525f84aa497ab57c24f04255ab621c873f04ae1b22b55c535025559fe2ff967ead530facb2583eead4f10dc2bb48c781a6119c1f188c7015d5a963e08356ad47011c09c88369a57084c695821483fb07740fe56a18f1619621efc06500ba02bc46383dead3f1b9c25c569d8ca6085ab4dc0f5027e0442b4cc2452d2f051441b5695a332550c3c992fcad2705143e08560800f00e44618837000e0f72b48c30b02295a3e02080e7090e021c01183ecad1b2234434568b82ae03ac89356898f62152ab29c0e72ca545e612b91788143028404f86f48947128c37a568781d613c277fcfb5034a3bfab42c2f900611956242865507d95a0e0178214ad03112c38886f4a4e30524938526585e60d049328370acff107423286758cea0f729a3c7f5268d59f62e09472acf705b40b491e0acf31d843b487dc928f150c3d889470a8159de128829aaceb45543c4879116c559ce4bb8818ace30bdc8af566f8d4e1f82b35c1492cd604ac2848598a6a74d4c24e44998932127438b9546acdb48648ac860eacd70524b34d5c727f2167ab33c5010bd21662b32c2db0579598e37d94ccacc309a4051565f8ed21d843ec546182665182b2ec53b0255157e91388f10abd596e1e691a4acb3035c93b484781a6211ab2bc9fd2c2159563218c86aca7121c05d5463821a518ab28c4692c9b022cb26564f8f6215eab26c0c70155592e38b865885230a4437a5649878a5832b23c039083a489ab22c42d010d590e3e787d5020159060259276908f023405588472c7f2344266563d88ba02aab1dc08d2c2d58e622e83eaac6f0c2c1ac563590a6229c1ac56338c3e055c2bd42a5887658ba14dc29b0dd20a92b18c8c907f12176093885d07f958be0ab95e0ac5b1574a2588ec8ceb19d42ad562b82b21f5c1b456298cee08bab13c673045d58961e283f8ac4710d41f75621885e1042b0fc2130a7e085ab0ec1590fae10ec2bb561b879a10a41f55619886615cab0bc0d308ce02aab0ac0d32c2711a40555611811a02aab07c7b50bda208ab06c41707f1582e12c8086ac13119ca565607808210cc04356058d621c343a1560390ca072ab00c46507b957fe1e2851b07f157f607e812aa8f7012ca3d55fb8f1a0bdc8d955f98032007c04355f7802e0074043431d863a0c543bc545793fa515aa57d4af022957d623580aaabe70f3c1f655f180960f1498655ef862a085a18fc11b062e0c7c3bc55ed89be22a204dc13b289d026604c809b0de957ae29895e2abd300d40e5886510ce213441b80050221579e32983eca8cb10d4a325543848e550a41cc0351071579601a813f084620e21fdc3c50cd20feaaf1c14d27f1578601d80e3010d577e25386f4abbb10541e283f907ba21e4465526f87a20fc2739ce7324de324c2d58c489ce739cc93755dba302170aaecc2ab0de9575e07a94aca8ab039c23e809b017502b605694552849575607a830b0225574e04080830ce61b1aae8c14d0a6204aaae7c835114e0d4a113c87d044d57361f7802d0235572e017802b07de020c08d55c981ea466e09f81112336156aae3c537021204aaae2c105245145d603f9174ab8711542cf55c1846607740ff55bf84b2094432c517981da45e2adec039083e489aa28c43128a156ee6be86691b0d56e628b8daeab6f3a4c2fd8ea4ab6b02748f055b39b9218146e355ab8dda56aaad8c6051c8156beac58dfb1c720c346c055ad819235a2ad5c2a328820a82ad4cd79027e37a2ad3c71d2b4b1d7c8a155a38d0e32b2ad0c46701a602baacfc309027a044aac4c4370af555b631c95892ad931d63408c74ab131a34737c683196d2e0e31b863916ff)))) (q (q (ReplayFast.packedGroup 6 0x58cba858198f324862c0bc93d302b45b49494d1f8fd6204c4b88d1f12dd604e31c86bf1d5d220e44189a6923707e49f2891b062560461d194eaa63f176498f4305860a191ac07c8cd099960364a288fb0b0d602e8b98914b01325bc8a394eab00f1a7c3a157ad8fe61c44bd6580585ca0ef2c01c2db057d600638c832cafff453c0bc914aaffb16dc8a757fb8e1a4592b7fc5c50b4150c6a1887fcadfb5bf4b7f8598aff305bc22d85a0a6534f9c9949512afef1c4c150466f8e4e19babfac5452ae6152a682c68d1a095bee2db96faafe7046419157f18df2241abf7c18d0326025c0b957ed82e60622bf5c75f0c6e466419257e982e24b82bf3c26324255f9619682baafc7435c86e87c121655f862188744a8eb16e4a3a57df8f1e1962beec7b50ef15f6e12e9240afaf45543b087632fad5f662e293c0afaf05c42dc83892fab1bcc2cf57d382e2452abe8c5eb10455f3e3938930af9b259c95957cb8d3e4f9abe4c69f2d775aec8b257c782c6175c60b8588999717646654d1f928a47c468f57c589aa1d12bb1d12d2ec6167abe1d12922555f0681c8fcf032a400abdfc7250df64c9aa6cd4d912b95ef679681a520595eee219857aaf7310bc2a157ab8e22010401d97aaaf6f1fc490557b5a0723cec0ce8fceaf6717ac40e57b18bd247cabd7d0db1e5a06dc7db57ad889e16dc9a4912d2ec7141c28497630de90eb617b83acaf571354225849aaf530b5447bc26311ed5e9e21883f2af4b5d3424f43ad875a4b229e7c71d2b4e4f3abd1c43307e55e8647a890eaf3f0b0c39b579da3661522bcdc041007e197abccc67f27cd5e5e0d6833caf2b0a6c0c38322af27054408d53db8c624f6a8e2d1c5267d5e463758778af1f1e9c47c578d8b665d9abc5d6850ef15e2622a859caf0f12fc31254d18ec2534291cc7ab24715e1633f83d722c92c7658e868116455e0e20597818f5e19dabbfc7630ed61f7abbec7172d415dee0d48f3caef30144029867ca3db1c8c8f657778e0e110c239577582e213a2bb9c7230d0e1e6c3365771898e033c399976f8dae11cabb6c039006611dabb5c6870f361f12babc6312ead5da60ad976788aa17742ce5765805a00bc948576384de09ac018576188b61164b428031040a0c92bafc79b0cd5528e05c94a311ed5d762808778ab7f1e4c9aa8c1304224f2496895bf086a0a6c05a91aeaa7f00bc1f3953eadeb11542ee859b04d65bd2b3ec71b2cf95d6e04180810d912426484872eaeb322b42c686db12895d5e3d38944adf30be4b7c575584b6241aba9c0ff02355d463f688fb1202251492286dd06f15d3e21983eaae6b073c08c9734adf30994b7c574d8dce1bcc1514499894210a424c571bae3605caba5c03f00760a6aba4c17301fe064aba2c3d12e895d1e9aa8c132e8b10d41f54c6f8dfa1be46375743805a05caba0d46302e54f263c993c8ae7f0a6c0bd8322a33b1c448ce53d78f3e4f5ab9ec0e501755cee0bd82a2ae7308141514f2b82f60c6c14d4f179e2e3e340db902a9e373c6c7ca81b720753bfe77f81a1033a3caab9bc20b06455cd62de80b9032547b634387308d831b048f68388a2a71e4c8a94d258d1a3492249c7690b4111fe23f84930de95cce47a8732a9c31be4a70573188660fbab97c6a12e5b1ebc33c572b832603944e951538e2e45948a98658ac7f58fc033532d8f161a8499686590cba10a41e6871707d55ca60a9811a881b014c2068030ae4f02142bb57258aee14e498c57238d0234a2b7ad6f50b315c86041924aae3f1a1c68a43d387a6142a8dad1b52452152ab8ec4a1093a01048f5571b8052142a8a9c20922a554fe32f953f04255c663cc87a319194c4694984f50ba64c444b753e98d1a1dfc37c94d322560b0c4b993e905395c5e17297158e261d1ab89d06105063b9aa72c75b29c95c461cf8bc2ae1f261c47a864704fa1cc2b86d519025a051c193570b85e6058c27a917726d55c262f191f2ae0f0b543898743053a19fc0f79700ae0b1b648e857038f321e945df57018e021e0c323459badfa44d42cd859d0a125bfe22d8030adfb141c22c8598adf7113c05c871f093d4d8622185a926c24cfab7cc20503d95bde31c8a4123c15bd63b986f489d30bdc97044e389d2138ab79c6f90d1a261c47a909108ca1cbab78c45908b644d4018811703195bb6b7687770b314e6e2eb81630b524e6ab77c32328ee0a6c0bd859eaddb16742cc87610a0e0c941029134a4834a9491e9240add71c4c133829cadd31a34b73d43722555b96387881f0eb6450aa69c7250df244ac34694d2a7bf1c3c9ef56e38e020e3c3c282f1254e4c9cb60c95d0db25b02b70c2630e261bd283ec5d702c6206440b86d90dae1d4483e543b89a650eab6fd2a523964f82b6ec7870d1a5b428d3c71308aa469a2d7c5010b5d4b5e22185a925ad4d969b2915492b320343738958adb71c143c3868d2da253749f256d996b6110c5a756d7910e25a2993d32723a13ac62768eb0adab175c64c56d38df61e143cc912b0d1a25cc4b8896f130e238441686470f8a0c1c95254eb85e20e34a7555a38d1a568ab68c3490f3e1f12af4c13b2bd125f60a2897c80d31aec03456c58c724f0a9dcc7f527712a3e3188a8e92631fa449853418df64d02b52c6fb2d8919d620f8674acb710a4b2d562d827e58b2af8c4152be1) (q (ReplayFast.packedGroup 6 0x460442253df8b9247bc4b791f1228e4e4a422c5b107421e7c17988450b9247bc4b8889b11c24f7cbef877f31663144941967d0eb62d841a496d1067618cc33f821d0cf232dac59c5b10b9247bc4b7914723e25b3cc4ec5a327255f7e9518c4ca7bf16c442285c923de25bc8a391f10b4a4e4a422c7ef07422114bef830311724f7c40685bf194a2bcc172928704c662749e757dfafbe16fc65298b1aa522d72befd6cf16c22c2e3c8915491731dfc179834903f253ac1c69845115921166509473195d16c62d88b0b316262cc3c7928318924c2c2d187150f1e0e84895896f228e25c444d889312e623d446b87250fee1e7c17986fd09861cbc399867f2fbe45940f783d708da11dc36f80d106f2471c14095911082211442788b907360d243c08311067a04cca2758b3874262cc64a8a29145a16d2c59c4c329923252c58c5b131621e3c4048c98b16362c4c59877f161616c41d0879f05e632649ef880927b21d6c5ad8349312e25c444d88e106765b44319821d0cfe19e464b58b384ea62c42d88c990e1e62149ec94f716b607e41c6905ab16316c464a5475a252625a585d4750b620e843cf98b123022c2ac58c77f29a65ba464982c3315f0d0cc374b0b99ce16fc40691550e3a1e44585939f16e551d62d88c93193251ce2df96cea72f1e04b6851458fda097437f89068b6b0e848958973130e25c43cf82f30fda18bc3bf94d32dd25324848894501b20d341a584c9078e4c322d8c79f0b724adc2d885b5228a59f422785c50b2a60848f7825d12e22384c5b9389315516c6c1a92b70b7216c41d098b70e4a44acbaa897312e2239ca3a815b28e61b9c37b871d0b3e1674c5784f30a021714c5898ad0f3e4e5c643547382b616e48a59472a8eb0e84895896f228e25c4470889b0b721e7c179837904ba62bc38e9475100e62cc3ad877b06925b4419d867f2b4662e610e8678b16f60d495b85b90b621e7c17987ed194a32bc317877f0ba247bc4b8894509e6570c2d89835194a17448f7896f228e290c52287ef07420bcc0ad816f02d60de48f0825b04ba4f7c9095473a25625c4470879f28e6201cc59877b06925b743e38551190d5d561d0912b12de451c4b987250fda3284b5a97550efe62d6b8796c6aeab44ac4b989870e4a328462596b515e618bca6490910e3a117cbaa93e8aa1f1dfca8758b3969e2a2c5af58b184ba5b1ca8492450e4a25dcc4b8ca4b15f2b745458af4b15b1dfcb8745b18f3e16c48c089592d9e20348aa85c50dce1c743b0879123de60844b8825d11c22be4c55caf52dba2aaac54c58f0dbe2542a3ec4dd0c560f0494b87490dce4cec12c947cb14f1374c4158a58efe1c0c32358a38bae18d42c558a18686618ac4fc71d27b1627614e84a72fc9626e131829c92b316c44ac58998aa2181ac4bc5d123dd62562138836a0fb0dd48a4907cb12717646685891a48a25dc45888ff09ea174c40d988f8dae163ac39c4e730e5623637982bab1171e7c3be9850b10716ccc4158898b924aea545c4c3299126fe01b89bf0c92304c5455887881e152ac42c70f0cad620e2ee8628b0a30bcc1d09445254a6144c29588180ea0464b9555078bb60e84179879f0b66541c313986302b615341a187c7129e25348a391292e0961fe13182bab0fb0a540ac8626b0f712c437a58798dce1d0a03dc07d00f60da2c3bc1d5077561d60ea83bcb0e71c4494342958c4e5a9c314428d851a0a5437a573782ea5cdc043587185023b9ab82d70506f161b6131974b0e264a1c32b829d24e661b2c32d8650f8961be0ea83c0b0db094c758586b87820ab41dd586981fe5ca2c33c2e50e264a5ac32c67f1d621d22bcbc6a90f6e101c33b489787420bcc4a7894d228e44a444b83792f2e47bac31c2db07816186895897311ea1c94b73873106860b0c1e0585f8e4a0974bb4894ab0bb222c16456f18dce1bccacb82d128ee49cc10296f0a6f717849bd57878f861cbc2a69786b0b702cc228849c8de31bc415e58578e2e47acc2b8030aa23099ca88578d82e25e32c2cc5b3229d615e1f38496b0ab0d249fa5853a88a4c9ac28c95d0db245cc8e3584f824a3f3a958c639256160fe1798378afaf16e4beb5759803e60faaafc2f30fd6058cba897592abd124e2f5845509265ecac1dc107025d50c6a188370a9b30e449c69431a47a20128a8c71305ca1d0cb8b8439017213acc1d893f22a20f02366d4310d9a1b4ca6c87fcb09b16e4c25c71d101961262dc91552f2b1d6cbd956efaf2a5bbac23c6370e32484ab52c7252d495c3e346970eb08b224c187440d881a19f2c21c5b92645610637d87fcb07f01b408d583d84aa46bac1dc35d06b6496c04384eb0e8d4e063179381267d60e620483d4b06f15ec2a356eb85ca5baac04c2d1304d4e7ec04912aa56314049cf45b5889e16d495887610b3160861d082f30b32167c2e2815b3042205ac1ac5b92d9d60ce12e950885c31c3c9ec82e5077a0ee40aa82e106d160c60a696b0a5bb195c15f824d25b960be1c99326b00f1c34c03582d8e4a4d02c15c5eb2571607e28085e7303e452ac14d18d0571609e13194e2aabf557c1bc582584ba2542a80c68d2a024242c11c2ff070960868a48378b03f1edc2079513303b57142a5581b8db20de28bbc6df0db645dc4a854318fce250c4a2896f12c650c2ba8c39f05e6) (ReplayFast.packedGroup 6 0x225a230c36f07d2058c1d0912b12de451c2d882f306f2118412e84f888e31cbcbc2847088c30bcc1d0912b12de451c1bc86dd12e2238444d879f0fda0d243c096dd2da24f5cbb5833d06761f1c33f8d130a2208749d38cde86df07541d083e9225625bc416879f12061df4b5286fb305a53342d184f7120a24b40ad836f031e063405c80b508c231245a793552e8e0f3c1e8982088c31df41d096a506de60b42d186fb225625cc47a87250f3e4fa460993552e8e046433f8023079e0f44893872f30421a942308931192d4fa63be83a102b660b42d186fb225625bc41694cd2ece2d6a496c3a1225625bc8a3897311ea1c94179837904b624b49e3cc1329d2538a496c7192b2e2d6c4d887f32de9241627b89030efa0fa41d0982d0b46075489589730e4a24140ad818f017224b4b798a0b0b5d24b63be83a102b660b42d197671929241627b89030efa0fa41d0982d0b461bec895896f105a53348a3897112e61c943cf82f30fda0de412d86dd128a2414b7985af27d21c7c505490589e607545af8c952de24fb227bc9030efa0fa41d0982d0b461bec895896f105a533433a81d515562bc4bb484f68b5f1df4c16912b12e223844b989870e4a1e7ca6996e929924244a8796f301b20d341a595bd120a16b227bcaf10b460e84895896f228e25c4470889b12e623d4392879f05e61fb41bc86dd04c2097c4a284f309ee2b74b798af50f2624b227bcaf11316263c22e85af0b5a13dc577492d8f3e24b433f868715ee4f1cb0d91650dce4fb62ee8598a78f19eca7f821d23b22bba496c5dd2f0d240e2d883e9193a16cc4818afd125a5da427cc5b116ca2bf41d0912b12de451c4b9898705e60dcc1bc839b0da2097cc0488b509f232ca496c3a1225625c447085b12dba32cc38c85b30fe6293c52996f4920716c464e85b330be0fa244bc3a1225625c44708973130e1e7c17987ed0c5e1dfca6996e929924244a87894501b20d341a5841f09ea26da27cc8730efe534c346892d0c8d13de48184f909ee20a2422c2a101621fcc22a92130b3e05ac8f044ff86860d6c1ae986487d316c41d0879f0f760bcc27f83e9108a33045218a452706622c33a943b071e2be444b8c50908b0fa427f85b107421e7c17993c7108a32a4b5a8a3714662bcc3be988b2e0a0e3c62596bf16b921162d883a10f3e0bcc422877d31160e3ca1d81d5314225c447098b505ca4fb2a1dc7072e092116386884515f94f1e1f483a105e6097469098a0908b0b9494b43e989fe16c41f48ca9194a622c33a838f15e62d74172982687d316c442283e91982290c5228c51311619d41c78af9112f5afc5b043e983aa16c43cf87bb07d21df4c458675112e4f1c1c7897105ca23849f6c3c106861f1433f8c130e92139c5a743e98e1a075464e8c550b66113c2d784e730c6125c31683e925e521162d8879f0f7611744228cc119324e0cc4586750b660e3c57c8b613156304c10893552e8e25c433f84352672116447087c50b3e0d0c168973e908b07543cf870d108a62743be889712e223849e382e507820d0c3e2867f0cad4f1e44b8971113607541d0879f05e62bc4a83986327da2bba422c1d50b6219d4c3644ff8b620e843cf82f3108a13fc9e38ca9194a5ad4579877d2e0a5ea462553c78b620e843cf82f330c24f1c3bf970715f250ec62857078c5e0e8417987ed2fce62844b9897112de261c4a29147105a4cfc2c1837904b65c1cc5ad87315b962862eb91eea78f313465793c715e96186c30877f0e065c14c508cc0ae0b16a49e092b30d9a16144ae912922e65c12c50d86715f96186657986715e913fe42284ff30c26284579938918956286c508af927123142c50c1d50efe18bc1d0879f05e61fb4c4e889712e225bc44d88e1128a20b499f85ad12062accc318343067a1f1c3e281390a22109c2ad489783aa628444b57e795fa31549e3c4e72e2d13fe42283a130c21dfc38184ff194a324c57987f305ca1c4c9e38973130e098c14e81ef0c8e1a0c65196e38c72484a9e3c7f323fa328c31c97e689ff07541d0879f05e66274b7184ff19322be45b085b3315625c444d82d12de20f048f38343278e0cf2c59c43f304162ae1d091ef23fa176465b981f191513fe1d0879f03aa1dfc31782f30fda618c1a1889712e2226c470894506760cf431987c70f8a04e40928123084e1a542ad88f311d621f427f80130449225e1d0879f23a247bc36c85c5112e1f1c2a698a789ba18aac4ec1d50b623304c36d8a7193961862d88845196632bc6508af531160754172838f07822d7c1ae986c908b19d412e85b107421e7c6548cc114a6293c65981d50efe22e45b282db30c60d0c1ad835d112e619233ac391311516c61d08845225625bc8a391f10b6219d4c30989d261561862d8867507422114c3098ab31665324264877f07425324a6980d9225625cc4c390910f3e5ba41a6834b30bb001cc2e58b3989a4e2457a58ab87424e7cc558b5f2cfa3132c30d12b12de47c4baac4430b4a48d233ad18107422114895897111c225cc4c385b10f3e0bcc3f6975530c218bc3bf96e92122543c4a2834d078e13d433a58ab8efe0e84895896f228e25cc39286ff3169618665085bb18995d561d08845225625c4470879f08ba1bf4baa81d50b7e4554406877b0f221c74c30868d31565f7e9cf8b5e908b))) (q (ReplayFast.packedGroup 6 0x1e7c07d82db08e2168c57e825d0d9b0e8465986db0dba1c34c10874508b210c41f544418fe61102238c0fb05b619fc1b985b108e21d543668c548eab0b6c4b7914709f20dcc2d883a10dbb32cc36d870d2fc24ce2366c22509f219fc17983a112de451c1bc815b06e616c43668975105e16be2d7896f228e25cc46b8afd0db61c2ca7946db99662bf438694eb22ca1e4c5b246cd897e1d143868cb28b5f10fc2d085c50c0e14762a8914b191d11c63f984f906e616c4220c25b04ba2c6c31b870d242503ee33f84f906e616c42da80fb19821a1c34c8c550e4a168c17983a112de451c1bc815b238e25c4473897311ea13e41b982250b621e7c26186fd0e6632cc57e8cbb0d4a4e7c5b28793088211c43b485010cee323c1fa85cd0aa21472238c6fd0e4a23d446b85af0b3e1b9c23844418fda13cc3aa85af120d0d0637e8aea81f70bcc1d0896f228e16c4112837309f216d41bc91c70f3e1fb407d834118aa1a64392815b12ea20bc4b988f511ae25c426186fd0e661a9423986db128a11043de85010c0e173464746a5811a19d61409502888325d4417897112e6251448387bd087e5bfc30343418b620dcc66040fb85e60e844b7914706f2056c2d882250f3e25c444d834112ea20bc4b983730fda03ec66087250d2e1a6462a875509e623d446b857d09861bf4399976d120e10fc22085a10b8a183430380d50aa215649ca45b584ba2bf22d7c6df316513e613184f90fe6611c11285af312e4e2427c8373044a16c41d08973130e315454582d104c61fcc6608713053a07bcc5286832dc632ea2d7c3730b6232ca27cc4f906e616c464e93df044913e69c482250be216c473943e9933e47ba1f3c44b093d0dce1b986750efa0e843cf82f307ce168c1f485b70dba13e21f4c3e7044a17c42d885af0b850f9e2da877d0f3e0f9c22a83e887cf089433a837307ce16ac56e44f988aa13e22dac3e706e619d43be822507421e7c2da86a5305a2be436686dd8e0e2b72366c39b278248042e68b0d2f962c02352c3e706e619d411283a10f3e1a94383870115c51a963be839b15e116d62d385ab15bd0f9e1b9988b071e19d43be822507421e7c17987ed0b5e113c1f487fb0b6a2aac3c983e70d4a264438b979b0dba1b4c4a5815b2f590f9e4c887170f265e6c31b87f30be21eec57c8725225625cc4b888f511c2536c33f865922ca08241f3859b226a458c27987770a022514bce94871d290fa61d082f307d116d63be867508ba0e843cf898f15ea262c31785b515f21a9635291ef23fa173457b981f15dd1a964c68991089e1fcc17987ed12e225142799349304205bc0b5825b23c246722d7c3730cea2bc411283730f3e1df433a85f10b62531c2d786cb0da2058c4a545af874260b41cd87fd161e257489483a123de47f42e285cd161a54bc58044f98d9a13cc9e087fd0b8a25742d0912922e62112230c745092e19fca8543e98d9a13ccc1085990da25f621b9c77d044a0e843cf85af06e660249c4988b071e2d3a1b9c77d044a0e843cf84f90e02118411284f906e6168c99f947512b90dce27c822507421e7c9c486a506e617341f44845a3a2056cc0d43e9a29e311a1b9c2f30f3e0e8411284f90efa0dcc9c486a50c5e1fb48f78971128a0b446288a09141a13cc38983e88d4b1df4380839b189113e63be822507421e7c27c85af8e0e11822c1c4550b4111862d585d127810fa61318844873717242d393c086e7622c1c7877d044a0e843cf872522561becc16897312e2168c2d385ab11ea23841b794db0cfe0dcc60984f886e726b45ad8b4f16be26c43f9871f24990dbe895897111c253242ff950e844b16c41d083e9225625bc416822506de598c654436f844a16c4654836f044a19d4579436f8b62089465483a107d21df4179879f225625c444d8341044a0dbc2d7982d0b461bec4b988f50e4a0dcc0ad8c93146e28cc5ae8ca10e324f1c379915a86e70e841f482f30f3e44ac4b8889b068208941b785af0df625bc8a3897311ea1c941bc825b16ba4f1c650436f82c60bcc3cf83a10efa50ec1f4982d0df60894895896f228e25cc47a872506f2096c1b793c70d490dbe9c48b52844b0dbc0b1836f07420fa4895896f228e47c417983790dbe08943a685d70b1d0896230858305e60e841f4912b12de451c1bc825d04be098436e86d106e60dbc3cf897111360d0447085b10fda251427e84fb09ea0e6c1a496d12ed60cf419d87c70d321a5c09c82250ab6234c43f439ba25625cc4c3839b116a2acc4148897007219fc4df44618b060bcc1d083e9225625bc8a383790da2096c1b7882d12e623d4392879f0efa5334a1d8461278e4e245a7458385e60e841f4912b12de451c1bc825d04be098436e86d106de25c43cf87ed0b061df4a1d894509fa13ec27a879f225625c444d834113162b74577882711da225c343937b15ed225e895897111c225cc47a87250f3e1cbc3e196e708460d342ad458385e60e84895896f228e0de412e84f78b622bf21a0c049008e0d02230c36f03aa0e841f4912b12e21e7c17987ed09ee11843be982d2876168c352815b0b06063c4a280b90c5e3132352c3a1225625bc8a3897111c225cc4c3879f05e61fb41bc86dd128a13ec27a84f92dd25324848950f069a59fa27cd389189913de1b783e908c219d457a898f1316) (q (ReplayFast.packedGroup 6 0x314c2d3832119352f563c6836b304d2c5641185d106e929f60bf849694f705ac0be984706450dd63c68cd7198e606c3c6877b06ea29ec53e8b1517aa1e949c78c2b22a30e44c284a7db0e64e6a53dc37514f64e6c3c9979a94f71e3453d8a7d06ea45449cd43758f1a329c9cd837503aa47121bac78d18a6606c57d97ad19365e541c88374af2b1e34c134375afce606c38085a90ef60dd28e2c7930f1a1d6c38982e52e960f041ad835d2e2a3ac427687432ef21b121bac80512ba45cc1ba4cf5999e4f9c67a47539032205c36c875289ef19fc27b4cd799ae1e34bca8c9a99af49543c6978519ae606cc3697e70ef61d7c64684f530be2bec8e28c0b23ae4abc62951c582c647142c4585f8eb6617c3c6978519ae606cc36896d30c961b62d38ca6b0cb1e343ad91f71815335e2e585d519ad61862d48c52a597139c965585f873a207ac23c78d0ec21d6c1ae81292fe92166079813310b161168bd8beab02716cc0ea8628a7374e6c411878d197e326c3929813308a5c0c3c68c0b2fce1e446628a47149647444b7882d267e168c9915845b026208c3c68cbf0f2233149cd8c9b0ef61d845df982d2d4a168c1c88afb2712314c2d5914d194d604e411878d0746609a9cdc8232fce1e343c8877b304e33143808bbf2e060e8c2eb96df2736314c1c8938915f55fae39288189047208c3c69813194d208ec0d97eb2fce1e343b1875b07565f44411960f1936171464685a709ea4cfc4ae92090b12056c0b183851815609e9c78c0ab04309741c89240b0371e343c88cc4a4f7175493d5813af0a5fae3c68cc6864302e43b0875f0eba1d6cb7d934926a20c84218831d06ba5faabfbc6810ff55f9ebf387930f1a32c2b9bc7a530a10c862db80b926a25bec218973703260c8408c97eb85c60a6ab9bc1cd03a25cdabf3c79317761e4cbf08cb501f64e3c60257e18eb64582994c77b0ec24ca239dc73b0de95f6626e8748af9b012c024866eaf8b10242a557ad8ec24962bcec60b0c0e050406b95ceaf3716f405c871f26755e163ad9268a4b3177492c577192ba44a41d18816aedf1bec3fe895d2252174490c576d8a621522b5bc79b0df61a1ca8d48e38df65dcc47187fc927b174cb5b893cab470e945d154378f3250dcc0c4e6f995e39bc65f556bab4655aa68cc6870d023462bb4d159102d5d9e2f5911aaec71eb4bd9523f8e4a48faba3c4b52e8310b420857278f621f7ab83c82d25695c1617297f688c3135423052ad8e0e16943a8874b255a4aea989c95f0c19478e0509740922324448f1943f103223fc3a586cb26255bfe1408ef0ade30414b71c09d02e5582e21c960aada33d040ce8fd4ad7317343d19218ad33169c99f567f88724b92b31c5ef0969499e1199266abdf04b409487b12979565e3c48806aabf1f54295877887170bfc1c5553f8896135424b52f98fd624cc27a92f8aa6731ec1c981f92a5f61144b155278baa4abaa85d76f0e5d541e47f97cc911f5c04942933e8f93223c16445118a221f22a79c0f3107153a62218906a39f473caa18678a0fb0e8c83e54e38c6e604aa6ec7752fd5482e3fa920aa9b71c5ca9f54d9848a5a62a3ac5c92a4d4ac63f992b08cdf1e8433753cf8fde4f3a637c6fb18dd4f9638293e4a88f10eca23543b83ce57ba97dc77f25f54b0e1ad92c2a7db0b44c4d53e98dfa130c46b88f527be0a0439b53df88861694239451d8d061474319528d8e0a4f940fc928ca7af1c443a153c7827620e29cac6831a2d4dee8aa875b10394d6e3d98676a677139c24e84a1089a588ca91531f873a0de2961c253064549360ac9213ae4e0da28f7c38d165946762f5935a9d2b1eccbd94b1b849e0f02586c0d52ee12bae343868317012b8e2df930a9413139c2de92fe937f0e7c1bc498b85e60e7c0ca8378925b04947e949058e2a5e6a481c1a11fa5225e38494d890ff176c2808455229e544c30e933a908b243430347fb8e461cba3dec25d2d711b761eb867f25851b361cf955e8b6b16fc58545b18f6e621a2d7c5bf10191476a6e98a489f3324c2a88c82888308749d343e9879a0fb21b9d14723e262a2112c7132a6503ee2d882250be20dcc07d83e90b6203ec17983a112de451c220825d06e6254464e44f7897e1d12238c4c30dfa1cca07dc225312e13e41b985b10b6a0bcc4b880fb0f3e1dfc4b7914711c20dcc11285b107420de40ad84710a3a1f0a238c0fb0d0619fc1d0896f228e0bcc1bc815b0fda25c4317879f0efe25142798373044a16c422a914b0b421714473889b0f3e32ec647855123b2049410e852307ea19ea220c4f906e613da07dc4f906e616c407d85b508e103ee07d84f906e616c43de844101f61ef416d879f044a25c44708975105e25bc8a388e712e61fcc27c83730b620e8417987ed06f2056c62a8cb315fa293c529870d0e1616bc34f8cbb0c621c9c483843f22965d8c64785a30b9a15443e1860b0e9a4c7a2d7c3730b6232cc3868c5505e60e844b7914706f2056c4ba882f09f208943cf86dd0d9a1d142d184bf0b5d1ef6112897311ea0dcc2d88c5529da33023aac7250e5d1b6e38882db2f8903ee07d844f0fe613e41b985b10db6096c12e8b1b0c6e1c5c37a46db8b620dcc07d84718b6e25bc8a383a105e60de40ad844f0fe632cc5278a530e2e5d8a07dc67f12de451c27c83730b62) (ReplayFast.packedGroup 6 0x1f0c2a6816103be117452d8a570f22332495985a309fe075431682e5263d1556904927b24b2327a22fc16103be5f9c19083750aaa32f4319834308bd1556615816088bf0b6cc3741f192ba4a9a0b0c45d2fce0c843c88cc90e021a541ba878d0ef61d8465592b512ca258c4c388e1314a19140f78555098a117c3c98c9103e2058464f47938f3a46c20f8c793229d058638092b512ca261c32283d907b662944ae920912c623842d58a5914aa172c956923526c21f0c3e28c0f02b605740b08145275613a44198aff03e2209a3c9c5c30bce452c43f817d197a0c8c1a186328aab0dd434a97e70ef60c843c88cc919564ad44b28987314a07bc46b85ab0e021d842aa93df08e6327c21f8793127e179c53d914a927f32ac64885cf25111e4e8a785990b8a4a222aad7e706421e4466486950ef632ac95a8965130e0dd4c52914d0f26424c05281ef050615523c9c32119560dd434a97e70ef60c843c88cc9256a25944c398a503be1e4c3c6893f2d5a0b9457f828321b924febf383210f22332434a877b256a25944c38375314a077c05281ef21a60a0c49f8afea29b02941ba86952fce1dec1908791199232ac95a8965130e62940f782c32299077ebf383210f223324380869506ea1dec66181df19564ad42d584c312ca261c46b88f5314a1cdca8581ef058602948a6c27f0aab0a6c57f41df86421e446648cc32fce1c0434a914d0b464cfc4b288d711ea077c263873701a2542a0efd7e706421e4466487010d2a1dec1ba8cc3229a168c99f8965130e19141ed8a5912c623840ef8723197a30ac648879d0f8a4eac52a8555106a229cbf3837506421e4466485a3267e25944c3896311c21a543bd879d0f8a4eac2aa87e706064e3c1a98c0f05e64e042d9942a83bf0c84bf383750f22332438088f50d2a1dec4c3864507b6629449387e714b2295431783030e621cbc06c823b08be241c0ef886f10e22324419855519225924615975f197915563ce85550f8545360ea83210f2233241ba8cc32fce1d848a68c9f0b524cfc4ae920912c623844b288f50e021a543bd96c3192217846158cbd0f361c8cbc356c3a4f6327a615c32106ea30ac3cf8bc2a58f0e4456341fb8e265b0a0efc23b04ee077c0fd4e9583060c8a34ad7e7258e1dec1ba83212e1e1a54bce8e950cfe4f9ca938c90af3b1a0c65e4695afce0dd43418321197a1a5419097ad193d1a563ad867f0cee0fd41ba970f258e3a541908cab26f2259c417896311c2239c2d58a5914aa5f9c34a86930cfe0c0c3bd93e719221e742a885cf0f8e5e74bd4c1250a455e163798496a58f5e149638321193e5f9cb8783750d0619fc190875b197a32ac33b85a707ea4cfc4b188e728665e6e9f38c90af0b19fca91832106ea5f9c3468cc2a58f5f9c1ba8683064232f43ad867f0cee0dd4bf3868d0642330c3c99547258d4a266558c910aa24a2499f570f86421e4466452c788aa1c4426a92c6a3cf16cc8f34e9586423a5462b531f85d262047584e959d2a5e146254e95af525e6cbf3878d0f221d842f88bf12f563a547398c49267e058c4ae920922e6162491a970f0eae1b7c98f57ab8b8a172c2e78c4910fe311abd4c79118a95e6e190875b23ef47dc62b5795aeea2b72b87c58909ea583c623487fa7ce544c43f98310b610c8619085d12e1d5dc62eb8c92ae1f5c3c1ba83212ee203ec2eb8bb6aee35c3c190938f0bae3002b87c375271e5eb466bccd718055bce2eb85d9190551de14580d1050d4eae34a823d2e014c8633f9320976b03ec5da539bade64c42912c5b324494ca62d1922582e25f549d54c2b8bc24ca25eac141039648941a94b1581f62ef24c8c88d05910c861ba97e70ef6264458a8bd5064230ac57c83a30e4a4e6a615c77b2fce0dd43cc899117aa0c8407d870107464f0440b8c2b12e54e6e3cc881712e6261c38093c10736534cb7494c92de642440a2824101b2108cc2e4c2b86ea5f9c5de87252de64e245d4432197aa0dd419080fb162a30ac1ba8cd781f62ee2615c1d5238a2afa5eacb1506ea2644bf3938f159630ac5ea8c0898571c04c0c87250d1a25cc4b7898711ea20b484897010e5e1cc499f83d708ca07bc25f82c30b462fc4a3b871f092d2f569c7832118062c54c338aca962b4e3c1908b1518062c545ea44ff89fe61ba5eac37513225f9c380938f0f321dec3b0925918022f54615881312e64754b878bf130e63022615c725181261cc5ce8bf123aa4f825ead7e70e021decb6f8b9c962b0dd44c897e70f320e44bb892a693234e3c3c88c0d0f220dd4230c0fb17810c869c7832087371e64c0c94272a1d0dbe9f38c0686430dd419080fb27c225bc4168791181a4de45f883a52fce1e6499f836f18121c443bd8701073630042d1844f12e6261c16d846086430dd4bf38b1512de20b45ea9379267e4a9c5ce85a706ea17c43cc97e707460dbc1c8879117520c8464c97a9298d0c861c88c2b06422914bd4899098575eac521432186422afa5eac79117812c561ba88238f32205c3aec3a317390dd6c0d97e710460dd4380878d0ef62c54b6f8bbe89ef0e8c3a9437597aa606c1ba97e70e024e6c3c6875f0eba302c1c88afb0e260b946158965130e235cbd496e104c6314c21f9477054216ac0f780a52e0213dc2394c2b8f1a291c525981b06ea5f9c3bd92b5267e))))) (q (q (q (ReplayFast.packedGroup 6 0x550437686e30ebe450c14e8be91a3a39726ffcd17317a2e5268ec63731e92fa603c8a9f8dda1dd4c6b433793325504b8f82592346449cc79835f2aba37fc31b863925ca4c1421c841331ee1f5c3dd863d045e0d0c37687750dc61d7c1d783b5227a450c54f83371bee385416898d08abf2fbc59d838f174d0cde3af86e322861dd4376913d0c6e18e4024833717be2f945f78b3b174e1be43c182f1071e37f472882330abd0cde3af86e3228618dc31c8be91a2a34745c3821f0df61e1419b4be98ebe1b8c8a18be90f0e1e0c5cc4be98df218b42d1875f0dc6450c5f4821f066d2fa631c8d29171e0bbca9982d116450cde024875f0dc6450c3ba86ed227a17c459683371cea39dc6f281432cb12cb631b8b99188a0b4459643378eea1bb489e833705a24a0219bc0491c9a0cdc2af4a9f8ebe1b8c8a186370c72348c54f8d1717d22e549bb8d2d187e1e1c1c787011c2a394410f855e933363cc371875f31f659fc4cc836705d663e24ccc6eb133163eec7b86e3252d63dec7d839d0c6e63dc68498f30cfe1bb4371835f075e0e9caae8b7d185e0a74c058b18b1f71bb431c863d04b208bc15c98f717b218dc68498f30cfe0d0c3ba86e30ebe0d7c1688b7d228644f458c82ef0f0e343c940928cacff18dc31c967eb1ef63cc3eb86390c7a096411786ed0c6e1b8c3af836731ee0ebc1d892730576450caaa80e1087201a497258f78c7218f412c822f0dda18dc15c98f72cff0b6cb3f58f9a28601a2c7bd8f306be55743eb86ed0eea18dc371875f2aaa0ed48a1913d053a3974c7ad8d11c1963ce31c86370d7e0964c4b86e3250d602e9f2980b29d563c621d98ecb1df0964c4b58ed84ae50cac5fc6370c7a62fac75cdd904fa3772c68d28131a22e62940d28107260e445a658e98dc61d1a727cd431c9e119c72958bb8c6e18ecaac83f10b7a62eac73cc671a1d365e6cb8d59033a36d2c72c43b2865634e31b98e5188a6344c6958e58c6e44c41c9895d1bfa45cc0fc94eb186d638e3b3875f0fb9638639f83c0a4c718dc31e803f049e498c10a58df8c7218ec29984109c2f37dc3218e16b1bb16ac62b58db87262872c6cd131299a2b6ac6bd67b0711378e6f18dd4b1ab16946815723ae463472596d8d1165a634e1c68dfcb1a334740fc8b2caeaf18dc31c9756b19f0c2ca5958cd8eea1d7c19358cb806e08f493b4c67b196169c63358cb99d616ac62f44778dd61b8c23b4d278c7a18ec69358c986163812babcb870d022e3a2afce531caa1f9c2f8862d1bba168c06b8143100a157c4b1850f2ead631e178838f061d6316371875f030a201ac61ce0d1c6a09fc6a8571f8c6e18e403f807d0d85346e31c8d1a9a4f44d48964b1d8c6e18e458e4d1b9a361a343408d269a3718dc31c971f1a3563063968e34b17f093c10a58bd83f22c9a44ac2f10f0e09740fc89a7112a0c3a736ce070c8639b2c5dc6eb0c6e1b8c31d8431093a0fc2b66c0092d994b362ea92ccb16f0a84c5ad4d701624782c59c68329c562ae31c86370d7e1d9c3af83c131531f7421d924eab6b0414ada58a188761b0ac4ec5c526c1626e177833ab12f10e4a1952619986331c3468cb4a3cb10dc930466fa45647943375891a07a44442fe911eb11f40f488c86052221622e38c86a12d41621e3018601221d62062e5858aa68713d49a158738e0e1df43439517256561b635d86bd010d619679f8fd3033a40f2b5bc77d2d6d617e22a84bc908b169c42292bba3e220b495d874d2f396176038806d0ae545a6029804d089645a2c28c06d00e215eac23c7b32ef160c603680710aed60be2168437096960861d58930b0371a9cbc057f1809e014c2a551b58ed646d2b22c0532c895f9e0949836afab172c2e88d00af5b052c9fc51c792de451c4b8889312e622144c3870504ba0bc41c6878703f24f948e38287061e51dc18986490842090c95557ab875224c62f288208e171c9c12e870b1261505e38e8267282e201abd2c709305d5e762d492b2a6ff0e7c9bf5791832e3cbabc5c5d309ea62441b9837912de1b6440d57878856104292ec3ab24b95d7e178878528615d763a792a488b705843f986eb08b65e2ab87c7f32f221682b61c38d2ce95b063d0881aab7f1da42ca881ca88b1c24c1054438c5e5fc223bc0b3093d11be23b86cf08dd50ce31c86370d8950ae05a829aa843261c9f24815902a50843a79442a84347443a58814a8130e44b6353ab874254c29c0c6fb25494d163a78376a42f092c90b524384c6490a998c25906d14c7e1298214a55b3edc0ce8f2ca54f44a490484f50ba6623c949528989ea174c3d19330a4cf025c0185241a68a162a912c701284147163f9975ca3635114c2996c1254945360b0803f007a0ca2899c7192b7d30ae1fa943294f72b041c88b9e927f0ea4b07487f9e523ecc0ce9026904f01249334161afc205823c8d38915e11e360b193cd0eae162234ac0b90c671c7cbd2445fa67e07bc4b289872e010dd627a81630b1d0c860b8940883bf12a41ea41618642058462b938906422bfc19097e70f223324380877b271e303c1c8825d24822f0a0b0c1df06421e4466483750ef61d840b0845f129e20b495991330b52327c0ea9225238a155660784ff87222bfa22fc4ff12ba0c8422f8c9102c21e4466487610aa913fe1ba877b0d2a0c8422f8c910f3a) (q (ReplayFast.packedGroup 6 0x3abc6a88dd31b26012c01980d32c2204fc42088372bf6090c72483b51c69635e371874113723a5c7458eaf1d4217fca184dad83aa1b8c3a089b91d5e36b4a1858d3b16639c2c68c6370dc618e435f98ed0e8d63063718d23076a1d0ac5ece71316639c405e86eb2e4612dac5bc843015153ce09994f2b16b1bac25b58ab8c6e18e4c55569788325a5ac59c4312ab162ae39f924eb15318dc31d9622af0f3a3c28b8daaaeaf3abcc608e8aae4718dcaa34dad9d163aa42fc8e969b4b36b4b9185130a2a3692b91ce770a3636a2ad2c14927f1562e02781052299557637584b8aa9f10b4c6f55418ece1dcca6ec04f00a6151a94ec6eb0dc61d7c94e5439a87232eaa36c6e30ebe201aa18cd07194d4a760c0849f100e39ca67dc04d19f54a0621b958ea4cf10dc2bc4d078c6e18e46834adb81fa478243dc137066a2b6c1ab887b114928760268a1ca3df18e431d9786a29b18f431d803b24cd393604680d10151236638188d89c73022c0544dff861a044a009d4ab0cd2004c1fe4d2d8c2e15ca691c2590fae625a680c42f09692f96024823910652c8e3ba875f064e510258fc28328492b6e11b833504452a6e06480d51ac127963928727163d225644a86e30cae4a1c1269896912b1d9c3af967f112a1f6a4e2c6830d0232fa208ca9b032a065c6ab433788222c8c1ce86ed0dc6340419b82d105390cde208839d1646348c4f2839f1a022d3431b8d2d066e2b6c0fc89c517c934b61cf8c369a4710441ce86ed0eea44f268dc6ed1a2f013402882c09a031bb431c918d28820ae25f6c3391b412f966fd8e0b066222546fb4ac78ece1d7c3ed87dd02a661b24f2c9e5066e10441ce87670dda1b8c3af82b9112a1f6c3a18be4882310445f68d010ece1d7c19b87db0fba10ec4f3863717be1bb43ba86e30c72450c1e08bef02ae345456386c29a2b1b8c3a380eb00d134065f6863708222f7c19b86ed0eea1b8c3af914317de2f943a18747312e2b1e129829d064a2b1cc6d8b3a97db10444f2c9e513ce0cdc3b387750c6e18f43af8bed0fb61f7462282570d760b941758087042a054c19295af16752fb63af86e322862fbc31b83370eea18f472e8be505ca0ba4563821507260c9459d4be58c722f9431b8bdf31662fb2622c7670c6e18e43af98a90fb52e5631c863d049208ba54cca991bb52a6e6cc81a91ab5287601e863d0c76027407f8030938f0234a8149c5866e1d9c371875f0cfe195c3ed8d2293870974a1848958c7218f4342c24d045d104650e8c451c9a2c7419b8e39112a1044342929d153d1a1619b86851c7222544e28a9e8d0b1dd471c86390ebe0c94193918d1535104619b87750ebe34046d1841128de0c9a208c4111a02368c5a68b951c4e1a1406a8ddd0292504c09481051b7e452c68a4685866e38e42088d011b462e547138241173218dc5c387010f062d34342888b2fb60b22342c3371c722e54713824128de360c09e89c7138618dc451884f0d0a20dc1ac8e5b08261eeca198113010203c40944b958c6e2e1c19b83b305b662acb918b948d0b270c5c38685106d340620883371c721dd431b86390c7a1d7c0238335026e385411782b7055a4634118824d1aca389c1928e5b0196270c5c397570d0a4b4a208c3371c72225431c863d068a104470a822f056e0ab48c680811aca389c6fe95af28da368c0d48dbf2376350c13f808b2a05104619b8e3906920c0c31b863d066a368c20881290102051c10b958a88230c0c19b8e390ece18dc31c863d0c761d7c07e81052b1636fcaae82171cb602143348e510822637c8a587df1a02058c6214895809e014444a4c4596461dd458e9335188a2d9a68ac16316f13116607838f19912c9e9408c4523de2e62591c3370eea1d7c1928b230ebe0cdc3ba8325164e62fc31c875f066e1dd4192918d229a1bb4a6b91e101860aea596cd9d1b5e19a46d24b27866e1bb437182d105421dd48a6875f31692c8e31c918d0dda18dc31e806f009a085416882ba9533553c6eb4a1d8c722c7469483370eea1d7c5938e391532287419394dd153751bc44a4a1d8c722c8c31b8d150c7a086450e8b8e953318e419b8e390eea4cd46038a9915361bb431b86e30c7a18ec3af82d1053a0a848c68e1505760cd404a8da3006251bc08283271b7e085c0b1808119f2452c0964b278c721dd499a8c0715322a6c19b86ed0dc61d7c1c8838f16462e3c16898b6963b1b8cad248959b460cd470a4337866e3abc58e83370dc6346c44a835f0cae348a44ac7750dda0ebc89e82c30ebe1b8c8a183430c6e51045968d2d1a2e30fc5ca82d1071e22545934d2d8dc60cdc32b4d1b963a1d7c3719143066e1bb431b863d0e86348c696836506be62f410b8b95187e0a741c78dff1bf92c763af86e3228659fc37686370c7a346c1b2835f042e5d5cc5e954105720a741ce98d3163955063af86e32286550416892811cb934b6aa08d2cb17b1dd499a55bbab763642b91c6811cb54e56b918de49a47346c31b8639197e4e54691542fa85e109c2128e82a85f50bc74955538c6e18ecaa957239bae19a46f85659acb23abab3fc6390c7a5512734ce690c863802b2cce230cd239faaa0c6370c725c8a9bbc6431c094c167578e710c86383268ecde31be12fa66c9956f1ba52666ab78dbc866f0cdcc79835f2aba18dc31c899925ca) (ReplayFast.packedGroup 6 0x146c66e8a611bc6497c1278b2302a6479254dcd5101a2031c069886f02260f5c37586e30c722a6c6988d350c4647bc30e86171b32356c6ec8de51bd637b472082af0a3611ac9ca849f18b134d60698e8a9a633a2c3b387730c46185c6ad84ab0a952a6e3b38773153617842a24a9b9aa20344063886f02262a6c6988d371a7a34d46cc861b0c42369456d8daa9a7b044c31c8de91ad638b430d86211c820abc6d28e8f285a11ac62c4d3782260f5c37586e3093e18846f94d358be20344063886f00b6017c0898d351ab637646f28e41055e0f1428b939507fa2324475855a9a6b044c30d86211b4a2b6c7504d3195363544069886f02260f5c37586e30936379c6d38e751d06145c6988615096934c60898e8515b711ac6234a9b9aa2031c06986390c7647bcb108da71ad23a0c74484b31d0e1454ab34a81aaca47ba53ed14f1ce521be06780c910de561c6988a7d1a6a12b40d08d4c94fb033c4378a9b2b0e39046a780c91a620abc69e84ab1a8a19a453e804d2b6a2b6a53ec1130c6e18e401f8a7d15012b6e43780cf019234c4ac38d37095a066c6a64a7d8c8634ea437ca9b01ae03146be95ad009a02541578e531c3621bc53e8dc7056206647304a7d8c7a18dca118e0302260f5c37586e323763624ace827514fa02ea437c0d71afa18f454d86372846380cad682af1c360774026803b012a4784078805b00ba21bc43a885115b6369ca538d87066a39841d78e3e95b7394c01d8adb1bfe36226c3c05d0672529a6bec0c91ae612ac3718a9b1b721d7c0bf8807022601348dd87730dd612b42cc958b007602548f080f1055e390431e8637284603243b386390a96371470b8dcd1aee363c6bd8d7d1b0e190c334851b19b9385e6d581a11d35373602d805f022618dc088884b10a223244628dcd192a32cc2d483e29b9b044c1eb8e6907f6385a6e2cdaf034238f26ddc7a505e65e2a6dcca9b1c8212b46e68db9033637426dcc63d153618dca1184ad095637340cd82af022636ec6dc8dc507f60774467887d2955373654d8e311b99390621c98aa9c6306641588e6295370354c6f8a9b01ae38ac72081a1095a38c2720cd9f2b1612b46de819b1c6138f66b884ad1d4938864fe884d2d9a02aa6b7cd672aae35ba70ed4052c2134ce20b92269a0f106c9134a1d822a2134b0141139ce25b2c73898a9022634cc50e8e93047259fc70e4a1d9ce2341c31b863b2b0228726d6c6370c7a3844a118a12943b34cc50e82391c42044c7388d072aa636b47208e1b0c0a38f2720d67f022538f6030805d046218dc31e967f1afa34f45098d0b042a0c0c13a8e3c943b3884699806100ba08c40898e711a0e554c6d686370c7a55ec6c895611a1608541818275143a353c71ed4572c05388669981132afa5582699ce971ce2341caa98dad038a55546994e13acae20ca699ce710c6e18ecc6d8d071ce2554ca178113316635046d68143068639c4aa980410c6e18ecaac83f100e21244ac38d331066019c4fe88d1099a39d46a396111b8e02acb26918b1ad2145cada8da69a6700d401b803331e634ca6a0d67f1c3128767388d070c6e18ecac041139ce2341c31b863b143a044c6a095811a9d37ee07a88389a8339c46838a1d02261d9c3af87df1b5a554c31b863b07e212446a48d471a821f0430285bd194d287637686370dc618e431e8231143a091411f82391bf6384c8d58214943b08c431c863d1c8e08dc1178e20822739046d698bd1ce2341caa9942f022636b406780331ce218dcaa396411cf9044e7388d072aa6044c7208dad019e00ccc5e942f2e46590471e41139c8236b406780330ece1d7c3ef98bd1ce2341c31b863b022655d46c583f12a8e117473b947b10822872abac7c1194e39c431b863b0b7a0fc2089ce411b5a02943b3875f0fbe62f47388d072aa650bcb9181130f8262ec6534113822639da720cdad317a39c46839553285e18dcabd95b12aea58f472081132a8e39da089c2451b5a033c0198e71009651ec42080331066213431b863d0c7655641f8808508ba02ac4f4800904ea044c10a98c8ac7b36b47388d072aa655ecad89575019e00ccc5e942f0082181471f82452c7a62cc73a804b1066213437594611b4e013cada84b6b1675c8c738563d9b5a39c46839553019e56ccb1e97231ce958f604680330c6e18eca3d88412c7956c66d680cf006662f47388d072aa618dc31d83f12a8e11740be95b3011a02ac42095b128f639dc3028e74ab6362cc12295b09b9309648934a1d815659340468d6b143a3722c79cd3b2afa3502c59c245047e38fcabe8e02aacf1d9c3af95670fb23232b46c6370c721a343438a8295b7013c56d4d079ce218dc31d96231a0d0b260e5968d0591341e73898b31a0d637e06a80cf1a7d635e0a181351b51386602580491c31341e6838dacaf0f5e1c73c58d382c64d82ab0d67f1425341eab081c50dc618b44dc8ca70e82341c75758bd828656e60a08e40ab5b035cad64e3b99461a0c6504bed9d2656e473e4b8b9c262fb471d4b838c722e0c5c589c50d1a2e22b1ed63d07e157ee6ef8dd5055e375c0ee80f11af2366419c94a71bba212c6ff4dadb17a37cc73896cb1ce262a473898d31ae636b40ea95fa971718e45c58b82abf718dc31d84b331ae05e40c181852bf6636e22e83f0abf750bc73f8e8b1d2e))) (q (ReplayFast.packedGroup 6 0xd24177952e803328e4289803d12ba44a44b188e11136006400b8a99148e1df401f80411282197432d875b0ec21c343cc89cd147e26b4521867906920bbcc0c821d0f8e171419f854d023a14542a28a229283144c01e896311c2291c33f89cd272e26b2289c017148e4e3c4f780fb139900f654c8a610e12291c3be92a5072226d454c8a61226226b200cca9914c21c2400b8a470efa1e6401e803f003225c44b788e1105a44c495283911282144c3e28343064626b200cca9914c21c2400b8a470efa47f400c92a5072226944dad38f13dd269654c801714c244c41d289a4928326d49c789f68033291c00c8a390a2700fc020867f0d0e196c3868a428033258c4708965124e005c54c8a4723fa48ac2e280750efa1e6400c87c50f8625044a4854d07ea144c19889d10252150a530ca6113192a665278017148e273407d89ef271e26b400b80fb13de241451c8a61131a4cd4b6d87631012290a01dc03d00762a6267dc047258933760fc888e98b3487c8a04bdb8ea248625e3c4c32a2d2b4e3178ad28eb313d43ac936c97230a048234b8b8df6200a3dec2f102c61ef491a478da46a1b7c3c64b2d8e0e4b5a56dc1b103523e5a54dcf1d035a3bea52bcfdb28223e3a00bc0172312295a519c50b2521005e52b8a9b15b601d400c801700f227bc4e68173073e5ec42bb8a23165a177c5194adb953627bc56d8a3300ea01e42bd89cd073e2cb492a8a22965b01d400c8129139a291c2a8812507563ee256dc9cd00ea0064b84812b144604942ef950d1455177e2ef92b895374d8c52b4a9983aa064a4e1c70913852a06327928691074f941c6888294c30b44ba549d98ba228ca4bec6fb240124163c7890490bb0e8c178838f30a510a6028804d0de60b021f4c42907d1152e01980452ad111dea4d94492ba9016e396842525a5003e43781130ee61dd431b863d0ebe003c02d8d99030205dc6bb810f1b4621746ab80cb08ee367c6d794231b36464456d447780b603340658da71c82367a113c7c112f9017607d8b3e80b7003c02d886f030237ca02dc00f10de016c02f8113044e05dc6bc80f30222212c464805d1bb2032c06c8d5b1bce12ac2568de52bfe37b202ec86f1bba35e4007811307ae1dd431b863d0ebe508c02e8dd5065627646ad4227801e21bc3b98775021e217454087730eea043c113800f0076016c37586370c7a1d7c0c298c50b3e152c06680cb1536188c53094231c822e548c884770352372a23bc11307ae18e4a1c8e7308ba11dc8f080532b76014c08980f3295a26c4728830d1c0129860d48dbc8a971dd437683890ee61bac0c2859f0226631442e805b0c6e18f46aa8d6d1ab203cc2a594231ac22e443118e7308ba52b40d68d6e8a9721740c28d6d1aca631401d87750c7a18ec3af91911659089e007803b0dd61dcc37687750c6e18f431d875f044e508c02e8a61021e2a640c298c52322167c1c4854b1aaa35b46b28b2d9aba0c344d88b3f16b62d9401883910b5202c40598adc8a971dd4007822700ba298454c87730dd606142cf875f0c7a18dca119191318a044c0668a9b1c82152c7498d8b1c0a395456dc6432b192a6e0d48dc68a9718f400786372846044c052956523de39042a58d7b2ae259546c8454b82260f5c31b854b1cfa39447008e692b19152e07985170a952a664378a81882236d2530c63d0c6e508c08983d70ebe21bc3ba81771af237546ad8ddd0656276618680cd16be379c7208d1c80bb18f40078637284621bc02d805d0ee61dd442e810f02ee0ac4afd42278ee61d7c00780a510de1dd437182271bb237a46bc80cb01b203cc6ad8de709562174ab28de5021e05ac28b817f100e152a113c00f0dd61dcc3ba818502ee63142cf810f10ba089c4ec8d6b0a2e29824ecc50d019a032c7158e2d23de145c714422780be276453080cd019638acab2822694c335846b38a81172127663b9800f014a017c3b383f50a8e089c0658d5501e635ac06c854a90bb00ec31e863b19f5152e02d805f022618dca568c87233658b46478c830b4a1c0c3bf87fd23be5dda113ce2d1afe38bc079919b191e169c641400f90de016c08986ed0dc63544068854b13b255948f7800f1c5237646cf8e2d0a2e089c0c18d7f054203cca5680a715dd089e08983d70dd61b8c24f8adb1c5d003e6a880c710de29840078b95076a36646ad8dd706720ac46ef400f94c23544063886f001e0abc1da8d5a801f29844ec8e410a9655948f7886f00b6017c02e811315320ed46f48dd7272a37941e2851707fa2174467800f044d2a66530886f076a3662530c9d91c82152cab291ef1aa2031c43787670c721d7c3ef8b9514c22a646d48daf1b422cb43e08be095332e543b38e410ebe1f7cab291ef0c72558c5f08bc7285a145c6d284ad1acd29865ca8a9914c236c419a8e2294c32e541d98b8a93b334d46a8454b9aa2034c74589d91aa203440638d61095629840ab84371536152a4ecca611536354406389d9095635ca4ecc9d91c822e545ed8d711ace19a46af49d99c8210dc5ca83b513b22f6e0ab84370a971d9c3b984ad0a9615ca4ecc1130c6e18e46ab8d711abe358c19a89db17b6276432189bd049e3572530cd5101a2031c4378d5b1bb212b4255886f1c820abc9ca8df11bca01346cc8437018a044c1eb87670ee618dc31c8ded0a96) (q (ReplayFast.packedGroup 6 0x21a947c0170e2653524d2c46b13494a36771827f20b5470e3c191c2a4eb1fc4bee4771802e1dc417f82fd04ce4f0a923c017086e491a92bd257036a068c7cd52618f62557a921c5e128f948ee38298ac961b1bf45864d33809634ca6c5c7091b1538860678e20a463012cb4b487b846e21ea90fc38f2ebd48063d1978aa36b1ddc8da4827806e209a49ec7a31279477e3c295329ac75b2c6b148918b4a22428ddc785318d46ae2ea936c91c71df447151a58b7e4dea170c98d05c1385e3bf8e16a32304cca5c518b81ea567a8bec4152c4909be22b826ea2cf140cc1c51518bd6617a879c3ab2485221e1d58886a19305849ae509782c24d1a82ac16129ad0cae0b0832a864f0584193479582c21e52823c16128b53ee63f6970a9d13058497d4e878e224cea738c1612e1939a628694789cc755648d24e6182c24642728c787251938fe3bf95009c7b1c34be44e318efe5382714c7992dcd385e3cc96e89bff00e4af849ef802e10ec12b89bc8007119c00388410156000c00689ee9a67035c699491f88ce247a405c80b218e46049518dff20c25c4c13e90952e7a009459f8307061a42dcbc98f669bff086c10c807d049e009c84a80bb30e1202e863918104e2202c10c971302fe0e141c387630dd2450a6efcddf206240fc0dd8f1e9bbf377c87681a31e81377e0d381a51e61357e416914705e253343688370901f013402984bb101e17bc22a84b6901f203c690d14f145d203e51b8ddf101e1694506480f9bbe28dc52d804d00a612ec2e2880f1a42110c70089f0901f377c52d804d00a636e425d85c51abe203c5068a5323aa37fa407c789101d37fe9f089ce9abf01340298db9146e01c4036857b0046377c1f5805100de37fc70b8d5e93b748ac9f089da9c2f01340278fd31e7e385c3a381b5207a0ecc8754d5f8d8e448488891091e7e421c88c90fb0472033401c8d5e9c2f0134027931b1fa538167e981a91e7d38060b18c17246934864f581632f8e305c9cc8d209bff1edcbbc4997b032265c8484ddf80a601346e6c44b096d371e51785a714a537163c4806d00a6013c038875b0ec260da6dcc6e7096d368e0798133295936863ad87610a8d367e3d885469b1f014c02785012d11362e12e8391268a4a9223bc1dd08ed0ca60b083289b1314c49b34d87829604a4096853d297934861d187510eae348440b4d7d850239326bdc01722f935e600b960a9ae700cc70943e1878a10541f04d6f883a00e406b8141106535ae1e296009ad300cc063882a9acb054c08d8161293a10cc2bb961d0f9e5aa41e8831e9ac7054c219857b0ae61f543e787d72c860c7ca4e85032d5135860ab86190af615cc3e796430a4e0c7a6afc605207a105c0258d5f08ce3bc46b080671182592428685171fa657f4a8f8f7501e257926b0c13f03023dd26afd5dd0aa657c26aec07f00fa1b1a6abc01703ae496a6aac77d1935353e3be878516c5351614180ac923f033cb08491b883a10948794891898624cc2e3920912166262443c2d127a1220e65a81f90f0e1c14181827514b20bc412e838d11224f94441891b251a245448f813d048245cc443837728ee0a2c07a944f1072214420988432c2211741ed83f320aa53dc8644891912232d4382827519920dac52c98d91a7b0e3412e82f103f21e1c382896512c625744c38885112645cc8a0828728ee631c18983770842090409e8dfa912319fc1c68cb503f20c0c13a889124c21c3c3a182e90436416a448c7ef0cfe0e3465a81f90e0a1e245e18d3d11221ebc65e8681310a330a448c2f10fda1e1c317833711221f643bc84f3107a1ea43d58cbd192214a433b4d3d996a34f46638bc32e2222e269ec38d03f21c143b582ed0ec622448b9971129d534de177834913690c960b083249a6b005c3b587772fe260e40184d31806e503254cc16105f60caa530c149246d09be13780c30145293e3c4867f0d021f643d78c06948f09b415c4a43802e021c92f82570fb528fe00b80ed22f2497c3ed4a39ae5e550c9964a2b802e013c93a4a2380521144c2d954b093d27de661952916cd27be01c8467083a4c324ecc6f3093527463c29840939b53ac0fc9173112126d63c393ca935b412476e8283212526962349096931b1e249f149418b56130c88849058f321f1a40ac3911029196e0b0916689ef0bbc569411da432472cc2040798e4a0e949a04077a2e644a42e884f680eb25cc039c8f50ea901063d29150807f1c94398403d98f64a148a0403b874e0ef200dc4ab0e91006602394f2802f00ec00c801700ea01cc01f804100ee01e44e68a39120a15c43c5932d149e290c32e865f00361bec392867f0dd21c644c6803d135a44c41c9878512ca5a9447a839d247500f69478018807700f401d811d007a168c99f85bf149d144e3d786a70fb10cfe3c192b4807b005c4e6833f139a04744b7914714c2005c01e8a4f281244c44f7938f135900f600b83a500321eec01e82f304ba5b1cb6189510b7228aa01ec019007e27bc01e83a72461047600b895d225204744e6833f93b24f8208ec11d0b8a25748948017139a1e9419f83a523a10cfe00c80170e4a1c9c5218a3f25321a9c26e87410e921b9c15784b8823b2574894801727c2273201ec9ad253627ba00cc0171532291c3be8a610032273407d89ef271e26b4898839303f2) (ReplayFast.packedGroup 6 0x450a8e7c6a1239d545e4c68adca82f46245764c5985e2602ca75867f115e22b43f0898711260d0c62c540f9f0a067478753db810a02042b94b3d97360bbc59e52d7967e0bbc5ce51e9974e0bbc5a647f9856a577a367c6cf0e9a1fe42c3516b89865072855c785071e5cda829c5d12fd53d8682990ab06163d82455c3a3115524461d185d102c624420ecc2f90429075e0ec81d722d64f442b68623278545ae0ec81d725ae4f442769536a09f13bc2768d7b0fc21cfc1df4e3186be61da549c24124ed116e22c845a924b05e480f466b8d024f92287c79d124a23849ed866b0a1e1f0a32dc65b152527de10a835b16351a4620583d48cb7413c9ee8cc722d62c2ca07817d21920d0c32d81ef23021e7c34893dd13ee38c465a516b8d224f745b3504f8f761a44b3a93dd16ce0bdca07817d22bd2a8e3bf88df11c2191c3e281ef06860c92348d1810d212a861a4879f0f8d268e37e84c30e6d1a464d193dd193e4f743488bc293cf545c1dc469185de2a844f3878922861ba437b928322aa2634a90830327ba2bfc6618c570b7e32ac26185cb074e09c410c80a7888607e43c385a3227a0e1c17f815b02f2162c1dd88fd11f60d0c1b3898711ae224c094914127ca11cc18884210d22029c00c8f9e95434f7465a49e7a7ba32d44f393dd198d279e4f3871d27ba16bc6558aa125462f0c62b8cc30e061e7c1a4868d2dba38c4261895503de23d4bcf91e89543099cb6782e5283205fc8b549e7a7ba32d44f381f915264f7466383490f3e4cd43b188092a652a4e9ee8bc293cf4f7457f49c988861694c4049a3a7ba2724181817126f616e48ab92b7306a505c038806f00da268c1c18a9315422a8c4f386c906d207e43468349209d54ce7188cc287d31dac17e82ff07d234d24e4d3dd02e24deca0789c8aa5f5ccc4b9535f81064d7aa95cecf2066119c81b4b4384a6096419442dd89c20b740608db90e8d1fee37e84c30ff50b4e06082d330fd2abe55783911685549633f821d1291547634f97faaa1b1c4cc0282e50e8607346bc83b8a86b50d465841038b3e040c08d550181ea633aa7dc0f32b3d4ee601980d1244d4e6e3cc85c910254d3e1c494b50eea0bfc9dc4d5f871e357a949c5b9269d1b5e221872525264e6c4b946d38dae1b4cc065493ac2e119ca4954f38c6e1e2c3bc532b901a172499553f78b92203440b881911fe4fda9f9c7192d41016e121805aa7e3054cb0c505d82fe453a63bc26d074e0af2406c5c912ea203440b4c3b8f5e1a8448ec78b0fb520362e489752fd6247440687a5177924764ba89670b92169c9f9480d923a4fc440689750b9253ca48ecc3b27e220345f385c912ea49bc48e8c0704da0e9c16d938f057258145c6832d1a265bac59093e503f219fc82e93d70b4a31daa79c81712321e8ca794c3b8b9225d44588c3aa7e320342e4897528064fc4a7d8beaa7e317244ba940312ce169c9f8480d8e1e2f9c40653fd8f121a9c94a952b2ef249443ec843702b228fa5f3cbe727fa17244ba97eb131a5484a80950caa2f1e2492887dd13de0eea772cee50506417aa86d18115f230246579335271e0e9c17e8b61043207e44ad905eaa034ff42e489752fd62f9ca90898d11622be412e895105e62ef29fec5c912ea5c0c40b4be78b9225d4a018be70b46259c9f8c817103224643a586cb0ffa2faa5f3c5a30b9225d4bf5896727e253ec9fe881710321d2c36587fd29e62f9a9fec5c912ea4ff2a7dc5c912ea24629f8c5c912ea24642e489751032168c4ba89670b921b2ca7d93f1102d53ee2e4897524de2f8aa79c96b179149be39396c087d30fa493797a30a8153a6221979d0b52547238dc44b0e36170424b4099813202eaa70c4b508725312a6bc43909e14f26274826705ee4f2438c82112e75535630397a10e5d52e63f594e8a95702e4ba69332889b11341ea549b83a207349e854158df65054b5c446f806600e4237545b8e0e516a831d06d20c619a482252858d62304a775cec51dde145c77551c38e024a148e1547d85fe480a902c5d9024a48148bd547983aa4dca975d88d096d4a460809728a40f1e2c2b287b10fb21f7435b86b906ce481c0299291232d481e3d88565240d4a4694892ea9aaf1c342f084dd0fca4a5c3598d5729f6496a8bdc5d922f5516e0198039088616a423a54498fae0f02a1cc35f30dd11be261846ea50b4a1401b80390f061922a17ca0f1c9950b6ace830d10ea50464289190958f08d419a83092965005e00b8ac6a3cb005c8f2540d802e59ea54fc017153d349e00b8d26a7a3005cc36445b802e116a9e5c0172c894f0e00b9524a773005c9e1440d802e10329ccc01730ad1b0600b86c0a6f7005cc21536d802e5bf29aec0172ec1454e00b9152a68f005cb9544e3802e138a9a2c0172de9166e00b859aa683005cb7b4eb1802e3ac299dc0172dd949c600b9270a647005cb5f531b802e5a1292fc01724bd4bee00b95eca5cf005c9915125802e449289ac017226945e600b9178a5af005ca9a52c5802e5b1295ec0172771281600b8a04a537005c95e5291802e4b9a53ac01714e9274e00b89d293af005c4eb42e3802e0b8a4c1c017130522a600b88a8937b005c4de4961802e25828adc01722b5496e00b925aa407005c90151eb802e47aa8f0c01723c1465e00b91968063005c0184087802e)))) (q (q (ReplayFast.packedGroup 6 0x100c2e2815b155219fc3ec87ad16071ec42f74aa98f1245542d18aa90886162c47e898711fe028c05391811606203465093e516b92c0e3c491550b462aa4221858b1202491447e89870146029c8c0865b16064f94a758c0496072ccc49e8b3e9553028c0538789250627963228b4e927b0974c1f440d8146029c3c49283131a191455444038f124b045d7840d02b626348c0919301462fd4053878922861b9c8aa85a3250654844c6840329c21f643d887af13ca2bc449e8bfd26562c0a201c789230254844c6840315e22fec5fec4f515dd2fee4c680a70f1245542d1932b15e5100e3d8840f08064bc25fcc5d316052f7e26f84d9010d2dae373804d00a612f25b4cb6b0b9217345b44baf814e10348c080a3131a0d9410d878922aa05fc5d791932a4216fc9778bdf17ee2b945ec4b6b96e2174c5b54bf7814646044c68bf58cb612e25f9cb7d16f2171c5b74bdf8f62150c4c487d9081e4b925ecc5d719952ebe5c883af1dca43125c8cee1172209f41418eda97232e447694bab871a31624c2d495222510363c491430dce46048aa95210fba1f843d687b10f5e16fc0bc83c1249e10bc21c966283b75b642c58b5a81470d7c3c491430dd21b9c8c091552a4216fc82a81db064a539419182f9275a4bdc928817d0232060c0c38573078261ac12b924f277e10348cb80df0145076e1af905522ba1e248aa85bf2302450c4c687bb23322eac193817d0232060c4fb81db175e49443f087ad0f625aac2b989850bde2f647cb901710f640925ecd009032a3f525d7d181131a1e248aa835f17560c9c0c189f7005e0f04127919920aa45748a186e32a421fbc5d794c30876142c29493be975f0d7c3c49155131a46045d5832703060f0408c89f7004245e4017915d0b7e450c37393af27664ef4b109662975b0bccc124bab8ed60be498f925097371eac97c4b31874a2ae256fc2831017190c57a47159fd23ffc396900a8cd7416427840a7873a1e248a186e9230245544c680a70e2a0d7c1dc83bb049e060c10a81e7064d12e65b38aff1106303a053cadf073a1e248aa880b2286483c37b86e92a4226345cd8bab175a19ac59883a509721d7455f8b3309864cd417680a69663196cb888c0e8cd72ef41d2839f0cb630fa25cc78922aa0e7440592830cd62eb48a186e30fde12e41b395ef074a1d74598920d03f205e47cf819f20252eb68c0839d241e2eb41d28bba975b196c61b839f17bd2eae1ce920f22ba2eac1d28bb69757196c5e9839f184d2e6e1ce878922aa16fc9078ad30cb60e945dc4ad395a62e161d2875c95bf12e41b3878922aa450c37187ef2bde2b7a569cad317b12b7e0dc81a715be05e47cd4ae58ba2173c2e58cd295bf06cc0dc8f8695a70e7c61749858b8a26124c4c7b11311279e2fe85fb221d2626bdc87d889731e248a1839d10d645748aa85bf241e1ba437386e3250654843f783b907760b5c16c81cd02f2060c0c295ef010e279c3b587690f62043c25c82af03da26241379663080200c24c4d1e529ae1f8225cd15d0f12450c1ce920f22aa16fc43589e70f6217bc1dc82d705b20eec0e680870dce26243f08439097126268ae878922860e7490791550b7e21ac4f387b10bde0ee416b82d90776073404389858dce60ba435c6e91a2d202e1af8e9507751d6601c803700663b4238ad54304360b5c15c466b931a1c54564866b074a196a38ac98d157a0e84a0b4645931a1d644b791470c8a53ac55e8ae10f1245542d1914729d647c44c685b927262b7a322c64505da0bbc99a8b9a8cd7263455e46458eb225c44c6866b15c22b2432d87e923022af457a87a50f0e2b4c5d584f30cb6263455e87a50f12450c37b86e3230254845738af50e4a25c444d897311ea261c3f787790e2a0d0c19e881b043a191433c8ae50d020e9c877464595ea261457389890cfe51a432287310e5e0f1c11a80d90992202c09c930c9017439c1be83b12006065481c47158f12450c37b91550b462634a908ae70cb61c944ba882f12e623d43ee92510a9a19fc39882c30ba22e12335c71506062634335880b180d19ae181898d10161d644b9898710d619ac8c08bf897571dac99a486baa42314238ac71510d52cf610e881a8e2b1ebc3c487150d425aea435c303131a21ac5fc880b874e202a435c7af0eb225c444d8973130e0c0c4c681f927ca19fc928834306ca19e410d821d17ee206c5cd83a720c1206e3d2833a8eb30c0ca90898d2a2e206c32d8bab0f5e2eb45d78bfd17f62fe440e97b324aa18bc3c385c517ea2fcc3f584f5167a2e6c3d5875910d6293e2a68987149e4f925d7c98d06062eb43d7878905e20e34a759173175e46246384bab90362fdc1788baa97ef196c8c48bfc9757206ca8b95210f120e34a75917317ee31e463987ad0dfe4b545d58c6897ef206ca908bf7231231f25fbd51710364624a9a868130152eae3c495329037545ca90898d10360bc41c694eb22e62eac63286ff17ee47f46314bf786061e243d792d5175a31825d5d4eb22e60e3417883032a4226343c4915d175631742e4926f196e1ebc5d68c6b175f1c1496a4bad8f5e473a5d5c38d0e4a60cc5d5481ba2ba206ca908bad0f4a2eae5d78bab0b925faa5d6d52123a6314240dd52118ca2fdc3928bad0f4a206c9bd85d718b54dee50a937aaa6b460463855338e2a) (q (ReplayFast.packedGroup 6 0x6a479452f99ffe40dc0ca8fcaa18b0f040ab90c49f2704ec7c952f7827a52bc1ac52f18d8e611c04352d795ca463419552d5847627a2968c281015d4a360289206901709fc4054eb3819603447595251804a02ea927c0f3024d48d67eb819d1e85481e98d803103c60caa7c9c13f02663e4a7a3c13502863d1a7b6c42708363db2902d5f72ca53ebe0ca8faea3fb18f437187751a560ca2683c04b1a0d287609d8a1ca3cb038463851e3884e56528e7c0e709e135be4268d6ea2ff14ec0975165a0aa04a28aec13d296204528aac7112a7d2fce3c5916496d32da45f951338a2e298a862c1d1010d413e2d38ba4a09b1194aeb50258fe21fcc2f75017883a0f14a494f698dc61bac24d431982c20c643bc4f5d85265cf2780d075046a423277dc309061a4132774d47101753b9637a859723c53b86a4183e08a6f14dca264ed58282632a769d3cb26313b4611e96369d7b184c244935e9d2b1e8c9024e0185fe46d26ddd39716c136e62e493c527350d361a6833d02721f1a68bc3a7266a482c138947c9a133e047ed819d1e1933ae67581af033206ac77d4ceb94ae065c0ca8f0095b72a6c56d819503363c1254dcceb15b62a6a675cf091efa06dc7ef4ce793ea0024008949299b704f441c4cd383064552665cccb19a63bc42328ee899a7119c23490fa999743e4776846b222131f61ea931a8007107400149ad935a31ce76a928c98e310c42784c65809a50f404a91eb07aa00c2631c39104ba1c24bae837098c3172c2d284431c01258682784ed09de25846bd82e9077d31762b28a208dbb1bf447a88d708da1b743974c5b8f5e4ff262cc1631b7530be0aa80eb1af12ff627a85d50b112fee1318bf98c6e1c6437a481584ba20525fbc5a52c992fd612e83912a112f9e9aa8c1325a244cc21a835d05c52f6602691e4975f10c4a474bab83ca084a5cdc6ef096d027e04e809f05792c6e01a95849613194cb4195e6802721b446480129607038402681591af10a360f18051086a194c8cc828d23d657ca580c1570ae52b6e0cb8ada95cb07ac11749cd902226344e64a33898653524f2c2f105e62cea4e6cbf9161126364c685c90b9a2c024c6cb130b8e2c1a458c7a50f421e8c5e248838c0a3ffa385c4230ac119ae3028f708c8b037c043440d95ca2f6466d85d519d5100e81390bd0c0a42ea145c65329ed029e2f0920681470144126808680e74574051918100e6029c8c48cf2814f19ac053840d2302028c0398645183e53ac92289772a4233bc8bf905319cd01ce33580a3081a100c03980a70f12450c37b918105164834600428b83f20e3412e94eb139a22bc3d687af130e22148a0828b08c6220c3858c968cd7028c4c68af08147028c322c0732419028e8c080a3180a1914053840d29d622c447f80a313ca100c221878922aa168c8c085bf0cd648d4684466b8886464c2e281630b15028e4f28645081a028c053878922861bdc8c0898d14660bc433587ad097128ce20687870c5e279420180a3230226345198bf5173a4b5c5cd8a4fa4aa2ffa519c789160645524f2c64508061034053878922aa168ca9089e5149e30245198b038b7e300a527c64513ca46046024a338b92130cbf58aa9149e25ca4f2c0a7081a53ac457825d08061e248a186f7230254844f292c108861fac6508ca50e4a510a4f2d4eb248a25dc45888ff05e21724c4497eb26de32bc3d8866a8c8b029c20186450bae2634a9084430f12450c37b91550b462afc2df87a513ca161c57c8af317fa486426187b112e62aa447a854d265e1d524f2c8ff17ce2bca322c98d23122bfa206c0a3131a2aac0518b5b00e64834051952116c21034051878925822d72206c0a3167e100c22187eb0146029c8c0825d081a1c942e48b5f2fd6510c4b9440d814646245b344038146029c3c4928322fe27920edc21b29ee0d943f040738f124b0420680a316ba01cc206815b0146029c3c491550b464a0c20185c9101a23fc0ed4073881a01cc2a680a3014e1e248a186e322aa168c94195210fde2dc45a88b7509861914554865b14662de2554d16f2fd5191620680a316e217148c985d116f110363c49155081a19142e291930b7e5dc45fb4645931a10343c491550b7e029c941864515e6056c2d195211926110c2c5890111fe49144ba94eb194a2ee460185750cb5103620180a30f1246048aa898d02f21744206821b06ca2c6a4e6c2f10cd70e344e6440d881a436c3c49155081a01cc0be918125065e8c4c6817f2a4241ac183830d1eba3af47b4946915be3dda206c40310221e2494185f1230201ccbd191430dce1b8ca9087ef081a17bc3d885690a5a459c8d9946306fa0bf40b6866b006201346dc440d880620442f88b030f1217c4201881100e6450c37187ef28c610348d985ee881b028c0b980270601100e051878922861b8c3f7865b14662fda039d17f080626343c49283014e46042068aa90c8a2bc464a8c93175601cc6004a338f5a4954a3181730052009c51940738b8a029c3c491430dee4554a90865b27ba17bc4ad87b109865fac3ec89730cfe01ca554c0a316b510368bf84030b8a056c051898d15522aac3c491550b461034221858b11fe26348c08af5014e1e1c5d7880d15e52ebe3c491550b461034221858b131a196c5fb925517fa2afc5778acb0f565d42554d17f0f12) (ReplayFast.packedGroup 6 0x3162768c13d1da127964f291e89223169c4884bad873e2eb282ed05d2295316e3878c5aaabb10546b55505aa0a5572927c133249d3d1e09d8f469613094c58441fd846607f2b5fc6b92d7d459e2299166947f10dc51f550b8dfa542a6b9c0cf1ae51e362e5878c80b7036402d485d8f0a21729aec72330e54d160b0935c9feb1fcc9a24fbba23e401c0d990ea9e7b42547f481b3214d3c6e88f903d0336401a781cf3f207a065c8034e659f763fd40d690e89b9f3c6c7818f3c9b87373c0cd81a71b85373e73281991b9d5c36603868118695c2e80c8fa7033a3c92781c1a1034a3c0aaf6d5ed21c55bf67398ea09687021c98d8b42adef40d4aee9032adeb5b9c6bd4fc580963f12b76c6ef09795ba63c586b90fb55b9e6e38a36adb31df49c056cd9bea36cc0ce8d74a8ff329c66b8caaa1ff368c84c50f9a1fe43e484c4e1d9ef251847ea4c6d817239ca3e5c43b0f9615da58cc0d31c392736889947f214d24264848646931b27344c68b1898d331a463656c9a3a6476c01f56c78c7618e43759746ad8b1ba415c4f3d9e7a40ec0ce8fd0ad8305c42f75661849e3e5222bc4572cc15afe10693f2a55700d495541eb80a619e420581eaaacf1c9445894cba9961cca7eec6f90dfe2bd27cac1d904353e0e7ca9567033606847c14f959fba3e540d6903aac8b31d47f08f9b035a40fa63ad645032a066c7ea4c6d98ea31b2b55c17b282d5a5e1af83c0ad1300b41f75685935a5642b41c1a503423c1ab3dc2070cbd57feaff92b8aceb07542a456579f3640fc0db8f1eacab0344069909c9d6708f411b9044923b5cc4a32891c8e6b3acc39a5653827605047af56459f0e06848045641886e1282956d2ad205958f698d832aac6f16f42a45235a46a41027d0cfab033e425273ac11324ee3e8420a8e74ac4b05642b956218192033c75b56198b2a5c6ab05d56103254ff69fe9036ac070ec43ed55ff8bca57fab00d0271f360cd480c50f98e5a43e2affd1890a91365e099813d1f6510462088d969d67035475955fbaa7e0eeaafac71f054157ce09a81411f6557c67eb8fab0e5a3f2aaf6c72d21dd575e19c8335216d56ee7e08fa706623ecaadac5b53096494408d55b186be0c92ad6c7db02020c7aaced595143e16945395595942a29fc2d48a689c0b38148034a4381ca290aac6d1950e2a065497c92570e5a3f5aac5c25126494c5e98b8fe11f3606ac81855879dba3bd43968eeca62f4c5c7fc819f1f0d4c5e0cc9316ab07560c7ac558589625762ac1cf7b0e5a3dc2ac0c1971e6155d688890a30e5a4482a0bd575282d55ee21b84f0aaeb55d4788819d1f0d55d60cb81951e0d55c606f8a42a4af495c7f455698d5e021a8cad195203d559e80281951fa12b1e0798ac6a6a7115422585c293b3025c05d44518dd22762014c4a1005211449a94c7d9a4e165c63e55618b22170a572c497030e3da2194d18d15ca0ca27e2c0471f89125e37186eb092d557e37186eb093d076619381d90645043e3ba8773021d556698d8326978b1e743cf879b1789554e19383230eea0a4263ec16f0b2a31f43bc4de58c7237b46ed8de51b32375c9ca851b066a2f12aa5c085010215da1e8c43307a25aa2a9fc15906d152460429490aa6f095c3225505aaae62d28dec14123790a8e37186ed05454dc614782970de94a2e37186ed05414406373937098d31a343438c6896ab5b24c144b538df21dfca82950e96a357e4afb817285332d545a885a716a50a4614c829096532ca41c78ad69a4b57140c643418df61bfc1a04d199a32349468950f7980e3064bc78c349bf704ec6fd4ecb804e54fa16fc2df076d3aee01a803900663aea764d61f28be54da719c24b15c9246e7648e328d1f1a3c48d9101082a43da764c0d51d9138ce76480d901a23b2a713c0292e8537e60cf8fd09a23044c14d8d3f1c4e38cc56f8df89a1310b4945491b882e246a347c68f0d2e1a246884a579a12295aa9fc02b02e547863749784821f043c8f055358c765d9277cc1a51df107ae0f580309f4300e406b953499d7011c7d04a5794ae33ac78481b51ef94c360ca819f03423fda164c0d5059135a60228d68801b00e441b884108d657d4006930c8143028401855378c7a1de2a9ac41d24ed54ce13e8af4a5ef08f418592f6aa2f0c2497b4d69a88635a27d0c04b00923e82a84c4b3213553de8af876b275953867938fe903523eaaa6ad01f1e4e06747d55257a03e06547d549e7a4ae3cc4818819d1f8126164f38984a9871ba413582631a5552c609e813f217952be06980c71e71525601a9582a92709148f14d059a0a329a7dcc0d71f71523e71b8e350ef138e67768e391e71022ead080a901163cca322c04d0c8951f6afb80baa8d3212ca21c849017d34266758d090346067c77c501b84160d6c1914355866a0d52789c24f04aa0c8a76cc16106c21f7a764cec9019e035c76c4ec99d92034c80d47358e6a3c4c0638ec88027106c00954179fc23c7c0d48f9aa7fb3ce40ce8fcaa40b013406d80869f73032479c4eb5a1d6180c8714d058d0e341239bc43124091cd606780c91d69074e3d58fb8839f073c0e980868d971cdc3658734a7bb180c84e520581ce48124cec6fb0dfe26721f3c3e709e14f1602684b1096631f29dec3352b9d4dee06080eea6df04dc7a4532b84824bda98ccfb31fde))) (q (ReplayFast.packedGroup 6 0x4aca3f820706be05ac9a2933a840f165c22a85990ec204aca3f859b04ca1424103915b27e62484ba2450984ca11542cc85090ed21d843f995cb2cf230b43ec836506ce064c05a94a1232e12d2ae5c0b92df6572c0c9567b85b65a5a455d1af11553e760ad812b1f3a46be65585d91909165e8d78596a73f0e8c9cf45978256554c2cb54e78efe1a343929819286e25cc1a188f529ce0edaaa9c07328fd4efe3c280788b2f165c8d7d2e70bdd456e38c967a9f2f31b40c745978b2e17bcae18509025651fc0c68c2d8ed259e49d6836702352dee21c91ce91631df4b6f4597ad82165c2e2812b11612c5e24286f49163056c45545978b2e0b4445883c095a30494af845978bde5b040ad85c50256165c455cca918062bcc1c888aa95632ac458b839315a12ac65bd8b4507222ac258bcb17071a30b22cbc5970fe605ecb60812b1f2e554c1af947e9f2f04acb60815b0b8a3e5c455cca9180622ac6554f9782563e5a808cca918060e445794f97ad823e5a7cecca9180632ac4558f979952300c1c78b5c9e430a4cb304ed989f2326a6ddd1191fa6145c8844cdf9fbe06ac7cb4c3f8e7a0b94bd94c3189b613848d74bf9a2be4b0c3b58ed895ab3c847ce819d202123e6afe8dce9163064c07f8bf8825704ac2f7979e8b3b135c2688d7a87df10c424f407580ea5faa095c12b2f4109ae458881283db2b541c98b4883bf1e145b34091af0a30fc1cf8bbc811f02440478906825704ac0ef9163031a063c28480b703da054408d835b09a2021a0f6c18f091a113c3f98cdf0781077e095915b0fe65f9407681df04aa13448d7859d0325077ebcf88f903265f9407682c30256113c25f92e722b6171425484d103be00bc6dd826b07760e7494d808107de5bec24f92530dd20ab40f684b9277e19ecbbf8c3084d7113c3f9871704d61bd26ddc2f902320c94127808683bf04acbf2844f0fe6077c2428cdfa81e0eea618ccdf12e22384c068cb7197e2ef4bc78dbb138a30c22ced5490b3960367ee9566afcb04ac26b84d111f2064c0b59839078123e6095915b2a921fcc2cec1df04d651c2095c45502561674256818d2bfa505a095d15b26be05ac47c979f095a04ac4f35785874a2ef20efc4550b3644d42ca81de97f3064ca4e829a91f32fe447c50f78ba2173c64848f9af3e23e4903819322b605ac87b816126be04ac3f984a92f0a0ab48bc83af175e19ec3f087b918f95e161e09697293a26b4a4397b4a927637466453cf828a524a903c0e713b143de9af980d02363cae8e7819291f323e45fcc4ad2f3d23e60b7816b22b611543f982d104c61bd415d86f711f25e7c2ca93731e56064c903983f239d23e616882630576087422a87f317f24f3c1ce935f02d604ac97397e52a92473c21584bd0b8a16541ea9135045a23e45ee90f731ba619287bd83319bf22c440b4bdd8f061e145af48f9873a3324458881712e625c4493889b30ca5e1447c90f717ba4dfc66f583392de60cc41694cd256a2fc247cd78511f232eabf2c2d104c60a6c5fc97e4accb09b41d39664b07f10c421583d4a2b75e8426a915ab06f0e441c98b3ea2b75e84c1b818f01ce1fcc22a859f0a12456c04c873d307e0f028adc4550e26456ac29c4db09c235ecc7087e0b06f60dcbd0584387460e945d25837b06e05acc31983f89b613844e9983982a246bc1ad811a81df02d407758378fe61154b70583392de20b495a8b4e98731df461c58298dd20aeaa67c799299e1f12c12d7651ce560567508e970c0237ca2c7c725302a163ac0bc725302d603603f80832ff7046c4e957b99922154466357a1af42623abcfd79f2f715f768a3882d18c550861b19420af93099401857b9a07a44642fd911eaf43621c81c85ff206d48563f99214af3f5e7cbd057b381ce0262bd0d03f0c02446abcfc5f30bee40e2bc7c0fb19855e2e3738746af0b33042d58c50a86350c4a71577b82260f5c7068e232b5e4c14ae05043848608ec11a90429a8f044c23584651a8d5dde64d85a518a55dc637198d10e815d9608983d70172557a8a4c5d1074653ac8a494029fb33f44bbd90049dd3039c7744fd79f923f5c3348fa69eff442c8918669211102867658e27020a0282785cf7f1e1606747ec4745887610dc3a250f1882e10748784edb81aa033c76d576182a65eeabafc43b086e1d22b20c4332c815d760898421082a39f29c5c7990f024b8c1a4938aae9b1e045b2574b8b22363aba3c5b71a4d59ce2f4919290074914b394801809a014c25d46cf90061b3c40057438f0a2d72b9dd1d5245550861b080869a7b259469e9420ae6f59645414881889657644405571809a55c2b99c40900615cbe1998f5eae570ab433e5723b1225c8c81b85f722255c8e2fa8603207d487637d921ca81f0aa437a4f1983623c6277ccef91f0f3e1c0d581af1e0d3e1e78881b51f0d3be67988fc103523fe26f7c6e50dde126a6f0c40f1b99370e90184b495b7452c2e14a9b95b62a6ca0781a11df136de6e18def1b6e06cc6f05683a8da3c5e78b8ea0acaf5a0cb2b571b9d8e3b140d58ee6ada33d9c7a581ab1e915a0eb4196d09207447c481903cad9706ac80351f3a1d63f4c0da8f3e9e2f349c73947718eea1dc2001c0d30005288e0598a229acb5b2c6b24eff9dfe3c5a7fac5b31fe947a68f9936695b7056c56d4c598742) (q (ReplayFast.packedGroup 6 0x38b44cc8d7e9b33635c6cc4ddb9bb656e46f44d67809601146b34e838226107420f8e82ab37566cad4585f8f76044c7478e851b1a339c6a5585782263a5c20f87bb02263a5c7458d9319ce3542c1ccc0915f225b464c583384a66282c06cdd51bba34e456f8df09bb705140a18dda9b3337a409c8d989c3701240238d9c9c07386c1198e029bef08ec11a8df69c7701c403584f095db38ec6534579aebe15e2564c5490255298e3348a62957b2b2455e8aecae0b4c14c618af4a5bb1b8c96e8742adff01c40379432a5bb63bc3a3464f8c9e4b72a60cee720c209fc84a5497a2522462a41d4c12906525a8e6d0e30c0a439a8cfd5bb06665bfa802c13702823e6a7c5c46118193c563f9919e9e03401478045978b2e068c0cc8f109e170a6c88091cd042d3bf67858efd1e2a06a47c54efd832e065477e4f939f265c1467d48839106400aaebd07b2bae3f02c02d0d921ae17fc86957e5810602141b457c5a7fe329273bc415083e39da338c6710d7d5ecea48953eaf5b0ad4c3d5619ac32443abc8c23b25b1341e11c8d06af0b0964364808306d14dbe6cb936eae8b08f4122906c9ed700d401c8f6aae0b42dcb7fc33920e95b06a7195af17055ae6b1090011d9d592e2158920ac331cb488e4f93826e3e4aab4c6e90e8d536eb4f8746a09717e485050158c4e5e7ca3f500f848a08fc8254be18f321e945f04f478eee151a6aecf471ab9403680690150466403a815c031140a5f122a2c75b0ec215125f0c7a117c13fde0898d8d1b9655bc7474203a9b600c4101964a9f270ccc67d4f45860e209a6aecf93205604e47a246739fee19cc6ae4f4d827a05047a650838d5a5cb2837d06f213e08d4841506f8472090c8374f5b8ad615a404346ad8d5a55a27a8cca716fa2cdc07d8b449df73bec7a883071eb557a6ad395e8abdb108c4db55e984ce1c7488086f4aba710acb43516b8b9a45acb5c55cba2de48aaa73c267300a44dc0bb9704a97f1a1c3fd4aa18f022a82a54c7990efa0472a50d25b07714bf63c586b725f9242637c89088b1f13d42c7542182b653a2a02c77d3081476e64d80fb176d2ba68ed9818957b2ba407d8abc96a71a345a9538582c24e12202c4050d5a5e02115c22b0d5e5cb29f9c77d0f854e16a1087dca6e30b8cb4b5357829652fa953c77d18152e5e59c80fb172d11862308cc4976b2ed464651af8422622a8b6c7831809456e9ae8c06a22f1dac3ee510591fe259c9fd50e9a2da49ba596c7851659145686b8fb70a2a436a872c2f12401435616d9604a1a349144b48b8aa19b47bc25e50b182c20c9c3b587daa15f1cb4886503b8ec21da43ed4cdfabda4252182ccdf060a40ba7bec9151fb606e47be502b9e8e3e4c7a65011806a4d5c8c55005846e09048395001ac42031c78f4e9b806609041408e9a99b709040658cda9fef10bcae980a29ed3044c1eb8f68821b0434b0c4eb9806a00cc75c4ff18482090c8584fd19f3a16ac7dacc8f0aa233127cec70b188d3e5e605855117fd3e3e5f885ab1819356e6da81af1ab53d8e5ac855116c53c3e8648e272ab124864908f0e9107220c7f04f2f97f6098ca544e9b81b23a6c26182ce930b0904a814921930a2482787c98520713b6676c90028d6b094c7ca46b38d6a1acc0434093811a024c75b4eff9dfe4022507d00921b63bcc8538f792216448c6be803301a204fc02584190486283a77fceff214d3b6685090d7217a3bbc76c8f729dff3bcc7bc90db1db2430241fc281107e35f276cd18b280a35f274dc0d9048227a266fc30519bd39967978ff703523ef26fcd0051fa206ac7324deda1ca3f340d59000985b30b45294ce9886a028a636d0d92dfe428a616c5ab1419288e4e78125144d2516210841522091f4e3e981992f211f4e7fb81a31e1d0c16182930d1f0a069c7c0473f81da1cfca6b47cd8fa61f343bc4921a07e17e481b4915835a06cc7c748f99eba0a4c01396ae8e17154462945979fc23c7c0d79030860b06640ca8fbc813303949b88098840f43b40cf8fd48257081c0958a9f060a1d7c3718807081a17bc72c8e9b304a300ca63839119510c160958207081a17bc74d8ded0c023a42103cd27025704ac8d78597241a04ac1038073194e165c32d87990fd24b9cb67930b02b6324c6528c852d6a328427a98190c5e1dfca73868d254e25c41be94371d1224544a2830516b9165e0959553040f081c2cb92e70819165e103920d040e165c385903b074e43a49c28df891570b6c01d470b840e1c2c0b487f5074e4cd43b58777063e0eea385c597025623e445590d520563d8c38590d1190a46e47da8eff0a2e12ac866470b8286035c2118a1d039657a44328867109a2acca30870b1f6a0d3cbd690ae91f34e3c10348ab840e4b9c455812b298e32a41c98b5c9157064c10392e718d9081e2cb820711565e2420648ab8b2e22ac81582071fe20634afe81951f6922ae103818d0b2e24842cb820711f204acbc488aa91f3081c2cb88f9031a2486afe8f8291f3165c10397891f2d14261729696840f081c206859721b604ac28490109157531c601839119b2343c6748c5917ad142610385970256389c7658f9d0a1202e438f93230326288c07f80308a131034739911711560d7c82a85092fdd22ae6538cab19523b649a18c848a1303fcb7188f8840f056c09588ab0b2e) (ReplayFast.packedGroup 6 0x18f431d8dd50ad6054c2e19741226a359a6eaca190ece1d7c68d87db001e10ec92d8c449b4f28643b3875f1a361f6c007843b188a15bc92d4d1b9432003c3b3875f02b21f5c12a8d1b2afa369c076967f147e4f2c6ea4dd98226617451b850d185a45f473c4dd582260f5c31b8639260a5cda6d3c35f0ebe1b8c8a18d1b1b4e375408983d7092e5d6478b4dd5801e1f5c68d957d0ebe056450c87670aca15b4ab895fd1a3a05ec2084da98c3a2b6a6d3cd1b001e1f5c6cdd57d030e34761518d769a370d7c371800f143209540ac811307ae1bac68d8d1d2a76125c21b8bd91a8328ac1d789e69a3b346c50c8da7268d346e50c8255001e056408983d70dd61bb43ba86e31a8254ec68d8437091657e4afb83af227a16dcbf64d1b801e286412a815902260f5c37586e32a764f2c3b39161075e346c68e97471eb6598a6bbc1130c6e39747578d5115be38326a0cda70dc61d7c0079143143209540ac8d41086e03b430e962528fa36a26a0cda714325104371875f001e450c3eb967f075e284c6e98d391a8236a4c2e8dd49a8321bc00787d702260f5c73580390c7218ec2f885652e82350473a8d9b026a4d9c6bb4dd38dda50f41604da785a22862685ce5d1b260c347064a1987820d7c0078da702260f5c50c8497086e557c0738d0b2eb235ea685c00f0fae28646858dd30dc6369c08983d7092e557c07384372b2e3764b12914f2de9376600787d72cfe384431c863b0be21594ba08d412eba375e6f98d9b1b2528661e086ed0dc6369c50c848b0542003c3eb8db49433369c08983d70eea28646eb8ae5064d375e50c8da71ed2003c3eb8dd7017235fa6ebc11307ae1dd4572832a94330f046d3811307ae2b94685800f0fae5d5cc748da71ed218dc2de80b3016e05fc6eb83651eb628645424dd7b0ba4d9c0874dd38dda1b8c14e811307ae18dc72b8e2f1d3a381c73695329b53170c6ea974b0311369e00787670dc61d7c6e98da70e861f6cabe8dd71b5210dc8e7829e9baf374c3b3875f1b4e1f6c0078113007218e431d85f10aca5d04bae8d412cfe38446f9886f24ee04d4afe8db09ba71b8c0078da9086e369c3a18dd31e56374c00787670ebe369c3ed81590dc636a437586ed0aca185c0c68193240e0a74866825117b1374e6d3800f0ece1d7c3ed8da9086e1b8c3a186ed0c3a473c6e94d3b84fa0a0469d4dd58c7a18ec2e19135031136a66d387670ebe1f6c37186ed1b52374e1508db59afe0a7a6d4c00f1b4e1d9c3af87db1b520d7c6854da98dc61bb414e943d2a09369ea24800e9b3b55f414f4d9b822600e4437813b24ed360630e86370c724f6cc504d6f827605046c04d6797d2352e0898df31d1638346c98dd31c9208f46b795d49a8f1eec3b387730eea1d7ca478d931c9256bc995429f8dda1b8c14f811307ae18dcb824a19822628647064d1d801e159430896c6801f003cc714be99ace0abc70c491fab6606548e08da70c0a36a2007c91f02a22fa400749f99baa3474c758af4801f247c00787670c6e18e43af87d913f209649728c31009e01342084ae180e60d7c558400f923e55f40a8800f02260f5c37186390c7a18ec57080ff2ea60c0caa28d47092e5534acb817b146e349c0188e7301123a147038d4b1cae387c2338d449a8f247c0be8ae09a730a8c089863730192b8608983d70dd61b8c6a3849b123e55f400795550546366c6f38dd51a723774233828315c1366e6a3891f2afa0a8c371875f22861bb43ba83892aaa3a0c0078113007221bc1af967f156238546c18dfd009208cc93b4d47923e003c08983d70dc6061c24b912d13eb565cb7e49999d3a1804749491f923e60546a38999001e064c31b87670ebe1f6431c89f925ca390409889f4923f247c6f9480b822618dc6a18dfd1016396a48fc6370ece1d7c3ec8639133227e497287291c8221bc6a3817f2b36044c01c86ed0dc618f4150931f1c6a0d9cb3f8e231bee48dc024956523de247c9694d47831a26640c48d471c8226e26a3c48b01ce1bb41af8d0b0dc60a74a1e80bb004a4bb42084ce790de37640688d389333003c08983d71d06266424b954d19ce27d4c2f8d47189527d60898a371a4e1eec371914d2b2e03c473989f51d1d339e4cc912d02260f5c24b800f0f763fdc0398e729333003c4cc807319ce55dcab0817f1ed1339e1af807302fe339cad58a37281a2ac24ccc00f0f761bb43ba899900e60d7c1c495551bd20b445584d998a7604b26bfc11307ae1b8c31e82511a5526666cc98e91d061eec3b3875f0fb2555412c91a32e3e4eb4b3f91971a1635044cc8d7e9b3321bc6f380d91bb12fa61af9752801f1d9c3af87dd001e1d9c31b86e30c721d7c3ec89f91c824a5c972491f9cee044a007c7670ebe1f745f4800f02fa18b2007cdd717d217c41af957d1d0618e431e91c1001e3664aa28e1b1b6a36f448f83af1b36067c0ca8dc09b37366c1198d9c9b6b044c01c883324ee27f46f38db52c7634e26ebcbe9030e18b26decdd50466375a69fce0d0466388a48fc1130072072c93b88651bee27f469f8e2b123e36f26c1cddd028639525f4c5f117d2615a673ce830f76044c72a8e531a86339c6c149f593ea36325f4c62d02fe1eec2f8811317d23a5a6f4c1131caa360cab78dbe9aff566c3dd81130072489c93b88f124fe37a24ccc1131bee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x63341f38e41066e28ec72086e30ebe450c59195af319a12a4bae8be9001e05fc2458b7f095a2e0c112973d004a04bc2e1409b821e0f9c7208d9b0ece043c1d7881f07ce28ac72084a92eba2fa419b809b031216442f792ef2ac9026e72086370c7a508c0bf848b16d2089444a943d1426026c6f943e7821e003c3ba86e307ce060c1da8b23064e56bc508874117063aba1f3c6e30ebe450c54f810f066e044c1eb8aeb07ce26040c3817d15ca2334a2098bf0232415417185c313ae003c08983d70bce12cc2a4843c919b044c1eb8337021e2a7c575898115ca05f40c383e7001e233456d8548919b0a8c69c8775064a247c72d900f1199247e48f8ab093030f9c59198cd13012dfe72d8df11c8e382c6c88dd110de35bc11e901087cf003c3ba86370c7263c435f98ed2aaa1ca4b8b8895085e2dfcc5f8be9030e0c9455883e696ff1dd459183272b5e2d72575ca9f021e0cdc5758d9b075e1b8c3a08b69276a62fa5b4ceaf001e044c1eb87750c6e18e4982832b1a162dfa575c00f0ece63c4aaa83af103e51fa1f3cddd10de0f9a4c0c00f0dc6260251dd5ab1aed28ae076843724bd27e60ac8bd8821f043c0c189f90781286625689d693f3043c0c38a171b391d16c7798e0853f1bb4371829d02260f5c31b89f8821f286400786e3021e0a7c3a2963291a304f4808429f8dda1b8c0c282a1001e18dc31c86bf053e10463ba86370c7a234410c410f8782068c50c8337001e10446bf928b016205fcbb6810e88231b8c376829d1aee1b8c3a184112eae10dca464411801e32fc3ba832b0c6e18e465b8d0b15d63aba0d1c337001e286421d937d286504be208905d025d026eacd8113007221bc41981a3109a361404d8dc094331b8c3f286e30ebe450c19b800f0eea18dc31c86bf0e8e4b74c4b832704a656bc50b84d5001e2d742e197ff1ec63a5a50bc00f0c7218dc35f92dd0dc663843a341a39ab606640d18d588fcb1d0c4e14337866e133e2678e410dc61f944e144cf8dc64a5c4e14337942e3da419b800f022618dc3718639143263c43a08eaf1d163544ab68467099d286650b83370c3e003c37686370dc618e4a4c86bf054236d41e04a17830e0cdc371800f0eea18dc31e8a17284663c419587412d820cdc50b861f075e16f49da967f1ba5285e19b86e30c22187c2f8800f02260f5c31b86390c7a526435f8e6b078216f40bf8a17287a55146d695791bad285e058810f2a9e55fa19bc1d5066d0f9e741811307ae393c6c183e6919b34e408983d70c6e393c6c18c45142e286219bc8cd066e28444f8c6e313e1284600786370c720b6c35f49f18e82270e007838929c50cde19b86ed0dc60a846da89c1801e18dc37186390e8e1afa4c0c7412d810e2600786370c7255ac1c448cd8b7a061c0bf88cc91a335fc19348cd8c6e18f4466942305a250f446883bb055a55e46a548d18be250f431b863d2846566c741967f2af2044c01c8df31a7e21bc93b48cd8c56003c37686370dc618e43a383370d7e2334a1e967f0575233608983d70dda1b8c05880b5053a043c1288a2b087a14eca8c44cf98d231aa1f3c3e71b7a072c43488cd099e380a1f3c1130072019c93b88d1099e379a1c4c00f0c6e18e47374337801e18dc37186390e8e1afcbab9563197d01a6aca959d1c1e16ac508400f8712003c1f38175225a0cdc51d80690c461b8cacb804f009a2e021f3c6eb066e044c1eb80690dc60e2403580711476003c311898107ce127cacb8053009e28dc6ec8c2d1196630472b8dab1b1a2134a7d8e42930328ec00780690c460e243719597066e01340278b8880d328ec034833687130cdc3b386ed0ebe0e244c087db1c8249ca4d5c391138526060078185071228ec69183b50dc60cdc03786ed0c6e18f415082151aed0e26371875f228628ec3768775001e05e41c48b69066e27c40c28f690306044c1eb8d43064e2c8cad595af135627044c083911c9d2e260bb912d17035b9c6e58dab035235b24fad54100a6013c5138a37185a5e1a4dccda5144d0cde19b89b9001e35340ab89f501d610dc04386230dc6565c08983d70ece1d7c51f87db1a2a094c1f381811a8d0cde00789f50ece1d7c6a68157147e26e400781830c7a1dd41938637030a56ac10c95af153e35340ab854d13ea18842d184bf0ece1b8c31c875f22861f6c68a8d8124aa0ee419b839d1cba2ac42e88aa917022e4c9128b889a9b638c4dcc00f13ea03ac4dc84371af526e6007815513ea03ac6bc89b89a37353472c49f59a36359c693811307ae125c37189f49acf003c51d87670ebe2da44f787db1a870ed40074b69801e06145b487670ebe1f6c21d86e30ebe450c0c28f690c3e170cbff8b0096d31bb437182a10fae35fc6bb4a3b8ece1d7c6a187dc931b2da44c6838d1475353608986371d4a353456f8e089a87003c1da800f0dda0ec4b3f82b89a3707540074c45822637f43218e5a9433044c72d8d431b7e10846b94017847a46f2007ca190ece1d7c68d87db1c82005c0078069809a541200bca190ece1d7c68d87db1c82003c21d8c451b4e01a400b811307ae125cb4140698eea0c9c192815324c5005e50c87670ebe346c3ed8e41188a1b8c8a1800f02260f5c3758d672a76126c00b8069029a02cc0bf810e9acf2864a208da70ece1d7c68d87db1c821b8c8a1800f0c72) (q (ReplayFast.packedGroup 6 0x3c9304a89801e475a543c00f24152a1600797b69507003ca424a65801e5b82531c00f234d28f600796809477003c84b4a2b801e2a1a50cc00f2bb1285e00794629427003cb2d4a11801e577a18ec00f06390c7e007831e93ef003cb2149f5801e54e24f8c00f2979275e00794b6938b003ca384101801e04024e1c00f23651bd600786f48ef3003c3bc49c18e4a6064c2249bf86b60d7475849b986b60d745ef499999322d6c9df8bb687fb0f141fe49898efa331a4c0c9d116b52586874927a919b1d2cc2047e58fca23324a9c455096925165e18cc7272e2d9a48fc3a52a6124568e58c7a91c71c1c1d28c3886ab1c4c1338354919b33942ea8d02912b33f45e680fb184120fe3be984112c623844b288f50df65adc471935d23da5dac0248235098e20fa437c5d7087920fe0a295ec902b175c90e480b846e46f2400d28d2df11f962eb98928fa72ef4bc78c088eeb08744714773a25248fa3b8c68d111d1d9e12192d88c7b0c1431e8f7d261a3e023afc7990f891d160d38f7c83771d143af81b3034e06ec784475f8e8a1f4c7ef81af1e391d163a2875f1e323f6a3afc19b034a3c323a2c7d3205d1bb63b191168b2f0e742cb458f8ba6163a375c8011b851b8e0eb89608dab60ec73846d386864dba31ec19b122918ee05290008c730bcc4df41a38106068a089c1370225043e2b4810e8c6f1c4c3b845458c3a4a022a0c1451e99133e20f8944892f1df4ba643d18ec20f4221ec5a923aa48643a584430ea2541c2c344118fe631f21f3c5bf2b690d363cf834c87135434b8b4337866e347a1aac7f5269d0cde36a86d283eb27dc10c41d3873e074a0f5c76b03d5068e0428ed2825f1c2440a4113846e0d52087c5451311026e11e9500801f003c087807100da07d42bd809b0dc61d7c403810f066e026c0fa812f02260f5c4fa96e72abe05dc896410f813651b40d1810f0136349c0fa811307ae455473941a387ce0e240d143e78136349c08781f5025e044c1eb929c8713026ca36810f0136349c0fa812f001e044c1eb87750c6e18f47399825092e557c98f98ef1cc256bc5ae82a396ca169c5ad429f81a220fa0fac1d5025f026c007811307ae18dc31c863d025e07d4037805100a65bfc14f8deb272a37c453b8a831bc60854ad38a970b565d9450d429f83ea0e240fa800f2dfe013c6d7804d033a35c20fac12f0136003c08983d70c6e1b8c31e81f5053e125c21b97652b1e0f9c9be857b054634ac0ac8df123fa378c73d8b5e87cf026c14f811307ae5d940fa8497086e1174097800f0dc618f41f3937d0af619fc695815923fa56bc8aa8b8287cf003c089937d0af60a8c0a68d911b5e06846d18ea52aae39f2151c00f31c907d604d812f001e18e431b81f5302a2bb20fac2a3013604bc08980390c6e1b8c31c8e9d1be23a4c4378999083e050c6508a351a4e324c58e8ca91ce660942d494c703ea26dc6ff85d50a1a39f44a98ea483eb18dc31e823103ea085470542a38136003c08983d70c6e18e435f9155053f026cb41812f85460a7c09780530dd6013430b84bc8713007c00e800f0c6e4d04525868314790cdeaa0800f2dfe014c028804f013618e474e8e1f1cf25e1c531429f866e0a8c14f89c30dc61d0c515843724b6054c5918b950e890cde00786390c6e1afc371829f31e24a5a151c9f1053e003cc7889c0853f026c267862c83470e24757410f9d42026e04d810f001e01b4038857b013604beaa0800f2dfe014c028804f0c723a5c6d89659226639fa087c09b00a6013c00787670ee6043cbf898311371043e007809b2dfe014c02780710c6e184430997712a82043c5138bed2d1a55b4544410faa82003cb7f8053009e18dc31c8a65150a2a544e28bec81371b8c3af91430136043c0c1812f066e003c14f92811c82003c15181a304aa30c2151c00f07ce50c214fc10f030e10420d1d56307ce329a097cb1d021e060c097810f01360cdc007811300720f5c3b387730dda1dd431b86e30c7a18ec3af8ce702fa0a84b8784112502285c0d1957d1a5608648cc8ddb04620c0c08b85c30062275c22e808909565d742a08e19106657f4151883713fa219c0558de5039617ec6a441a38dda1b8c1508637053e344468d880b1a762bd40d18af288231dd43af877301361d9c087817d2e1e0cdc7b485c28547044c01c8ea51c8a478c74841a3822656dc2fd9376825f061c087c6e30ebe450c0d1810f054604bc1da87e4825f0a8c0d1810f01360cdc3b387730eea1d7c7208f6902f204ba0d1c6ed0dc60a8c15081a308221b8c3a18b6885470614087c2a30136043c21e87e5087a044c01c8df31b263abc6a8886f0276108468e9441317e0c0c13a945717ca59fc71147e5964634723a2c113007237cc7578e232ef621bc6b7842110e22f9221ec00f0dd6390468098ec87cf3aa46f985fb1d2d0a8e3ba875f0ee6026c3b3817f2e1e0cdc151848b163a170a151c3370136043c1f386370c7a508c15186e30e810f9e31b863d28460a8c31b863d28462da2151c7750656003cc788e412aee342c5ae412fae1e170a087c09b066e1b8c08787e5001e18dc31c87450d7d043e3718747001e50c47548e8b0bfa37ca04dc10f07ce026c0c18185076a2c8c1518e411aed026e08783e7013604bc0c3817d1c823474a209055143104be04d810f1646) (ReplayFast.packedGroup 6 0x4cec0b092931952457cad88be7023207bc1058ca10f061334290c7b115c9133640885c5146e13346518405010e15cc0e8812a899b5ad493793bb12e613cc4c3859f0c8e05ec34081fb19490f1e17c82052b6251fa19bd18127c62bd2090cc470b7e312c2dc8c490b8e314c3ce870b0b464604626950f11d2255a003c073188e2ea462987a3000e3144a9488092d9e60d45a7877b0b46312417784f5066d001e00385510242312c2df8b0b30962d3cb6d8adc8243048462540078f46001c0908c4b0b9a48644b888e7189a4adc8d58c48824316fc9858c4c800f1c943d18e3f0df21a345a9839b2a1e17344aa894d11ea23743aa8731083a036411d84cd11b6230c00383dd02420f1c1e285208c270eac30949238ba20e8c1c780771abe25744b7913e8f1b169c3c6489d8e125f6a2e9d75f21890cde2e983368a23249c4aa8929113a248c3c083490d9a14444a1464f8e1e0b6c1d592b9250e12b432746e18c5e1a3437048e991fe20bc474955b27aa182a680c68d29d933d62b4856b2941317617c8c5c999b0ed44f34cb78e124a9263cc1610f620d7c9d687db0ad64f42134c2692f9111e624284790de92a0626e8945150228842b1856724b52a06921894493331df4a8d42bbaad20aea4a2c3bf01de2514aa5938f074e57ea4b6c24b057125161df861d0c2203bc2d996372a964d9cb22965702fa05fc7658e27013a22acba781592c3a0da429c963d096a1b9c9c38d2a91570eec15883c08e831d24b0e83c08adf06844e640ef8e82114c077856f0ada4a6c01d40efa4d616cc3a084530ade15b42b2861d0c22168c07788ab128a327c65b85d51921258696d91aa928b4d9c2d196572c8a056c0be96e3102a042c8af89989157168c3a084530aca16cc30e856d0ade03bc04888ab198503be94d937304c635ec4a280ee915722acc1c4945a5364dc49b987cf0faa0d94902829b05421b9438c8b69042e3b2c0c448ab8bae17646664745a1da40c40d08fc08c7b1e0c6574305860a1d1431e4741877e15bc2b6861d24b651249e146b38e1a1acc3a043bf88a60efc26e85e5261d0efe2df83bf19920efc22985b30b7a16fc2d18c9d18aa110c4558944877f25b41df89611312114c2d18cf518f22a0498785c50b7a315c2f092af192131e65e18c79181d33d64b085bd17860efc663845312da16fc2d18b6706920bbcc338b6715fe34048ef8d57196931e644b986715fd2a0627689bf219261bc08c925a92db16cc64f896198f2114c1df85b30b4633f426e930f0bc225849a18bb517fd25865df8c0b18b2323248ac3a32b4518d6c1b8acb071e2aaa1dfc4530b66168c63c83bf0c69184e30997168c6b59ecc3382db2c0a2f745db8c01112e2bc21dfc453077e629a309ca65094e47fa1dfc45318f216f42d186130b8a2a0416d87490d4e1aecb8b83bf12da110c4b093a30c6a301c5658b3f122a49ba4b6cbf112da2b724b0c44312c218d60b1896d0b1618d455f4961980e25845ff4a81ae2e32da1dfc39d15020efca1e937b1af532de6079711181e25b457f4c799156114a62ec205064931163c586a10e325aea22bcba901f62fc2229d8210b7e16cc2298457193925f61d3920d266a09c40b4816d2e66380222bc4530b66326422b84530b66168c6228c5d1aaa61044ae912912ca23d437d8725247e31e42e2862b097e1cbc33f897d073a06cc0d381b91bbe3f84b788f9a92fb61044ae9129225625f467a4c79b0325fac1d18c2298bb1c9460083a3025e2bc49d88998988b115c22985b30b464e3c4cc445788a616cc64f40b18162030c22b48e38cfe4f9c63c46cd8f3e6152229c5bd0b7e168c22986cd11c631544718443128b30345e081633145238e4718c5117e2058c40a48e38bae238a366c5bd18ae16fc66484530b46330c6078bc32e2225142e285d5261e324425f8c5d1312331c3cf8c450d9a13cca894c5d89b2137c3d89385014e35ec9b984b8928b0bcc0b1936912da0e3c57f8b6730124d8465a48e3887a47549f744538b6616f42df85a308a625149c78d1118ba3304b6a8bbd11c632fa62ecd1108861c949888d150bae34443928c5d2e0610f44098bc1198a25c41a482ef074a125c44d88e1103638a4bb5821d0cfe4e9c65b4d15ade6323c21e8c8a928b114c2df85bd0be2168c6648c571986295466389892566258c4ae88e1241249ec648883f197a1edc68a9799128934560b082f714764af4279942098bb175c62e4d1198aa2d3c6288d0ba77e2ea262ecb61087a2d924a3cc5d0bc2137c26c840f1af6251a229d20d266a00ec0b4816d0ec61dac3bb86ed05fa0b5c16c80310fb20d9c6e4919708a60f52680ccc918ae2d9c6488aff0f0a0e4c9664cb79976313c21e8cb699fb476c600436f8cfe1a1c1b74ce78fa632fa63ec8fb0f5a53ba635d7c3126d31a63c18cb0988b4d7465e4c3f875e44f2007c00f1e2930c600797ac8e77003c39d4bed801e4d5a04cc00f01311f3600787cc8633003c18c4b17801e2c5a5f4c00f187d2f9600792148143003c0504881801e22025e6c00f281d2e560078ee89713003cac24b83801e56b2148c00f05212e060078d1696ff003c77247f9801e1fe2146c00f05192da600792909647003c6c3447f801e11fa58ec00f30f52bb6007927495d7003c6b044a3801e128a572c00f23892b6e00795ee953f))) (q (ReplayFast.packedGroup 6 0x504c84a836d28de3d640b0825120920c3459783a52c1e2d32128c16104a2488c3c5836891df0a6c8808f2e869f219c1a788ee941307545044bb982ea3d625aec17921452d4ea299650946f05dc76e4a31835a05d47f44a098522407a455d6552c250a460e288ab29aa3eac0d090a7095a427451a8a371462282485193dd0522072c76e886908d2603a504c1c51156495c504817f1db928264558fab038a495ca6a81a1214e05f47ac80f31f4212b484e8a35146e011c50490a916a64f1a504c8ab038a495c0be8f591412071445594d51f56068485384ad213a28dc51880f328c2213443281cb0be2181485081590fae3424bdd909b2c1242625a9c23915e70adc839429191563eac0d090a7038a53547d092571c6e036c0bd84b109660adc15a8f59213641cc579823320920a444ec845d08fe43fa579c8ab1f56071492b94d502f63d6407981a1214e12b484e8a35146e011c9e34a09838a22ac92b8b5315e642340e288ab24ae53545a98fab0342429c256909d146a027451b804d008e28c450493dd1dba428c0be85911eb23c3c84994fb10a2210ca35922720923c0412281e32a8642a4b4e82752b4242625a9c03500663d640bd8edc95e722ac7d581a1214e0714a6a8a37146212b484e8a35008e3e8493b8acf856e3c0251ac4172a1122ae51a90a7034a066c7938fe9038a041497688aa946b28d40e292ed07812abe184909294cb1064254909a946b28d485080f101fa04147f4819703323c9c84a8a37095a12cc84e909b0c0a012c53295191eb2428415b8f012bc92996850842301fa3d64078850d233528d66c48a34946f035c256909c946b0534853819b246e3fa2518c13502763eaca378f5894132824853819b0bee3fa40bf90a294130714256909d27ba181485190a102fe362492b49f1894e2994a1e499393260a2c6748eb2932708dc12297452a86422a045d4af1c7252bc045496b861208dca4a49698bfe446a335c66b1ee51f7e7798ecf0bf63bba3b6c2ff02d24b82342c611077d184e2b287b10c261db43b094dd0fc21a143a484ed09de35ea342c7df0aca184c3f082550f621db43b094dd06ce0efc75886848fbf159430987e1076a184cbec46db8e0e2f7440246bd999249bc65d46138bc21aec30986bd039e1594c5346138aca178430946b194121ac436d86bd22d202dc45446b18db61ac42de8e868d0b1f841da862c8a53075cc3145038d0a55143ef43618a5614a428185050a02149c3b785690f6215acab885650a1a12d437386f30896450c7318e730b864444851910921f63f4c7e290f101b245f401c88cb118227f44b4823100ce04cc09b8f75217e0d84b9449698ad615a49028c6d2b423bc24abd7812319254621d92c3010d1efe79283351e0d147e19e87bf0a3d250e09286cc8927124cadf919c92531714bb348dd93e248a246dd2550bca57fc459c3bf0c4d1f0e80c9089034a22ac7924671a936580a336c66d155e0e4c1c78ace8cdb3094588838d16ed0a1e3848cb72dae0a1a309c04f13250c76a79878b0cba14fcbbf831d2b1510fe0e98565198d0f1e22e83d72c3611b421f8351897a479425a41d3878e32ac1a88b5d03a6300c3098ca917720e940399181266a329c65087630692385cb59461397720f1c655835116ba074c601826d146e0e9c917913d1926175c309839315e64e24625843d0c6e3292309c3c71956324c2eb83512e865ad4b6f43c783a64d8c601435183a64e3c60141d386d6074c5ae8351194a2ee43098cab28fe1c940398ca927562fd44b78af3105a6024650933f0b464e241e38e728c272ee43098ca70f3e0e7c17987ed0cda097492a9161257232143d985c5024a328c2f58c9302c613d44a88373115a226447293a1067a1efc910466d95e6184c0e98b5d17720e7c1a88ca524aa45841d5980921e6321436a87b31a0a19c47df461383a62d742e9d3af24aa57fa288d2c304a6060414d440babfe4eba1a8c40b195649542058cab06a2074c5ae86d50ba60e442888af28ba72ee464281251f6d102e20581d316ba28dc1af82db2d2e0744a4d8c790fc24f6c2e9440b90220daca3f4351995262c40e9c1d319560d4464287a307460bc4181866d081632a21a8c1d306d60d44309466d83a60dacaa9435186a2074c65583a305e20c0c205d743071e46c21a8c3511946102c65281d319561e644b58ca68817074c65596bd03a632ac392836b10ba184a1a8c50d03a632ac1d196b5146228d439387a1081632948e9885d12e625c4654892711ea23840398ca70f021a1cbb991ed2ed61d543e1823501b20d44af6440b8cda324c0e98cab07461c2c57994eb248a25a48a785a318f6102a385c7f308aa2992336c1d319561e84393836b11660e3c309d5531951074e92a8bb9190a0e7c0e98ca5177204942888af329d622b444d91890d9a329a288c7f10c2513363d99160881760d465441d3a312102c653878105e21fb48b0925525721e5c3d98c851772328c31887230d0e1444336821d21e617ac5798c93071a074a205c39f17710f1e51b835f20aa4d141e38cab275e599caff43c797720dac40883c7146e0d7c82a9345267605849498ca90fe65ad41d084cd0ed61ddc2cf913505a2602453296ef194232940f787832a6225cc4c386470c921a041eb8ca308161042266c3a105e628dc1af9055268a) (q (ReplayFast.packedGroup 6 0xdc11985ad1e6618ecbac8ef7285a0a4413a88510e6e34cc79c463b80a23c940ff804f1e0e3adc141942d115516b60288f25046600dc0278f07026a014c79b8057082a16b475b9621050627a4419942d08d627f477b8f3f2b2605f478845ad8b5a3bdc0ff97588b5b0144792804f1e0e014c79b806d00d601bc038942d04ea51f422e8da283ff014c79b80511e4a013c783806d00d601bc038863b1dee07fcb1080d51f7206dc42c8f23285a09d439b85ad28f921660298f37009e3c1c036801d00de0a4c7ae87370b5b11746d18f3283ff0c0c0278f070c763bdc8c88851118a210c4268035026a07140298f3700a23c9401180571a0e3d0c0ff8f2310b220cca328f330b5a01447928235036e131479480531e6e00840378215284609d475b808b01da5ab43eb8f3a90b3014c79b8023082a22ea0ffc303009e3c1c31d8ef72322214443a8035026a014c79b80511e4a01b403780570466077458f81ff1a66489c75b863f1e721054b478f328c770c0c0278f07026a131479480531e6e0144792802300e20c6c791863b10b23adc1418b1f104e21cc20a88411e6658e40574859809e0714b55463b838a58840bd851b809e505a262c051009e3c1c3df84c51226146c42c8ef68a37013c783851b030205ec78f81951e21146e75b8033098a014c79b80230a3618ec42d841b082a3d0c79994652c463c8c31f887890b7244c028804f0f7e3c9411b8f07026e015cae7451b92261314028804f0f7e3c1c09b81751e2203e4093885b114e468428d491392263bdc1848f2c92270c0cbac451b835606dc1d98f30898b013c78380531e6e01b4038850d0a2e146c79d8f411a5a013c78380531e6e145c79d850d00a21efc7928237026e01b403884c5114a15dc3dd83569177519479944c580a63cdc79c841700a2013c3df89791e0e146c7a085171e763c9411b813700ae34cc9138f1f0c3227542628dcd139522aebac8ef690f301447928233009e3c1c09b87bf10f23bdcbac83032b8221c4450835290f30c2c42cc859249d17fe28685171e761f5c93340ed846217fc11a8f29036e10e40768d408bff106411b80570c763c7c09d8033106621e44fe922710a25a4441c94951c423c8c004830308ba094c05482751612086c79985ad8c7e0f822a5c237066a33ea148c30d23210946193876b0cee0ca20dbc291203e09447d58047036e3fa4a7081ab035a425485383b1211a04dc2a581811dba00cc256909d2caa16b451a8841159e20da2d6c1b71fd20a4480f854b03023b740468183214622ac84e454b9eb20a4480f8251036e3eac7f481ab212a0ec484680f921260c242d6854b296516b6148901f04a206dca708fab1fd206ac84a83b1211a0cd4579454b8522407c12881b729c23eac7f481ab212a0ec456741b78522407c5ae8291203e09447d5854b214e06dc7938a311eb203cc0dc90950762423415b9073066a04dc78081771dba0444425885510ae21b445d924f0452143428d85cf0baa198484d85ad22e212ac4d2454b8a964284148901f03a207340bb8edd04a23eac0ba8f59026624948518913146e426c0888851108623142ff909d2caa105cb288d6b00323c9c84c8231009a581a2ffc291203e09447d581751eb204cc489811110a2210c50481d30a9642840e681771dba249485184ad086e3c9c580857b2c9a2fdc8ab85ab2ffe32722a5c291203e05dc76e82511f5605d47ac8133124a428c4898a372136106428b919b2c5a04442ff884b10a2427442b84ad28ce3c9c0da854b231e0d2c84649138522244c80f4a378522407c4928913146d24961488924946f0a4480f8a3721460a4480f84b31e4e05d47ac8291203e09447d5813316a612a484e4a65861258d4a7d499382866252489c2511f5603e40798bb91fd10a8ea2588ca84a3052491b946f1eb20a8c09e825085470a8c128d08d1fd2424c1d881491c6e04a4083838504a22c8c79e4477ac5a1a0c1fe42a3a8de3d647f480f5122642741a182a3082610dc21c90a1151a58b4286941285473fa44c9884b1192244c84e80eb0292013c504808714ca426415193db0a1a14cc8be909a8547299484c8149009e244c84e80eb010e3fa44c9885511a6214c453834328de3d6407a90a1083e2abc0949413005a0094084850d0ab658b4546834904a6028c5a1904920e611dc13a89ad030a02ec851934925460a8a532c14914ca04b2557c09b29b2412412990a894cb2abc7f4850d214205240278913213a03ac043899310a221d41a1946f1eb203d45f38a652c5a2a3412980a3209241cc18595c10c7e5a240944be7a142282485381d30be6428c241924b07d52abe0a4804f12264274075808704623fa44c98853114e51bc7ac8a090af61eec5578358932751bc7ac918b2125244e5f3946f1eb20714489908d212629847f4918b2826300c29890a110aa234c29d909b0832143409e855b0bfe428c025804f029204a401680252ab2214442181d1030a3b74069808d01524044b0b827513264262601c04f28de2f9c0a48f59038a244c846909314c23fa48c58853114e04a401680252ab2504c184813d1412429c0d88f2724aa0adc4be914b1e020d643dd8f510ba2172c5bc4be7877242548498a611fd205245048e370252504c0838109070a09443bc960f164614d4569904b214d09460a481290056) (ReplayFast.packedGroup 6 0x142c26783a9038a171421484bf22d201a42b3860d121644a44ed456794d22854b9d8a768a1711ec0ea83a914fe133c0e285c5085212fc2858975105e18342f3916900d1146e958876e8a1729fc01092e313c5133e23d81d50042014421491fb0b8a276c4ba882f038a12fc267860d03a5133e23d842900e201ac0ea84f12ffa0ea4b73447b80e2178403684cf0af611ec1f6801d2ffa007c0b988792669133e26785e100420ea41f6801d08f610a4bfe801f02e601448fd815b0b8a12fc029804f0f625b9c4ed896f12ea47c4416882f0a16151c9d684f30b1229cc4c08a6c8a1717142a68a2b0c0e26cc53f89d114f1133e21484d508f717841f685e7075201a4ab0804d009e61921f6c04d0a350ea621492a31b8a202471d4383a2de204a1bdc5cd0b92297218ac1f915a9008e2d1842909a6294c0118d21144d0c06029804d0a2e067479a40218042296c0ea8053003e0074026804f0bca24c48a883a902e62a6a011c5a91419008652d85c70852014c026925522a2008426a83010b86617438793d9070601cc5138071308e01bc362802307da074c520805300a2460c3f1886b20c615443218cb0860310a401084d500a601348a895db0b8d0086029804d22a249542e398470fe210a4036806b003e008c037807109e2523422e847b09061224c2e850b0dea1b0c01092f10ace133c54a40218fe2007c01087ad29e61e2c40f837b0dda197c18a83008acf1b0cc2e842900d601c4278845d00a601442b3918303a6133c9ff46c3885201ac03884f108ba01bc3618a4530ba133e513804d0116014c0278eeb0066031cb2688411482014c028804f0fc63f5c8c1886b099e1a2cb5145c7885201ac029804d00e222ac92a91510b8e13c49518a7f14ce57fc6e3880e8b8f014c026915124aa22ac21484bf09aa5b3c026808b009e287c53f8a6714e601a449985c71fa648240ce92329157495445587f700a601348a896e714be57fc40748ab9156495451348ab8fee1434026805330ba203c8a88dc6901f014c0278dba8a9704dc2a5442988522374407805300a2013402788ab02f23be41d992ea91570134027965713ce505c1d388aa91bb013402781d5282e595c4f3801f003a0e9c2ee8172897701b4035801f0b7e16d4951984b2ff510a6029804d097610a4036806b009a013c03780710bd62d441d58ef890d7014c028804f221a460c28b8fd688530ea4214886b1509049e42b886d2916049a45dc051009a600a455c01f003a43d243cc053009e1dac7a347ff9b1e15ea3e8c7af2ef11f365258551144d1dbe8fd85ee8ddf1f3499845b188aa16640bc85828acf1c5c5f94505831e61a40c94361af7a436a159c567056616c40a693e72d624f9c8fd824d056616c40a687d106c22f64b7680ec86c312d43778ada85674f9c21d91fb049a1edcbbc82b32d62021c353852b06c2135c5ec96872cad0ace295850523f61edcbbc815902ae0acc25a822d24050ace3ff93e731c21dbc9f391fb2eb64d7c2258717097a0acc37a43618ec20d8425d4567a7ce10ec8fd824d0f6e5de42b38bdf010e030425d40bb81ce02ea43ad09f0bf642921a8d17106a1216e0b0931b0ef1216612e839121a20dc23b9cc3d17260e3459242d58e260b54c3f81e305391cde5528391167118ee93d85a9220918969438a87094e59922ffc5c911fa25cc5ed85868b5b1fc41d5888704c60b4458e8b55053915763b9895c8a3b114c31244c58282035454943fd82c65d54924893c87f70904122873087d7473481843e1a06256047fc43df828a09f47a240ed91ba14d49b340af86be43240ba939c815b0bec19340938c5a18a44e1961c81173cb40768f1f011605dc2628f29009e0ec477c408b81165d6475b80ed1e3e022c0c18f3f015a3ccc23581751e22024c2628f2900a23c94181831b1a8a3c8a056c0ed1e3e022c0ba8f1101263adc2628f2900a23c940118071015e0c0c18d8f2307d60a0c22e80ac815f5d64045ceb701da3c7c2628f2900a23c940278f07004201bc77b81330c763c8c04580af04260e0c13a83e10b5902be0278f0700a23c9477b863b1e4603b478f84c51e520084011806f00e20c0c8c8885110860f7c10a83ed04ea117405783e181a20f821efcef7009e3c1c181919110a20144792863b1e461314794813301da3c7c0298f3700ae194c7a1823908364ee41f0408b809e3c1c0288f251d6e18ec0768f1f098a3ca41ef830301160a041f0c3b5036d0f7e0278f0700a23c9431d8f2307be0e0a045c0531e6e3ccc20a804f1e0e04cc75b84c52322212c42888551192210c46288d301160fec79d8517290615741fe851d07c10fee0298f37078a10540278f07098a3ca40288f2500da188c1fc83fb0bfe3d0a31dc28328590f7e799804f1e0e04cc07980531e6e0a4631f81ff9dc20442076c0531e6e0144792804f1e0e008403781c5026a07fc1488f2304260e0c13a863f0c763adcb1097591dee064c2d68f33078a1cdc11c823507be3d0c0db845d08ce3ce4076873f0c3a3cea39bc0531e6e3ccc20a804f294a3c1a2d6c0531e6e014479280570ca63d0c11c841b13d211742d6463b83fe0a44791806f0042084c0288f2501720a4c0db823501aa22ac0278f0700a63cdc2d68f33082a00622d6c02300e20faa148c1ff009e3c1c09a80531e6e0144792806d00de)))) (q (q (ReplayFast.packedGroup 6 0x74c1d189230ba22d6c4e5807703e2257464a913f12de451c6318af108f639cc9fd8c48939732740e9892316b60dac1c88af1139625cc47a8cfd139e304c942847b235e19fc64c8c490ff6325a4e7c1d3193a0e4457889cb12de20b464a933f271239ca4e5d2e3176d07c603b81f0937f178415945e38bc64cda207c7810f325e92159c40f056526f676d901d01a23b324dcc2db250e1d24a9296c493670b0c238437185e60dc242dc1012f25007600e885a8a3b007428e4951803a2542294c01d0a511a1600e8684916700744594671803a19c246dc01d11b5251e00e89469363007454049a5803a33d24cec01d18f109a600e82688d670074359499b803a26fa4c1c01d1371114e00e8452877f00741df497d803a25f24a2c01d128903be00e80ee86ab00741aa4981803a30ba4bdc01d159125e600e90828407007410146ad803a1ab249ac01d1eb5249600e902a92270074c1e459d803a167246ec01d30a504ae00e812a8143007405048bb803a5c72455c01d2ab122a600e8a4290f30074b1e4411803a1042435c01d1701073e00e81ce9027007486246e3803a1b8a0ebc01d03ad203e00e949a871300741c447ff803a372231bc01d0c6d1f8e00e92468fa3007494747cd803a58ba3b7c01d13dd1b1600e8a3e8d8700746bc46c1803a4f4222dc01d08b5197e00e93c28b8f00749cc459b803a1b022c7c01d26d9162600e93448acf00748a944e3803a138a291c01d1fe9146e00e859a8a17007475844bd803a4cea25dc01d2d1511ee00e93228853007498d43ed803a497a1d4c01d2bc10e0e00e92fa854b0074152437b803a4b9a180c01d22490bd600e913485c700748bc42c9803a449a10fc01d258905ce00e8a048117007494d4087803a29d2038c01d05c501be00e898280db0074454406b803a26f2034c01d24b5014e00e920280a300748f54031803a00c2027c01d010d013600e8d7a80873f3c7cd86051f95008e551893a80433ad4818401d8852010c034801d00da008426e8a9c8043007402181d500420144026804f004622ec15f8a5713fe0b440ad83a3133624d4922897700a5008e00e802108f61e8c011804303aa0e7403589ff13ba049407d82f3197e1f4454a926f12e225bc44d9147067a50241a193731335014e010847b0f46008c40b401d809a022c0288429097e0084011847b0f46007437d801f05860afc1d380530e4a204c4b988f50eaa19fc33d824312de20b48a3804303aa17c402781732cae185c980806f033a0b247eb8d8b180d0076010847b0f46008c392881312e2226c21484bf00e2007c161801c80e301a437e899d2712287a00ec069003a29cc9178a010042010c1d1847b0f46278c09282f3315e0cf200fc7252995007623d8021003a01ac03689ff18b2277200ec57d003a007c23d802102e6163a00fc069008610a422184d3143d0076010872508f61e8c011804303aa10a425f8051003e0074026804f0df648644b988f50e660b0c15f83a700e105ce0ad804303aa0fb2038c173282d01be09a81431f9d01b6028804d074e09b4160406b8852137402140698086075425d40238042175c01085d90b8a010c0ea8069009a013c52e85b316d6373c2d78022808701a4010804303a60dec180804d009e01a40218021102217bc10f83a300de0dac036807100d62d447328a9b0762074c1d480730f760144488816314ce48047f28f851fda0bd443d4301808628ba10fc9cf00d2289c01083a50f4a01a402188110bde074c1d4807308521f4425f804d009e0494782821f14d62a5c406943f0b4e20bc954421f80d2010c01088110bde013c1d281251f7a087c1d389f2843f00841d2926f12de47c44b888e7009e01a402188110bde014c0928fc707ee01447d2821f1f7a013478281d3075201cc214806d00d601bc03891ab1266154c6b48ec3074e28045a889eb0b4e122c7ec404383a6008422a847b0b9a1e8c1d4807300d210a425f8053009a013cc2e8043185a12f44078591282e3e1c0e2941d102d010e285847b08520ea43e885b709aa146c52080210b9a1e8c3dd8429097e010c027872724560e0c4b9896f12ea153c52288f5105a20bc4bd86fb13a21d5430689b10d160724180835f237a3ec228dc42909aa16dc034985d0042142c23d85cd0f460ea43e884bf1482291491586fb12e625c44ba88f511ce21843aa867f139e288c1d2851b0c0206f40ad965f22c5146e028804f1f4619a4291450b875201cc52944cf8df25fda23dc069144d0ea60348a2700420ea403487a30b8a074c3e6806d0852499c25f804d009e022c7e7819d036a5da430743a980d2074c3e6806d0852499c01085d1223501a60368053009e01c423d8543099e1ffc2678069075229fc029804f08f6150c2a68021085212fc53985c90a161f4454b96e72b95142e2678053009e11ecc288542899f013c23d804d099d01a6027847b009a01a4267c1d52cad01a6029804f08f6150c03680710ffe074c029847b085201ac026807100d213c422584bc80d300842e887f700a6013c23d85430a9a10a425f805123f645a4034860722b2008421484bf0b1111ee0108811085212fc02885c508f607140ea83a9099e142c28d854d0bce1dbc8b480690ace183448591290b1348ac53588451435146e2f380510042204423d81d500a6013c6d088790a36) (q (ReplayFast.packedGroup 6 0x44a448f8ba880f301cc62a801b1752021c626878300f1021e3d78679045a5e04b0d8ba9045601cc62a801b0e4a1e2c9968c452c3e2b749c78bf517e1010698390ee80370104628801b010e193c62b4087975201040398c5318a21c3c07d862517e1010602080873042315a043cba9010e314c62882db01f62fc41d39665271e09b4a7382b9287a2b74aa189ac810f3144020801b189e184c623808717e24a8462b8ba90e4e45ec4b98927074e1b8c4dc40878082021c9358c56810f2ea400d8c4f008231443098c470bb20e8c937896f228e25c444d87a703ae31541798125271a0cf456e834326e501060208c55010e0e9c0e98c512542315c5d492e312de20b4a738add22622d3c1af80af0775021e0e98c5517e2021c23d85c31ce624440b18c57200e49548dc8ba9125a311a043cbf10082074c62a8087169e248cbb18c56810f2fc40438c4718a231545d486d5024a3edc1c8870b15b9021e0208c552ce6315c00d8c4f0e4e1e84628885d07462d3c097899d15ba0744284404198aa314c020925518ae115c0e9801b189e3154629804124aa315c2e8922b12de20b43be879b18a2021c23d8e732272338c0ad835515b9021e3be8c510a02021c5318adc810f44c46719329169d01060e98c5318a2311c2a48f9d0082315c5d481251cd23f3ca8c925c8083173c3be801b189e1a7ca3a922b0d0611ec4b8896f189a2384416863717e2010456e8ce30b460dea020d3c917522a845a7401b98a20104043801b03a65e5c9f386ab039e26fc26e8a208037133462b8b4f0ae2174400d8c530f021bdc387871318aa2b741c996df175115c600d8c530c4a115a289c5a306f639ca266d255010d0d8ec26847a810f021c2668c56810f006c629800718aa2d3c04381d31f3a4e2c5d440878036314c5a784dd2e2e53f456e8c4d072644c44b188931a6e2ea2020cc51008254a462a40418036314c0438bf1008218dc62b4041810e2fc40b080410f6e38f462687f72e120d8c3bb82fb05f22ea428985a31ce617a42c74513ae12074c99f895d241245cc9c997b108f50d8e0e987f715da2b94279847b1ce6058cb4c85cb29e1021e0b080410f6e38f4626801b18a647dc3db816105ee2b9423d80870e021e642eb91ad073a205cbcc8e8880830d8c62b8041188e006c62985130ed22ea407d8bf10ae21c24bca457181f62fc41d285d90f3a1df499493c08a272ea40b08e3d189a1c04623836318ae176400d8c530f3a03ec09293e117e225c417b8a3b11ce2a8c27993210a490d8e020801b0f6653e40e985491f3a24a440e4041988e11ec00d8c530efa010462b94752512074c2d184dd03aa18b4175c2db0e8101063fb801b0f6649a40e985491ce6170c7ce91188037006c62b926b0036315c8c98c5b18aa606cb0d8571189a1a9c0208bf105d62d3c3808a0b299a34f41128adc85d7606c3d786a702c2144c3ed852d27b645d41b193ca8083006c9508c56803701045f8981b0d4e0b6c00d966485d3075c3a4862d05d60ba4036404198b63154353822515ba606cb0d8571189a1e0c0208ba88eaf5f1c3ab87928e371c6c5f8479387464e4238dc07318a618de07d8ba88bc716942e9c44309861b722bac57512e223842e99181074a2d7c545899729922d3c1eb84bf0e35174e3c096db06924e5c550976b0cfe15448c08c8727ce32b2287cabf01f62bea23dcbb703e2143c23d8077193e178c2e98c9a8bc7143c2f181f108f601dc64f92550f76320c27c85490daa613a2f1c0773042327a03bc5e303e2143c6008077176e11ec67e835f0742327457885292812326492289772a61178e0f8850f180201dc5db847b19fa0d7ca3c450f8a1e178c64f450f8a1e5b3c64c807319364c2c64a868d03e230049b28b0b30960e745ad980b15e1178e03981f119f9143e0f8863700e6143c67e8c9e8a1f18dc0398c9b03e230048c08c95176e1e4c28795292dca2d6c1ce88b88a1f1e4c5db863700e6326c8c08c950efe178c0e981f11802326434684cd192e1afc28790dd18920e34b3e8b5a8a1f07c460082f30fda1c8c3fd893b24aa143c64147938c6e2bc43c8d7e127c518de2f185a3193a170c5db86371aaa1e440f88897180118de0f88c010bc601dc8c48c9e8bc707c42df85e3193e33f464e81d501dd178e64e81f10bc6326c07787ad0c3e4eb423d8bb68bc7168c0f88c010efa178c64c9709176e251444b86212e2e2bc22f1c5a30e52178c0ea84528bc71534aff96b70bc6325a1f4c89b10bd07c60f893350ed6458464f41f1a66a0bb490683a7271e2edc13687f50f4a0e940f88af105a223bc0bb82b9076e18dc10e83431932206c74091d283e34e3c5ad8bb7266a1d8c1d28793193a1e143d2920d02d205b41d3827104da1fd41c98709264e5b7cb5281f10b8a5bcc64c8053147a0fa23c9cb5b00e620248c08c9b193232541a48e168d3f17343c9942724550fd60e98c8309f21e742e787930cfe1a1c64b935b176e0fd4bd4447b993a2d6c3c28c01071e11ec64f87a519fa0e8403b97bf1932184c64183a101f61e945ad8a29145a435464a96f3024a619c578825d238e602c932926f0cfe0874b968c9688f732745ad839f0f0a0e3c179918919361e7c1a48d5f11320cec10e90f3113a2bc20f8c7250e4e326464b951d2f961a7c50996f32f0222c464d4077993a) (ReplayFast.packedGroup 6 0x196c01e82dd0b862bfc0fc8cc90726415c10c94b502b60b84596403d95fe196c5b38cc907262d9c0fc8c5703aa17c40fb863f0b52470c01e8a5907b60b940778cc70d1a26c466142e5a0ae40a4929952d211e131485641f783ee315a14ec5d506e907de14e86f916ce1e1c31f857d0a2633242d481f7197a0b94648872314aa1ca4c20896511ea1fec3978cab107e12fc2f081d5087e1472172c2e5199107de2be863f0a2633240fb8c9105cb1e1ca9341f78afa18fc2898cc914aa29643c3845f03ee32ac2d4984112ba482493684f30bc20b920fbc5a919ba110c3c384c311b26104447884526c24aec1ed896503ee243449c88d70c1a1b2ca858b0d028650ba22fc2e10afa18fc2898cc90b52337457f86f90f0e171422f8c0f05ca13cc3bb942125c1117e2d48443071e20144ae92090b8a058c2c684f305cb26fca89429d96ce330c020855d199216a466e8aff053a0e3c607845f2dd50a762d48cdd15fe0b9438987030f0e20144b2895d130e45ccb8081ef2dd60a74607825b05e24f322aec63f0afa144e0f880af097114260e985cb0b9e320a266cb7d09862d5a263c5f10e4a110c16e85e30bfd07c626681f084ef1b5c34686f90c5e1c94c0c839b132e50dc4b9841f028a261c47a94b90ab6191c397803f07f623c42638277131e56f20f8c0af00e6196c28981d30aba1be431781f10e4a1fa4284804105ba130c22185ff120e235c47a847308e253b413c868d15f515760f88513099a196c0e985c90aba0104b3e80af23022bd432d8073196215d45dd455d80e6196c0e9872505ba130c22185ff0dba32c49f58db88a27144c0e984cd899a4b02289c65b03e201cc28480410a2613344044513888617c416e85c9197e1e649068bbd02b60e949204509a50613363b1933488af1e043bf8b5e80471a3401194ec84e709cc0b6838687af60441d1880286ab185434242dfa3120b7a16ec5a503a50aee36084e101820b748c282ba85bf0d5416f436387565b921aacc0b149e612495c85c50bca0eac8b0921b26ca074c3ad88092286301c2d1855106aa1bdc343872314650d566108bbd0886175427a850d0b4616fc2c381d31f2e258216fd82b05be3104c108c23149e14345d1927b11f6239c8d58f97194d0b7e60682df149e1df4a9342df949e1e74612877d304230742a885ab26f2173c4b1896711c220bc3e3860b068607141d583ba84cf169c3674265934a15a42b587d7009a416432f421f84ca5ce2097d46f031102bec4f81cf151202bc38e83550e4a01cc09791813096099c16f821f073a2f848e8897311ea55aca76804084cf612c0e7871d13761d8c9f1421fb096073c8c0871d04ce1db43f781ef065a0b7c1ce8457043e612c1aa80af039e46040398a892fae1fbc0bf83d72bd20b0c1b197192d910b7e9a5913728be50ec0bc82de88af19fc8c0832d08ae4f8a10fd4b5043d115e3ad867887eb162c221804087af1bf402043638e4a00fcb64893b126e1d2c3d088df2252191c40c85d723f633b21aac65b039d0b862e581d2839f0d8c3c881cf181e08b4057871d025e169426184430dfa0b449e980a508e62354904975485ab5d240c7423f981622445274205847e37ea080c101142e06220e7c073039e302cc26820508f6074c2e48163182e5d54116d3890081081638e85ae839f0814949878f039e02bc34682050e3a04bc1168973130e23d484894ed07ae5bec020422d8ba26062102c71d08f60814097877f015e1a3437c8725273617244b98997130e23d41eb864729da07bc02085c10d29081623d80af0e4a1c74097939b08f625cc10281cf839e3012102c0af0e4a1c74984930b0082168c2e9812e839f03ec5dd40af8e3a02bc097c5af03a502c611284392e2d02be057871d0fde0b949f182e104c6195c943829d208e1fe416a40af86c6172c0398cbf3096168c2e08041088602bc604865b0f322ef41d2924102b65062057d84b0b82010438e8c610b5a330a03cc1010235010603c8041188d01e603c925518ad010603c8c572312314c1d5801b0e5202bc32d8bf12436313c5d48687073e0102057c07918ae46246298c550efa006c37d879d0a1a0eacc1081d31f3a02bcb5b98411332313c4b1867f0f66239c470935b2fa230ac1fa40af8b4647e4739407980f2314c057938f08ad02be03c8c53169e1e043cc801b015e2fc41d3826d245e44f423d8ba905da1dac2eb8349074a246471489710cfe1a1c44d8c4f31720cea057cb4f00f2314c3cc801b0e4a0dac42e871b18a901e60398c5500f202bc0e9851317e202c44918b4e816301cc62a8079015e0d7c82a851317e239cc0e985a300361bec39285d1074604bc40c8add12e60b44c048589130e313425e8783039e1ddc28385952b6208140588030839f006cb77859f03de081417a86470c921a041eb8691189d02be0398c5500361c94057938f06be2fc41d1812f28f22b72057cb4f00e631543c2801b17520e9485596a517e20e4c56e81d5276d01e600d807318aa01e46858b4e80f301e40398c5500364e8c62380af0aba6102057d38f17e201cc62a801b0e9e1e0c626980915ba0e8c42c407980e6315403c8c4f0f42073c3c28783169e02bc62641cf83a63154bb7801a815f01cc62a801b0e4a4e3cc048bf115ba021e1d1812e80f301cc62a801b00f21a84626933f12ba))) (q (ReplayFast.packedGroup 6 0x437228ec011076214748634571964605843b1875b2b8e092c9768d990dde00acb14451d8a3a3cb42a581af1fe515761da90928a972984008451d8022504c0088a611fe603740a485310a76435c86783b5009606dc28e8183030a3d9475c8ee3027e023425690d3069e1ffc02d90dc8a3b004429890d70a76433c20c850d14c23fcc72f8b230eb60524ae382052b923d9407e831e869f405c8654205895a6012008c011237240b41028d8913f63fcc0cb843e840b0044a8c834f219e12cc1a790cf0a3a435c28c902d0022111c02b95fd040914761a790cf2bd63fcc816819706eb12cc796434f9b120044afe90d7083240b40258011088e5464102cf65040a435a146d0b3047a0a32102d02d006a050c93b90b3205a050c0e5834f1439004681684470a1a14c429d90d7219e050c025841928de3d9401a8011040a3b8c1ba949f136d0a36146905a86eb435c20c804b205a050c2f889fb0c0243642a584ad0a3a3cb422e84832c9a432c42088c306e9152e4fd84ad06c114768598f65006a435c39f90dd2fc60914a0042058a62435c29d90cf205a111c10289fb0c0212b486c8f2d02fe065c7f94205a1ae106481681430a1a49e2008d46f1eca14c486b853b219e106481681430a1a08142ad919b11d60044b1842059cbe2c8c0b0851d029651bc7b2853121ae14ec8678419009640b422389fb0c02039c86c86c3091605fc86e8ff301ea08140db8243278d08160a580e70d8643747b288f9040a416a28ed46f25de062228cc4230a2712a486943619e5a40b485981b7032e4ab41b08ff3020a574486b8f2d048240b40a0917f219e10646b444fd839a0b8a27dc1ad21b511d62298626852f50f472f828f851e0a5c508445f895a436a146d0b31cbe08dc120824520ee424c14690dc87c7012c02b82498966433a07cc137008e08f401b81ef02ea06047f98ee301f20f442a5883320ee27f4124968487a3034c0638444802f00dc21983e3205a111c72f804707a2054c2bb87bb032a3fcc07f8d65023642cc181801687a33d9421983e3205a04d402381ef088e397c22f81592c3a15dc86e83d10f9e1f5469896a90ef221440cf81952322431c7f9830306fa54d222fcf6503de42cc94f946b2821111e06b80c9088b434c21fc4ad1e590f8e30c8b0087bb436c1edc17507b306b47f943cba1b20a4e0bc8ff2842f106420f90cf079a432a0f1c21703c60ed4859421781fa03fc15782ad1df1078e3b790d7028a0d0c20f80f1004a00b40f1824f1eca22acaa18217052618fc77183cb21a60f6422e846b0e7e188486c43d9a9120f8a1e5cee303c6085c31f954304ea231a1bbcb19289d0dd61e2841507b90c3e394935e80d7093c035430b886e188c58042e58486035400c428da8ca00b414642e18f5e1edc2bb428bac9e15ca0f4c3cd0c96589c0f484a2850f095c16442698e52114a12fc43728b90926124806a83cb10cc3b7969d0516094c01781e50f9a57d4af3425b8f6205841af89a50fb9086622787f326a25bec1348b1683ef005465a41f392ca25cc466921883c3011c11e830b16364644a2c8851001662da0b3cec51d6e0674767403d8d1a07e44844015807a18fc25c9389002900f62be81f119922d9c01e8aff072607e43fa8787002a2f0c0f081f30cfe059a0f9c2ef0726337472885a7069232ac3588cc683c32d9c01e8bc305de15f40f88cc915fe0e4c0f08cdd1ca2169c1a18cab074e61da0f0ccc30cfe1a043468cbd198e1ebc33b920d266a05a40b681ea82cf4f5c51e82c304b60a1a01eca89002b00f40fb867f002a08946614015802a303c5b381f700821c0c33f87870d0232f40b3895d241215f40f88cc924f65e6a0b3c57d03e233242d487fc82cb11142238824802b315c00a895d16ce18fc17082e4802b07dc00a864316ce07cc3208037007a09d431f920918ae110c52c81e105ca16a41c782e1165a49b44b2816502ce13ec10c41e194b22d9c0fb803d002a315c8b9864303e6190401b82f104ea1e1c31f862f0fd6097c0f0883d09f613f42c2857f05ca110c178838f05c20ddc4b282610433235c414846d08ea210406980a883c3296422192090afa1d4410c85a905c216344b2816502ce235c2368475084a034c0f0959084bf29645b381f7007a005462b84432412190c0f98641006e0bc413a87870c7e18bc3f5857d09ea086441e85a905c214642c68965079605940b388d7105211b423a884101a656420f0c841117a20a41e5866707fd005662b83752412078412f82610dbe1b445b382f10f0e18fc52c8a5505ca16a41c782e112ca258c4c388930c920c4c18783d9027a005407b80f50b19005600a959885cb15f410c41e196ce18fc2be804103c2257417241e183c20104381844314aa296427e84fb16ce0bc40fb87870c7e18bc3f5857d22e647d410c85a9071e487c402837712c6059c44991bb0626091409e8111109621b4412883b0cca0cc411441e196ce0bc43c3862f0fd60dd40f0883c86eb2d9c31f857d12ba315c172c21905c316a41c786da83c3315c3cb81f70c7e18bc3f5857d08861c0c8fa866303c208662898cc883c31c0c2218b6724120bc40fb867f0f0e18fc2d4838f0db616348e1896512c605940b3898711261924189830f14b232f41ec813d022219e4425821d03c2209201ec63f09722d9c31f857d18ae) (q (ReplayFast.packedGroup 6 0x3fcc27d8ff30052432c01690d7083e00347db81390a1a005c03385f10ab603fc4768ee313fa04ea033cff3005a06cc0e9402d8052432c016842d219e0f1421b90d30826005c0ba8ff30a1a0604771808d2976585a016c01702ea3fcc01490cb007214340068fb7008e397c0c190d903023b8c23581ad21b62bac06283d1216603e4b08813720b6210441b806b048206da014c017001a3edc03381751fe600a430c84fa8053397c00b80670866060c86c8175029e00347db97611ac60a2c8ab83dd0302149c014802d079e5ca42cf816106322e0c3b7829b135a531a014c1810866060cb98974f123a1e2cb7496a916d212ec014801c80cf00340338247a1b6005c1ed8fb6844f05d400b420582ea3fca0d9c017001a3edc0d48f2d03060812033c00d1f6e005c0ba8ff300ce06cc0d4843e8367005c0c1980480cf005c0ba8ff301fe3b8c0068fb721ae14340d481ab1e5a431c00b8145006600347db8139008e156c1d983b111a612b4b2a828d00cd051621180e28277023430d861521a6585486c411382ee3fca07fc181002d031620f841521ae14b4867409389664ab200bd02d002e3fcc00681951f6d005e00b90d7018a00347db902d026a011c07f817d21b218040bd8ee30066033c0cf92ad218e12b415890d3036e108c23484c52166527482d89ad25a9005e816800d1f6e04ec04990cb086603140a2861721a640b4078861102a600347db8135008e397c0bd80ff122e3b8c2828033060606cc6b2857721660a343dd80170f960b84a7290dd231a109483b8835114e044a00bc43302a615dc0b0800d1f6e397c5c183192752416c8678417002d06ce06280ff001a14bc2ed8a3b2dc64ab2049d02d001a3edc0d980c5028a185c869861121b2119420e8039205a03c42f8800d1f6e04d40238e5f1dc6063c28280ff02c2067c95690c7056206dc26290b3062e024ca4e90dd135a090c4f4414583a6054c062902d1cbe051486c860321a610dc2b9828b0af6149c11389f7063d089e0a9902d028a436430190d3086e0a2c062857b044e3b8c28284ad02c21b141b04227801a3edc81681b382f604ea0a2d02d001a3edc0be813b832a3fca062c00d1f6e40b4008c1a121b500360068011018a04ec0a2862b03a5051609d8011001a05140e980c5818a0044816800d21b617f42fb85fb21a6436486b814d04bd03c606b80f121a5031600690db002240b409d90d70bf603140e9413b802240b400690db2b8a066c7f940c58a1a0044816800d0be20314869862b01ae14cc867804b082e51bc7b280350276089cb1f806708ba23040d94227802240b400680c50c56158c0a690db04625ef40cd86451fe606dc9778241216506ceb24960d21960f0cba740c58022003406281458c4e137422940c58c3a51bcae280c481e3035406780c921263b8c79684d3052d03160c6801181e205d47f980c521ae00448698423001a436c2fc8183030243647718469108d03c60628011001a504c0788a611fe503c686b8f650a1a434c21190db0bf25722008c0f103663fcca09850d018a435c0a4800d21b6060c0c28f651dc604fc07a9359005a041ca2890cb289e051420f962d10a242cc0088327044e5f8c1a482e3135e4ee40db414587620512113c0c521ae03c40a481831eca04fc0c28eb91dc606cc7f980eb2826143485985750136416c1239271082610e411390dc848f42cc86b8247049e094c83b81b721ba5f8c02480d1084e46fa078c1b32826003407841e38956433a078cff321b603c486c41b383aa031486b800d21b605e486c85f303a503c60ad91b70b0211ea062c1d50292397c062850d0a6614d429590cf26b200b4078810701fa078c7b290cb036642cc09e82918222212c464917c8367397c0a480c526b2041c0d98437153e15ea0d9c00d018a14cc86790d3082e2984025852b0a6a14340a48e5f245251bc01681071eca00d40d983b3036e03640f190cb22fa23041d890b3002204f403341e388665cc4a79857a8367436c7f981458366431a062c0c52a3d0426129929e818b003486d810923d216c4206400d9b120032008d0b3046e0904122823d051a41dc84990dd20b6078c865400d801a00441e88ee2802300340628011219d03162598f2d00ab03342894011818a432c008851d2166152c006818503023fcc7b280f521ae436402a9093028a05240ff904d0c7e434c79082e320b65f8c97b40c580221474859854b001a06140c08ff31eca03d486b805521265a6c42a88d3018a052472f829121a6601406696931e5a437421a95368523186c2438be918e101567b2805500be336c06c844481c712b4869400da1ae00440068ee30302152c7f98f6501ea1474859814501c6433c02584191072090411e828d2126416c86582911e41038e2a58ff301ea0044071851d216605140a484b30a32015c41c8231048a465c86e400d8a3a42cc86b81450a963fcc0088149001a433c29d85192cba57f40788f650952434c1bb846721960f8c1468838801b147485990d7028a1064019804b069e489c428854b1fe600440a4944f1eca57f40c1850d00190d3e2a58ff3011a1474859801102920904122828d212643741a782e321a5003686c90d70832012c05280332166051491889b7001a5004420980521965f8cac880eb09fa0b2412989ac8aeb08c4122804f0872) (ReplayFast.packedGroup 6 0xd62051d0b71cce1adc3c5802d01da10cc9e5805512ae1972035c0d3076a0ecc85b801705ae0b4400180a3015a07540e2966103b201ac83080f915623b442e892e3114225d44268861231653ec0de40a3876a0ecc8c0807300d5000e0e6808b05ae034c05680e9076a0ecc07180a308664f2c3f18017216e438c86f90e1027a000a071c1cd05ae034c05680e9076a0ecc3b782e3050e465c00b90b72962438c86f90e100070d2c1848003022a3b9c4288185118a5574875406bacc207640358b6281a7003406983b501c6019c07840e385a2034c05683b501c60c3482880c52d5e41d4015833926b23eca07cc2d1076a462459393350dda1d8c3b5876f0fb5038e1da80e301e33ecc19c9075055e06d479440d3815a0ed41d9833305a2003418480e301a64324138920d26c65abc0bb8b311f3e0a0c76240d3876a02b4006830901c60ccc0ea80d324aa46248b0876b064e2d8c1cf8b45168257fc54840d3876a02b4006830901c60b4416b833303aa2b4c0698327064607640f3839f01e21dac16b83b5076656ec1178c3b039a5c947cb8fce81e30b4400680ad0612034c16b83b503b20c8c19381e701c60ccc1d995bb045e073404584070d460942071ca612826019c906925501a70e941cf8b4c815b02b406983b506623d7a056cf5707663d9c0568a611e9606bc1578ef681a70ecc7b340c585a2550a056c3b31ece3d241da972e80ab01547e040a3a16e439c3e090ee81270e1417f935880d73bec7b04067a8de02b49ac4055866a41ea016c6b70fc1006605c829b295618cc2188070802310ec051400d801a3edc00c8017205a111c0084017805a435c0068fb7002e145428b90cf06ea00b486b800d1f6e005c28b90cf0a2a015400c4017803200347db80171e5a031c0d481131dc5005e00c805f005a435c0068fb7002e3d94079806702ee05e477190d901a6434c8cd84ad0be6436a033c01900be00b486b80171eca00347db8ff3035a436c0338185095a6014ae4406780323b8c06980e2803300b4033806b300a27ec00c8f2d001a3edc0d4829280d70064006802d21ae3edc04990cf0a2e005c7b280c5255a03ac0798133008e20e403582912195024e00c800d0125031600c802d21ae003420c90cf012712a4bd7401980ce00b486b801921b617e486980930832078a049c02d21ae019c00c90db0bf2434c25385f321b2003428a85f10956433c2a1809307fe0fe48be86610786432c24183512aa21c3409d4093801a3edc00b8f6501e604cc151406b8862031200cc02d21ae0514033802d0966433c25690d313f660140bc80dd005a435c0068fb70a2e3fcc0c28ee300d6024c03580171eca00347db8019018b08c41468155009d024e0068fb7002e3d940798133006a011c21a90dd00b6424c1da82b1055e0a347c990c680d700347db80171eca04cc865846706ed019e033802d21ae00347db80171eca03cc0998e5f23360444211841f084e106410b884b21a6432c86e90cf0c96215c92781e920ee0ce419a90c721661fe44c092ac80cf00b486b800d1f6e005c7b280f3008e145428b90cf00ce57942894067801a3edc00b8f6501e604cc088885511a600b486b8517219e145472f80650ac21eec033902d00d642ccbf18241046e424c83b84af0ce60a9c39d406b846201ac86e82430ab901ae0aa800d1f6e005c7b280f30266260421790d309660ea47968ee303522d4c1e54067838a00b486b800d1f6e145c86780930a2900b6014802d205a03c42f8800d1f6e005c7b28133006a011c956819f218e0ac40db806724ee00b4816800d1f6e031486981a121b64ab420b824880cf08d415b9076805b0754014c06721b600347db83d900ce436c0068fb70052019c86d802d21a605e486c85f503a5019e01690d3001a3edc00b8f6501e604cc023806b01f23fcc0d481ab1e5a431c1d983b1056e06dc85990771e02036419a883902224574209806710a103e603581771dc605e486c800d1f6e005c7b280f30266044442888c5005a434c0698157008e2d4c79680dd0966433c20b8d6b1072432c1188433009d01ae01690d3001a4ab40068fb7002e3d9481680d701e604cc023811110a221340cf888d10ca431c0e582b1056e06dc83b8235278e13241664067860600347db80171eca04cc01a804721664a7c03581b701b209049139647084a432c0f290dc805b019c0168ff280cf03140bc80c5023e432c0bb8ee301f2019c07f845d090a10dc0758157009e08c40068fb7002e3d94099803502763cb4bd780c7036a593429690c71082433c1d8884f28f6464408490dc827700347db8e5f095a436c3fc81b9218d047e0628067002e3d940068fb702ee3b8c0bc90d908d6368c867852d09565eba07fca7d21b103e621b80f90f1254849419687018903e621b857b02ae0316816800d1f6e4ab40d0845e80cf019c18584ad001a4ab2033d0db001a3edc1858029834240b200bc017040a00a4869802d801a3edc0d681a9087e436a014c0170052037479682271fe600340d48fb6805300b41138ff3097e00a400b818300ce18640c093f11dc6432c2508ccb011a034c20e9617188e27f400b81811dc600cc0a7800d1f6e011c08f81ab1066431c11883b30762013c0db843b1fe1019e0068246805b005c0c184bf300a005c0ea81d28053005c0ba800d1f6e))))) (q (q (q (ReplayFast.packedGroup 6 0x20aa03bc07715e9008e9518041018e008c07f88110642335c0a287d3039e25c447082dd01f62cfc9cb867f31090b7607f8b9d18c260d423d41cf8ba24f844114145864203fc0638cd700461bf4261832101fe1e6403985d1243225cc47a87550d1a073c09d82dd00ef30140a297de8047031c07f832119ae54a4011807706422c5407f4077864203fc01180fb06621e6403b921912e623d4a76868d17760b7695b84c708f501de2e880fe80470cc407f816106421e6403b85b9256e201c37386f705ba0d2c2e285cd0a36166417c8501004630521a5c799243230141a5897285bb03fca9488110fa60c8203bd52918120cc407f807701fe0c8422182dd098e17fc602834b91ea340219cc13300b50cce2ee895881ff08fc07f865b015e460425c432995ea005458940ff815e16d411f83290cb6074c19c8c0f15fe03fc5e1423f86c60ccc194834b069e46040e980af05ba110c32d832106a21bf4261823f001a5d542e588fd2412261c46b88f5121611bc239846d0c0e1834067841f0ab20d8434693e9314a268c4c7979086c32bd41c68b5e86a30b742218c0916c22be43de833798122d841c68af886670ca41a5834f03a602bc32d8333177a302407f8af886674f6437b8161069e0ca41a581d3015e0c84261800d047e0ccc346975502c623f448088f527d249143978abf0db218e2199d18106660cda11fc073069e0ca41a581d30cb608fa1a7c5e523490d2ec24847a86732c2c2dc847a866359f40204329a5460102190c0730642329c1988329015e4a8c23d804115f603fc5df433381fe2eea190c331015e01cc2df832115f50cc6063807318150ca60638073181601cc0578afb0b720c86b61800c821f043c02643198aca22ca18bc38d00190c36129804e85d3046402742e386ba0d6c0274239a0de21d42fd823920e10b863608748859b165c1f042a7829615c2151c243046a422a102c4a104090a861388f0a852f098c15086e511dd0a4e0b8859a8523187c077428d82fa04aa0a8c1512ea50a1e7e9903d30ca067c15890ea84a33e347608f911f322b7c7c44249b1ce319cc6a8c80848f089c122c5a908f5089e7c58cc8842f114c3164205999601020ebc1d703d213bc276804c8407168c29481d70c260d9c1b282030a1658740f4420386ce142c17441e9877e18b20f3c0d901a23bb20f2c167050206da0f1c1630b96502c0f0d18712ba48243c641c1a7ee25bc8a3880d11fe1d5a0d9c4bf151d06b605e81c0834717bc88f415588561aec3a441498c3a188422941458746301209dc50f15950486a7a97a70e91047e1c7800c822b3dfc60341138a0e0f52084c04b009241fa081c39d00a9014605c805081ff0e7c1fe40fd827e156a07cc3af199901fe03f81a281e3115ca1a40e98566544a02ac0550771038e408898c81a7058420840c58ace080a056c04519b5028e3bb93c48137014c69a40938f7e3ca2035d03b0b3d019eb05818880ab000c1dd4017812602b2001c3b5013605840018cd300d5000e062805501364e3c16880170006075406980e300ce169c2498a7a80cf038c1da809b00ce41549c780550766124c05140e3876a026c02a8183064e1dac8b040d397420e4456140a3a1d647cc7e996e32d95026e1688055002e000c0ea83b50766026c071809304e2501c19096af02ea05dc0bc80a30b4e034a049c7f701260e4c1c78aba81c72b0c1c98b3681472cd41c98ac08137015400183b3013624bc5e0409b85a2015400b800303aa0ed41d980ad230220849b292a303a6494c04d96e51779026e0bc8183013606142d1807324aa504c09080a31f0e5c6c25684c3154a0a0c83240ad958a2e941c68b3880ab0ed402a80c7015a01ac0c18b0a818f5f5c0f840ad80aa46040639253002e000c1da83b30159028e05181792da20c241869050815b2ccc5ce84b9074602b2069c0a31de241a41418aa4818f02bc02ac2d100aa03149c78017000607541da80c70006075459b8b3b0ba20b6c906922f177a056c59a85a72439031e1c98ac3241a48bc0ba81791582169c05140c580062f02056d0b7060e418202ac055002e000c0ea83b507660b0c056830305b60b445de81cd0116104c06290b71f82011c09b8b9d018e277c5eb8bef158a1c9482986ff12e623d439983fb0996573a063c391157d03165ce83a3258e2fba056c055002e000c0ea83b30abe0734056818302ea0b4455885d1018a3be487690eb1ff212c4081866d02c6413a056c003002e157c1da83b305a2031485b8f670612024e39b8b2e80ab0ed403382d114c2005c049805500060ed41d98b27015a03161d1984315760e4c59740ada382026e7fc90b71ece026c07a83092966550c11b907a80a31c7c02883ef2665028e7ba8309217d01561d9805481270ecc1da8003012601ac8c080af24a6028c0bc809b0b7207c43ae8bc281373d9c85b906101363fe2051c0e9254602bc530935924a20642049c14901fa060c585811a80d73c4c0354003800651bc0ba83b50766024c1578ef88127467caeb406ba302627c0ec4003815a0ed41d980d30006432402a8017216e365c7e095d7054e0abc06283871e6241840bb8ee72e26031c0f0405594c2024a001c003039a022c16b80d3015a03a41da83b3002e42dc09e830900d6028c5b180671f820154a7d832910a61a8c45390ef048a) (q (ReplayFast.packedGroup 6 0x4b5c8c68e6103060a6c4d68ccb2c822af20d4c35b02c2055c001861b07620afc37881d1279653fc71992d7138606a230dc25903a2161230cc91b095a1cd230ac53503a5075e3eb81d68bf7058416d975f2d2e055c14586708bf30b640608c76851b05d4146430d839a074402741db86be0152016c7e103b600b418641a7834e1d122fad0231f5e3faa14cc2990b5216ac5b841a3881a068a2f9d79d08f517b60b883ce8bd33cec3028f3889ff13fc22245e38a2a03ec00b45db8ba252a22e9cbc7256917366af896f071e1d4c91e913e865b54441964137846e04da246c393071a12322e4c3910019171e2e8941e8b871c540d595f08b83000c0db45bfa5de0e2c97642a1a67a59dc150444d8eee0bfc22680308b7742dca8c8fc08b73169c23d45b58f0a1e0c5a3453f8ef214fc992865c8b5f1a043fd91dd067d04762e485a70239165ec2d85c68b2b0f9c5bc838f0726309c5448b12835301ac02a81a90ad201320d4c06b030605d48db81812ec212842888fba80d707440ea806a829f40247ea81a91e8101ae0358549029e1fc43d6805506be1f5442d414f8a9206040c1806b029e0154026835f0f9e1f5403c87f3204a10342ca406b875605d40c183b10b2e15245808455087601aa2cbc17503020ec4001840d0bde06dc00690c120123bcc140808d13091656b208511223d15e617085788b1f0a6c66589ad15cd163607384370099019603283092a2e155c50e458b83aa07a22c4d86108f5161621d8159009d089e3f98b22804f009c0158800800f001c1134583800e1f92123c007048d019e0038066802f001c00b4581800e4d4a2bfc0070ee515d600386bc8ae3001c3364563800e3e2a2b0c0071381157e00398428abb001c6d44461800e11822a5c007172d14d60038fb48a5f001c7c7452d800e3f42295c007292514a60038ab08a4f001cb864249800e0922292c0072ac114760038d188683001c1a04519800e2ca214cc007053114560038b268a27001c6374511800e39ca287c007298d142e003899e89fb001c4ca44fb800e29c2277c00714dd13b600389e0898f001c52844c5800e2f8a25dc007174912be0038bd0893f001c5e44497800e31fa246c007188111f60038c1888db001c5a54467800e33fa22fc0071849115e0038cd0888f001c67b4445800e332221fc00717ad10d60038d0e885f001c5f7442d800e3362208c00717d5101e0038d2e87ff001c67043fd800e33921fdc0071a510fe60038c8087cf001c68143e3800e2ce21f0c00717310f760038b6c87b7001c5bb43d9800e2ada1e8c00717190f3e00385c28797001c58843c5800e2c121e1c00715b10eee0038b208773001c39043b5800e33c21d9c00718690ea60038d128737001c6624361800e2f021a5c00719650cce0038cc08663001c65d4321800e323a18fc00716c90c5e0038afc860b001c60642f1800e293216ac0070f290ad6068927c85570bfc01841bb9b6e06ec182946f031206349da83bd287a0aac4eb405d80ba49545b3423f80ba2d9c11f87b5103a01745b385ed047f001c5b287e716c62ccc3cf8b3f00ba2d9c24b8b59024a0ad423d823f03a615247b185cf0bd63f3413bd1b9289a160a11fc007092e2d943f38b33167e1e7c15a85df08f501765b1805d166507c63ce855111d106f636080690e8506ce0c181750b3d055688f8969222504de0238137277903fe39281b30e5d005600a8b8681e3012c02385248177173c2e58cce815f0734288834a80f7015416d836506ce606c35383bd0e920554198407782b606f2011c023301501ce0ea88b2804707e4382878704ba0e3417888af115a261c44288932282269ca3b89b50626108412092aa800f001c011403d8fd60ad2003c007102208fa003c5bf015e2b8c2da807301e203fc01e80bb0afa17c4003832103e20754a39800d0c52171419b827700ed001e2df803d25fe16fc2da807301fe07542dd80070ac6141416a807d01ca01ec40942d58b7616fc05783a913a500f605d857d03e202bc07f82d5007a51cc604403d85aa16d459f8acb15c612fc960877b05aa1c94190803d18090b5616a825d062e1c941908ae31fba12fc2da80bb0fd616ec006804106c2110c37043178b6a51cc19b800c85ab01cc09d40bb815e02ec1998ae3064207542da85bf0c5a18a42a685c503e203fca3982d515ea307c5b9939f19dd0b561cd8c2116ea0c5c58740bb8b7e612c07f833303e20c8403983b30c36171458584bf15c61fbca3985bb0b5e4b0437b875b0ec202ec90382d503260094ba9831f2eb6178425483c10cee0b0c1da40bba5821d843ad85af0dee16eca3985bf309603fc19981f106420ecc30d85c5097e1fbc0c6818f0176009418f83c100aa178425482c32e560ed6ab38894876716fc58580af0b7607543138505240e039c0c683a982a60f9a1c2c72518d61cba1bac5d708f507ae0f5867686c70e8c0b190e4841b459c01842078e3e02e40c78191039a000c0e880192946440424f8431009e082c10695cc834f069c103903e834f06e40d38f9a86a33eb481081a121690d3e53095c511650d2e21c833181d6013a15ac2f3073e0ad216ecd5f11321b3215ac4f522ee0a7427a9750851f5cd438f80b909c6087c45d41cf91420d6204ac095039e0a3cb9e41cf891a11f450c4145812a0ad45ca40c78026) (ReplayFast.packedGroup 6 0x22841a98359019e03ec57f4167800603f41d78167064661ac0e7946f2c01073e0b381b181fa000c00683af0646404cc359019017e08f418381b106a651bc80241b183ba529c44f4167817e003400180fd20260c1c16883ab075e0e74161816707b22ae455280cf0f4a0dac2f1820105b62ad437d96c90cfe1f841d7800305b20b5c156893526ce58020b3c0bf000603f4809800d060e0b441d583af050a09ec0b382b11e3e0e9c1f083e30f4a0e7416182db08da15fc156854b0e4a5b24b00894b0cfe06c43f08d89207d059e0b3800d0722000c07e9013050a0b441d582b11e3e03341d382c30a2a005c16d81ed0e4a54bc48f4167801a0e4400180fd20260a0c7678285017e0c1c11e803705a20eac1d7839d05860e9c28a801713521e940b382db03da0ab4b6496010cfe51bc692813282cf05fc0c38fe111a23d3a07ec2d103fe0a4c0b381cf074e0ac405f83ab075e0e7400182c305b60b5c15680fc839f0ab40e7416785f20ebc191829303fe02fc006800305620a7c045946f02f6104c0b342f9875e5fca0b3c057047a00dc0a088330002059a07ec057047a003418380370282145400b87a501fa3b5441b91bd0ba222d42f1839508da2d241428c390c06007a07ec05702b603f43e1970b1b120414842917f083241fa07ec00d002e14543d2830702820cbc17c81cb25c617444b7914701fa24f41bc8ab50da20caa07ec00d060e03f45a482850657132400f42f98a2a08f4183886510ce21c445195c106b2534c2f181ed0afd073e14980bf001a07fc16883ab073a000c16d83a70562015c14f8fe7282e51bc0c4818d0b460be4209808b029a114c294948d039e220a17cc515047a0c1c01b81411daa20dc8de88270ba222d42f1828518720e5a14fc2b1075e000c191946f282d073e0cb81ce85270ac400196b905a23ee4064819ba8aa35d416d82a9179a2e540128097282e3c44a3781290336063475e8f40800321c44fe83070506000405441ff817e00341d782ad208a012416d82b103fe3c8c0ce829f1f3e020c0a3814d1eaa0a4c8338035061204148dc81a5279e41ac836853d22fe5cac8e491a8854b01944b5429385263c8a14fc19d1f3e48dc149c1971fc508362468b62840314645b141ff81920ac479140fd801a00dc183823d072a22d44518873106e0d64100942508261eec349863f0d9261ac84540cf801a404c1838395116a21cca12986b203102fe1d78003204e033c0ff82b11e52065c7f795eb075e42f40019027041a07fc06780bf1dbe0ac4794817f019242fc30081cb10ce2acc08291b928de45fc2868f5f2172106407e40bf875e392c0019027017e033c0ff8d89080642f430090bf095a3ca40cb8fef094a0a4c1bf923713ea3af437a429380060ebc20181ff204e42f430090bf1c9612b479481971fde164406780a10e7a3af491b41ffa04e43040d281fe819f0ac443f40bf875e000c81380cf041a072c4318849056202fc794420daca651bcaf941ff85623ca204cc6f30dd2121c04c41fb827e044442588c903fe107c23b41cf8bd23c7a0dcd2cf21c1068e24487f882af01240258c070cde281a099d02720724f3c82040ddac96150a042c0d125a101ae2e8852880b70044014c07f00a900461d5800580d60744b3a80dd00220e9c0ea800300fe055c0148005030a4f6c18582a50af240ecae181a30a22021405c8336800b07540148003036e59d43dd801100d601fc1858b01082610ec2198f6b000a42ec8618fef1dbe090c396829e800b06dc0f3824100b60c2409e8359114222944269227000a567a02dc1b71e96560c14f8ebe802307542a487bb002256940ea815702ee0744035800300fe3c040db8029041a0a4c0688281037225e402d8f491f66365c1849457039d016e88081b700520a4c0198f01008e0be47258f5f026607ec5fd88f7306655ec861805b21750be614080d10da629947ab833506ae264445242939dae3afc7628ac71dbd06e603581d101ba075401483a7000601fc0088f010f7656940dc420d83aa00a4001807f00223c0403581d101ba1eecad28177074e0a6c4d681b98352005c0928f492a2e3eca0d4c3c5159a0e3c5564011ab4a05e40ea815702ee0e9c0e8806b00060044b3a80dd27b60c2c58093cb0af210ccb208957053600a4665858f002e2b44623410d980e0f441c683ba81d71714149840c81bb01fc0ab89512161028e17e844c80ff07540ab807f01d610dc027804d26f902162f7840d139901fe042806b0006186c1d8807f2436207c3b587ad29025244bd9843325ae028a03fc0850a920d7c0148157000606dc042806b0c360ec41a1807f057e5b1406e8365009e291c2198f6b0c4206a49f68515074a005a03fc08528261f3c3ea8157000606dc035861b0e920ec41a1824b0372074402793cb00fe255c71984331ea6043404881a8837309c4906933505fe551463b809d03d506a62dd90e321de3d9c0238338821b337caf881b90b86273408690250ef1028e310832a8113030c106408583a202240ab80a3010a0d942bd40a3926a54fa044d2550c36055c001874907620d7c1ad938f036e06a406e804f279610cca7f861d05465b1430f862127da0cac54c877705f246d463280a3135a022457c95032b0d1886a6182b88c3f10cc0c181810636590466593d3135a2af230ec4331c66))) (q (ReplayFast.packedGroup 6 0x1ca4a6b43538712003a19cd879001d0cde3e8800e866b606c0074333a596003a099c133001d0cbec03800e86571ca489d4307ae2e003a17ed66f001d0be6394954885cf4e9400742dd8e525312158c729288d0ab639492de85570b9c00742a9a52e003a152d299001d04c6098800e853f1ca436342938d56003a142c6a9001d0a0e353800e84f71ce400742578e26003a127c711001d08f6386800e846f1aec00742298e5213c2106c4eb001d0826273800e8403138400741ff89b6003a0f6c4d5001d07ae39486be83c7137400741cf89ca003a0e5c729077107063a3800e83631d2400741a5a15e440a08dd7533046046a0cdc3cf268d05ee204854681db1fd40768271070e44f413981690ed624920b3c2fd0555019e25884b302d205b43fa877705fa0e04018819300ce2c7424783d482a70dac2f1414d8ed607aa0a3c5a703c5050612a896c826f0e8c0e0413385b6490a009c613002504a616d9294824f09642c2411388b2044a07ec7f30a2103ce29f8ec881a715944a3401b8b22034a007c00d01e6608419980fd07220e3c007816303a62d8457c85cb2712006c9b09809195d03f607e80f31812003c19983ad241a2d840ad839315f22a242d6801b0e324d8465740f381e6330a07ec0f31986003c2ea85cb01fa30a449f8cd481fb5eac60440f3977a03cc5b0800f0bae0ccc9f090ab12de4754604882d00362a248988af881e7003c19980f303a624449c78c0881e70ccc5de87a5001e175c9f0897123aa238400d833301164e0c65f84d3019d039638b82090b2d033e0ea858b269a02fa048c1d5019a162a007c09108f6033c00785df19cd033e0488333019e5f142a48c8b197e2ef4092800f18120e7c16e8b610daa3f3a048c091001f003c23d409181225d8c23d4091812211ec0678bbd01ca04942ee8cc304ee17647ea40e5819e322a048cbbd01220ccc6048cc303a642ac9718b6112de20b4bee8af93012074c0728332819f11ec5de97b130b20ccc0e98cc325c60e944b7882d001e302467397dd12462be45b080cf01cb18f495a93890035033e1af80938f621e2c02a87dd2dd2000404940cd89be136402680be81930e8c2e640bf8782000402a409986be59e40d994f6812715a4409408ba8720004718406f8182137cb4f406d873e049444390f3017a08740e183e926fd01960e491bc80c70d9c12a800100060b64964808b00de01b43b1876b08721f6202fc38d060901764a2858280b3074ca43861507223e5a015c3e10a9611b2012c20d0401004e2b285e108e9003e1bd817112b6166a000c2b100ba015c000800f055a02fc00683af00060b44a3780250a82004c6fa8e251b2a3a6406482a4804b053491491650055004e000824f075e0b44007946f1f2a18fc16d805d055a02fc00180251e9e3d5c7b98197034a08dc7a58f79246e46e429d853d010614347b7972b083247243638f7b0cd21f04009892b0d350096001800f28de02fc2a0805d05b60b4415480250002093c1d78f95074e015c156803500b240e48428197034a08dc801911b246e46e429d853d01061434883972b23921b1c88e841b018d01660068309006a51bc2a08057279e016402f82371fce1f0c84591b90a7a19343288b7e80bf0c24032949480b300d42a09019026608dc329805920650096a3780c9019a5ae481b8b95138a00949a3812902924d7a02ec001001e0ab412780bf001a0ebc0018f1f1aea0b447928141046e0e9ca378f951dee0c2402e8f3b00be5ae40cd8fb880bb0534076936722ca1e2c02e402b80565aba02fc03500ae4f3c7a186531e66016620f9494801f0b440078003017e4014000800d075e0b6416d83a705520ab4158805f00c6024c02c8ecf20323c7c00b823706060d4ca21889e81275ae4802819d1d6e024c7928033002e08dc181965706a604dc44f886d024e12a411483f71e6d018eb5c8057200a3e6c7838ec51b663e9c01982372cae35a403185f10c2e072c7e7886710d248c4ade8fc91f86128c1e6865480c7104c6d984a909e23f2423c84151f85017e001800f05620ab416c80bf200a000412783af00be3c1c7628fa71f9608dc6b484130846109420e804f1f9e48d47e181530ca61ad202fc003001e0ac4b5c8057055a0e9c16d82d9017e4014000824f001a0ebc02f80591d9e406478f8017006651a411b830329f6573c7a7841305d1017e02b819d1d6e024c7928f3900662ef400b82370606573c2648bd4801f000c05f800d075e039402f82a9055a0ac4007809300c6067406480031f96505c0bf817b1fa63d2430183091439018e0ce8db3138a2764a0b405f80060ebc02c800f81ca000400683af00060e9c15482b1002e4154b2b941702fe05ec4ec97ef1e421c5c0074001817e00341d7800301fa404c183823d019e3d3c00081471f3603cca598059855a5802000c00301fa0ebc1d580bf05a2059c02f806300023b3c02c800d20260c1c01b8df5207204cc211841f083240dc819903501320f3432584a2828f059c209814d0115033e00180fd075e0eac05f82d102ce017c03180011d9e033c0bd82b12382505a067c00301fa0ebcc3580cf2c0206c2067c00301fa0ebc1d580bf05a2059c02f806300023b3c0728059082600348098307006e57f40a3804f04ae4104099841b0a6640d2000d013047a003418382830002) (q (ReplayFast.packedGroup 6 0x58c27a879d05e600f4092839f06e62264472851e80db4954c108ca708f602ec0e58c8d04c2058c0368bbe84c3072c9b182df0459072e1cd936308f6098456b81cb3042329a0e5c1630b4e095c0e54261873617249b18c0a84af0e4457d42518e4618c40b186fd0886130c4e488fd11ae23d4a5c914527be11c439782610d16540a0c6c1d5031908e61498285009d06362f2818c83fb050c09c825083470b6c0d8418dae1222cc8c982db07264bcc05f41518efa31a20a6c5b5023905266a787fc8247074c2dc8534822b16ac0e94113827e0dda032c06524ed0416530838b26b103a6c3a8055000616fc4f3403ba71e00ea070c5d1187100ee01d825710d500ee544811500760384074978d02e20dec2cd85a30b8a27444b3882f0082074c9b184c30c0e5f4cbdc40e9951200ec6a7811526c6038408280e918be17cc9b18bd312c62384b6e841d19e503a6906815b151200ec6a7811501c2041409181130be24d8cbce85a92a4e53a44b2895d09e6235c904945b242220fc2e28cbd01d23242091d363049227444b2896312ba235c470920917fa048ca74945b2422272427985c501d620fc0748d0c82472ecc6238349272e5dac4714105a6c6331a070c03b1a9e1bec5448725020a03841ce922d226e056c1d28bb1179e175c2d4883081c30e9c916913702b60384c168815179d04161d38105225625c444d803b022a5b4c9a582ed083a0b445dd82b906922cf2082c39d245a11ec01d85d7087a044a01dc39b029200ecbc681150f020534082814d029200ec08a81232f1a11ea091c6970d1a1e643c085f104ea175cc0c89711126226c47087c706c20bbc1d2923910360d34366855b024623cc8cd887703fa0c420a6c11506920d82082c1051c520e942574149a6c6111201dc11526c62a2401d8149029a09241f383f9086a110c44886fd09860ff40a8818d07f610bc9cb895511ae23d423989a3014a0b0c14d832d23f506369b187fb127623849cb842e82a34d8c1fc843507ce22441fe867f0d0e4f9c1fd414d951201040e98a890076053489b850b02b615844b791f1139211ea0a6ca89007614443928a89022a00ec0a48799073a47444b988d70dfa130c1c2800d08de1c943cc91d112e2226c34c869706d609d41cc88b50a16171c0e48aa913265a8c36684ec82934d8c2038467092e329c39284430b4a1bf426193110bfe323446b88f527be53b423880a50cfe0b0ca88844d052e147415b93a680774d8cbf48171245a0dec2cd87630ed60e742d185c503a60524203849708221c9437e84c30f4a507c00f81c5058600ea0a4c445008244ac4b988f5151653b41a5867f0d0e1c64b5d8330822b0c7c5b181492f1a0454089414996c64d8c544836b04ea00341ca88b7108605240c681510299063637d8b6326c605c41bd859b0b46171461c8b6682a31bec14c940512ca257446b9209225244ac5bc8b57099a2df4221800108e6272472681b6829b2a249169137053217b48754149873a015416893b7242e0ae208ac76d022a0e749a5827303aa0b4420e8a47076e0f440a68e32822b353c9b185f312ba44a48958b6682272a24020410f80022732082c7250bae533a070c58907350376a37818d020a5fba004c0090762591406e81491306136426f84d30c4e01340ac8903074e054446d8193052a4174123804081bb0ec406e965706be002400083b12c8a0d9cba9859d06ca464c25584a701c227e41e082dd021e1b0c1d382b71aba04ac2098ceb02fe3aec0db800d0546044c96c827505021f7c294411381a2035476740dd80120ec4b2281d32cae12ac04e83a707560adc0d1867b022a10c421b84d12fca037405490150f721fcc2c9811300390456070800d00020b8c11488f70229068e5818439055a405433e8765034507b63be878108d902a61e79014809301240238fa6801308040ff82e3040207fc02680090eca02a413d800d044a12ac0f18115874e0eac15b867b004a14540a9806b022902a61d89656801320741d881ff040201340f181ed03a6595c255800925d25e7a004c1d3076200041e787f304f61fe42018225047a54b409082d50eb2216c0c4841f056e5ecc87b89bd17221f7c004900d208608e2004cd5d19d606dc16782cb1116222442789fd015200240888f6d1eed11369e9829b300260a221dd583036109ee13d87f8834710e407081a304510e0e21a85cb07cd078687681af1e81072e2e581e1171501be22a982f0a4601bc02681d530260e0cb7493730395109608c84e288470754009425b895206c2007c25b001e4eca20fc501303a545220ec71910d5106e4e185ee875b00c420086ea84c7098c1d642b984c60ae2007c5fb001d075e0eb800e85b70b6c00741298252003a03dc07b001d06f60de800e882b1ca423a42038406003a10bc729042d0b86170800e82430484007425b84b6003a0a4c729029102c6058800e84cb0994007440daa46003a15dc2bb001d100e4f8800e878f1ca41e343f78d66003a175c2eb001d0fa64cd800e87c71ca45bd43e1a9b6003a1ecc7292ba50f463949784879b435400743c18e524792112c225001d0eeeb32800e87735e2c00743afb1c2003a1d6cbe5001d0e5e46e800e80d301a40074393aebe003a1c6d715001d0e263949686870f1ca4abd43818e5231c21bfc729175d0de6407800e86af) (ReplayFast.packedGroup 6 0x537c1e980f2805f008416887cf0faa007c1e787f317da056412f807f2c3a00bc01c89cc805f01fc0ac801f04be1f3c3ea83cf0fe62fb4b0e95f103424652010c7d50f9e056400f825f00fe587401083cf0fe62fb401791952be215bc01cc5252b1900be00f8021079e0d04020815906ca45d49e5825f2bfe5874161978106be003457085150986559c2e2895280435894219815922ea0d7c3ea87cf003e097c2d195ff00fe16dc97e8fdd004237bc03c818902b6003428a80e30ae21c94c0b8831064100862db848102b20d949e595ff2cc5007eaff801f005e0d7c033809f00425894b2080b9050900860108725005e0d7c1b2801f02b201fcb0e809f22ea589404493cb086610dc97e964100725c8c05c9781058617147ee826b001a25cc47a803f0c6a149a010c02f06be007c03f836b013e58940448433086e590401c80b90002008400683a1002d027e1af807f02da02dc282402f803e57fc0ac961d06861534b5385390aee10ccb20924d26ea027c01780d5000e0544482894d225260642e292be81ab027c06a8c0a81b701bc61140d5803e05642bb9641249a027c01780b90276027caff800d0722001a017d5ff005e331a04fd24d003e0564b5385770866478417b8c3f007100be05c961d02b215dc21993752bfe0d0c2a6844502a2027cb928797005d027e2228151178a00be3e3894f105a1554b6c401f82b2007c2bb84332d4e152402095ff00fe5874665802f00821b5404f943d00de00ec16882472ae9027e91a93fd01f20a62017c1592426007e03f835f003e1634282401f813e0d7c1b287d50f9e007c020961d2aea074c0b6856d01aa43e4bd1974f005e036c3728e8d2d4211a410980b52b0d036e99c80672a690356b0e807f232a11ac232958701b63ce47468bed033a57c204fc35f003e056403f809f03a5007e02095ff00fe58742f884c30a9245d4b1283870f9e1f541af841312825c8c2e280d50586444402084c30dfa14ac00f87a506c1035603f97230082130c2f891952aea4f7488a851101fa089c5b495f105ca10ea01cd61d2aea43e403f919502b2117425080b7007217c4301854927b63a343e787d506be4f2c5f68b69220657c46d1843a807302dca51961d007201fc8ca8159011205b429c8577082606dc0d280d500965464af8813524ee0a8c11d82432d2a41b20b6c56d009902262a496252c8202e4033808882d30cac9aa81ea82cf1e2cb9340bd817a0a520a0c4cf0769046e3b5877708b6167a082d2b512ba45cc4b288f511ae130c2d586fb073e225c1b8936b0db21b7c23885d308e6090c4e340ef897e446c4908185030605e47798f7902264022076c2d1089900f601e844481d7075405f40bb824a0d8201ed82b08f6608492a803d0baa172c216403da4aa00f423e9821085a01041d5921b04a20ffa01ed821008200f421f88912312104201ec04108860c141cf87ab024a02ec01e839b18fa0a72074c51107e902c60f181b0801f0b6c1c682ab016208940268379075d001616d969703b6003c1bc80052605035e127849c81473ff4aee8ffa812f3bbc13f9066804f00bc0134095817e0e4c974408995c20032033c3a700a5018e2e5847a80a7014c001808900c64834018817102f205d40bb82712ce201541b282a10426530404a4053877a4e3c033806304e2022499a82d70eee0bfc139816704da014c160822f2c4e05a41ea406784e20b4415780df2d5e21ac373920d013a4cd40b382ff0eee09c404487bb00c600c49b1806712fa46e40758fbd20f2417c0ee887b05720d42033d20d02e2018c9b184b30bde0f5404b806681134834018803b0112000c138805520624bbc07c8255034e3f0415784ad008e04d483d84b3271e438c87096af2a7e035c20b906121ce0fac0dc8037046626da04ac50f21d5018ec3a80a300aa018c04a40a3a41a0d541a781d5034d027e2b687d50f9e22a4282403184da0e7401885bf00a900c601882ad073a027c00180bf012a03bc0314095800602fc05182d7271e09b43fa953f077e18b407480950325028e90682d9271e05f448980632fc9027e01882d700064e3c1ce936300aa4cd4906876b0eee05c40b6816701460d9c08d809e814754fc0bd82ba813f4cd4906816d02ce05c4001805505b20b44026819b07ca1004051403180620e7404f83bd266a07440e68a4701da013c202912e81db291c138826d266a1dac3b1822b0a0603b402d409f873a02261de8a470112092c02a4089839a4e3c1b4805480630e74136920d04e24cd417f80890bf2027c523877718ee12cc258803107aa01540a08367059208ba044c39d30ea483499a82ff0eee1dac138826d26c600ec0b8816d0bde00c463b84b30962022404b8067020a07342a3897f2fcd025e13687f508fe025a15dc5ef034d0ae6026983f0759025e04b826d2e7a50f415e416984da1fd41dd8c77096e11e41bf406784e248340b4816d266a1dac9c78067006205cca37972902f508be0189783045d0ab69b18361074a111214dc50b07050a6639681b6852b112c24c8dcc852755d40d842858a2a003213dd86527f23c0a130d5ff082901be0ea845523ce16cc03785dd30fa02fa037c1d50bba09840f1841504c2134c0f192590ed21774037426183aa620a12dcbcf191a18ec5d842378506096c19a41cb857608dc03440bb8baa)))) (q (q (ReplayFast.packedGroup 6 0x1c940f985db11ea023c64694ed08e250542a785530486292414082b480c701b40e985cf0ba2018cbff80de80c7018c0e9406d83a617442e5806d2f3e153401082b3229e066c05f820d04da1a1cb5b82b10bee4102036c1d300c616dc02084c308aa168c2e8800d017e01e48a597d3303e14040be803d011a0e441c7807f06ba0d6c96b80f3246e5be40d397f505ea01b44bf828a811b456c0dc407f96c64d740bd407984d6074a030c1d300c2172c2e88079001a02fc03f817f00c659148a5951880ff02fc0e9979f01125c8c8a780e7070e10dc171826080f3074c03085cb030a05dcbc4847a80c3018403c818502ee447cbc4851080f3074c03080410986444c07382290856442c1c3911b07c6448c17c90fd014a40fcbcf80bf02fe027c63a90091ef2546407a850d03f501860e98061017e01e4490848b2f3d01e605b8ead03a6049c03c9723139a1254440407982b213442bd40618172112c22e81d3039a000c0c28177030206dc00690091ef203d403090c100aa090409e83092316214c453835900f2446cc17857a80f33ab42a6855702aa02b40a28f4080c305dc80481811ef203d40c281d3076201fc0f0911b02aa12ac09f82f9221652b487e405181a2384a01dc003030a05e40c181b71dda3ffc7b8800d011a35f433a884100c2213ca27401b803600ec9c48041022a168c8a78026807701bc00d402781760c8200dd38900820064122847b063e061c1828363064214440ea80410026091a00cc5a300a2006cb9a80270032045c105828e80370144045803b0036091c02040518036168c28880b90e3e087c0138119022e0064028831b041601e2013c71f0172406c0c981cd03a2000c02794a322020fba00dc06f0b4606cc013851b0bce168c0d98027003609240c8816b02364d4402884d720360734027411b8036074cbba811a8323168c0d9801b03a65dd40c880b9023506ce00d81d30b46045c8a784550a92092412881c5030206ccbc485070006171410c8337008208bc103c52d09865c64b36411b808208bc29785ab08c1006e00284550b46453c00d81d32eea0d7c03884bd0b8a008404482510366081ca688041045e144c33f82728037168c013851b04e2179c095835f22be2fe40e681d12efe1dac08d91970592006a139c4c3170a01d2138c0270a36179c01040538be20b6c002836705c206c4b1581d12f4100e6029803883bf014c0ef400580a60012136c053053502a602980a882af014c0ab426b80a643da015c05300550986029859482a7014c0a9425f80a613fa00ac0530029096e029832884a3014c146400780a6001a123c053048d07de02981f68497014c4c4424980a625ea119c0532f7104ae029812a845f014c295422780a60922109c05313c908460298514841b014cbea420580a65c42101c05309f907c60298bc283bb014c52c41bd80a6306a0ddc05316dd06e60298c42836b014c2f741a580a62f2a0d1c053174d06860298c26833f014c501419d80a62de20cdc05319f106360298bd2830f014c222417b80a62e3a0b8c053165505b60298b12828f014c583413580a62682091c053186d043e0298cc68203014c5b340fd80a632d2079c05315fd038e0298c0e81bf014c64840d580a632f2034c24f00d206f410681c0813f07140c38ef30fbe17f42a28eec8113014c010812a81075ff40204081af460fc41f995472e42367a03cc04f03a202fa038c35f0422304cb5f83230d6e046402780712855017e2d5931326f1016e0ff820105c5014e92a805b00a660ac8c4847b00be0b6c29a83210262010449988fb11ce46ac1b0405f80a606340e9405b80a606340e983ab00be014c0c6982b05b604c41e7918924aa15249b185b9223243ac7cb8059073e016c12d405f80a60aac1a9405d8106020414f405380a6003202dc1d30c2a13e40a38f9680a7014c02d92552bfe102c02e86d500be20743b587690b62142403c8327030605d41d58df9024637b203cc3b11041017e92a80530daa016c02e81d32bfe017c05f806d8012248202fc05b1041017692a805b03aa098202dc053075624c490781d30bd601b40b093630fe2486c02a835d24aa57fc591805b00b21854091855121e61dd4644405ba1ce3f3c0da819f03563cec81c9003095a03042e0817702f258643ff820480a7014c02d805d07560b4414b818502fe17ac0dd405d8926016e02d805310224d8c9c4803c80b7016c8c4806c80b7608492a81d300b60e3c3dd9363047d016e3dd86fb26c6016c23d85a70292259c0f8936317fd016e2e785cb1821014e02993630c69014e9b1831f00be0c5a01fd4eb062d00e625c8305063e0c5c1a591c70ae900be00f80be8043007c02d80be803f007c0ac961d0042007cb0e81a3003e00bc0ac807f086e097c2b9861704063c6a017c01f02b201fc0178039086e097c2b986170406578c4814039803e58740d1402f803e0564b0e8021ad4e068a00fd61d003e056412f80210a9201fc30885b32bfe4d9c02e810f034d00860ac801f04be57fc03f961d0f9e1f5401087f517da014c00091952be256340d0837d02e22734308841a8043056400f825f00fe587401085b30b7a0a44308816d007a00bc00080df1bbd00be1ba89cc80430d7c1b287d50f9e056400f825f00fe5874b128433004200bc2db80b90e3e11446f781010936) (q (ReplayFast.packedGroup 6 0x543c55187710f8a15343bb81ef068609a4b77973f01ba11ec7c181633139011e033823f00ce007408f80e2802b00540ce404580322d8a01ec06f000500ee0238045038500d607d8abe806741540b081d50e2e00cc33f8755097e0394c2d83252a7a10a2019c71702c2159c32c80b330b6083c212819280570f6c1eb845e805301bc23d401d80ce001a001c067001a00f401981d3006a000c0c28179030606dc01584ad0966079c061803b0986132439680410b6e4e2400e83b1056e3c0408480290d4a3b7c4688ebe80533b1c7f78f4b027a3a6a00ec1b50a1a000c0db81d1039a00a402a8049003a402c3ff80a2803b06ac1b6801d05022b2a00ecef51d8a354c3ff82590a6e14f48b3801d06d101267fc8ee721ce044c7b3402b807a00d40c18179030a000c0e280670b4600cc0e9804b1df20ec40158021036a3b642db8f97046601048b58bb48057074c01985c5007a168c0068067006a06140bc804b1df20ec498c802b04de060c0e685e700921dac3bb842905f60f3c8b3840907ca5f9a015c0ed004a084400b94a90055012e01e8035030606140018067001a168c01985c503a6504c9ac85e7020e012402a82bf0de20a9a024c39d07620c9c0768571004a084400b813706de07b4a548e2900570d240154035807a00cc05f8049006a505c166951928de00042f3853b0312012c24583ce80972e6c15392ea806b00cc01e81d3017e012425684b3006a130c02085b7036a1434025931700020adcac691fb00ba5ac40f597c10e2e18146fa8c308097010425984ad1b1251bc441818909221254b7b860503323a6461890e6806b3a3481b910325f2071c0e4804b0a6e3624a8c8b2328de052c153910f0cd614343b181610dde0da48408419006a445411880c6809300f40198591079e00f405f817f00664bbc2c881b5009e12b425980671d9602740b980512dc6042c713817d001a074c9c48049077a2e2412a8717042a0b5443c89c304222e141f5404982fe000430c804880a31d946f7854702b25eea024c2b7009247ec00081b72712117425984ad18621c5c24782d503d607d434789c32c32561c15181fd18e627a2027c0bf00664bbc01e817f0b22019c00680f92d9a07941e78a83027603ca01ec067006601442f381d3007a16e4003403d806600f402885e70a1a003402780bf00ae14c40ac96b12b120a1caba405780b2074a027c0510a1a00f422e81d3039a074400181b7009e444414984c909965ac488c80570592465c87d95dd2211015e129824d04b241a484383df217d013e00181b703a2073401e803309a212a42569589009e442402b8f3f223208c4065841900c2401c70281af28de43ac7ba83b111a242fa030c17702ea3bc47ba813f1ad10166751845d2f4212a425691091e066194aee80a1090a43ea028c033036a0dec010803d0b8a022400181b7038a4e240e9800d00b201840288c8d1cd22efa030c00d04be038a028c799303259b44b8872d11c24fcc2b1403d80660184028802100c600f40954063836a11540e980410986444418784ad2cd209ec0bb8e0480a301840e98041098600cc28680512222039c17c83e3061e12a4256838721f64484884911900c6619491b8f0280c705dc0c090071eea03d40fd406183a6010426186fd0066171403081c503a2000c0db80630a1a5ffc028820322223a7c778860d09520d5c1c080d1121e442489090fb04861cac231917d120e233c13c87c880c7018400181b703a2074c02084c3006600840da84552cd600f48888ef122323f4c256838906ae04e479f84132242090c6b4403d8066019c0e281d3008217142d5803d040e0102030c03303a601840288021036a5e8422a830f095a59a429697b480a317142f3805080c3074c02084c30066444403084ad1e05018601984ad30ca4bbc05f40518082074c2d585a5044e5ddcc0c897311ea53b4a5f867f27ce111a019c1d300c2018c7798033223e01440368041098611ac88990fd06fe0e0421883c100fa0744b2b979f25de204a036c05100c600cc88f80611de6117403681cd000605d400681b7010a0a04420884f00fe4fe470e407fa7125ffc287406d83a65e7cb91964109ae064c05f83ed28de00241de40518066018c030978900a201b4b22946f031501b69c48003036e447c779850f05020032028d11f1de6074c02084c308d6444c87e818f03a20e02019c06100c63bcc01981d30b4601b4010911b00fe117404682330c2a402439286fb0bb607cc64688f501de153c2a987550e662924121805080ff01b4031806103a601042619113061e027c0bc93f900fe02fa04fc1d30082130c889830f0042446c04f81d10006060c1ec8357141d027e096964480db160403683cf00c601840e980ad013e05e405f81592ae6562425a409f83a60184031806d079e02b404f80b9025e591205cc1cd00065ac44e640ad88ba3bcc88d808d2012027c88989210226060c7bc409fa0121174286848321fa577488584ab03c23d040a78001032e40fca3783b11dfd02360bc8921017e4bbc03fc009034d01b62d1806300c2074c2db8041098601b4bff97d3303e02fc03f803d021e4d7406a407f83a601fc1cd833115d252fa03fc00d03a6176c65c8c0b0b5e032412b8cb116c659dc0b48c1280db1bf403080631de600cc7558ea703a6008488d82330c2a) (ReplayFast.packedGroup 6 0xc04001802b004225bc8a389270ba20004392803500ea1cc418b82c5007607340e886ad005a0ffc005847c805b000c009802700560084829897311ea53b402085b70ba200d401d81cd03a21ab422a81c50e4a1cc418b897510c2005c0168331285203fc28b81ac807717c4095402d800607340e880992cf200b49a48177012d00d60158021002617c40018fdd25fa1ae4186812a8057019c000803b2ffa00ac37f8046805700ecbfe8001008e01243928013004e414c4b988f5008a1cc401f84bf00765ff422e80350a1a25bc8a38927002e1744000800304ea00ac162800b088e1a846f084050d5e076406082e880170974a1489492f9e0f24b0688cb119e112443e800b02be24f411140498e4a004c013905312e6011401f803b2ffa117401a850d00024f9c223863128524e241e5825d228a0f24b0688cb089212bc0af894a808b004c01f84c9099612fc01d97fd006a009c8298975105e25cc00b80010e4a000c33f872d27ce111c31886810d160ed40b3977d0a9a0114023d389079501160f784fb09de117444285d10fd20974015828920aa039404785a30156182c42081c7106d00fe000803b2ffa13ec27780350026009c8298975105e25bc8a38971113625cc47a80170ba21c9400187bb0e6601d4121867f27ce111c3d084cf0d120ed40b3854d0c1e071c0e49389106a0f2c45383d704ba12bc1ac82f313160cf201dc003002e004c013905312e623d402094ed0cfe130c2e885f1000200ec2888aa90a9a4f9c0b38141088d00ee0208013004e414c4b988f529da1c9423882430586130c286897510c2235c2e880030f765ffc8a5914f0bce056c2d1817f007611bc55485c7137a109c0a19400806b00d437e86ff00824e241e140358002117c01a8013004e414c4b988f511ae174401ec5010fe6000c3d880130be2453c2f397fd0b46010426194ed078e2aa433f854d063900d6000845f0026009c829897311ea00d429394ed010500d6000981f08bd005e00b80278062157a00bc0170a1a1e8c009905312e2226c001835f0686009c1b093f5063d005e022801700060d7c00985d100021c941e580670055005e022801320a625cc47a800306be1c9401f804108e20b0c00b97ff007a00d200bc0130ba21c941ee83c507ae005a01fc01320a625bc8a383012ffa0f7401f847c808b000402384af093e5ff40224047a7121e94009905312e2226c4b988f500060d941af83430002010426194ed0cfe01141ed845731361ec49f3821d088e133c1da878b05a624d43ec40458026414c4b988f50e4a010423882c3098625d441783430ba200d401e81c500ce5ffc1d8860d003616ea01ec00306ce01141de803d00110116a8c9237229500f600985f10bce12b4a8c80890a4a505a01ac0130082130c2e885f12226438c2f383b12a32022429292f88067074c0ea8021019a085a000c0670002175c2be855f002617c4829880d12de23fc8a3803302c604dc074836127122eb4287403380ce000418240138006074c0ea8012803b108c00140138026006600180210121005e033847c8003005c033800100320074010807303a624442d38b9d277e2cfa00ec019002e1e8400080670006007401981d303aa0c6200cc0170f42175c000843d0082019c2be8019003a00cc2f081d2806724440a64019836a075400c401d8bae10f40208017245625bc416938900ce47c400180a70c6a099c0e94019804206d426981e88003019c2eb922b12e6249cbe6896f23e225c444d87a1087a0104001808b06be2e140e980190b4e0474a1f874d0e9e45b40ae85870002076c001400180064e240338acb173a2e141af8001012627b4001808b03a6175c2be8725036a2ffc36a81251d2a47647d485530a9e08d411082c702ca20aa00bc0170f4a175c21e80410006019c9c4801d20fa00641af8634803b175c21e80412712019c0018c07003a074c08e916d14720d7c61d8002803b000c0ea84d301a600840f44019922203ac0e940178bae10f4020872500ce4e2455f80871739000e001801d008e019c00b9389008221bc00c80db0032005c0278047003a0e8c024896f105a357c02298408033011c00e8017009e019c39280030f3200cc1d1885d009225bc4169841003208fa019d3890096019c4ae912900a9005e0278067008e1c9400e800300a200d402a897312de20b49c08057180a011c001801d00ce014400b80350df601544b9804f12de20b4c2085a312e2238447a8799007a17cc020803306ba0d6c27180ce80af48ec5654055923e0154c0c403580a2011c392801d010e00d200bc04700a2013c00e800300ae25bc416938102a6013c00e8003008e014402b896f105a4e044b8889b0f32019c3928017074a016433f8687180e017455383491286626c22081a880bb103c11f4059803a011c027800300a2015c033896f105a4e044b888e1002e4e5c11f405780ce247c8959819074601562eb806f173d01460278067008e1c9400e8afb010e0154012938112ba44a40284055808e00743928afb010e609a028c91f1745013e03380470e4a00743be81511a9e4a9cc04808715f5012e020806f0be501260238003123e5fac89585d700de2f3a023c06701c607c4087801d049651143cf80f3003a011c00c940512c623841b5824b0df6000c0ea938905a2602402080fd0d1a))) (q (q (ReplayFast.packedGroup 6 0x30e4619400f8b56017c30681b912162454a4b400b8b96173c2e881a12ffe06f2004c001000e074c16d8131008216ac00285c904ea002c0068001097e001403381c505b604c40208003000e074c0048025042201ac02f400980020b6c098804100b6040c004400b80020b6c0db81d1039a06c41fb867f001a09f44478bba80131c1c2d58ba301c2068a002c001017e002c00282db077a04c4001800f00ce00442f3914b25de0022008c00703a601042d583cf015212b406e9864801f000405f800b000e000c02d8d4f097e001416d81d3026201042d5800d2566259c417806703a608fc1c78f9700f200d2005c001000a02fc16d81310082000c0e997a10382248418386e5047a149416a812111062c8c0219417032a50f4a95400580020b6c04a80038002000c1b2800f000a0e5c1008935003d00160008003000a0d9c00582db03a6014c0d883e1079e179c0e5400580020d9c16d80c1000a0132007c00100060d9c1b282db03a20c34002c1ff05c1000e000800305b602fc0e681d106f205e400582e10fc215741854003800200440008013000a0b6c00381d306721f8481d85990b72000c1e6826517ba0e74033800f223e17442e5825b042626ac0d040138002171400282db000e074c00981b10fc212fc2a68017079a15ac5ee80bf038a002c02085ab0c125c1c486401780020b6c00981b10fc20c2c0174013800200461bc80be800f001c00880170026019c00081d3030e157c40688ff0f7609b418284c705e2058c07483cd001e093c0948038802f019c0c3855f0026001c008826d030e074c406839b11fe0c1418f8163229203a49c483168027004423d4007800a4e3c00340118022004c0c3831f271e158a009c005063d0046033800100261eec0e981870ba20b6c00b855f002213b425d9811248a008c4bb8bbb24de0cbc26240118002061c2af81d30ba20b6c13a8303002222b44b894eb24de301c1e6822b303e101411b8283066a0ecc10d830d04ee06c425583148023061c2af80190002226c44982ef030e1e942af81d30ba209d4181926f079a004419d821d054a04344da83a8802300040e98187079a17442af926f0f4a224c46f82ef0f761fa41a18347068a006c008878703f213dc9f291410626108407b869d117e0442008c00100220ea200dc00104ea0c0c086801180f602fc17e97ff0021004e00b806703a6061c2e8855f002600664b7914729d60c1200bc3170002098a009c18727c2061ca018410800b00040458004801700041278069039e0b9a001c0210fc100060018001030d000e03380030002038c2e480f28007000c005835f18ba01c482a81610032074c00080672712010400b801b002611ec07185cb31a5005e00b800101bd006e28085210bce0204bfc809a80171bec000801d00ce009c3c2800b2296453c0ad817f05a20a5c1ce931d01c5002e9c4801903a60104261800b004e27444b288f511ae019c00e8001005207dc3c280010342006c0c6402980061ec43c596bf0e324e1c05280b52a1624d499740278002040200ec017000206ec00e8067037900763c280170002069400c81d3071e04141164019803a006200bc01700174e24005804103a616a401440178a1a009c01580170df6000c04581d30ffa259c41789631136259446b830300021eec9c48041098611bc2e786070c1a077407181f10a9e0724179820526fe202c91c402b8006022cb3884e900420942013c0170a1a000c01993890082019c000810101c607c400dc38f0209005e3c1800103be004e000800300e203f2005c5ab0459000600b87250026000400d80212712000c2f8844f0b6e002c0138923010e00ac555402780161c9400980010036008400185f1004e48fc4b7882d2712113c2db8301159644c459f802b81320222013c30127122ffc0438aee8037010400d80311709006e01580130986002c2d587250036009c0058013127224dc4169129256a1d2c8e9402b8026130c00585ab00021bec2f8872500061eec1ce80210ba2414c2e38aa903e601d44b8896f038a071c0e4842711ae23d433f889b11ce20b42378471256a2744121877b0e9a1d2c3a787d90ed61da4015940100ca48e4599835f0daa457c22a8251005a1682015c0f114490006005801300061ec4015839d000254c44b9896f11ea20b401d80410b56130ca7692b50cfe1dec3ec854d0ba22aa201dd7fd002d0006000847b00560e74009905312de20b44b988f511ae174400586fb2ffa010401e833f177500ae00b800b00265ff402085ab0e4a17440f997ff11ea009e4d983bc802f000423d400b800211ec01580210026009c8298975105e174400593890082130c00b80358be2183c30381c50b4604aa00dc1c50b8d005e005802b0042004c013905312ea2184417897311ea005c2e88003098653b433f977f29a25fa422a8035038a18342d1801b00ee167a01ac00b00560084009802720a625cc47a94ed0e4a11c421384c3098e09d446b85f10256168c23785c7038e07243b3402d8bea12b477e400b800600ac01080172836000c01580130be2008422a87f3004e414c4ba886112e623d400b85d129da01042db800b2efe53449a4816b04a205bc8af802d097e01d437b8fdd0dea1e2c0628bab2ef900b60ad803b038a05dc05e81be8017004c013905312e623d4a7680410b6e) (ReplayFast.packedGroup 3 0x1c0e98131008216ac3838005038a07340e88067036e0024005800d001e12fc06c84c103620fdc33f823915ea223c19f8037047625744b39129105e182c0088171026a15641674011a4562bda007c5ab00be183456b8171121a242c1d1882d22524ad43a58816801b00040e282db044a0c1c25f80af0c1a257c0a4400b8002019c16d85cb0b9e1744005800d071e003c112830708f602bcbff81ba801f05b4bff81468013000416d81b7000a019c0e881cd038a001c09880410e0e074c2d580030b920024005800f097e036426081b107ee19fc11c8c0702ae1ea400881b9033e048c4cc888f0ab24c52008c3a5244a)) (q (ReplayFast.packedGroup 2 0xccc1dc8007024d00460018009001e0014000806f055208f400a400f8012002c0018001001d0036004800b00060004006800fb0de0fa40f4813305d50036002831e80170754001400980020b6a002c0010006001416d80b0800f000405b80d6800b000c00081e30606162c0ea962b017d000e000800305b6) (ReplayFast.packedGroup 1 0x580bf0002000c00480b1000a003c0008003002200340038041068619fc0eb8d4f16c601bc3af92f50be5001e00580030012000420685bd0412)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41399 : (runProg 6 (evenMask 217) (s41399,get4 s41399 0) p41399).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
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
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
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
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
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
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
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
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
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
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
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
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6707 := (m.poolC false [46, 63] [60] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h42 h64 h78 h87 h91 h94 h96 h103 h106 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u23 := (R u87 Z1129 87)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u119 := (R u117 (R u103 (R u87 Z2848 87) 103) 117)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s41399 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3181 u64 64),Z7389,(R u1 Z4 1)⟩,⟨Z890,Z4416,Z890,Z890⟩,⟨(R u103 Z1792 103),(R (R Z5543 u42 42) u106 106),(R u103 Z1792 103),(R u103 Z1792 103)⟩,⟨Z2467,Z6374,Z2467,Z2467⟩⟩,⟨⟨(R u68 Z171 68),Z3527,(R (R Z7622 u64 64) u128 128),(R u68 Z171 68)⟩,⟨Z1090,Z4674,Z1090,Z1090⟩,⟨Z1959,Z5707,Z1959,Z1959⟩,⟨Z2667,(R (R Z6652 u64 64) u128 128),Z2667,Z2667⟩⟩,⟨⟨(R u65 Z421 65),Z3741,Z7821,(R u65 Z421 65)⟩,⟨(R Z1282 u91 91),Z5157,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u121 Z2121 121),Z5836,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u53 Z2758 53),Z6908,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u78 Z689 78),Z4128,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1490,Z5404,Z1490,Z1490⟩,⟨Z2299,Z6126,Z2299,Z2299⟩,⟨(R u57 Z2950 57),Z7179,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z3261 u119 119) u128 128),Z7435,(R u65 Z26 65)⟩,⟨Z932,Z4510,Z932,Z932⟩,⟨(R u4 Z1834 4),Z5562,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2495,Z6442,Z2495,Z2495⟩⟩,⟨⟨(R u65 Z219 65),Z3582,(R (R Z7681 u64 64) u128 128),(R u65 Z219 65)⟩,⟨(R Z1126 u94 94),Z4720,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1976,(R (R Z5768 u42 42) u106 106),Z1976,Z1976⟩,⟨Z2694,(R (R Z6698 u64 64) u128 128),Z2694,Z2694⟩⟩,⟨⟨Z503,Z3784,(R (R Z7851 u64 64) u128 128),Z503⟩,⟨Z1334,Z5185,Z1334,Z1334⟩,⟨Z2213,Z5864,Z2213,Z2213⟩,⟨Z2805,Z6956,Z2805,Z2805⟩⟩,⟨⟨(R u15 Z712 15),Z4187,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1566,(R Z5424 u91 91),Z1566,Z1566⟩,⟨Z2347,Z6190,Z2347,Z2347⟩,⟨(R u57 Z3010 57),Z7220,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3375,(R (R Z7488 u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z987 4),(R (R Z4572 u42 42) u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u53 Z1877 53),Z5584,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2573,Z6514,Z2573,Z2573⟩⟩,⟨⟨(R u103 (R u87 Z317 87) 103),Z3633,(R (R Z7731 u64 64) u128 128),(R u103 (R u87 Z317 87) 103)⟩,⟨(R (R u87 Z1181 87) u119 119),(R Z5094 u91 91),(R (R u87 Z1181 87) u119 119),(R (R u87 Z1181 87) u119 119)⟩,⟨Z2041,(R (R Z5784 u42 42) u106 106),Z2041,Z2041⟩,⟨Z2714,Z6749,Z2714,Z2714⟩⟩,⟨⟨(R u4 Z563 4),Z3833,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1367,Z5331,Z1367,Z1367⟩,⟨Z2236,Z5986,Z2236,Z2236⟩,⟨(R (R Z2906 u119 119) u128 128),(R (R Z7035 u64 64) u128 128),(R (R Z2906 u119 119) u128 128),(R (R Z2906 u119 119) u128 128)⟩⟩,⟨⟨(R u15 Z730 15),Z4308,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R (R Z5471 u42 42) u91 91) u106 106),(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨(R u78 Z2394 78),Z6258,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3072,(R (R Z7264 u64 64) u128 128),Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3465,(R (R Z7538 u64 64) u128 128),(R u4 Z155 4)⟩,⟨(R u53 Z1043 53),Z4602,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1926,Z5687,Z1926,Z1926⟩,⟨Z2613,Z6578,Z2613,Z2613⟩⟩,⟨⟨(R u68 Z367 68),Z3697,(R (R Z7781 u64 64) u128 128),(R u68 Z367 68)⟩,⟨Z1221,Z5131,Z1221,Z1221⟩,⟨(R u103 Z2066 103),Z5809,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u53 Z2736 53),(R Z6845 u94 94),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u15 Z614 15),Z3875,(R u15 Z614 15),(R u15 Z614 15)⟩,⟨Z1435,(R (R Z5378 u42 42) u106 106),Z1435,Z1435⟩,⟨(R Z2268 u42 42),Z6054,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u121 Z2933 121),(R Z7128 u94 94),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z833,(R Z4363 u91 91),Z833,Z833⟩,⟨(R Z1736 u42 42),(R Z5500 u91 91),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u103 Z2432 103),Z6316,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨(R Z3103 u128 128),(R (R Z7306 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z3206 u94 94) u128 128),(R (R Z7396 u64 64) u128 128),(R u1 Z12 1)⟩,⟨Z899,(R (R Z4474 u42 42) u106 106),Z899,Z899⟩,⟨(R u103 Z1802 103),(R (R Z5547 u42 42) u106 106),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2476,Z6390,Z2476,Z2476⟩⟩,⟨⟨Z175,Z3546,(R (R Z7631 u64 64) u128 128),Z175⟩,⟨Z1099,Z4684,Z1099,Z1099⟩,⟨Z1964,(R (R Z5756 u42 42) u106 106),Z1964,Z1964⟩,⟨Z2672,Z6666,Z2672,Z2672⟩⟩,⟨⟨(R u65 Z428 65),Z3756,(R (R Z7829 u64 64) u128 128),(R u65 Z428 65)⟩,⟨Z1300,Z5165,Z1300,Z1300⟩,⟨(R u121 Z2128 121),Z5842,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u53 Z2762 53),Z6917,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4143,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R Z1498 u94 94),Z5408,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2318,Z6146,Z2318,Z2318⟩,⟨(R u121 Z2973 121),Z7188,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3321,(R Z7449 u94 94),(R u65 Z30 65)⟩,⟨(R Z942 u23 23),(R (R Z4557 u42 42) u106 106),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u68 Z1848 68),Z5568,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2504 u128 128),Z6466,(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨(R Z249 u14 14),Z3589,(R (R Z7687 u64 64) u128 128),(R Z249 u14 14)⟩,⟨(R u87 Z1157 87),Z5076,(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨(R u103 Z2008 103),(R (R Z5772 u42 42) u106 106),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2698,(R (R Z6706 u64 64) u128 128),Z2698,Z2698⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z3792,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1338,Z5190,Z1338,Z1338⟩,⟨Z2217,Z5868,Z2217,Z2217⟩,⟨Z2859,(R (R Z6991 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u15 Z716 15),Z4259,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u96 Z1583 96),(R (R (R Z5444 u42 42) u91 91) u106 106),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2356,Z6214,Z2356,Z2356⟩,⟨(R u57 Z3014 57),Z7235,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3382,(R (R Z7511 u64 64) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1002 68),(R (R Z4579 u42 42) u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1893 u39 39),(R (R Z5664 u42 42) u106 106),(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨Z2585,(R (R Z6530 u64 64) u128 128),Z2585,Z2585⟩⟩,⟨⟨(R u4 Z339 4),Z3642,(R Z7746 u94 94),(R u4 Z339 4)⟩,⟨(R (R Z1203 u23 23) u32 32),Z5103,(R (R Z1203 u23 23) u32 32),(R (R Z1203 u23 23) u32 32)⟩,⟨Z2047,(R (R Z5788 u42 42) u106 106),Z2047,Z2047⟩,⟨Z2718,Z6781,Z2718,Z2718⟩⟩,⟨⟨(R u68 Z577 68),Z3840,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1398,Z5336,Z1398,Z1398⟩,⟨Z2240,Z6010,Z2240,Z2240⟩,⟨(R (R Z2910 u119 119) u128 128),(R (R Z7052 u64 64) u128 128),(R (R Z2910 u119 119) u128 128),(R (R Z2910 u119 119) u128 128)⟩⟩,⟨⟨(R u15 Z767 15),Z4312,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u1 Z1672 1),(R Z5479 u91 91),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2404,Z6274,Z2404,Z2404⟩,⟨Z3076,(R (R Z7277 u64 64) u128 128),Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3472,(R (R Z7563 u64 64) u128 128),(R u68 Z159 68)⟩,⟨(R u117 Z1059 117),Z4624,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1939,Z5693,Z1939,Z1939⟩,⟨Z2623,Z6602,Z2623,Z2623⟩⟩,⟨⟨(R u68 Z377 68),Z3722,Z7791,(R u68 Z377 68)⟩,⟨(R u96 Z1226 96),Z5135,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2071,Z5821,Z2071,Z2071⟩,⟨(R u117 Z2741 117),(R (R Z6862 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u78 Z631 78),Z3879,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z1444 u91 91),Z5382,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2276,Z6078,Z2276,Z2276⟩,⟨(R u121 Z2937 121),Z7149,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z849 65),Z4374,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1750,(R Z5505 u91 91),Z1750,Z1750⟩,⟨Z2439,Z6330,Z2439,Z2439⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7342 u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3211,Z7408,(R u1 Z16 1)⟩,⟨Z908,Z4484,Z908,Z908⟩,⟨Z1815,Z5551,Z1815,Z1815⟩,⟨Z2481,Z6402,Z2481,Z2481⟩⟩,⟨⟨(R u1 Z182 1),Z3563,(R Z7649 u94 94),(R u1 Z182 1)⟩,⟨Z1108,Z4690,Z1108,Z1108⟩,⟨Z1968,(R (R Z5760 u42 42) u106 106),Z1968,Z1968⟩,⟨Z2679,Z6678,Z2679,Z2679⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z3762,(R (R Z7839 u64 64) u128 128),(R (R Z462 u14 14) u42 42)⟩,⟨Z1312,Z5170,Z1312,Z1312⟩,⟨Z2193,Z5854,Z2193,Z2193⟩,⟨(R u117 Z2782 117),(R (R Z6931 u64 64) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R (R Z4152 u42 42) u106 106),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1509,Z5412,Z1509,Z1509⟩,⟨Z2325,Z6162,Z2325,Z2325⟩,⟨(R u121 Z2979 121),Z7194,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3341,(R (R Z7460 u64 64) u128 128),(R u65 Z34 65)⟩,⟨Z970,(R (R Z4561 u42 42) u106 106),Z970,Z970⟩,⟨(R u68 Z1857 68),Z5573,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6482,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u78 Z262 78),Z3595,(R Z7695 u94 94),(R u78 Z262 78)⟩,⟨(R u87 Z1163 87),Z5081,(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨(R u103 Z2018 103),(R (R Z5776 u42 42) u106 106),(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨Z2703,(R (R Z6712 u64 64) u128 128),Z2703,Z2703⟩⟩,⟨⟨Z546,Z3803,Z546,Z546⟩,⟨Z1346,(R Z5315 u91 91),Z1346,Z1346⟩,⟨Z2222,Z5954,Z2222,Z2222⟩,⟨(R Z2881 u64 64),(R (R Z7008 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u15 Z720 15),(R (R Z4276 u42 42) u106 106),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u96 Z1638 96),(R Z5451 u91 91),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2377,(R (R Z6230 u64 64) u128 128),Z2377,Z2377⟩,⟨(R u121 Z3028 121),Z7244,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3417,(R (R Z7521 u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1010 68),(R (R Z4583 u42 42) u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1907 117),(R (R Z5668 u42 42) u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2601,(R Z6542 u94 94),Z2601,Z2601⟩⟩,⟨⟨(R u4 Z346 4),Z3651,(R Z7756 u94 94),(R u4 Z346 4)⟩,⟨(R u96 (R u87 Z1210 87) 96),Z5108,(R u96 (R u87 Z1210 87) 96),(R u96 (R u87 Z1210 87) 96)⟩,⟨(R u103 Z2057 103),Z5794,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u53 Z2725 53),Z6798,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z586 68),Z3860,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1410,Z5355,Z1410,Z1410⟩,⟨Z2248,(R (R Z6026 u64 64) u128 128),Z2248,Z2248⟩,⟨(R u57 Z2921 57),Z7086,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R Z4334 u91 91),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u65 Z1694 65),(R Z5486 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u15 Z2411 15),Z6286,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨Z3092,Z7287,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3489,Z7575,(R u68 Z163 68)⟩,⟨(R u117 Z1067 117),Z4643,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1947,Z5697,Z1947,Z1947⟩,⟨Z2648,(R (R Z6626 u64 64) u128 128),Z2648,Z2648⟩⟩,⟨⟨Z387,Z3729,Z7799,Z387⟩,⟨(R u57 Z1242 57),(R (R Z5149 u42 42) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2082,Z5826,Z2082,Z2082⟩,⟨(R u117 Z2750 117),(R (R Z6880 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u78 Z635 78),Z3883,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1469,Z5390,Z1469,Z1469⟩,⟨(R Z2289 u106 106),Z6094,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u121 Z2941 121),(R (R Z7162 u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z871,(R (R Z4384 u42 42) u106 106),Z871,Z871⟩,⟨(R Z1763 u106 106),(R (R Z5522 u42 42) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2454,Z6342,Z2454,Z2454⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7359 u94 94),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3235 u64 64),(R (R Z7422 u64 64) u128 128),(R u65 Z21 65)⟩,⟨Z915,Z4494,Z915,Z915⟩,⟨(R u4 Z1827 4),Z5557,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2487,Z6422,Z2487,Z2487⟩⟩,⟨⟨(R u65 Z207 65),Z3574,(R (R Z7666 u64 64) u128 128),(R u65 Z207 65)⟩,⟨Z1121,Z4706,Z1121,Z1121⟩,⟨Z1972,(R (R Z5764 u42 42) u106 106),Z1972,Z1972⟩,⟨Z2684,(R (R Z6688 u64 64) u128 128),Z2684,Z2684⟩⟩,⟨⟨(R u78 Z478 78),Z3778,(R (R Z7845 u64 64) u128 128),(R u78 Z478 78)⟩,⟨Z1322,Z5177,Z1322,Z1322⟩,⟨Z2206,Z5860,Z2206,Z2206⟩,⟨(R u117 Z2786 117),Z6937,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u15 Z708 15),Z4172,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R (R Z1524 u14 14) u32 32),Z5417,(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨Z2342,Z6174,Z2342,Z2342⟩,⟨(R u57 Z3000 57),Z7200,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3355,(R (R Z7482 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z980 4),(R (R Z4566 u42 42) u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1863 68),Z5577,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6494 u94 94),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u78 Z274 78),Z3603,(R (R Z7717 u64 64) u128 128),(R u78 Z274 78)⟩,⟨(R (R u87 Z1177 87) u119 119),Z5087,(R (R u87 Z1177 87) u119 119),(R (R u87 Z1177 87) u119 119)⟩,⟨(R (R u103 Z2027 103) u119 119),(R (R Z5780 u42 42) u106 106),(R (R u103 Z2027 103) u119 119),(R (R u103 Z2027 103) u119 119)⟩,⟨Z2707,(R Z6738 u94 94),Z2707,Z2707⟩⟩,⟨⟨(R u4 Z555 4),Z3827,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1358,(R Z5325 u91 91),Z1358,Z1358⟩,⟨Z2230,Z5970,Z2230,Z2230⟩,⟨Z2897,(R (R Z7026 u64 64) u128 128),Z2897,Z2897⟩⟩,⟨⟨(R u15 Z724 15),Z4292,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R (R Z5466 u42 42) u91 91) u106 106),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨(R u78 Z2384 78),Z6238,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R Z3050 u91 91),Z7260,(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3424,(R Z7528 u94 94),(R u4 Z147 4)⟩,⟨(R u68 Z1016 68),(R (R Z4587 u42 42) u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1914 117),Z5675,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2608,(R Z6558 u94 94),Z2608,Z2608⟩⟩,⟨⟨(R u4 Z353 4),Z3677,(R (R (R Z7765 u64 64) u94 94) u128 128),(R u4 Z353 4)⟩,⟨(R u96 (R u87 Z1216 87) 96),Z5113,(R u96 (R u87 Z1216 87) 96),(R u96 (R u87 Z1216 87) 96)⟩,⟨(R u103 Z2061 103),Z5800,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u53 Z2729 53),Z6823,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z592 68),Z3866,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1420 u32 32),(R (R Z5373 u42 42) u106 106),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2261,Z6038,Z2261,Z2261⟩,⟨(R u57 Z2929 57),(R (R Z7117 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u96 Z804 96),(R Z4350 u91 91),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1718,(R Z5493 u91 91),Z1718,Z1718⟩,⟨(R u15 Z2420 15),Z6302,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨(R Z3099 u128 128),Z7296,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3498,Z7602,(R u68 Z167 68)⟩,⟨Z1079,Z4660,Z1079,Z1079⟩,⟨Z1951,Z5701,Z1951,Z1951⟩,⟨(R Z2661 u119 119),Z6638,(R Z2661 u119 119),(R Z2661 u119 119)⟩⟩,⟨⟨(R u1 Z398 1),Z3735,(R (R Z7807 u64 64) u128 128),(R u1 Z398 1)⟩,⟨(R u121 Z1270 121),(R (R Z5153 u42 42) u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2099 57),Z5831,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u53 Z2754 53),Z6901,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u78 Z682 78),(R Z3914 u91 91),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1473,Z5396,Z1473,Z1473⟩,⟨Z2293,Z6110,Z2293,Z2293⟩,⟨(R u121 Z2945 121),(R (R Z7171 u64 64) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z882,Z4400,Z882,Z882⟩,⟨(R Z1787 u39 39),Z5526,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2459,Z6354,Z2459,Z2459⟩,⟨Z3175,(R (R Z7369 u64 64) u128 128),Z3175,Z3175⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3182 u64 64),(R (R Z7391 u64 64) u128 128),(R u1 Z8 1)⟩,⟨Z894,Z4417,Z894,Z894⟩,⟨(R u103 Z1796 103),(R (R Z5544 u42 42) u106 106),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2469,Z6378,Z2469,Z2469⟩⟩,⟨⟨(R u68 Z172 68),Z3530,Z7625,(R u68 Z172 68)⟩,⟨Z1093,Z4676,Z1093,Z1093⟩,⟨Z1961,(R (R Z5753 u42 42) u106 106),Z1961,Z1961⟩,⟨Z2668,Z6654,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z422 65),Z3745,(R (R Z7822 u64 64) u128 128),(R u65 Z422 65)⟩,⟨Z1288,Z5158,Z1288,Z1288⟩,⟨(R u121 Z2123 121),Z5837,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u53 Z2759 53),Z6913,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u78 Z691 78),Z4134,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R Z1495 u94 94),Z5405,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2302,(R Z6130 u94 94),Z2302,Z2302⟩,⟨(R u57 Z2951 57),Z7184,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3263 u119 119),Z7438,(R u65 Z27 65)⟩,⟨(R Z938 u23 23),(R (R Z4554 u42 42) u106 106),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u4 Z1836 4),Z5563,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2498,(R (R Z6446 u64 64) u128 128),Z2498,Z2498⟩⟩,⟨⟨Z225,Z3583,(R (R Z7684 u64 64) u128 128),Z225⟩,⟨(R Z1127 u94 94),Z4728,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u103 Z2004 103),(R (R Z5769 u42 42) u106 106),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2695,(R (R Z6700 u64 64) u128 128),Z2695,Z2695⟩⟩,⟨⟨(R u15 Z505 15),Z3786,(R (R Z7852 u64 64) u128 128),(R u15 Z505 15)⟩,⟨(R Z1335 u94 94),Z5186,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2214,Z5865,Z2214,Z2214⟩,⟨(R u53 Z2807 53),(R (R Z6958 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u15 Z713 15),Z4188,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u15 Z1569 15),(R Z5428 u91 91),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2348,(R Z6194 u94 94),Z2348,Z2348⟩,⟨(R u57 Z3011 57),Z7222,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨Z88,Z3376,Z7499,Z88⟩,⟨(R u4 Z989 4),(R (R Z4574 u42 42) u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u53 Z1879 53),Z5585,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2576,Z6518,Z2576,Z2576⟩⟩,⟨⟨(R u103 (R u87 Z323 87) 103),Z3635,(R (R Z7732 u64 64) u128 128),(R u103 (R u87 Z323 87) 103)⟩,⟨Z1182,(R Z5095 u91 91),Z1182,Z1182⟩,⟨Z2044,(R (R Z5785 u42 42) u106 106),Z2044,Z2044⟩,⟨Z2715,Z6761,Z2715,Z2715⟩⟩,⟨⟨(R u4 Z564 4),Z3835,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1394,Z5332,Z1394,Z1394⟩,⟨Z2237,(R Z5990 u94 94),Z2237,Z2237⟩,⟨(R (R Z2907 u119 119) u128 128),(R (R Z7036 u64 64) u128 128),(R (R Z2907 u119 119) u128 128),(R (R Z2907 u119 119) u128 128)⟩⟩,⟨⟨(R u15 Z731 15),Z4309,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1659,(R (R (R Z5472 u42 42) u91 91) u106 106),Z1659,Z1659⟩,⟨(R Z2395 u106 106),Z6260,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R Z3073 u64 64),(R (R Z7271 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3469,(R (R Z7551 u64 64) u128 128),(R u4 Z156 4)⟩,⟨(R u117 (R u87 Z1053 87) 117),Z4604,(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨Z1931,Z5688,Z1931,Z1931⟩,⟨Z2618,Z6590,Z2618,Z2618⟩⟩,⟨⟨(R u68 Z371 68),Z3716,(R (R Z7786 u64 64) u128 128),(R u68 Z371 68)⟩,⟨(R u96 Z1222 96),Z5132,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2067,Z5812,Z2067,Z2067⟩,⟨(R u117 Z2738 117),(R (R (R Z6847 u64 64) u94 94) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u15 Z615 15),Z3876,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1436,(R (R Z5379 u42 42) u106 106),Z1436,Z1436⟩,⟨Z2273,Z6058,Z2273,Z2273⟩,⟨(R u121 Z2934 121),(R Z7134 u94 94),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4364 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1738 u42 42),(R Z5501 u91 91),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2433,Z6318,Z2433,Z2433⟩,⟨(R Z3104 u128 128),(R (R Z7319 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z3207 u94 94) u128 128),(R (R Z7397 u64 64) u128 128),(R u1 Z13 1)⟩,⟨Z901,(R (R Z4475 u42 42) u106 106),Z901,Z901⟩,⟨(R u103 Z1803 103),(R (R Z5548 u42 42) u106 106),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R Z2477 u64 64),Z6394,(R Z2477 u64 64),(R Z2477 u64 64)⟩⟩,⟨⟨(R u1 Z176 1),Z3547,(R (R Z7632 u64 64) u128 128),(R u1 Z176 1)⟩,⟨Z1101,Z4685,Z1101,Z1101⟩,⟨Z1965,(R (R Z5757 u42 42) u106 106),Z1965,Z1965⟩,⟨Z2673,(R (R Z6670 u64 64) u128 128),Z2673,Z2673⟩⟩,⟨⟨(R u65 Z430 65),Z3758,(R (R Z7831 u64 64) u128 128),(R u65 Z430 65)⟩,⟨Z1302,Z5166,Z1302,Z1302⟩,⟨(R Z2131 u106 106),Z5843,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u53 Z2763 53),Z6921,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u78 Z700 78),(R (R Z4149 u42 42) u106 106),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1499,Z5409,Z1499,Z1499⟩,⟨Z2319,Z6150,Z2319,Z2319⟩,⟨(R u121 Z2974 121),Z7191,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3323,(R Z7450 u94 94),(R u65 Z31 65)⟩,⟨(R u87 Z950 87),(R (R Z4558 u42 42) u106 106),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u68 Z1851 68),Z5569,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2505 u128 128),Z6470,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R Z250 u14 14),Z3591,(R Z7688 u94 94),(R Z250 u14 14)⟩,⟨(R u87 Z1158 87),(R (R Z5078 u42 42) u106 106),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨(R u103 Z2010 103),(R (R Z5773 u42 42) u106 106),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2699,(R (R Z6707 u64 64) u128 128),Z2699,Z2699⟩⟩,⟨⟨(R Z543 u91 91),Z3793,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R Z1339 u94 94),Z5191,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2219,Z5869,Z2219,Z2219⟩,⟨Z2866,(R Z6998 u94 94),Z2866,Z2866⟩⟩,⟨⟨(R u15 Z717 15),Z4268,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u96 (R u87 Z1588 87) 96),(R Z5446 u91 91),(R u96 (R u87 Z1588 87) 96),(R u96 (R u87 Z1588 87) 96)⟩,⟨Z2362,Z6218,Z2362,Z2362⟩,⟨(R u57 Z3015 57),(R (R Z7237 u64 64) u128 128),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3412,(R Z7512 u94 94),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1004 68),(R (R Z4580 u42 42) u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 (R u103 Z1900 103) 117),(R (R Z5665 u42 42) u106 106),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨Z2598,(R (R Z6532 u64 64) u128 128),Z2598,Z2598⟩⟩,⟨⟨(R u4 Z340 4),Z3644,(R (R (R Z7747 u64 64) u94 94) u128 128),(R u4 Z340 4)⟩,⟨(R Z1205 u23 23),(R (R Z5105 u42 42) u106 106),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2050,Z5789,Z2050,Z2050⟩,⟨(R u53 Z2721 53),Z6787,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z580 68),Z3854,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1403,Z5338,Z1403,Z1403⟩,⟨Z2241,Z6014,Z2241,Z2241⟩,⟨(R u57 Z2914 57),(R (R Z7067 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z4324 u91 91),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1680,(R Z5480 u91 91),Z1680,Z1680⟩,⟨(R u15 Z2405 15),Z6278,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨Z3086,(R (R Z7282 u64 64) u128 128),Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3477,(R (R Z7565 u64 64) u128 128),(R u68 Z160 68)⟩,⟨(R u117 (R u87 Z1062 87) 117),Z4632,(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z1942,Z5694,Z1942,Z1942⟩,⟨Z2634,Z6606,Z2634,Z2634⟩⟩,⟨⟨(R u68 Z378 68),Z3725,(R (R Z7793 u64 64) u128 128),(R u68 Z378 68)⟩,⟨(R u96 Z1228 96),Z5136,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2072,Z5822,Z2072,Z2072⟩,⟨(R u117 Z2747 117),(R (R Z6868 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u78 Z632 78),Z3880,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1447,Z5383,Z1447,Z1447⟩,⟨Z2278,Z6082,Z2278,Z2278⟩,⟨(R u121 Z2938 121),(R (R Z7151 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z851 65),Z4376,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1760 u106 106),(R Z5506 u91 91),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u103 Z2441 103),Z6334,(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7347,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3232 u64 64),(R (R Z7410 u64 64) u128 128),(R u1 Z17 1)⟩,⟨Z911,Z4486,Z911,Z911⟩,⟨Z1818,Z5552,Z1818,Z1818⟩,⟨Z2482,Z6406,Z2482,Z2482⟩⟩,⟨⟨(R u1 Z186 1),Z3566,(R (R (R Z7651 u64 64) u94 94) u128 128),(R u1 Z186 1)⟩,⟨Z1114,Z4692,Z1114,Z1114⟩,⟨Z1969,(R (R Z5761 u42 42) u106 106),Z1969,Z1969⟩,⟨Z2680,Z6682,Z2680,Z2680⟩⟩,⟨⟨(R Z464 u42 42),Z3763,(R (R Z7841 u64 64) u128 128),(R Z464 u42 42)⟩,⟨Z1313,Z5171,Z1313,Z1313⟩,⟨Z2194,Z5855,Z2194,Z2194⟩,⟨(R u117 Z2783 117),Z6934,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z4166,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z1518,Z5413,Z1518,Z1518⟩,⟨Z2328,(R (R Z6166 u64 64) u128 128),Z2328,Z2328⟩,⟨(R u121 Z2981 121),Z7197,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3351,(R (R Z7467 u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z973 4),(R (R Z4562 u42 42) u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1859 68),Z5574,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6486,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u78 Z263 78),Z3596,(R (R (R Z7696 u64 64) u94 94) u128 128),(R u78 Z263 78)⟩,⟨(R u87 Z1167 87),Z5082,(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨(R u103 Z2021 103),(R (R Z5777 u42 42) u106 106),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2704,Z6716,Z2704,Z2704⟩⟩,⟨⟨(R u4 Z548 4),Z3806,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1347,(R (R (R Z5317 u42 42) u91 91) u106 106),Z1347,Z1347⟩,⟨Z2224,Z5958,Z2224,Z2224⟩,⟨(R Z2883 u64 64),(R (R Z7015 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u15 Z721 15),Z4288,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u96 Z1640 96),(R Z5453 u91 91),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u78 Z2378 78),(R (R Z6232 u64 64) u128 128),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u121 Z3036 121),(R (R Z7247 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3418,(R Z7522 u94 94),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1012 68),(R (R Z4584 u42 42) u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 (R u103 Z1909 103) 117),(R (R Z5669 u42 42) u106 106),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨Z2602,(R Z6546 u94 94),Z2602,Z2602⟩⟩,⟨⟨(R u4 Z347 4),Z3663,(R (R (R Z7758 u64 64) u94 94) u128 128),(R u4 Z347 4)⟩,⟨(R u87 Z1211 87),Z5109,(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨(R u103 Z2058 103),Z5795,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u53 Z2726 53),Z6803,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z587 68),Z3861,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1415 u32 32),Z5356,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2249,(R (R Z6028 u64 64) u128 128),Z2249,Z2249⟩,⟨(R u57 Z2922 57),Z7087,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u78 Z799 78),(R Z4338 u91 91),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u65 Z1703 65),(R Z5487 u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2413,(R (R Z6290 u64 64) u128 128),Z2413,Z2413⟩,⟨Z3093,(R (R Z7289 u64 64) u128 128),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3491,(R (R Z7577 u64 64) u128 128),(R u68 Z164 68)⟩,⟨(R u117 Z1069 117),Z4644,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1948,Z5698,Z1948,Z1948⟩,⟨Z2649,(R (R Z6628 u64 64) u128 128),Z2649,Z2649⟩⟩,⟨⟨(R u1 Z389 1),Z3730,Z7801,(R u1 Z389 1)⟩,⟨(R u57 Z1248 57),(R (R Z5150 u42 42) u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2083,Z5827,Z2083,Z2083⟩,⟨(R u117 Z2751 117),(R (R Z6882 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z651 u79 79),Z3884,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1470,Z5391,Z1470,Z1470⟩,⟨(R Z2290 u106 106),(R (R Z6098 u64 64) u128 128),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 Z2942 121),(R (R Z7166 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z873,Z4392,Z873,Z873⟩,⟨(R Z1764 u106 106),Z5523,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2455,(R (R Z6346 u64 64) u128 128),Z2455,Z2455⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R (R Z7361 u64 64) u94 94) u128 128),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3237,Z7428,(R u65 Z22 65)⟩,⟨Z916,Z4496,Z916,Z916⟩,⟨(R u4 Z1828 4),Z5558,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2489,Z6426,Z2489,Z2489⟩⟩,⟨⟨(R u65 Z208 65),Z3575,(R (R Z7672 u64 64) u128 128),(R u65 Z208 65)⟩,⟨(R Z1123 u94 94),Z4708,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1973,(R (R Z5765 u42 42) u106 106),Z1973,Z1973⟩,⟨Z2690,Z6690,Z2690,Z2690⟩⟩,⟨⟨(R Z490 u106 106),Z3780,(R (R Z7847 u64 64) u128 128),(R Z490 u106 106)⟩,⟨Z1328,Z5181,Z1328,Z1328⟩,⟨Z2207,Z5861,Z2207,Z2207⟩,⟨(R u117 Z2787 117),Z6942,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u15 Z709 15),Z4176,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R (R Z1526 u14 14) u32 32),(R Z5419 u91 91),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨Z2344,Z6178,Z2344,Z2344⟩,⟨(R u57 Z3001 57),(R (R Z7201 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3357,Z7483,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z982 4),(R (R Z4567 u42 42) u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1864 68),Z5581,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6498,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z277,Z3613,(R (R Z7722 u64 64) u128 128),Z277⟩,⟨(R (R u87 Z1178 87) u119 119),(R Z5088 u91 91),(R (R u87 Z1178 87) u119 119),(R (R u87 Z1178 87) u119 119)⟩,⟨(R (R u103 Z2028 103) u119 119),(R (R Z5781 u42 42) u106 106),(R (R u103 Z2028 103) u119 119),(R (R u103 Z2028 103) u119 119)⟩,⟨Z2709,Z6740,Z2709,Z2709⟩⟩,⟨⟨(R u4 Z557 4),Z3828,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1363,(R Z5326 u91 91),Z1363,Z1363⟩,⟨Z2233,Z5974,Z2233,Z2233⟩,⟨Z2898,(R (R Z7030 u64 64) u128 128),Z2898,Z2898⟩⟩,⟨⟨(R u15 Z725 15),Z4294,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R (R Z5467 u42 42) u91 91) u106 106),(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨Z2388,Z6242,Z2388,Z2388⟩,⟨Z3052,Z7261,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3428,(R (R (R Z7530 u64 64) u94 94) u128 128),(R u4 Z152 4)⟩,⟨Z1023,(R (R Z4588 u42 42) u106 106),Z1023,Z1023⟩,⟨(R u117 Z1917 117),Z5680,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2609,(R Z6562 u94 94),Z2609,Z2609⟩⟩,⟨⟨(R u68 Z361 68),Z3691,(R (R (R Z7767 u64 64) u94 94) u128 128),(R u68 Z361 68)⟩,⟨(R u96 (R u87 Z1217 87) 96),Z5114,(R u96 (R u87 Z1217 87) 96),(R u96 (R u87 Z1217 87) 96)⟩,⟨(R u103 Z2062 103),Z5801,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u53 Z2731 53),Z6826,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z599,Z3868,Z599,Z599⟩,⟨(R u96 Z1431 96),(R (R Z5374 u42 42) u106 106),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R Z2264 u42 42),Z6042,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u121 Z2930 121),Z7119,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z811,(R Z4352 u91 91),Z811,Z811⟩,⟨Z1724,(R Z5494 u91 91),Z1724,Z1724⟩,⟨Z2428,Z6306,Z2428,Z2428⟩,⟨(R Z3100 u128 128),Z7298,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3503,(R (R Z7604 u64 64) u128 128),(R u68 Z168 68)⟩,⟨Z1081,Z4662,Z1081,Z1081⟩,⟨Z1952,Z5703,Z1952,Z1952⟩,⟨(R Z2662 u119 119),Z6642,(R Z2662 u119 119),(R Z2662 u119 119)⟩⟩,⟨⟨(R u1 Z405 1),Z3737,(R (R Z7814 u64 64) u128 128),(R u1 Z405 1)⟩,⟨(R u121 Z1271 121),(R (R Z5154 u42 42) u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2100 57),Z5833,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u53 Z2755 53),Z6902,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z3934 u42 42) u106 106),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1484,Z5401,Z1484,Z1484⟩,⟨(R Z2294 u106 106),Z6114,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z2946,(R (R Z7172 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨Z885,Z4402,Z885,Z885⟩,⟨(R Z1788 u39 39),Z5528,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2461,Z6358,Z2461,Z2461⟩,⟨Z3178,(R (R Z7376 u64 64) u128 128),Z3178,Z3178⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3183,Z7392,(R u1 Z9 1)⟩,⟨Z895,Z4418,Z895,Z895⟩,⟨(R u103 Z1797 103),(R (R Z5545 u42 42) u106 106),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2472,Z6382,Z2472,Z2472⟩⟩,⟨⟨(R u68 Z173 68),Z3531,(R (R Z7626 u64 64) u128 128),(R u68 Z173 68)⟩,⟨Z1094,Z4680,Z1094,Z1094⟩,⟨Z1962,(R (R Z5754 u42 42) u106 106),Z1962,Z1962⟩,⟨Z2669,Z6658,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z424 65),Z3746,Z7825,(R u65 Z424 65)⟩,⟨Z1290,Z5163,Z1290,Z1290⟩,⟨(R u121 Z2125 121),Z5838,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u53 Z2760 53),Z6914,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u78 Z693 78),Z4141,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R Z1496 u94 94),Z5406,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2308,Z6134,Z2308,Z2308⟩,⟨(R u57 Z2953 57),Z7185,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3317,Z7441,(R u65 Z28 65)⟩,⟨(R Z940 u23 23),(R (R Z4555 u42 42) u106 106),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u4 Z1837 4),Z5564,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2502,(R (R Z6448 u64 64) u128 128),Z2502,Z2502⟩⟩,⟨⟨Z228,Z3585,Z7685,Z228⟩,⟨(R Z1128 u94 94),(R Z5073 u91 91),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u103 Z2005 103),(R (R Z5770 u42 42) u106 106),(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨Z2696,Z6702,Z2696,Z2696⟩⟩,⟨⟨(R u15 Z512 15),Z3787,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R Z1336 u94 94),Z5188,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2215,Z5866,Z2215,Z2215⟩,⟨(R u53 Z2808 53),(R (R Z6970 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u15 Z714 15),(R Z4254 u91 91),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u15 Z1572 15),(R Z5429 u91 91),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2350,Z6206,Z2350,Z2350⟩,⟨(R u57 Z3012 57),Z7224,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3378,(R (R Z7500 u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z990 4),(R (R Z4576 u42 42) u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u53 Z1888 53),Z5586,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2581,Z6522,Z2581,Z2581⟩⟩,⟨⟨Z334,Z3637,(R Z7738 u94 94),Z334⟩,⟨Z1195,(R Z5100 u91 91),Z1195,Z1195⟩,⟨Z2045,(R (R Z5786 u42 42) u106 106),Z2045,Z2045⟩,⟨Z2716,(R (R Z6763 u64 64) u128 128),Z2716,Z2716⟩⟩,⟨⟨(R u4 Z566 4),Z3837,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1396,Z5333,Z1396,Z1396⟩,⟨Z2238,Z6002,Z2238,Z2238⟩,⟨(R Z2908 u119 119),Z7038,(R Z2908 u119 119),(R Z2908 u119 119)⟩⟩,⟨⟨Z758,Z4310,Z758,Z758⟩,⟨(R u1 Z1663 1),(R Z5476 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2401,Z6266,Z2401,Z2401⟩,⟨(R Z3074 u64 64),Z7274,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3470,(R (R Z7556 u64 64) u128 128),(R u4 Z157 4)⟩,⟨(R u117 Z1056 117),Z4608,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1935,Z5689,Z1935,Z1935⟩,⟨Z2620,Z6592,Z2620,Z2620⟩⟩,⟨⟨(R u68 Z372 68),Z3718,Z7788,(R u68 Z372 68)⟩,⟨(R u96 Z1223 96),Z5133,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2068,Z5816,Z2068,Z2068⟩,⟨(R u117 Z2739 117),Z6853,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z618,Z3877,Z618,Z618⟩,⟨(R u96 Z1438 96),(R (R Z5380 u42 42) u106 106),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2274,(R Z6062 u94 94),Z2274,Z2274⟩,⟨(R u121 Z2935 121),(R (R (R Z7136 u64 64) u94 94) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4366 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1739,(R Z5502 u91 91),Z1739,Z1739⟩,⟨(R u103 Z2435 103),Z6322,(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨Z3105,Z7329,Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z3208 u94 94) u128 128),Z7398,(R u1 Z14 1)⟩,⟨Z903,(R (R Z4476 u42 42) u106 106),Z903,Z903⟩,⟨Z1805,(R (R Z5549 u42 42) u106 106),Z1805,Z1805⟩,⟨(R Z2478 u64 64),(R (R Z6398 u64 64) u128 128),(R Z2478 u64 64),(R Z2478 u64 64)⟩⟩,⟨⟨(R u1 Z180 1),Z3548,(R (R Z7642 u64 64) u128 128),(R u1 Z180 1)⟩,⟨Z1103,Z4686,Z1103,Z1103⟩,⟨Z1966,(R (R Z5758 u42 42) u106 106),Z1966,Z1966⟩,⟨Z2677,(R (R Z6672 u64 64) u128 128),Z2677,Z2677⟩⟩,⟨⟨(R u65 Z431 65),Z3759,(R (R Z7832 u64 64) u128 128),(R u65 Z431 65)⟩,⟨Z1305,Z5167,Z1305,Z1305⟩,⟨Z2189,Z5846,Z2189,Z2189⟩,⟨(R u117 Z2780 117),Z6923,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R (R Z4150 u42 42) u106 106),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1505,Z5410,Z1505,Z1505⟩,⟨Z2320,Z6154,Z2320,Z2320⟩,⟨(R u121 Z2976 121),(R Z7192 u94 94),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3331,(R (R (R Z7452 u64 64) u94 94) u128 128),(R u65 Z32 65)⟩,⟨(R u87 Z956 87),(R (R Z4559 u42 42) u106 106),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u68 Z1853 68),Z5570,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2506 u128 128),Z6474,(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨(R Z253 u14 14),Z3593,(R Z7693 u94 94),(R Z253 u14 14)⟩,⟨(R u87 Z1160 87),Z5079,(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨(R u103 Z2012 103),(R (R Z5774 u42 42) u106 106),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2700,(R (R Z6708 u64 64) u128 128),Z2700,Z2700⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z3799,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R Z1340 u94 94),Z5192,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2220,Z5871,Z2220,Z2220⟩,⟨Z2878,(R (R (R Z7000 u64 64) u94 94) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u15 Z718 15),(R (R Z4274 u42 42) u106 106),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u87 Z1594 87),(R Z5447 u91 91),(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨(R (R Z2370 u14 14) u42 42),Z6222,(R (R Z2370 u14 14) u42 42),(R (R Z2370 u14 14) u42 42)⟩,⟨(R u121 Z3026 121),Z7239,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3413,Z7513,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1006 68),(R (R Z4581 u42 42) u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1903 117),(R (R Z5666 u42 42) u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2599,(R Z6534 u94 94),Z2599,Z2599⟩⟩,⟨⟨(R u4 Z341 4),Z3645,(R Z7751 u94 94),(R u4 Z341 4)⟩,⟨(R (R Z1207 u23 23) u32 32),Z5106,(R (R Z1207 u23 23) u32 32),(R (R Z1207 u23 23) u32 32)⟩,⟨(R Z2052 u39 39),Z5792,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u53 Z2722 53),Z6790,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z581 68),Z3858,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1404,Z5339,Z1404,Z1404⟩,⟨Z2242,Z6018,Z2242,Z2242⟩,⟨(R u57 Z2917 57),Z7077,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R (R (R Z4330 u42 42) u91 91) u106 106),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u65 Z1689 65),(R Z5484 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2407,Z6282,Z2407,Z2407⟩,⟨Z3087,Z7284,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3483,(R (R Z7566 u64 64) u128 128),(R u68 Z161 68)⟩,⟨(R u117 (R u87 Z1064 87) 117),Z4636,(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z1945,Z5695,Z1945,Z1945⟩,⟨Z2635,Z6614,Z2635,Z2635⟩⟩,⟨⟨(R u68 Z379 68),Z3726,(R (R Z7795 u64 64) u128 128),(R u68 Z379 68)⟩,⟨Z1235,Z5137,Z1235,Z1235⟩,⟨Z2073,Z5823,Z2073,Z2073⟩,⟨(R u117 Z2748 117),(R (R Z6873 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u78 Z633 78),Z3881,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1450,Z5388,Z1450,Z1450⟩,⟨Z2285,Z6086,Z2285,Z2285⟩,⟨(R u121 Z2939 121),Z7153,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z859,(R (R Z4381 u42 42) u106 106),Z859,Z859⟩,⟨Z1761,(R Z5507 u91 91),Z1761,Z1761⟩,⟨(R u103 Z2444 103),Z6338,(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7350,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3233 u64 64),Z7411,(R u1 Z18 1)⟩,⟨Z913,Z4488,Z913,Z913⟩,⟨(R u4 Z1822 4),Z5553,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2484,(R Z6410 u94 94),Z2484,Z2484⟩⟩,⟨⟨(R u65 Z202 65),Z3568,(R (R Z7659 u64 64) u128 128),(R u65 Z202 65)⟩,⟨Z1115,Z4696,Z1115,Z1115⟩,⟨Z1970,(R (R Z5762 u42 42) u106 106),Z1970,Z1970⟩,⟨Z2681,(R (R Z6685 u64 64) u128 128),Z2681,Z2681⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z3775,(R (R Z7842 u64 64) u128 128),(R (R Z466 u14 14) u42 42)⟩,⟨Z1316,Z5175,Z1316,Z1316⟩,⟨Z2196,Z5856,Z2196,Z2196⟩,⟨(R u117 Z2784 117),Z6935,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u15 Z706 15),Z4168,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R (R Z1521 u14 14) u32 32),Z5414,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2334,(R (R Z6168 u64 64) u128 128),Z2334,Z2334⟩,⟨(R Z2998 u106 106),Z7198,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3352,(R (R Z7473 u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z976 4),(R (R Z4563 u42 42) u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1860 68),Z5575,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z6490 u64 64) u128 128),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u78 Z268 78),Z3601,Z7702,(R u78 Z268 78)⟩,⟨(R u87 Z1169 87),Z5084,(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨(R (R u103 Z2024 103) u119 119),(R (R Z5778 u42 42) u106 106),(R (R u103 Z2024 103) u119 119),(R (R u103 Z2024 103) u119 119)⟩,⟨Z2705,Z6719,Z2705,Z2705⟩⟩,⟨⟨(R u4 Z551 4),Z3823,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1349,(R Z5319 u91 91),Z1349,Z1349⟩,⟨Z2225,Z5962,Z2225,Z2225⟩,⟨(R Z2884 u64 64),Z7018,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u15 Z722 15),Z4290,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u96 Z1649 96),(R (R (R Z5464 u42 42) u91 91) u106 106),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2382,Z6234,Z2382,Z2382⟩,⟨(R u121 Z3037 121),(R Z7254 u94 94),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3420,(R Z7523 u94 94),(R u4 Z144 4)⟩,⟨(R u68 Z1013 68),(R (R Z4585 u42 42) u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 (R u103 Z1911 103) 117),(R (R Z5670 u42 42) u106 106),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨Z2605,(R Z6550 u94 94),Z2605,Z2605⟩⟩,⟨⟨(R u4 Z351 4),Z3671,(R Z7760 u94 94),(R u4 Z351 4)⟩,⟨(R u87 Z1212 87),Z5111,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨(R u103 Z2059 103),Z5798,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u53 Z2727 53),(R (R Z6805 u64 64) u128 128),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u68 Z589 68),Z3862,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1418,Z5361,Z1418,Z1418⟩,⟨Z2252,Z6030,Z2252,Z2252⟩,⟨(R u57 Z2926 57),(R (R Z7094 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),(R Z4344 u91 91),(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨Z1706,(R Z5491 u91 91),Z1706,Z1706⟩,⟨(R u15 Z2414 15),Z6294,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3094,(R (R Z7291 u64 64) u128 128),Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3493,(R (R Z7587 u64 64) u128 128),(R u68 Z165 68)⟩,⟨Z1076,Z4646,Z1076,Z1076⟩,⟨Z1949,Z5699,Z1949,Z1949⟩,⟨Z2659,Z6630,Z2659,Z2659⟩⟩,⟨⟨(R u1 Z392 1),Z3732,(R (R Z7802 u64 64) u128 128),(R u1 Z392 1)⟩,⟨(R u57 Z1253 57),(R (R Z5151 u42 42) u106 106),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u57 Z2095 57),Z5829,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u117 Z2752 117) u119 119),(R (R Z6883 u64 64) u128 128),(R (R u117 Z2752 117) u119 119),(R (R u117 Z2752 117) u119 119)⟩⟩,⟨⟨(R u78 Z679 78),Z3885,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1471,Z5393,Z1471,Z1471⟩,⟨(R Z2291 u106 106),(R (R Z6100 u64 64) u128 128),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u121 Z2943 121),(R (R Z7169 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z877,Z4394,Z877,Z877⟩,⟨Z1765,Z5524,Z1765,Z1765⟩,⟨Z2456,(R (R Z6348 u64 64) u128 128),Z2456,Z2456⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7366,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z3258 u119 119) u128 128),Z7431,(R u65 Z24 65)⟩,⟨Z917,Z4506,Z917,Z917⟩,⟨(R u4 Z1831 4),Z5559,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2491,Z6430,Z2491,Z2491⟩⟩,⟨⟨(R u65 Z212 65),Z3579,(R (R Z7677 u64 64) u128 128),(R u65 Z212 65)⟩,⟨(R Z1124 u94 94),Z4716,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1974,(R (R Z5766 u42 42) u106 106),Z1974,Z1974⟩,⟨Z2691,Z6694,Z2691,Z2691⟩⟩,⟨⟨Z493,Z3782,(R (R Z7848 u64 64) u128 128),Z493⟩,⟨Z1329,Z5182,Z1329,Z1329⟩,⟨Z2210,Z5862,Z2210,Z2210⟩,⟨(R u117 Z2788 117),Z6943,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u15 Z710 15),Z4184,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1553,(R (R (R Z5421 u42 42) u91 91) u106 106),Z1553,Z1553⟩,⟨Z2345,Z6182,Z2345,Z2345⟩,⟨(R u57 Z3002 57),Z7212,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3359,(R (R Z7485 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z984 4),(R (R Z4568 u42 42) u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1865,Z5582,Z1865,Z1865⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6506,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z281,Z3620,(R (R Z7726 u64 64) u128 128),Z281⟩,⟨(R (R u87 Z1179 87) u119 119),(R Z5090 u91 91),(R (R u87 Z1179 87) u119 119),(R (R u87 Z1179 87) u119 119)⟩,⟨(R (R u103 Z2029 103) u119 119),(R (R Z5782 u42 42) u106 106),(R (R u103 Z2029 103) u119 119),(R (R u103 Z2029 103) u119 119)⟩,⟨Z2710,Z6745,Z2710,Z2710⟩⟩,⟨⟨(R u4 Z560 4),Z3829,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1364,Z5328,Z1364,Z1364⟩,⟨Z2234,Z5978,Z2234,Z2234⟩,⟨Z2901,Z7031,Z2901,Z2901⟩⟩,⟨⟨(R u15 Z728 15),Z4296,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R (R Z5469 u42 42) u91 91) u106 106),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨(R u78 Z2389 78),Z6246,(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨Z3066,Z7262,Z3066,Z3066⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3430,Z7535,(R u4 Z153 4)⟩,⟨(R u53 Z1032 53),Z4592,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1924,Z5683,Z1924,Z1924⟩,⟨Z2610,(R (R (R Z6566 u64 64) u94 94) u128 128),Z2610,Z2610⟩⟩,⟨⟨(R u68 Z365 68),Z3692,(R (R (R Z7768 u64 64) u94 94) u128 128),(R u68 Z365 68)⟩,⟨(R u87 Z1218 87),(R (R Z5128 u42 42) u106 106),(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨(R u103 Z2064 103),Z5802,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u53 Z2732 53),(R (R Z6828 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u15 Z612 15),Z3873,(R u15 Z612 15),(R u15 Z612 15)⟩,⟨(R u96 Z1432 96),(R (R Z5375 u42 42) u106 106),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R Z2266 u42 42),Z6046,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 Z2931 121),Z7125,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4356 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1734 u42 42),(R Z5497 u91 91),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u103 Z2429 103),(R Z6310 u94 94),(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨(R Z3101 u128 128),Z7303,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3505,(R (R Z7611 u64 64) u128 128),(R u68 Z169 68)⟩,⟨Z1087,Z4664,Z1087,Z1087⟩,⟨Z1954,Z5704,Z1954,Z1954⟩,⟨(R Z2665 u119 119),Z6646,(R Z2665 u119 119),(R Z2665 u119 119)⟩⟩,⟨⟨(R u65 Z415 65),Z3738,(R (R Z7816 u64 64) u128 128),(R u65 Z415 65)⟩,⟨(R u121 Z1279 121),(R (R Z5155 u42 42) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2102 57),Z5834,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u53 Z2756 53),Z6906,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u78 Z685 78),(R (R Z3935 u42 42) u106 106),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1485,Z5402,Z1485,Z1485⟩,⟨Z2295,Z6118,Z2295,Z2295⟩,⟨(R u57 Z2947 57),Z7173,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z887,Z4404,Z887,Z887⟩,⟨Z1789,Z5531,Z1789,Z1789⟩,⟨Z2463,(R Z6362 u94 94),Z2463,Z2463⟩,⟨(R Z3179 u64 64),(R (R Z7382 u64 64) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z3205 u128 128),(R (R Z7394 u64 64) u128 128),(R u1 Z11 1)⟩,⟨Z897,Z4419,Z897,Z897⟩,⟨Z1799,(R (R Z5546 u42 42) u106 106),Z1799,Z1799⟩,⟨(R Z2475 u64 64),Z6386,(R Z2475 u64 64),(R Z2475 u64 64)⟩⟩,⟨⟨(R u68 Z174 68),Z3534,(R (R Z7629 u64 64) u128 128),(R u68 Z174 68)⟩,⟨Z1098,Z4683,Z1098,Z1098⟩,⟨Z1963,(R (R Z5755 u42 42) u106 106),Z1963,Z1963⟩,⟨Z2671,Z6662,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z427 65),Z3749,(R (R Z7826 u64 64) u128 128),(R u65 Z427 65)⟩,⟨Z1299,Z5164,Z1299,Z1299⟩,⟨(R u121 Z2126 121),Z5839,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u53 Z2761 53),(R (R Z6916 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u78 Z696 78),Z4142,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R Z1497 u94 94),Z5407,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2316,Z6142,Z2316,Z2316⟩,⟨(R u57 Z2955 57),(R (R Z7187 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3319,(R (R Z7443 u64 64) u128 128),(R u65 Z29 65)⟩,⟨Z941,(R (R Z4556 u42 42) u106 106),Z941,Z941⟩,⟨(R u4 Z1838 4),Z5565,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2503 u128 128),(R Z6454 u94 94),(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨Z244,Z3586,(R (R Z7686 u64 64) u128 128),Z244⟩,⟨(R u87 Z1156 87),Z5074,(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨(R u103 Z2007 103),(R (R Z5771 u42 42) u106 106),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2697,(R (R Z6705 u64 64) u128 128),Z2697,Z2697⟩⟩,⟨⟨Z517,Z3789,Z517,Z517⟩,⟨(R Z1337 u94 94),Z5189,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2216,Z5867,Z2216,Z2216⟩,⟨(R u53 Z2817 53),(R (R Z6981 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u15 Z715 15),Z4258,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u96 (R u87 Z1581 87) 96),(R Z5430 u91 91),(R u96 (R u87 Z1581 87) 96),(R u96 (R u87 Z1581 87) 96)⟩,⟨Z2351,Z6210,Z2351,Z2351⟩,⟨(R u57 Z3013 57),(R (R Z7226 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3380,Z7509,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z999 68),(R (R Z4578 u42 42) u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u53 Z1891 53),(R (R Z5663 u42 42) u106 106),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2582,Z6526,Z2582,Z2582⟩⟩,⟨⟨(R u4 Z335 4),Z3641,(R (R (R Z7740 u64 64) u94 94) u128 128),(R u4 Z335 4)⟩,⟨Z1198,(R Z5101 u91 91),Z1198,Z1198⟩,⟨Z2046,(R (R Z5787 u42 42) u106 106),Z2046,Z2046⟩,⟨Z2717,(R (R Z6778 u64 64) u128 128),Z2717,Z2717⟩⟩,⟨⟨(R u68 Z574 68),Z3839,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1397,Z5334,Z1397,Z1397⟩,⟨Z2239,Z6006,Z2239,Z2239⟩,⟨(R (R Z2909 u119 119) u128 128),Z7048,(R (R Z2909 u119 119) u128 128),(R (R Z2909 u119 119) u128 128)⟩⟩,⟨⟨(R u15 Z765 15),Z4311,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u1 Z1668 1),(R Z5478 u91 91),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2402,Z6270,Z2402,Z2402⟩,⟨(R Z3075 u64 64),Z7275,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3471,(R (R Z7560 u64 64) u128 128),(R u4 Z158 4)⟩,⟨(R u117 Z1058 117),Z4616,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1937,Z5692,Z1937,Z1937⟩,⟨Z2621,(R (R Z6600 u64 64) u128 128),Z2621,Z2621⟩⟩,⟨⟨(R u68 Z373 68),Z3719,(R (R Z7790 u64 64) u128 128),(R u68 Z373 68)⟩,⟨Z1224,Z5134,Z1224,Z1224⟩,⟨Z2070,Z5817,Z2070,Z2070⟩,⟨(R u117 Z2740 117),(R (R Z6855 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z619,Z3878,Z619,Z619⟩,⟨(R u96 Z1439 96),(R (R Z5381 u42 42) u106 106),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2275,Z6074,Z2275,Z2275⟩,⟨(R u121 Z2936 121),(R (R Z7144 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4368 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1744,(R Z5504 u91 91),Z1744,Z1744⟩,⟨(R u103 Z2438 103),Z6326,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7331 u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3209 u94 94),Z7399,(R u1 Z15 1)⟩,⟨Z905,Z4482,Z905,Z905⟩,⟨(R u103 Z1808 103),(R (R Z5550 u42 42) u106 106),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R Z2479 u64 64),(R (R Z6400 u64 64) u128 128),(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R u1 Z181 1),Z3550,(R Z7648 u94 94),(R u1 Z181 1)⟩,⟨Z1105,Z4688,Z1105,Z1105⟩,⟨Z1967,(R (R Z5759 u42 42) u106 106),Z1967,Z1967⟩,⟨Z2678,Z6674,Z2678,Z2678⟩⟩,⟨⟨Z436,Z3761,(R (R Z7836 u64 64) u128 128),Z436⟩,⟨Z1310,Z5168,Z1310,Z1310⟩,⟨Z2191,Z5852,Z2191,Z2191⟩,⟨(R u117 Z2781 117),Z6929,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R (R Z4151 u42 42) u106 106),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1507,Z5411,Z1507,Z1507⟩,⟨Z2321,Z6158,Z2321,Z2321⟩,⟨(R u121 Z2977 121),Z7193,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3337,Z7458,(R u65 Z33 65)⟩,⟨(R Z967 u91 91),(R (R Z4560 u42 42) u106 106),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1854 68),Z5571,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6478,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R Z254 u14 14),Z3594,(R Z7694 u94 94),(R Z254 u14 14)⟩,⟨(R u87 Z1161 87),Z5080,(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨(R u103 Z2014 103),(R (R Z5775 u42 42) u106 106),(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨Z2701,(R (R Z6710 u64 64) u128 128),Z2701,Z2701⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z3801,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1343,(R Z5313 u91 91),Z1343,Z1343⟩,⟨Z2221,Z5872,Z2221,Z2221⟩,⟨(R Z2880 u64 64),Z7006,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u15 Z719 15),(R (R Z4275 u42 42) u106 106),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u96 Z1637 96),(R Z5450 u91 91),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2376,Z6226,Z2376,Z2376⟩,⟨(R u121 Z3027 121),Z7242,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3415,Z7520,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1008 68),(R (R Z4582 u42 42) u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1905 117),(R (R Z5667 u42 42) u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2600,(R Z6538 u94 94),Z2600,Z2600⟩⟩,⟨⟨(R u4 Z345 4),Z3649,(R (R (R Z7753 u64 64) u94 94) u128 128),(R u4 Z345 4)⟩,⟨(R Z1208 u32 32),Z5107,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2056,Z5793,Z2056,Z2056⟩,⟨(R u53 Z2724 53),(R (R Z6792 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z583 68),Z3859,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1409,(R (R Z5353 u42 42) u106 106),Z1409,Z1409⟩,⟨Z2247,Z6022,Z2247,Z2247⟩,⟨(R u57 Z2918 57),(R (R Z7081 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u78 Z797 78),(R (R (R Z4332 u42 42) u91 91) u106 106),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u65 Z1692 65),(R Z5485 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u15 Z2408 15),Z6284,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3088,(R (R Z7286 u64 64) u128 128),Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3488,Z7573,(R u68 Z162 68)⟩,⟨(R u117 (R u87 Z1065 87) 117),Z4641,(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z1946,Z5696,Z1946,Z1946⟩,⟨Z2639,Z6622,Z2639,Z2639⟩⟩,⟨⟨Z384,Z3727,(R (R Z7796 u64 64) u128 128),Z384⟩,⟨(R u57 Z1239 57),(R (R Z5148 u42 42) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2076,Z5824,Z2076,Z2076⟩,⟨(R u117 Z2749 117),(R (R Z6877 u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u78 Z634 78),Z3882,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1455,Z5389,Z1455,Z1455⟩,⟨Z2287,Z6090,Z2287,Z2287⟩,⟨(R u121 Z2940 121),(R (R Z7157 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z864,(R (R Z4382 u42 42) u106 106),Z864,Z864⟩,⟨(R Z1762 u106 106),(R Z5508 u91 91),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2450 u79 79),Z6340,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7352 u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3234 u64 64),Z7420,(R u65 Z20 65)⟩,⟨Z914,Z4491,Z914,Z914⟩,⟨(R u4 Z1825 4),Z5555,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2485,Z6418,Z2485,Z2485⟩⟩,⟨⟨(R u65 Z206 65),Z3572,Z7661,(R u65 Z206 65)⟩,⟨Z1118,Z4704,Z1118,Z1118⟩,⟨Z1971,(R (R Z5763 u42 42) u106 106),Z1971,Z1971⟩,⟨Z2683,(R (R Z6686 u64 64) u128 128),Z2683,Z2683⟩⟩,⟨⟨(R u78 Z472 78),Z3776,Z7843,(R u78 Z472 78)⟩,⟨Z1317,Z5176,Z1317,Z1317⟩,⟨Z2198,Z5859,Z2198,Z2198⟩,⟨(R u117 Z2785 117),(R Z6936 u94 94),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u15 Z707 15),Z4170,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R (R Z1523 u14 14) u32 32),Z5415,(R (R Z1523 u14 14) u32 32),(R (R Z1523 u14 14) u32 32)⟩,⟨Z2336,Z6170,Z2336,Z2336⟩,⟨Z2999,Z7199,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3353,(R (R Z7478 u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z978 4),(R (R Z4564 u42 42) u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1862 68),Z5576,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6492 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u78 Z269 78),Z3602,(R (R Z7704 u64 64) u128 128),(R u78 Z269 78)⟩,⟨(R u87 Z1172 87),Z5086,(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨(R (R u103 Z2026 103) u119 119),(R (R Z5779 u42 42) u106 106),(R (R u103 Z2026 103) u119 119),(R (R u103 Z2026 103) u119 119)⟩,⟨Z2706,(R (R Z6730 u64 64) u128 128),Z2706,Z2706⟩⟩,⟨⟨(R u4 Z554 4),Z3826,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1352,(R Z5320 u91 91),Z1352,Z1352⟩,⟨Z2228,Z5966,Z2228,Z2228⟩,⟨(R Z2885 u64 64),(R (R Z7021 u64 64) u128 128),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u15 Z723 15),Z4291,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R (R (R Z5465 u42 42) u91 91) u106 106),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R u78 Z2383 78),Z6236,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R u121 Z3039 121),(R (R (R Z7256 u64 64) u94 94) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3422,(R Z7527 u94 94),(R u4 Z145 4)⟩,⟨(R u68 Z1015 68),(R (R Z4586 u42 42) u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 (R u103 Z1913 103) 117),(R (R Z5671 u42 42) u106 106),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨Z2607,(R Z6554 u94 94),Z2607,Z2607⟩⟩,⟨⟨(R u4 Z352 4),Z3675,(R (R (R Z7762 u64 64) u94 94) u128 128),(R u4 Z352 4)⟩,⟨(R u96 (R u87 Z1213 87) 96),Z5112,(R u96 (R u87 Z1213 87) 96),(R u96 (R u87 Z1213 87) 96)⟩,⟨(R u103 Z2060 103),Z5799,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u53 Z2728 53),(R (R Z6817 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z590 68),Z3863,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1419 u32 32),Z5362,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2259,Z6034,Z2259,Z2259⟩,⟨(R u57 Z2928 57),(R (R Z7106 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u96 Z803 96),(R Z4346 u91 91),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1712,(R Z5492 u91 91),Z1712,Z1712⟩,⟨(R u15 Z2417 15),Z6298,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3098,(R (R Z7292 u64 64) u128 128),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3495,(R (R (R Z7596 u64 64) u94 94) u128 128),(R u68 Z166 68)⟩,⟨Z1077,Z4656,Z1077,Z1077⟩,⟨Z1950,Z5700,Z1950,Z1950⟩,⟨(R Z2660 u119 119),Z6634,(R Z2660 u119 119),(R Z2660 u119 119)⟩⟩,⟨⟨(R u1 Z396 1),Z3733,Z7806,(R u1 Z396 1)⟩,⟨(R u121 Z1268 121),(R (R Z5152 u42 42) u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2097 57),Z5830,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2753,(R (R Z6900 u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨(R u78 Z680 78),Z3886,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1472,Z5395,Z1472,Z1472⟩,⟨(R Z2292 u106 106),Z6102,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u121 Z2944 121),Z7170,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z879,Z4398,Z879,Z879⟩,⟨Z1773,Z5525,Z1773,Z1773⟩,⟨Z2458,Z6350,Z2458,Z2458⟩,⟨Z3158,Z7367,Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3259 u119 119) u128 128),(R (R Z7433 u64 64) u128 128),(R u65 Z25 65)⟩,⟨Z926,Z4508,Z926,Z926⟩,⟨(R u4 Z1833 4),Z5560,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2493,Z6434,Z2493,Z2493⟩⟩,⟨⟨(R u65 Z218 65),Z3581,Z7680,(R u65 Z218 65)⟩,⟨Z1125,Z4719,Z1125,Z1125⟩,⟨Z1975,(R (R Z5767 u42 42) u106 106),Z1975,Z1975⟩,⟨Z2693,(R (R Z6697 u64 64) u128 128),Z2693,Z2693⟩⟩,⟨⟨(R u15 Z500 15),Z3783,(R (R Z7850 u64 64) u128 128),(R u15 Z500 15)⟩,⟨Z1330,Z5183,Z1330,Z1330⟩,⟨Z2212,Z5863,Z2212,Z2212⟩,⟨(R u117 Z2789 117),(R (R Z6945 u64 64) u128 128),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u15 Z711 15),Z4186,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u15 Z1565 15),(R Z5423 u91 91),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2346,Z6186,Z2346,Z2346⟩,⟨(R u57 Z3003 57),(R (R Z7214 u64 64) u128 128),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3373,(R (R Z7487 u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z986 4),(R (R Z4570 u42 42) u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1871,Z5583,Z1871,Z1871⟩,⟨Z2560,Z6510,Z2560,Z2560⟩⟩,⟨⟨(R (R Z304 u23 23) u39 39),Z3621,(R (R Z7729 u64 64) u128 128),(R (R Z304 u23 23) u39 39)⟩,⟨(R (R u87 Z1180 87) u119 119),(R (R (R Z5092 u42 42) u91 91) u106 106),(R (R u87 Z1180 87) u119 119),(R (R u87 Z1180 87) u119 119)⟩,⟨Z2030,(R (R Z5783 u42 42) u106 106),Z2030,Z2030⟩,⟨Z2713,(R (R Z6747 u64 64) u128 128),Z2713,Z2713⟩⟩,⟨⟨(R u4 Z561 4),Z3830,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1365,(R (R Z5330 u42 42) u106 106),Z1365,Z1365⟩,⟨Z2235,Z5982,Z2235,Z2235⟩,⟨Z2904,(R (R Z7033 u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨(R u15 Z729 15),Z4305,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R (R u96 Z1657 96) u128 128),(R (R (R Z5470 u42 42) u91 91) u106 106),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u78 Z2390 78),(R Z6254 u94 94),(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨Z3068,Z7263,Z3068,Z3068⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3463,Z7536,(R u4 Z154 4)⟩,⟨(R u53 Z1041 53),Z4596,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1925,Z5686,Z1925,Z1925⟩,⟨Z2611,(R (R (R Z6568 u64 64) u94 94) u128 128),Z2611,Z2611⟩⟩,⟨⟨(R u68 Z366 68),Z3696,(R (R Z7775 u64 64) u128 128),(R u68 Z366 68)⟩,⟨(R u96 Z1219 96),Z5130,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u103 Z2065 103),Z5805,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u53 Z2735 53),(R (R Z6838 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u15 Z613 15),Z3874,(R u15 Z613 15),(R u15 Z613 15)⟩,⟨(R u96 Z1433 96),(R (R Z5376 u42 42) u106 106),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2267,Z6050,Z2267,Z2267⟩,⟨(R u121 Z2932 121),(R (R Z7127 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4361 u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1735,(R Z5498 u91 91),Z1735,Z1735⟩,⟨Z2430,Z6314,Z2430,Z2430⟩,⟨Z3102,Z7304,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3506,(R (R Z7617 u64 64) u128 128),(R u68 Z170 68)⟩,⟨Z1088,Z4668,Z1088,Z1088⟩,⟨Z1957,Z5705,Z1957,Z1957⟩,⟨Z2666,(R (R Z6650 u64 64) u128 128),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z418 65),Z3739,(R (R Z7817 u64 64) u128 128),(R u65 Z418 65)⟩,⟨(R u121 Z1280 121),(R (R Z5156 u42 42) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2105 u42 42),Z5835,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u53 Z2757 53),(R Z6907 u94 94),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u78 Z687 78),Z4126,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1487,Z5403,Z1487,Z1487⟩,⟨Z2296,Z6122,Z2296,Z2296⟩,⟨(R u57 Z2948 57),Z7177,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z888,Z4408,Z888,Z888⟩,⟨(R Z1790 u39 39),(R (R Z5542 u42 42) u106 106),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2465,Z6370,Z2465,Z2465⟩,⟨(R Z3180 u64 64),(R (R Z7387 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41399 ok41399)
