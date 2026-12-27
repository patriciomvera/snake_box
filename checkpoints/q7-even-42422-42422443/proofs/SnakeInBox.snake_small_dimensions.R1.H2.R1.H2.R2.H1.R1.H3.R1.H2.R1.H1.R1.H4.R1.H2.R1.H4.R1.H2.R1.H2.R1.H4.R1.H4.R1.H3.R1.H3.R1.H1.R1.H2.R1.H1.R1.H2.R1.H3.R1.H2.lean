import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s32917 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309873) (lf 90117) (lf 90117)) (node (lf 3825541157) (lf 1080987064797626464) (lf 3825541157) (lf 3825541157)) (node (lf 14564270279) (lf 1117010363385823286) (lf 14564270279) (lf 14564270279)) (node (lf 132506789404841) (lf 5903633720499123699724) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1646737) (lf 3441009) (lf 1646737) (lf 1646737)) (node (lf 105015105904783) (lf 113255738097692) (lf 105015105904783) (lf 105015105904783)) (node (lf 62127843434569) (lf 1144050653250650202) (lf 62127843434569) (lf 62127843434569)) (node (lf 7449927727) (lf 114358739402766) (lf 7449927727) (lf 7449927727))) (node (node (lf 1812127763) (lf 14362386518) (lf 1812127763) (lf 1812127763)) (node (lf 34638441930775) (lf 12482723894) (lf 34638441930775) (lf 34638441930775)) (node (lf 5973401671) (lf 1022413882503069718) (lf 5973401671) (lf 5973401671)) (node (lf 7852564533) (lf 990879889286758426) (lf 7852564533) (lf 7852564533))) (node (node (lf 102264984453258) (lf 126452763508790) (lf 102264984453258) (lf 102264984453258)) (node (lf 17114325167) (lf 136354743648356) (lf 17114325167) (lf 17114325167)) (node (lf 6510288929) (lf 1022425978875985968) (lf 6510288929) (lf 6510288929)) (node (lf 1139548161054572732) (lf 108863462883376) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1204359) (lf 3309887) (lf 1204359) (lf 1204359)) (node (lf 3959808043) (lf 1135033558861054054) (lf 3959808043) (lf 3959808043)) (node (lf 13893198019) (lf 927843783860142138) (lf 13893198019) (lf 13893198019)) (node (lf 909421) (lf 7010555458514021908492) (lf 909421) (lf 909421))) (node (node (lf 13624369291) (lf 3375485) (lf 13624369291) (lf 13624369291)) (node (lf 16174686383) (lf 123151745499164) (lf 16174686383) (lf 16174686383)) (node (lf 132505178595529) (lf 9372063008604333998182) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129722499121) (lf 87970862596116) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10182728842672787832836) (lf 16644104312) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11511308765289616048152) (lf 123157785346106) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 9076770979996205891734) (lf 1022425977399590938) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8523800679) (lf 127553684439066) (lf 8523800679) (lf 8523800679))) (node (node (lf 1297089471455658000) (lf 1135009369605242938) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 104466222547104) (lf 8855247898978539700270) (lf 104466222547104) (lf 104466222547104)) (node (lf 811075) (lf 1022421581634715708) (lf 811075) (lf 811075)) (node (lf 3383707) (lf 7231979464182001549372) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1351813) (lf 3244369) (lf 1351813) (lf 1351813)) (node (lf 11879620749) (lf 737308) (lf 11879620749) (lf 11879620749)) (node (lf 130306960662733) (lf 8855473095452583051340) (lf 130306960662733) (lf 130306960662733)) (node (lf 2056431) (lf 6124985643284297842702) (lf 2056431) (lf 2056431))) (node (node (lf 9961593105863934074886) (lf 95666437472284) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 12550840499) (lf 1117024657037197340) (lf 12550840499) (lf 12550840499)) (node (lf 1728595) (lf 1022435872064864268) (lf 1728595) (lf 1728595)) (node (lf 974965) (lf 104463537258516) (lf 974965) (lf 974965))) (node (node (lf 117657945956486) (lf 1008901982968873006) (lf 117657945956486) (lf 117657945956486)) (node (lf 103916399648923) (lf 117661569302606) (lf 103916399648923) (lf 103916399648923)) (node (lf 14564384921) (lf 1022431475360464928) (lf 14564384921) (lf 14564384921)) (node (lf 13872496543863466164312) (lf 127554087092256) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 55528894308389) (lf 1008919575154917454) (lf 55528894308389) (lf 55528894308389)) (node (lf 125907840344261) (lf 8855464071760653877294) (lf 125907840344261) (lf 125907840344261)) (node (lf 9003074085041039229092) (lf 1022435875957178438) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3178773) (lf 118760007204926) (lf 3178773) (lf 3178773)))) (node (node (node (lf 598033) (lf 3514795) (lf 598033) (lf 598033)) (node (lf 26941189349391) (lf 1026919677798285340) (lf 26941189349391) (lf 26941189349391)) (node (lf 5302181903) (lf 9371954913417183887446) (lf 5302181903) (lf 5302181903)) (node (lf 16980517101) (lf 7674638246268285353998) (lf 16980517101) (lf 16980517101))) (node (node (lf 5436088337) (lf 138546786828295) (lf 5436088337) (lf 5436088337)) (node (lf 101716973740181) (lf 136351119769646) (lf 101716973740181) (lf 101716973740181)) (node (lf 16443449541) (lf 1022405086275698708) (lf 16443449541) (lf 16443449541)) (node (lf 2023651) (lf 6936804516513626652694) (lf 2023651) (lf 2023651))) (node (node (lf 10805780629) (lf 98964972716084) (lf 10805780629) (lf 10805780629)) (node (lf 1548475) (lf 139652339056726) (lf 1548475) (lf 1548475)) (node (lf 16980386013) (lf 1044959919126413348) (lf 16980386013) (lf 16980386013)) (node (lf 1121530463204868280) (lf 103365233573926) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 88858040197222780681601030) (lf 1117010364258517078) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8486466154191170060422) (lf 8486529193584326639668) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076870068535266394278) (lf 1859804) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3326241) (lf 15571058792) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 155655) (lf 3473719) (lf 155655) (lf 155655)) (node (lf 7046897705) (lf 1035953267547095140) (lf 7046897705) (lf 7046897705)) (node (lf 15638012101) (lf 1144037459110920246) (lf 15638012101) (lf 15638012101)) (node (lf 132506789388489) (lf 6789095450437302304780) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 7379454317793767374980) (lf 3391859) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8781442908838841073806) (lf 1080977167783411740) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 62128917192781) (lf 8855473106447699329120) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194343) (lf 5903633724897170210836) (lf 16175194343) (lf 16175194343))) (node (node (lf 10403094675) (lf 1106010) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730989123407855654) (lf 737334) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 47834326425623) (lf 1022431474689376278) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712114357) (lf 96767358402586) (lf 16712114357) (lf 16712114357))) (node (node (lf 15944730714125) (lf 139646432886789) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819341489) (lf 136354877866086) (lf 12819341489) (lf 12819341489)) (node (lf 123709890961617) (lf 11811971120) (lf 123709890961617) (lf 123709890961617)) (node (lf 14093884496544902529086) (lf 127555160834096) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1597579) (lf 3227973) (lf 1597579) (lf 1597579)) (node (lf 1400995) (lf 1144046255673950320) (lf 1400995) (lf 1400995)) (node (lf 44535388921925) (lf 1144016568389943354) (lf 44535388921925) (lf 44535388921925)) (node (lf 909411) (lf 990893082486964236) (lf 909411) (lf 909411))) (node (node (lf 42333143965709) (lf 3473789) (lf 42333143965709) (lf 42333143965709)) (node (lf 132503030849681) (lf 1080987063388209180) (lf 132503030849681) (lf 132503030849681)) (node (lf 123709085556937) (lf 1022395190134030348) (lf 123709085556937) (lf 123709085556937)) (node (lf 13577312605488510795824) (lf 90169885884436) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10268876947) (lf 17046741118) (lf 10268876947) (lf 10268876947)) (node (lf 16711622825) (lf 136351925076026) (lf 16711622825) (lf 16711622825)) (node (lf 53332287348809) (lf 1044959918455324698) (lf 53332287348809) (lf 53332287348809)) (node (lf 7986798647) (lf 96767761055776) (lf 7986798647) (lf 7986798647))) (node (node (lf 15100813457) (lf 112159112249420) (lf 15100813457) (lf 15100813457)) (node (lf 13356277955) (lf 1144009971319881774) (lf 13356277955) (lf 13356277955)) (node (lf 1859779) (lf 138003474776124) (lf 1859779) (lf 1859779)) (node (lf 3260681) (lf 104466221613116) (lf 3260681) (lf 3260681)))) (node (node (node (lf 319495) (lf 3211609) (lf 319495) (lf 319495)) (node (lf 12684927117) (lf 16107044892) (lf 12684927117) (lf 12684927117)) (node (lf 130306960629901) (lf 8412679181188222074958) (lf 130306960629901) (lf 130306960629901)) (node (lf 1859755) (lf 82472901722126) (lf 1859755) (lf 1859755))) (node (node (lf 7600842263877932630150) (lf 113258757996572) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12550824083) (lf 1144052852273938460) (lf 12550824083) (lf 12550824083)) (node (lf 1761491) (lf 16845471756) (lf 1761491) (lf 1761491)) (node (lf 974947) (lf 1044956069761974292) (lf 974947) (lf 974947))) (node (node (lf 3825410071) (lf 1116988374025961518) (lf 3825410071) (lf 3825410071)) (node (lf 9224227824150620029098) (lf 126457662455886) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 136903762043033) (lf 15235022880) (lf 136903762043033) (lf 136903762043033)) (node (lf 136905775456473) (lf 7010609514903689986084) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10773348927599102173188) (lf 1080977169327194190) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 1630279) (lf 9150620984139798331438) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 16845946950) (lf 1892455) (lf 1892455)) (node (lf 3293461) (lf 14765555780) (lf 3293461) (lf 3293461)))) (node (node (node (lf 79791760605869320014184452) (lf 3359079) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 34637770711055) (lf 102258474139676) (lf 34637770711055) (lf 34637770711055)) (node (lf 131405666967751) (lf 9150621006130030886998) (lf 131405666967751) (lf 131405666967751)) (node (lf 15906676941) (lf 8560117990604973473806) (lf 15906676941) (lf 15906676941))) (node (node (lf 11879456911) (lf 12080685108) (lf 11879456911) (lf 11879456911)) (node (lf 103916265447589) (lf 102266661453876) (lf 103916265447589) (lf 103916265447589)) (node (lf 16443482261) (lf 1022418280415428628) (lf 16443482261) (lf 16443482261)) (node (lf 2056403) (lf 7305757412386998288406) (lf 2056403) (lf 2056403))) (node (node (lf 14563942553) (lf 1080962875541815348) (lf 14563942553) (lf 14563942553)) (node (lf 16980091067) (lf 16107044954) (lf 16980091067) (lf 16980091067)) (node (lf 6510305367) (lf 1022420480646676518) (lf 6510305367) (lf 6510305367)) (node (lf 1007675) (lf 108862791794726) (lf 1007675) (lf 1007675))) (node (node (lf 127005338427555) (lf 1144031962157006934) (lf 127005338427555) (lf 127005338427555)) (node (lf 4899528773) (lf 8855473082258443518004) (lf 4899528773) (lf 4899528773)) (node (lf 62129454243941) (lf 6124958620587021942796) (lf 62129454243941) (lf 62129454243941)) (lf 3260709)))) (node (node (node (node (lf 286739) (lf 3359035) (lf 286739) (lf 286739)) (node (lf 15637749927) (lf 1117018059967332359) (lf 15637749927) (lf 15637749927)) (node (lf 8560262142083443769540) (lf 1135033558256894006) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136905372803273) (lf 84671790792716) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 9597722763) (lf 3252619) (lf 9597722763) (lf 9597722763)) (node (lf 62125695688745) (lf 117653784674332) (lf 62125695688745) (lf 62125695688745)) (node (lf 101553310987325458780586000) (lf 9298240002412830916708) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17114718439) (lf 6789095454835348815892) (lf 17114718439) (lf 17114718439))) (node (node (lf 12013723795) (lf 15301927012) (lf 12013723795) (lf 12013723795)) (node (lf 1515577) (lf 16107044918) (lf 1515577) (lf 1515577)) (node (lf 135804250415303) (lf 10067140630) (lf 135804250415303) (lf 135804250415303)) (node (lf 2007269) (lf 7010609509406131847194) (lf 2007269) (lf 2007269))) (node (node (lf 33537319477269) (lf 918836587491065914) (lf 33537319477269) (lf 33537319477269)) (node (lf 12819243169) (lf 138554572243056) (lf 12819243169) (lf 12819243169)) (node (lf 123709823844560) (lf 1022420481854636088) (lf 123709823844560) (lf 123709823844560)) (node (lf 140204511707326) (lf 7674701319752812838968) (lf 140204511707326) (lf 140204511707326)))) (node (node (node (lf 7158066364012550996100) (lf 3227975) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550791339) (lf 1144052852743716988) (lf 12550791339) (lf 12550791339)) (node (lf 12249124497688531386380) (lf 9371972912422530613306) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 614443) (lf 104463000387596) (lf 614443) (lf 614443))) (node (node (lf 9887797112474236461060) (lf 3383707) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 1974449) (lf 1035953265466703900) (lf 1974449) (lf 1974449)) (node (lf 132506252353737) (lf 1022405085738827788) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507057660081) (lf 96766955749396) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1237015) (lf 95666437537838) (lf 1237015) (lf 1237015)) (node (lf 34638710399003) (lf 117661435084876) (lf 34638710399003) (lf 34638710399003)) (node (lf 12691792317210438467608) (lf 1022408385615937568) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16712130775) (lf 104464342564896) (lf 16712130775) (lf 16712130775))) (node (node (lf 2886000675) (lf 1035940073407561804) (lf 2886000675) (lf 2886000675)) (node (lf 8338874188302428700867) (lf 9371783754641110941742) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598678076773038304280644) (lf 1022431477373730878) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3244301) (lf 108864268189756) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1368199) (lf 3359067) (lf 1368199) (lf 1368199)) (node (lf 1062952877965000868) (lf 95661135872028) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 8707854109071898132620) (lf 1008919572671840334) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9224444023323630321834) (lf 6493974567954688507918) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1140973581) (lf 123151744991239) (lf 1140973581) (lf 1140973581)) (node (lf 33538930286613) (lf 112161863598126) (lf 33538930286613) (lf 33538930286613)) (node (lf 14430134419) (lf 1022420479036063758) (lf 14430134419) (lf 14430134419)) (node (lf 679987) (lf 8559982887014198624278) (lf 679987) (lf 679987))) (node (node (lf 5972893717) (lf 1135002772669693998) (lf 5972893717) (lf 5972893717)) (node (lf 9224227823600260169882) (lf 139651802185806) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16711885001) (lf 1022418281489170468) (lf 16711885001) (lf 16711885001)) (node (lf 136905641238713) (lf 14765293604) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12148088997) (lf 117656670388310) (lf 12148088997) (lf 12148088997)) (node (lf 98531217785703672605851654) (lf 9372062977818008420398) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108203214782563297027211302) (lf 13959454800) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3277079) (lf 118760544075846) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1384583) (lf 3260777) (lf 1384583) (lf 1384583)) (node (lf 97318524510351) (lf 139646432886812) (lf 97318524510351) (lf 97318524510351)) (node (lf 936862535504150670) (lf 1080987063388209242) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1941709) (lf 103363622961166) (lf 1941709) (lf 1941709))) (node (node (lf 14026940557) (lf 442375) (lf 14026940557) (lf 14026940557)) (node (lf 6936804533563976614036) (lf 12080332852) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1098999269854691476) (lf 1022435872601735188) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 1728691) (lf 7674701301061115166742) (lf 1728691) (lf 1728691))) (node (node (lf 50031738724379) (lf 1144013269854748677) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564735) (lf 125359358771296) (lf 1564735) (lf 1564735)) (node (lf 8523620439) (lf 1022431475763118118) (lf 8523620439) (lf 8523620439)) (node (lf 2072701) (lf 127554489745446) (lf 2072701) (lf 2072701))) (node (node (lf 1035923583082487942) (lf 126452763508826) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 5436416069) (lf 9298239976024551850036) (lf 5436416069) (lf 5436416069)) (node (lf 66528037642341) (lf 5682263784414951669772) (lf 66528037642341) (lf 66528037642341)) (lf 3260711)))) (node (node (node (node (lf 1204357) (lf 3506491) (lf 1204357) (lf 1204357)) (node (lf 12416589993) (lf 1080990363332509798) (lf 12416589993) (lf 12416589993)) (node (lf 6107553867) (lf 1144050653250650166) (lf 6107553867) (lf 6107553867)) (node (lf 8855486620552901755048) (lf 990879888347234316) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10403045515) (lf 3449251) (lf 10403045515) (lf 10403045515)) (node (lf 1369155862660448272) (lf 1080981565829988380) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 123709085573325) (lf 9372081021903331885156) (lf 123709085573325) (lf 123709085573325)) (node (lf 17114718383) (lf 84672327663636) (lf 17114718383) (lf 17114718383))) (node (node (lf 7748434236364146507923) (lf 16107217008) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524279136281) (lf 112162668904506) (lf 66524279136281) (lf 66524279136281)) (node (lf 135804116066455) (lf 1022407285701640218) (lf 135804116066455) (lf 135804116066455)) (node (lf 8523817079) (lf 104463939911706) (lf 8523817079) (lf 8523817079))) (node (node (lf 1318945) (lf 1026922978548154426) (lf 1318945) (lf 1318945)) (node (lf 12416589985) (lf 139654889193596) (lf 12416589985) (lf 12416589985)) (node (lf 123709555343520) (lf 1022435875017654328) (lf 123709555343520) (lf 123709555343520)) (node (lf 3293443) (lf 990910677626060856) (lf 3293443) (lf 3293443)))) (node (node (node (lf 303109) (lf 3457357) (lf 303109) (lf 303109)) (node (lf 11879669901) (lf 12482723868) (lf 11879669901) (lf 11879669901)) (node (lf 121509793849485) (lf 9372080998813587701818) (lf 121509793849485) (lf 121509793849485)) (node (lf 2056429) (lf 8560262104693537964044) (lf 2056429) (lf 2056429))) (node (node (lf 1171471) (lf 3539327) (lf 1171471) (lf 1171471)) (node (lf 1466419) (lf 1080990361923141660) (lf 1466419) (lf 1466419)) (node (lf 8855378520966094717072) (lf 1022420478901846028) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 8892402629997261095088) (lf 7010609506107596963860) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10256777044238889312262) (lf 927837189676056622) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 94905178115550791936065562) (lf 131955086458956) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 12691900407449987383320) (lf 1022420480244023328) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 1144050661371723990) (lf 114359947362336) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 11476983971) (lf 1144026464464650316) (lf 11476983971) (lf 11476983971)) (node (lf 11953940559313576148996) (lf 1144009971320176686) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 134705812644005) (lf 1022425980218163268) (lf 134705812644005) (lf 134705812644005)) (node (lf 3244303) (lf 1044956072446328892) (lf 3244303) (lf 3244303)))) (node (node (node (lf 335879) (lf 3490139) (lf 335879) (lf 335879)) (node (lf 1062952877964951692) (lf 1144009971319816220) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 5436465223) (lf 1008923970718351446) (lf 5436465223) (lf 5436465223)) (node (lf 8389501029) (lf 90169483231246) (lf 8389501029) (lf 8389501029))) (node (node (lf 2214731789) (lf 131950321729564) (lf 2214731789) (lf 2214731789)) (node (lf 93091568025198314593337364) (lf 123156980039726) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14832787605) (lf 124809334865934) (lf 14832787605) (lf 14832787605)) (node (lf 2007267) (lf 6936723451720333836310) (lf 2007267) (lf 2007267))) (node (node (lf 10268893333) (lf 837768495663366196) (lf 10268893333) (lf 10268893333)) (node (lf 68723570860061) (lf 126458199326806) (lf 68723570860061) (lf 68723570860061)) (node (lf 9150593986187843141784) (lf 1022425978070679588) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 1121531563521933496) (lf 6936804525309719674918) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1368103) (lf 1026938371710943318) (lf 1368103) (lf 1368103)) (node (lf 127008023060679) (lf 9371783757939645825076) (lf 127008023060679) (lf 127008023060679)) (node (lf 135805324288167) (lf 1044959922616074328) (lf 135805324288167) (lf 135805324288167)) (node (lf 3178785) (lf 14765654096) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1384581) (lf 3457387) (lf 1384581) (lf 1384581)) (node (lf 105015240155279) (lf 927853678659469340) (lf 105015240155279) (lf 105015240155279)) (node (lf 1071970524325265550) (lf 1144039658134208602) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 7584211023) (lf 107761669537806) (lf 7584211023) (lf 7584211023))) (node (node (lf 7674638256168252850316) (lf 13690830853) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 9002857884217955877012) (lf 131953475846196) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1761367) (lf 16845537300) (lf 1761367) (lf 1761367)) (node (lf 8121131109) (lf 118757322850326) (lf 8121131109) (lf 8121131109))) (node (node (lf 10403070090) (lf 117656670355510) (lf 10403070090) (lf 10403070090)) (node (lf 69823216672815) (lf 138553498501216) (lf 69823216672815) (lf 69823216672815)) (node (lf 8523571279) (lf 15235072038) (lf 8523571279) (lf 8523571279)) (node (lf 1711436586065690684) (lf 104465416306736) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 3288670247) (lf 139646903238746) (lf 3288670247) (lf 3288670247)) (node (lf 7047094345) (lf 1116994970222805046) (lf 7047094345) (lf 7047094345)) (node (lf 132506789404901) (lf 6936642381429482881036) (lf 132506789404901) (lf 132506789404901)) (lf 3457327))))) (node (node (node (node (node (lf 155653) (lf 3424565) (lf 155653) (lf 155653)) (node (lf 7046766629) (lf 1135030259721961477) (lf 7046766629) (lf 7046766629)) (node (lf 15638012103) (lf 1135024762163740726) (lf 15638012103) (lf 15638012103)) (node (lf 136904835915977) (lf 990874390789013516) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1384601) (lf 3457393) (lf 1384601) (lf 1384601)) (node (lf 105015105872015) (lf 1008919572671741980) (lf 105015105872015) (lf 105015105872015)) (node (lf 62128917192783) (lf 8486529217773582450784) (lf 62128917192783) (lf 62128917192783)) (node (lf 8523735119) (lf 118756785979406) (lf 8523735119) (lf 8523735119))) (node (node (lf 3422740499) (lf 14362001415) (lf 3422740499) (lf 3422740499)) (node (lf 31339772698647) (lf 13690830902) (lf 31339772698647) (lf 31339772698647)) (node (lf 5973401623) (lf 1022418280549646358) (lf 5973401623) (lf 5973401623)) (node (lf 16980582645) (lf 87971265249306) (lf 16980582645) (lf 16980582645))) (node (node (lf 18143888236565) (lf 131950321729590) (lf 18143888236565) (lf 18143888236565)) (node (lf 140200551866543) (lf 138553766936676) (lf 140200551866543) (lf 140200551866543)) (node (lf 6510223393) (lf 1022431476434206768) (lf 6510223393) (lf 6510223393)) (node (lf 1139548160517701820) (lf 114361021104176) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1335431) (lf 3350935) (lf 1335431) (lf 1335431)) (node (lf 3959775267) (lf 1135033558995271782) (lf 3959775267) (lf 3959775267)) (node (lf 13893197963) (lf 9150548933142830039098) (lf 13893197963) (lf 13893197963)) (node (lf 893027) (lf 7674638245168773726220) (lf 893027) (lf 893027))) (node (node (lf 7453250302387237781643) (lf 3391869) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11879702697) (lf 139646433181724) (lf 11879702697) (lf 11879702697)) (node (lf 132506252353743) (lf 9372081023002843512934) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129454063665) (lf 7010501419716539875348) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10182836929063844724740) (lf 16912523388) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12416622761) (lf 125356808634426) (lf 12416622761) (lf 12416622761)) (node (lf 1108004270018969750) (lf 1022431474957811738) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 8523800663) (lf 6493992592248802672672) (lf 8523800663) (lf 8523800663))) (node (node (lf 1297089471455625232) (lf 1144016568860000314) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 104465954111648) (lf 9297969756748374245422) (lf 104465954111648) (lf 104465954111648)) (node (lf 811043) (lf 1022425979681292348) (lf 811043) (lf 811043)) (node (lf 3178761) (lf 7305766440476973973564) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1613957) (lf 3260753) (lf 1613957) (lf 1613957)) (node (lf 15906250917) (lf 15033171996) (lf 15906250917) (lf 15906250917)) (node (lf 121510062301325) (lf 9150621000632472748108) (lf 121510062301325) (lf 121510062301325)) (node (lf 1958091) (lf 7010429358823966933006) (lf 1958091) (lf 1958091))) (node (node (lf 113811198713999) (lf 95666571690012) (lf 113811198713999) (lf 113811198713999)) (node (lf 12148170915) (lf 1135039055815114780) (lf 12148170915) (lf 12148170915)) (node (lf 6107619411) (lf 138003474382860) (lf 6107619411) (lf 6107619411)) (node (lf 958563) (lf 107762072190996) (lf 958563) (lf 958563))) (node (node (lf 117657878806662) (lf 1026916381478387758) (lf 117657878806662) (lf 117657878806662)) (node (lf 103916399583387) (lf 13825163342) (lf 103916399583387) (lf 103916399583387)) (node (lf 123709622509769) (lf 1022435873407041568) (lf 123709622509769) (lf 123709622509769)) (node (lf 13872496543863466164280) (lf 96768029491236) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10773132748219717271556) (lf 1026933971449659397) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 15369576645) (lf 9150611976940543574062) (lf 15369576645) (lf 15369576645)) (node (lf 8707908163813707907236) (lf 124809335324742) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3195157) (lf 14765506622) (lf 3195157) (lf 3195157)))) (node (node (node (lf 335897) (lf 3391845) (lf 335897) (lf 335897)) (node (lf 34637904994343) (lf 1080962874132037660) (lf 34637904994343) (lf 34637904994343)) (node (lf 100949364581849158054887438) (lf 8486529212276024311894) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 16175177933) (lf 990888684574605326) (lf 16175177933) (lf 16175177933))) (node (node (lf 5436219409) (lf 139646903238684) (lf 5436219409) (lf 5436219409)) (node (lf 103915996995749) (lf 138550143057966) (lf 103915996995749) (lf 103915996995749)) (node (lf 14564237461) (lf 1022407285298987028) (lf 14564237461) (lf 14564237461)) (node (lf 2023635) (lf 7674674279463350894614) (lf 2023635) (lf 2023635))) (node (node (lf 12416393365) (lf 1026919680013271092) (lf 12416393365) (lf 12416393365)) (node (lf 16980091067) (lf 15033172058) (lf 16980091067) (lf 16980091067)) (node (lf 139103322218701) (lf 15235055652) (lf 139103322218701) (lf 139103322218701)) (node (lf 1024123) (lf 7674701309857208188966) (lf 1024123) (lf 1024123))) (node (node (lf 88859811084653856798556166) (lf 1117010364392734806) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486466157489772093574) (lf 8855464075059188760628) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 9076843046387410583718) (lf 2056412) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3178789)))) (node (node (node (node (lf 155659) (lf 3211577) (lf 155659) (lf 155659)) (node (lf 11342766245) (lf 1080989263820882020) (lf 11342766245) (lf 11342766245)) (node (lf 14564335817) (lf 1035953265466703926) (lf 14564335817) (lf 14564335817)) (node (lf 132506789388457) (lf 6936669403027247153164) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1006739467) (lf 3424627) (lf 1006739467) (lf 1006739467)) (node (lf 8781505959783715651726) (lf 1117005965339246620) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 62127843418129) (lf 9371981940512506298464) (lf 62127843418129) (lf 62127843418129)) (node (lf 17114734831) (lf 6789077440436839301140) (lf 17114734831) (lf 17114734831))) (node (node (lf 12013707411) (lf 15033475168) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407855638) (lf 15033172022) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5839052823) (lf 1022435872735952918) (lf 5839052823) (lf 5839052823)) (node (lf 16980549861) (lf 6936804518712649908250) (lf 16980549861) (lf 16980549861))) (node (node (lf 33537051025429) (lf 139646903238710) (lf 33537051025429) (lf 33537051025429)) (node (lf 12819341473) (lf 138553901154406) (lf 12819341473) (lf 12819341473)) (node (lf 123709890961569) (lf 15235153968) (lf 123709890961569) (lf 123709890961569)) (node (lf 140204511772910) (lf 7010609525898806263864) (lf 140204511772910) (lf 140204511772910)))) (node (node (node (lf 1335443) (lf 3342661) (lf 1335443) (lf 1335443)) (node (lf 1532075) (lf 1144046255204073479) (lf 1532075) (lf 1532075)) (node (lf 42336231399437) (lf 8855446063959214129210) (lf 42336231399437) (lf 42336231399437)) (node (lf 909355) (lf 101164465455116) (lf 909355) (lf 909355))) (node (node (lf 9887580933094851559428) (lf 3506557) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1450153) (lf 1117015860944044060) (lf 1450153) (lf 1450153)) (node (lf 132506252353741) (lf 1022398488668962828) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192074449) (lf 7010510426915794632724) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12147925139) (lf 17046683655) (lf 12147925139) (lf 12147925139)) (node (lf 16711622809) (lf 138550948364346) (lf 16711622809) (lf 16711622809)) (node (lf 66526963769431) (lf 15234973722) (lf 66526963769431) (lf 66526963769431)) (node (lf 7986667575) (lf 101165807632416) (lf 7986667575) (lf 7986667575))) (node (node (lf 123156108083344) (lf 1008918475643289676) (lf 123156108083344) (lf 123156108083344)) (node (lf 13624713411) (lf 837765194242801710) (lf 13624713411) (lf 13624713411)) (node (lf 1859747) (lf 1044959920737026108) (lf 1859747) (lf 1859747)) (node (lf 3293449) (lf 107764756545596) (lf 3293449) (lf 3293449)))) (node (node (node (lf 581639) (lf 3227993) (lf 581639) (lf 581639)) (node (lf 15906152589) (lf 16643981340) (lf 15906152589) (lf 15906152589)) (node (lf 8707854109071898132676) (lf 8486466157483194499150) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056395) (lf 6125012664882062114830) (lf 2056395) (lf 2056395))) (node (node (lf 927837190414786694) (lf 117656804573212) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 837768498751226002) (lf 98967723868206) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1728707) (lf 1022398488803180558) (lf 1728707) (lf 1728707)) (node (lf 974899) (lf 14765162516) (lf 974899) (lf 974899))) (node (node (lf 5972893719) (lf 1135002771930857477) (lf 5972893719) (lf 5972893719)) (node (lf 9224227824150620029082) (lf 131955220676686) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101272265) (lf 16845635616) (lf 15101272265) (lf 15101272265)) (node (lf 136905775456441) (lf 103365099356196) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12148056227) (lf 1117005966212005966) (lf 12148056227) (lf 12148056227)) (node (lf 56630151028807) (lf 9298194936729743179822) (lf 56630151028807) (lf 56630151028807)) (node (lf 57731273252903) (lf 1022435876628267088) (lf 57731273252903) (lf 57731273252903)) (node (lf 3162391) (lf 127556503011396) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1106053) (lf 3408231) (lf 1106053) (lf 1106053)) (node (lf 91277957943850287122169894) (lf 6040240156) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912858267791) (lf 9298194958719975735382) (lf 114912858267791) (lf 114912858267791)) (node (lf 1941733) (lf 101164599672846) (lf 1941733) (lf 1941733))) (node (node (lf 14026940559) (lf 12080701492) (lf 14026940559) (lf 14026940559)) (node (lf 103916265447573) (lf 112162266251316) (lf 103916265447573) (lf 103916265447573)) (node (lf 16443285653) (lf 1022420479438716948) (lf 16443285653) (lf 16443285653)) (node (lf 2056371) (lf 7969840199041750106134) (lf 2056371) (lf 2056371))) (node (node (lf 14564139161) (lf 1116991672560844852) (lf 14564139161) (lf 14564139161)) (node (lf 1548469) (lf 16643981402) (lf 1548469) (lf 1548469)) (node (lf 6510305359) (lf 1022421580158320678) (lf 6510305359) (lf 6510305359)) (node (lf 2072827) (lf 114360350015526) (lf 2072827) (lf 2072827))) (node (node (lf 783718705347707014) (lf 123154228576346) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 5436416071) (lf 9150620987438333214772) (lf 5436416071) (lf 5436416071)) (node (lf 66527500755045) (lf 6493893502061884063756) (lf 66527500755045) (lf 66527500755045)) (lf 3309861)))) (node (node (node (node (lf 548883) (lf 3391803) (lf 548883) (lf 548883)) (node (lf 11879653541) (lf 1135032459349426276) (lf 11879653541) (lf 11879653541)) (node (lf 1663051) (lf 1144040757645852726) (lf 1663051) (lf 1663051)) (node (lf 136905372803241) (lf 6493974566855176880140) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10403029131) (lf 3375481) (lf 10403029131) (lf 10403029131)) (node (lf 62125695688721) (lf 1008923970718318620) (lf 62125695688721) (lf 62125695688721)) (node (lf 101553901350691461298454544) (lf 9372026978707803340900) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16040911055) (lf 6936669407425293664276) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161207443) (lf 15435874311) (lf 14161207443) (lf 14161207443)) (node (lf 31339772813353) (lf 16643981366) (lf 31339772813353) (lf 31339772813353)) (node (lf 119311441649815) (lf 15234940950) (lf 119311441649815) (lf 119311441649815)) (node (lf 16443547829) (lf 990895282449776666) (lf 16443547829) (lf 16443547829))) (node (node (lf 33537319477261) (lf 927843786745823290) (lf 33537319477261) (lf 33537319477261)) (node (lf 12685090993) (lf 139654083887216) (lf 12685090993) (lf 12685090993)) (node (lf 1013430876934635680) (lf 1022421581366280248) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 1148555360443678910) (lf 104465953177656) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1089541) (lf 3260743) (lf 1089541) (lf 1089541)) (node (lf 12550758563) (lf 11677319196) (lf 12550758563) (lf 12550758563)) (node (lf 12249124496039062568972) (lf 9298239979323086733370) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 109412288176133264657432618) (lf 990900779068473356) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 13758472331) (lf 3408255) (lf 13758472331) (lf 13758472331)) (node (lf 16174686353) (lf 1080989262411497500) (lf 16174686353) (lf 16174686353)) (node (lf 132506252353681) (lf 1022407284762116108) (lf 132506252353681) (lf 132506252353681)) (node (lf 132506789224625) (lf 6936804515414115024916) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10256632912558071889926) (lf 95666571755566) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 94905178124558541550665770) (lf 13690945612) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12691900407449987498008) (lf 1022413883174158368) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 17114783975) (lf 107762877497376) (lf 17114783975) (lf 17114783975))) (node (node (lf 11208532131) (lf 1080976069681348684) (lf 11208532131) (lf 11208532131)) (node (lf 1613893) (lf 9150503890549486485550) (lf 1613893) (lf 1613893)) (node (lf 107598678076773038304280612) (lf 124809335259198) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3260685) (lf 114361826410556) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1630343) (lf 3391835) (lf 1630343) (lf 1630343)) (node (lf 1062946280492531852) (lf 927837185984806940) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 8707854107422429315212) (lf 1135020364117262414) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584194661) (lf 7674566188674247294990) (lf 7584194661) (lf 7584194661))) (node (node (lf 2214731791) (lf 123154362794012) (lf 2214731791) (lf 2214731791)) (node (lf 31339638464533) (lf 113261375242286) (lf 31339638464533) (lf 31339638464533)) (node (lf 14832836819) (lf 1022425976594284558) (lf 14832836819) (lf 14832836819)) (node (lf 111830139851395718072385586) (lf 84672461881366) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 3825475609) (lf 1144009971790233646) (lf 3825475609) (lf 3825475609)) (node (lf 1548349) (lf 14362034262) (lf 1548349) (lf 1548349)) (node (lf 16711884953) (lf 1022420480512458788) (lf 16711884953) (lf 16711884953)) (node (lf 136905641107641) (lf 127554355527716) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 15369314469) (lf 117656804606038) (lf 15369314469) (lf 15369314469)) (node (lf 98531217821732469624815622) (lf 9372080992216517935150) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131407277777095) (lf 15235416144) (lf 131407277777095) (lf 131407277777095)) (node (lf 3293463) (lf 14765572166) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1646727) (lf 3359083) (lf 1646727) (lf 1646727)) (node (lf 105015240155303) (lf 1026922976333217820) (lf 105015240155303) (lf 105015240155303)) (node (lf 8781587041621250719886) (lf 1135030259721961562) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1957999) (lf 990896381156114446) (lf 1957999) (lf 1957999))) (node (node (lf 11879587985) (lf 1105974) (lf 11879587985) (lf 11879587985)) (node (lf 9002857885867424759972) (lf 123157382692916) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098997070428668052) (lf 124809334915092) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 9224480056518695862450) (lf 104463671476246) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 50031738707987) (lf 1144013270325116980) (lf 50031738707987) (lf 50031738707987)) (node (lf 34638576148527) (lf 126458870415456) (lf 34638576148527) (lf 34638576148527)) (node (lf 8523620431) (lf 1022435873809694758) (lf 8523620431) (lf 8523620431)) (node (lf 1711436586065756268) (lf 101166881374256) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1035923583015338118) (lf 131950321729626) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5973286981) (lf 9372026952319524274228) (lf 5973286981) (lf 5973286981)) (node (lf 66528037642313) (lf 5903624713299868942348) (lf 66528037642313) (lf 66528037642313)) (lf 3309863)))) (node (node (node (node (lf 1335429) (lf 3522875) (lf 1335429) (lf 1335429)) (node (lf 15637815465) (lf 1117019159478976517) (lf 15637815465) (lf 15637815465)) (node (lf 13893214411) (lf 1144052852273938486) (lf 13893214411) (lf 13893214411)) (node (lf 9150634525732254580904) (lf 87970325725196) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 11476787339) (lf 3473785) (lf 11476787339) (lf 11476787339)) (node (lf 11879702697) (lf 1117010363385823260) (lf 11879702697) (lf 11879702697)) (node (lf 132505178595533) (lf 9298240003512342544486) (lf 132505178595533) (lf 132505178595533)) (node (lf 16040714415) (lf 6789122476433113088020) (lf 16040714415) (lf 16040714415))) (node (node (lf 1220629) (lf 16107044871) (lf 1220629) (lf 1220629)) (node (lf 66524279119913) (lf 113262180548666) (lf 66524279119913) (lf 66524279119913)) (node (lf 1108004270019068102) (lf 1022408385213284378) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 8121147495) (lf 114359544709146) (lf 8121147495) (lf 8121147495))) (node (node (lf 1297054836503805968) (lf 1035930177802911802) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 855787295642878112) (lf 810743594062610478) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 1013430876934635680) (lf 1044959920468590648) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3416479) (lf 118759604551736) (lf 3416479) (lf 3416479)))) (node (node (node (lf 565253) (lf 3457359) (lf 565253) (lf 565253)) (node (lf 11476967565) (lf 13690830876) (lf 11476967565) (lf 11476967565)) (node (lf 121510062301381) (lf 1144026463994593356) (lf 121510062301381) (lf 121510062301381)) (node (lf 1941707) (lf 118756651761676) (lf 1941707) (lf 1941707))) (node (node (lf 43433863553039) (lf 8926216199) (lf 43433863553039) (lf 43433863553039)) (node (lf 3691421747) (lf 1117019159478976540) (lf 3691421747) (lf 3691421747)) (node (lf 8855446076609906966672) (lf 1022421578413490188) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1085498367919390896) (lf 990895282047123476) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 118207768879251) (lf 963865986695086126) (lf 118207768879251) (lf 118207768879251)) (node (lf 94905178124557991190806554) (lf 136353133035596) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 15101272279) (lf 1022421579755667488) (lf 15101272279) (lf 15101272279)) (node (lf 2039929) (lf 118757993938976) (lf 2039929) (lf 2039929))) (node (node (lf 12013854883) (lf 963883578881130574) (lf 12013854883) (lf 12013854883)) (node (lf 11953940561512800755716) (lf 9298167915131978907694) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 128108474179749) (lf 15235317828) (lf 128108474179749) (lf 128108474179749)) (node (lf 3260687) (lf 14765490236) (lf 3260687) (lf 3260687)))) (node (node (node (lf 598023) (lf 3539291) (lf 598023) (lf 598023)) (node (lf 1433647) (lf 918833285130780700) (lf 1433647) (lf 1433647)) (node (lf 44535523106831) (lf 1117010363385856086) (lf 44535523106831) (lf 44535523106831)) (node (lf 7315693645) (lf 990883187016384526) (lf 7315693645) (lf 7315693645))) (node (node (lf 3288473613) (lf 136348368306204) (lf 3288473613) (lf 3288473613)) (node (lf 93091568007182266614972436) (lf 125356003328046) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14832836805) (lf 15234875406) (lf 14832836805) (lf 14832836805)) (node (lf 2007251) (lf 7674593214670058078230) (lf 2007251) (lf 2007251))) (node (node (lf 10805780631) (lf 918833288956182580) (lf 10805780631) (lf 10805780631)) (node (lf 68723570810909) (lf 131955757547606) (lf 68723570810909) (lf 68723570810909)) (node (lf 6107586587) (lf 1022431475628900388) (lf 6107586587) (lf 6107586587)) (node (lf 1121531563521802424) (lf 7674674288259443916838) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 56628540153895) (lf 1026938371845161046) (lf 56628540153895) (lf 56628540153895)) (node (lf 127008023109831) (lf 9150503893848021368884) (lf 127008023109831) (lf 127008023109831)) (node (lf 128108608413863) (lf 15235481688) (lf 128108608413863) (lf 128108608413863)) (node (lf 3211553) (lf 127557308317776) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1646725) (lf 3285391) (lf 1646725) (lf 1646725)) (node (lf 131403519221903) (lf 1008918473160097820) (lf 131403519221903) (lf 131403519221903)) (node (lf 1712209) (lf 1080990361923141722) (lf 1712209) (lf 1712209)) (node (lf 7584210991) (lf 990900779202691086) (lf 7584210991) (lf 7584210991))) (node (node (lf 1204243) (lf 13691314252) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424645268) (lf 136351522422836) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5973401683) (lf 1022401787874983958) (lf 5973401683) (lf 5973401683)) (node (lf 8121131061) (lf 14765178902) (lf 8121131061) (lf 8121131061))) (node (node (lf 12483518610) (lf 8926216246) (lf 12483518610) (lf 12483518610)) (node (lf 1432179320012849198) (lf 139653010145376) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 8523538511) (lf 16845684774) (lf 8523538511) (lf 8523538511)) (node (lf 14020088513050675347516) (lf 7969876242132420296752) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 3825541159) (lf 1026943867054456837) (lf 3825541159) (lf 3825541159)) (node (lf 7047159881) (lf 1144016568389681206) (lf 7047159881) (lf 7047159881)) (node (lf 136904835916005) (lf 990873291277369356) (lf 136904835916005) (lf 136904835916005)) (lf 3178801))))) (node (node (node (node (node (lf 548869) (lf 3408183) (lf 548869) (lf 548869)) (node (lf 3825606697) (lf 1135030260326170720) (lf 3825606697) (lf 3825606697)) (node (lf 14027399365) (lf 1144031961552699446) (lf 14027399365) (lf 14027399365)) (node (lf 136904835915945) (lf 82472767504396) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1646745) (lf 3482023) (lf 1646745) (lf 1646745)) (node (lf 7010555477762724118670) (lf 1026933971449659420) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 53331750395977) (lf 8855464099248444571744) (lf 53331750395977) (lf 53331750395977)) (node (lf 8523735087) (lf 14765113358) (lf 8523735087) (lf 8523735087))) (node (node (lf 5570224147) (lf 14362402902) (lf 5570224147) (lf 5570224147)) (node (lf 34638307680295) (lf 13825065014) (lf 34638307680295) (lf 34638307680295)) (node (lf 65426915254343) (lf 1022420479572934678) (lf 65426915254343) (lf 65426915254343)) (node (lf 16712114405) (lf 7010510430214329516058) (lf 16712114405) (lf 16712114405))) (node (node (lf 18143888236557) (lf 136348368306230) (lf 18143888236557) (lf 18143888236557)) (node (lf 139650796044462) (lf 139653278580836) (lf 139650796044462) (lf 139650796044462)) (node (lf 53332287299617) (lf 124809335144496) (lf 53332287299617) (lf 53332287299617)) (node (lf 9335178535360133824700) (lf 118759067680816) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1204363) (lf 3547567) (lf 1204363) (lf 1204363)) (node (lf 3959775243) (lf 1144040758250029158) (lf 3959775243) (lf 3959775243)) (node (lf 927853687049044106) (lf 9298122885732774887482) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 893003) (lf 96766418878476) (lf 893003) (lf 893003))) (node (node (lf 1155085) (lf 3416479) (lf 1155085) (lf 1155085)) (node (lf 11879702673) (lf 1026943867054456860) (lf 11879702673) (lf 11879702673)) (node (lf 123709085573265) (lf 9298276037806919712880) (lf 123709085573265) (lf 123709085573265)) (node (lf 13577312605488510992464) (lf 7231862348601457147924) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10182836931263069331460) (lf 16912539772) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 12416622745) (lf 126456320278586) (lf 12416622745) (lf 12416622745)) (node (lf 1108003719927611542) (lf 1022435873004388378) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8523800631) (lf 91270202834976) (lf 8523800631) (lf 8523800631))) (node (node (lf 10625756950164750401552) (lf 927853682350473292) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 103366442483872) (lf 9371756733043346669614) (lf 103366442483872) (lf 103366442483872)) (node (lf 1876195) (lf 1022431477239513148) (lf 1876195) (lf 1876195)) (node (lf 3211529) (lf 7674701321951836094524) (lf 3211529) (lf 3211529)))) (node (node (node (lf 122887) (lf 3342673) (lf 122887) (lf 122887)) (node (lf 12685025421) (lf 15301640220) (lf 12685025421) (lf 12685025421)) (node (lf 130306155323533) (lf 963883575995449422) (lf 130306155323533) (lf 130306155323533)) (node (lf 1958059) (lf 8559955861018387841038) (lf 1958059) (lf 1958059))) (node (node (lf 783705509597364358) (lf 98965106622492) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12148170899) (lf 1144046255204073500) (lf 12148170899) (lf 12148170899)) (node (lf 6107586627) (lf 1044959917515800588) (lf 6107586627) (lf 6107586627)) (node (lf 958547) (lf 114359142055956) (lf 958547) (lf 958547))) (node (node (lf 1677910037) (lf 1035923580733145134) (lf 1677910037) (lf 1677910037)) (node (lf 105015911276699) (lf 123159127523406) (lf 105015911276699) (lf 105015911276699)) (node (lf 136904298930391) (lf 124809335013408) (lf 136904298930391) (lf 136904298930391)) (node (lf 13872496543863466033208) (lf 7010591500505180471332) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10773348921001831055364) (lf 1026933973664432206) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 15369609413) (lf 9371972905825460846638) (lf 15369609413) (lf 15369609413)) (node (lf 9003056068993060733092) (lf 1044959921408114758) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3227925) (lf 127556100358206) (lf 3227925) (lf 3227925)))) (node (node (node (lf 598041) (lf 3424613) (lf 598041) (lf 598041)) (node (lf 26941189316623) (lf 1135006070465789980) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912858300615) (lf 8855464093750886432854) (lf 114912858300615) (lf 114912858300615)) (node (lf 1974509) (lf 8560081961807954444302) (lf 1974509) (lf 1974509))) (node (node (lf 9731956877) (lf 11678031918) (lf 9731956877) (lf 9731956877)) (node (lf 103915996995733) (lf 139649654702126) (lf 103915996995733) (lf 103915996995733)) (node (lf 16443449493) (lf 1022408384810631188) (lf 16443449493) (lf 16443449493)) (node (lf 2023603) (lf 101165136543766) (lf 2023603) (lf 2023603))) (node (node (lf 14563877013) (lf 1026919677798285319) (lf 14563877013) (lf 14563877013)) (node (lf 12685107381) (lf 15301640282) (lf 12685107381) (lf 12685107381)) (node (lf 16980353229) (lf 1022413883576811558) (lf 16980353229) (lf 16980353229)) (node (lf 1040507) (lf 990896382766727206) (lf 1040507) (lf 1040507))) (node (node (lf 88859811120682653817520134) (lf 1135024762768031830) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8486466157489704943750) (lf 9150611980239078457396) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9076870067985174806694) (lf 15571116136) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3195173)))) (node (node (node (node (lf 286731) (lf 3277113) (lf 286731) (lf 286731)) (node (lf 11879653543) (lf 1117018059967332357) (lf 11879653543) (lf 11879653543)) (node (lf 15638077641) (lf 1144039658134208566) (lf 15638077641) (lf 15638077641)) (node (lf 136904835899593) (lf 990876589812301836) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1812045835) (lf 3473779) (lf 1812045835) (lf 1812045835)) (node (lf 8781505959783715618958) (lf 1135020364117164060) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62128917192777) (lf 9298194966416557129828) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175194319) (lf 82473304375316) (lf 16175194319) (lf 16175194319))) (node (node (lf 14161191059) (lf 15033491552) (lf 14161191059) (lf 14161191059)) (node (lf 93696104703966975552176150) (lf 15301640246) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 119311441748167) (lf 124809334931478) (lf 119311441748167) (lf 119311441748167)) (node (lf 2072821) (lf 990893083426488346) (lf 2072821) (lf 2072821))) (node (node (lf 33537051025421) (lf 139646432886791) (lf 33537051025421) (lf 33537051025421)) (node (lf 12819308721) (lf 139653412798566) (lf 12819308721) (lf 12819308721)) (node (lf 123709890896033) (lf 11812167728) (lf 123709890896033) (lf 123709890896033)) (node (lf 1148555360443678910) (lf 990895284463042616) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1597587) (lf 3162439) (lf 1597587) (lf 1597587)) (node (lf 1400971) (lf 1135043454465704056) (lf 1400971) (lf 1400971)) (node (lf 44535388872717) (lf 9371954898024021098554) (lf 44535388872717) (lf 44535388872717)) (node (lf 811083) (lf 990895281510252556) (lf 811083) (lf 811083))) (node (node (lf 81000833945388945089052676) (lf 3539325) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16174686377) (lf 1135030259721961500) (lf 16174686377) (lf 16174686377)) (node (lf 123709085556881) (lf 1022399588180606988) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507191877809) (lf 91269397528596) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12147957909) (lf 17046757502) (lf 12147957909) (lf 12147957909)) (node (lf 1116994424494424216) (lf 139650460008506) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 66526963769417) (lf 16845586458) (lf 66526963769417) (lf 66526963769417)) (node (lf 17114800375) (lf 990895282852429856) (lf 17114800375) (lf 17114800375))) (node (node (lf 1335331) (lf 1026932871938015237) (lf 1335331) (lf 1335331)) (node (lf 13624729795) (lf 9150422825756193669166) (lf 13624729795) (lf 13624729795)) (node (lf 1876069) (lf 15235252284) (lf 1876069) (lf 1876069)) (node (lf 3326217) (lf 7969885255928744820796) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1171591) (lf 3277145) (lf 1171591) (lf 1171591)) (node (lf 15906349197) (lf 16912449564) (lf 15906349197) (lf 15906349197)) (node (lf 8117504253868195217548) (lf 9298122896727891165262) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2056363) (lf 7010456380421731205134) (lf 2056363) (lf 2056363))) (node (node (lf 927837190347636870) (lf 9060433948) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1482805) (lf 11677384750) (lf 1482805) (lf 1482805)) (node (lf 1728659) (lf 1022405085873045518) (lf 1728659) (lf 1728659)) (node (lf 811091) (lf 127553281785876) (lf 811091) (lf 811091))) (node (node (lf 2214797333) (lf 1135002772535476270) (lf 2214797333) (lf 2214797333)) (node (lf 9224227824150619963546) (lf 136353267253326) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16711950553) (lf 1022408385884373028) (lf 16711950553) (lf 16711950553)) (node (lf 136905775325369) (lf 104464611000356) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 15369281699) (lf 1144027563976278094) (lf 15369281699) (lf 15369281699)) (node (lf 56630687948871) (lf 9371981913024715604014) (lf 56630687948871) (lf 56630687948871)) (node (lf 108203214782563847118798918) (lf 124809335406672) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3211543) (lf 990906280519008326) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1187975) (lf 3424615) (lf 1187975) (lf 1187975)) (node (lf 91277957943849737030778894) (lf 123151745204252) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 131405666967695) (lf 9150666042126304673878) (lf 131405666967695) (lf 131405666967695)) (node (lf 16980484301) (lf 7010609502809062080526) (lf 16980484301) (lf 16980484301))) (node (node (lf 10805715085) (lf 442373) (lf 10805715085) (lf 10805715085)) (node (lf 101716973625493) (lf 113261777895476) (lf 101716973625493) (lf 101716973625493)) (node (lf 1098999269854691524) (lf 1022425976996937748) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 1859795) (lf 990895282181341206) (lf 1859795) (lf 1859795))) (node (node (lf 7969822190145161576596) (lf 1116991671687872519) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 16980091061) (lf 16912449626) (lf 16980091061) (lf 16980091061)) (node (lf 8523620443) (lf 1022424878693253158) (lf 8523620443) (lf 8523620443)) (node (lf 2089211) (lf 118758396592166) (lf 2089211) (lf 2089211))) (node (node (lf 8486285992611741450374) (lf 125353251864666) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5973286983) (lf 9371981916323250487348) (lf 5973286983) (lf 5973286983)) (node (lf 57731273498697) (lf 7010402336126691033100) (lf 57731273498697) (lf 57731273498697)) (lf 3162407)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440955) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416524453) (lf 1144039658604183652) (lf 12416524453) (lf 12416524453)) (node (lf 5302231115) (lf 1144046255204073526) (lf 5302231115) (lf 5302231115)) (node (lf 9150666052579048063176) (lf 6936696424625011425292) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 11476770955) (lf 3408249) (lf 11476770955) (lf 11476770955)) (node (lf 1369121227842846736) (lf 1026938369496236060) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 101553901350691461164236816) (lf 9298276031209849946212) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16040911023) (lf 990876590349172756) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013756563) (lf 15436144742) (lf 12013756563) (lf 12013756563)) (node (lf 66524279136309) (lf 16912449590) (lf 66524279136309) (lf 66524279136309)) (node (lf 135804250415255) (lf 16845553686) (lf 135804250415255) (lf 135804250415255)) (node (lf 2007221) (lf 8560136011600552755226) (lf 2007221) (lf 2007221))) (node (node (lf 33537050976269) (lf 963872583764852794) (lf 33537050976269) (lf 33537050976269)) (node (lf 12685090977) (lf 138555109113976) (lf 12685090977) (lf 12685090977)) (node (lf 123709823844512) (lf 1022425979412856888) (lf 123709823844512) (lf 123709823844512)) (node (lf 3162371) (lf 107764488110136) (lf 3162371) (lf 3162371)))) (node (node (node (lf 106501) (lf 3293511) (lf 106501) (lf 106501)) (node (lf 12550758539) (lf 12080021532) (lf 12550758539) (lf 12550758539)) (node (lf 121510062301387) (lf 9372026955618059157562) (lf 121510062301387) (lf 121510062301387)) (node (lf 1958125) (lf 114358605185036) (lf 1958125) (lf 1958125))) (node (node (lf 13758505101) (lf 3441023) (lf 13758505101) (lf 13758505101)) (node (lf 16174686377) (lf 1117018059967332380) (lf 16174686377) (lf 16174686377)) (node (lf 8855446076609906966728) (lf 1022408384273760268) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1085498367919587536) (lf 7010591491709087449108) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10256777027746147745798) (lf 837765197128482862) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 94905178124558541550665754) (lf 123158993305676) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12691900403601495359512) (lf 828750299010629664) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 17114783959) (lf 108862389141536) (lf 17114783959) (lf 17114783959))) (node (node (lf 11476967587) (lf 1117004866700378188) (lf 11476967587) (lf 11476967587)) (node (lf 11953832472922519257092) (lf 9298086850338686091310) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 107598678076771388835266596) (lf 1044959920871243838) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3162383) (lf 990910677894496316) (lf 3162383) (lf 3162383)))) (node (node (node (lf 139271) (lf 3440987) (lf 139271) (lf 139271)) (node (lf 1062952877965000844) (lf 95663551791132) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 8707854109071898083468) (lf 1144027563506221134) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8389533805) (lf 87970459942926) (lf 8389533805) (lf 8389533805))) (node (node (lf 3288473615) (lf 125353251864604) (lf 3288473615) (lf 3288473615)) (node (lf 33538661720085) (lf 117659421818926) (lf 33538661720085) (lf 33538661720085)) (node (lf 14564352197) (lf 1022431474152505358) (lf 14564352197) (lf 14564352197)) (node (lf 2023669) (lf 6789122477532624715798) (lf 2023669) (lf 2023669))) (node (node (lf 5972959257) (lf 1144009971924451374) (lf 5972959257) (lf 5972959257)) (node (lf 33539064504349) (lf 123159664394326) (lf 33539064504349) (lf 33539064504349)) (node (lf 136904298930377) (lf 1022421580024102948) (lf 136904298930377) (lf 136904298930377)) (node (lf 136904835801273) (lf 990888686185218086) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 15369412773) (lf 1008923973201428566) (lf 15369412773) (lf 15369412773)) (node (lf 98531217821735768226848774) (lf 1144013269854765108) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407277777063) (lf 16846028880) (lf 131407277777063) (lf 131407277777063)) (node (lf 3326231) (lf 127556637229126) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1187973) (lf 3391851) (lf 1187973) (lf 1187973)) (node (lf 97318524477583) (lf 1080966172666970140) (lf 97318524477583) (lf 97318524477583)) (node (lf 1071971074416656526) (lf 1144037459110920282) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 7584211047) (lf 8560145012202737745934) (lf 7584211047) (lf 7584211047))) (node (node (lf 14027071633) (lf 12483338298) (lf 14027071633) (lf 14027071633)) (node (lf 9002857885867424759956) (lf 125356405981236) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098999269451923604) (lf 1044959918052671508) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 2007157) (lf 108861718052886) (lf 2007157) (lf 2007157))) (node (node (lf 50031738707979) (lf 102263507337270) (lf 50031738707979) (lf 50031738707979)) (node (lf 69823216705591) (lf 131956428636256) (lf 69823216705591) (lf 69823216705591)) (node (lf 6107619407) (lf 124809335062566) (lf 6107619407) (lf 6107619407)) (node (lf 14020088513050675347516) (lf 103365904662576) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1384489) (lf 136348368306266) (lf 1384489) (lf 1384489)) (node (lf 7047028805) (lf 9372080995515052818484) (lf 7047028805) (lf 7047028805)) (node (lf 66528037642281) (lf 6051198665889813790732) (lf 66528037642281) (lf 66528037642281)) (lf 3408175)))) (node (node (node (node (lf 1597573) (lf 3244349) (lf 1597573) (lf 1597573)) (node (lf 15637881001) (lf 1117019160351539302) (lf 15637881001) (lf 15637881001)) (node (lf 13758980291) (lf 9150503897146556252218) (lf 13758980291) (lf 13758980291)) (node (lf 9150666052579047833768) (lf 6936714439023520940044) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 13624270987) (lf 3187075) (lf 13624270987) (lf 13624270987)) (node (lf 1450159) (lf 1135024762163740700) (lf 1450159) (lf 1450159)) (node (lf 114912858316945) (lf 9372026979807314968678) (lf 114912858316945) (lf 114912858316945)) (node (lf 9372026984762097385646) (lf 6936696429023057936404) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 29139004497941) (lf 16107233392) (lf 29139004497941) (lf 29139004497941)) (node (lf 11511025036863824265240) (lf 117660227125306) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 972895731106496662) (lf 1022418280818081818) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 8121147479) (lf 118757591285786) (lf 8121147479) (lf 8121147479))) (node (node (lf 10625756950164750401552) (lf 1080966174076698682) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 104466222612656) (lf 6862999539014284247086) (lf 104466222612656) (lf 104466222612656)) (node (lf 827491) (lf 15235219512) (lf 827491) (lf 827491)) (node (lf 3482023) (lf 14765457464) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1155205) (lf 3178833) (lf 1155205) (lf 1155205)) (node (lf 12684976269) (lf 13825064988) (lf 12684976269) (lf 12684976269)) (node (lf 130306155323589) (lf 9298167931624653324364) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941675) (lf 14765096972) (lf 1941675) (lf 1941675))) (node (node (lf 9961448974183116652550) (lf 136348368306183) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 3959857203) (lf 1135033558256893980) (lf 3959857203) (lf 3959857203)) (node (lf 8855446076609906933904) (lf 1022425976460066828) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1085498367650955440) (lf 8560136008302017871892) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 83573018345606) (lf 963865986829303854) (lf 83573018345606) (lf 83573018345606)) (node (lf 105016045559987) (lf 138552156323916) (lf 105016045559987) (lf 105016045559987)) (node (lf 14564384969) (lf 1022424878290599968) (lf 14564384969) (lf 14564384969)) (node (lf 66528306077785) (lf 1044956070567280672) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 8338730055520019054755) (lf 963883579015348302) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13758931139) (lf 9371954891426951331886) (lf 13758931139) (lf 13758931139)) (node (lf 130307497435301) (lf 16845930564) (lf 130307497435301) (lf 130307497435301)) (node (lf 3293455) (lf 127555966140476) (lf 3293455) (lf 3293455)))) (node (node (node (lf 204817) (lf 3318163) (lf 204817) (lf 204817)) (node (lf 26941189349415) (lf 98962086723612) (lf 26941189349415) (lf 26941189349415)) (node (lf 5436465167) (lf 1135024762163773526) (lf 5436465167) (lf 5436465167)) (node (lf 8389501005) (lf 8560036925811680657422) (lf 8389501005) (lf 8389501005))) (node (node (lf 5435957261) (lf 136347495137287) (lf 5435957261) (lf 5435957261)) (node (lf 103916265447603) (lf 126455514972206) (lf 103916265447603) (lf 103916265447603)) (node (lf 16443482329) (lf 16845488142) (lf 16443482329) (lf 16443482329)) (node (lf 2007219) (lf 91269531746326) (lf 2007219) (lf 2007219))) (node (node (lf 12416393367) (lf 927840488210939956) (lf 12416393367) (lf 12416393367)) (node (lf 1423205656064065564) (lf 136353804124246) (lf 1423205656064065564) (lf 1423205656064065564)) (node (lf 12765696388194831515674) (lf 1022435873675477028) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 9187586568371679461560) (lf 101166210285606) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 56628540137507) (lf 1035945571099918422) (lf 56628540137507) (lf 56628540137507)) (node (lf 7896134315035445444742) (lf 1135006070466101300) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 135805189808295) (lf 16846094424) (lf 135805189808295) (lf 135805189808295)) (node (lf 3244321) (lf 14765719640) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1253521) (lf 3375473) (lf 1253521) (lf 1253521)) (node (lf 105015105904807) (lf 1135019264605519900) (lf 105015105904807) (lf 105015105904807)) (node (lf 53331750412365) (lf 1144040757645852762) (lf 53331750412365) (lf 53331750412365)) (node (lf 8523735143) (lf 108861181181966) (lf 8523735143) (lf 8523735143))) (node (node (lf 1543675923) (lf 13825531982) (lf 1543675923) (lf 1543675923)) (node (lf 31339772796967) (lf 138550545711156) (lf 31339772796967) (lf 31339772796967)) (node (lf 48934106587207) (lf 1022405086409916438) (lf 48934106587207) (lf 48934106587207)) (node (lf 8389566565) (lf 127553416003606) (lf 8389566565) (lf 8389566565))) (node (node (lf 12483518602) (lf 123154228576310) (lf 12483518602) (lf 12483518602)) (node (lf 12819325103) (lf 126459138850916) (lf 12819325103) (lf 12819325103)) (node (lf 1843297) (lf 1022418282294476848) (lf 1843297) (lf 1843297)) (node (lf 1139548161054703836) (lf 107763951239216) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 7046766631) (lf 1026943869269082208) (lf 7046766631) (lf 7046766631)) (node (lf 13490512069) (lf 1144027563506122806) (lf 13490512069) (lf 13490512069)) (node (lf 128108608659657) (lf 8559955859918876213260) (lf 128108608659657) (lf 128108608659657)) (lf 3211569))))) (node (node (node (node (node (lf 90119) (lf 3424567) (lf 90119) (lf 90119)) (node (lf 7046832169) (lf 1144037459580928096) (lf 7046832169) (lf 7046832169)) (node (lf 14564270277) (lf 1135030259721961526) (lf 14564270277) (lf 14564270277)) (node (lf 136905372803301) (lf 5903651734897633214476) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1646761) (lf 3359091) (lf 1646761) (lf 1646761)) (node (lf 8781505959783715651750) (lf 1035941170838618140) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62127843418185) (lf 9298185957018279116896) (lf 62127843418185) (lf 62127843418185)) (node (lf 7449731119) (lf 127552879132686) (lf 7449731119) (lf 7449731119))) (node (node (lf 10134659219) (lf 1089626) (lf 10134659219) (lf 10134659219)) (node (lf 34638307581975) (lf 14362001462) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106488855) (lf 1022425977131155478) (lf 48934106488855) (lf 48934106488855)) (node (lf 2040053) (lf 7010555466210603302938) (lf 2040053) (lf 2040053))) (node (node (lf 33537319477275) (lf 138547391594550) (lf 33537319477275) (lf 33537319477275)) (node (lf 12819341497) (lf 131956831289446) (lf 12819341497) (lf 12819341497)) (node (lf 1585320401054597152) (lf 1044959919931719728) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 2089087) (lf 14765391920) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1335435) (lf 3195205) (lf 1335435) (lf 1335435)) (node (lf 1433771) (lf 1135039056419192944) (lf 1433771) (lf 1433771)) (node (lf 1679437) (lf 1135009369000984634) (lf 1679437) (lf 1679437)) (node (lf 892971) (lf 6936804511016068513804) (lf 892971) (lf 892971))) (node (node (lf 42333143932939) (lf 3441021) (lf 42333143932939) (lf 42333143932939)) (node (lf 16174686383) (lf 1035951066443415580) (lf 16174686383) (lf 16174686383)) (node (lf 132505178595473) (lf 9372081028500401651824) (lf 132505178595473) (lf 132505178595473)) (node (lf 13577312605488510992432) (lf 990882087907393556) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 99516071190675) (lf 17046683653) (lf 99516071190675) (lf 99516071190675)) (node (lf 16711622837) (lf 131953878499386) (lf 16711622837) (lf 16711622837)) (node (lf 1777753) (lf 124809334964250) (lf 1777753) (lf 1777753)) (node (lf 7986798679) (lf 7674638256163890004000) (lf 7986798679) (lf 7986798679))) (node (node (lf 15100813465) (lf 963882479369502796) (lf 15100813465) (lf 15100813465)) (node (lf 4765294659) (lf 1116988373153005614) (lf 4765294659) (lf 4765294659)) (node (lf 1892579) (lf 1022435875286089788) (lf 1892579) (lf 1892579)) (node (lf 3227913) (lf 7969849227131725791292) (lf 3227913) (lf 3227913)))) (node (node (node (lf 188423) (lf 3178841) (lf 188423) (lf 188423)) (node (lf 15906250893) (lf 15435874332) (lf 15906250893) (lf 15906250893)) (node (lf 121509793800333) (lf 8265105228598277226574) (lf 121509793800333) (lf 121509793800333)) (node (lf 1859787) (lf 81373390077966) (lf 1859787) (lf 1859787))) (node (node (lf 927820697673220230) (lf 112159246352412) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 12550824099) (lf 1135043453861691420) (lf 12550824099) (lf 12550824099)) (node (lf 6107586579) (lf 15234859020) (lf 6107586579) (lf 6107586579)) (node (lf 958515) (lf 118757188632596) (lf 958515) (lf 958515))) (node (node (lf 2214797335) (lf 1080959577006932014) (lf 2214797335) (lf 2214797335)) (node (lf 105015911211163) (lf 125358150811726) (lf 105015911211163) (lf 105015911211163)) (node (lf 136903762043081) (lf 1044959918857977888) (lf 136903762043081) (lf 136903762043081)) (node (lf 113643491687329514818043960) (lf 101166076067876) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 88255274414891845003001860) (lf 1080977169192976462) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8412634141899923931268) (lf 8855473078959908634670) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9003074083391570215076) (lf 15235334214) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3277077) (lf 114362363281476) (lf 3277077) (lf 3277077)))) (node (node (node (lf 598057) (lf 3457381) (lf 598057) (lf 598057)) (node (lf 34637904994319) (lf 1144013269854748700) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912858300559) (lf 9150611998930776129622) (lf 114912858300559) (lf 114912858300559)) (node (lf 16980484325) (lf 96766553096206) (lf 16980484325) (lf 16980484325))) (node (node (lf 10805715087) (lf 11678048302) (lf 10805715087) (lf 10805715087)) (node (lf 99517816152213) (lf 12080037940) (lf 99517816152213) (lf 99517816152213)) (node (lf 14832672917) (lf 1022413882368851988) (lf 14832672917) (lf 14832672917)) (node (lf 2056419) (lf 7010609507207108591638) (lf 2056419) (lf 2056419))) (node (node (lf 12416458905) (lf 1035926879268028468) (lf 12416458905) (lf 12416458905)) (node (lf 139100906021045) (lf 15435874394) (lf 139100906021045) (lf 139100906021045)) (node (lf 138553499295948) (lf 1022418281623388198) (lf 138553499295948) (lf 138553499295948)) (node (lf 1007707) (lf 104464745218086) (lf 1007707) (lf 1007707))) (node (node (lf 88859811120685952419553286) (lf 1144031962022789206) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1646665) (lf 9371972909123995729972) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 5903597691702104670220) (lf 1908841) (lf 1908841)) (lf 3227941)))) (node (node (node (node (lf 548875) (lf 3309881) (lf 548875) (lf 548875)) (node (lf 12416524455) (lf 1117018060839911524) (lf 12416524455) (lf 12416524455)) (node (lf 15638143177) (lf 1117019159478976566) (lf 15638143177) (lf 15638143177)) (node (lf 136904835899561) (lf 8559982881516640485388) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1812062219) (lf 3539315) (lf 1812062219) (lf 1812062219)) (node (lf 1450033) (lf 1144027563506122780) (lf 1450033) (lf 1450033)) (node (lf 62128917192721) (lf 9371981942711529554020) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194287) (lf 5903651739295679725588) (lf 16175194287) (lf 16175194287))) (node (node (lf 10403111059) (lf 15301910628) (lf 10403111059) (lf 10403111059)) (node (lf 93696104730988573316399126) (lf 15435874358) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 119311441748119) (lf 1044959918186889238) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980549813) (lf 101165404979226) (lf 16980549813) (lf 16980549813))) (node (node (lf 18143888187405) (lf 139647037456438) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819308705) (lf 136355548954736) (lf 12819308705) (lf 12819308705)) (node (lf 123709622460577) (lf 16845766704) (lf 123709622460577) (lf 123709622460577)) (node (lf 140204511772862) (lf 103366441533496) (lf 140204511772862) (lf 140204511772862)))) (node (node (node (lf 1597603) (lf 3211591) (lf 1597603) (lf 1597603)) (node (lf 11745452195) (lf 1144050653720461432) (lf 11745452195) (lf 11745452195)) (node (lf 12249124497688531386436) (lf 8855464078357723643962) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 811051) (lf 103363488743436) (lf 811051) (lf 811051))) (node (node (lf 9887797105876965343236) (lf 3359103) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1450129) (lf 1144037459110920220) (lf 1450129) (lf 1450129)) (node (lf 132505178579089) (lf 1022401787203895308) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507057856721) (lf 7010555462912068419604) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 810731505810817156) (lf 810743599364210734) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1531963) (lf 113263388508236) (lf 1531963) (lf 1531963)) (node (lf 12691900407449987498056) (lf 1022407286104293408) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 16712130791) (lf 103364830920736) (lf 16712130791) (lf 16712130791))) (node (node (lf 2617548835) (lf 1026932874152804428) (lf 2617548835) (lf 2617548835)) (node (lf 14161600707) (lf 9297996778346138517550) (lf 14161600707) (lf 14161600707)) (node (lf 57731139018789) (lf 16845865020) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195149) (lf 990900782289698876) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1237127) (lf 3342681) (lf 1237127) (lf 1237127)) (node (lf 846773498378748044) (lf 17046683676) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 8707800064226900869260) (lf 9371909873022863589454) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1663147) (lf 84671925010446) (lf 1663147) (lf 1663147))) (node (node (lf 1187857) (lf 123151744991237) (lf 1187857) (lf 1187857)) (node (lf 33538930286629) (lf 102266258800686) (lf 33538930286629) (lf 33538930286629)) (node (lf 14430134467) (lf 1022413881966198798) (lf 14430134467) (lf 14430134467)) (node (lf 811059) (lf 5903651740395191353366) (lf 811059) (lf 811059))) (node (node (lf 3825410069) (lf 1135002771930857479) (lf 3825410069) (lf 3825410069)) (node (lf 9224218816401005428890) (lf 138552290541646) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15101272217) (lf 1022413883442593828) (lf 15101272217) (lf 15101272217)) (node (lf 136905641238745) (lf 114360215797796) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 125906229436579) (lf 1144027564110495822) (lf 125906229436579) (lf 125906229436579)) (node (lf 98530627489893313900199942) (lf 9372026949020989390894) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108203214782563847118798886) (lf 1044959922079203408) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3227927) (lf 114362497499206) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1253511) (lf 3457383) (lf 1253511) (lf 1253511)) (node (lf 105015240155307) (lf 131948911968284) (lf 105015240155307) (lf 105015240155307)) (node (lf 1071971074416656582) (lf 9298239994716249522262) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 2072813) (lf 8560136005003482988558) (lf 2072813) (lf 2072813))) (node (node (lf 11879456909) (lf 1089590) (lf 11879456909) (lf 11879456909)) (node (lf 103915996881045) (lf 117659824472116) (lf 103915996881045) (lf 103915996881045)) (node (lf 990910679371776148) (lf 1022431474555158548) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 1859763) (lf 103364159832086) (lf 1859763) (lf 1859763))) (node (node (lf 1269787) (lf 1135006071070359604) (lf 1269787) (lf 1269787)) (node (lf 2072765) (lf 17046683738) (lf 2072765) (lf 2072765)) (node (lf 6510272591) (lf 1022425978204897318) (lf 6510272591) (lf 6510272591)) (node (lf 2056379) (lf 14765309990) (lf 2056379) (lf 2056379))) (node (node (lf 1035920284480454790) (lf 125353386082394) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 7047028807) (lf 9150666023434607001652) (lf 7047028807) (lf 7047028807)) (node (lf 66528037642343) (lf 78074720927756) (lf 66528037642343) (lf 66528037642343)) (lf 3227943)))) (node (node (node (node (lf 1138821) (lf 3473723) (lf 1138821) (lf 1138821)) (node (lf 15637749925) (lf 1144039658738401380) (lf 15637749925) (lf 15637749925)) (node (lf 6107537483) (lf 1135043453861691446) (lf 6107537483) (lf 6107537483)) (node (lf 9150666052579048063144) (lf 7674566187574735667212) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 13624254603) (lf 3424633) (lf 13624254603) (lf 13624254603)) (node (lf 11216124826914795094032) (lf 1035945568885194780) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 114912858317001) (lf 9372063007504822370404) (lf 114912858317001) (lf 114912858317001)) (node (lf 17114718415) (lf 8559982885914686996500) (lf 17114718415) (lf 17114718415))) (node (node (lf 14161240211) (lf 16107044869) (lf 14161240211) (lf 14161240211)) (node (lf 66524279136297) (lf 17046683702) (lf 66524279136297) (lf 66524279136297)) (node (lf 118211661586583) (lf 1022405086678351898) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023543) (lf 103364428267546) (lf 2023543) (lf 2023543))) (node (node (lf 10478020867438799912972) (lf 102263507599418) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 12685025441) (lf 139654620758136) (lf 12685025441) (lf 12685025441)) (node (lf 123709823778976) (lf 1022431476971077688) (lf 123709823778976) (lf 123709823778976)) (node (lf 3195139) (lf 114361557975096) (lf 3195139) (lf 3195139)))) (node (node (node (lf 172037) (lf 3342663) (lf 172037) (lf 172037)) (node (lf 11879669925) (lf 442396) (lf 11879669925) (lf 11879669925)) (node (lf 114912724082829) (lf 9372062984415078187066) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941731) (lf 990910674673270796) (lf 1941731) (lf 1941731))) (node (node (lf 918813498284261508) (lf 3473791) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16174686353) (lf 1135032458745249820) (lf 16174686353) (lf 16174686353)) (node (lf 8265082710607389065360) (lf 1022418279878557708) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1085498367919587504) (lf 101165002326036) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 84023517546404981246148614) (lf 918829990421299246) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 94905178124558541550600218) (lf 126457528238156) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 103972048137830297584074776) (lf 1022418281220735008) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 16577781975) (lf 8560226086891635212320) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013838499) (lf 1135019265209892940) (lf 12013838499) (lf 12013838499)) (node (lf 97926681079912863791333380) (lf 9298122879135705120814) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 130307766132933) (lf 15235268670) (lf 130307766132933) (lf 130307766132933)) (node (lf 3211535) (lf 118759872987196) (lf 3211535) (lf 3211535)))) (node (node (node (lf 204807) (lf 3473755) (lf 204807) (lf 204807)) (node (lf 1062952877562298508) (lf 1135002771930857500) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 1695823) (lf 9371954909019137376334) (lf 1695823) (lf 1695823)) (node (lf 7584194637) (lf 8560027918612425900046) (lf 7584194637) (lf 7584194637))) (node (node (lf 5435957263) (lf 126452897726492) (lf 5435957263) (lf 5435957263)) (node (lf 93091568025198314593337380) (lf 11677679662) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14564352149) (lf 1022435872199081998) (lf 14564352149) (lf 14564352149)) (node (lf 2056437) (lf 87970996813846) (lf 2056437) (lf 2056437))) (node (node (lf 5973155865) (lf 98964972421172) (lf 5973155865) (lf 5973155865)) (node (lf 68723570860085) (lf 125358687682646) (lf 68723570860085) (lf 68723570860085)) (node (lf 136904298930329) (lf 1022424878559035428) (lf 136904298930329) (lf 136904298930329)) (node (lf 1121531563521933528) (lf 96768163708966) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 8412526037914533249156) (lf 1008923973335646294) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 118211393167559) (lf 8855274923874838855732) (lf 118211393167559) (lf 118211393167559)) (node (lf 135805324288199) (lf 124809335472216) (lf 135805324288199) (lf 135805324288199)) (node (lf 3490077) (lf 118761215164496) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1253509) (lf 3441003) (lf 1253509) (lf 1253509)) (node (lf 131403519221927) (lf 1144016568389681180) (lf 131403519221927) (lf 131403519221927)) (node (lf 1071971074416623758) (lf 1080989262411497562) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 8523751535) (lf 104463134605326) (lf 8523751535) (lf 8523751535))) (node (node (lf 14027202705) (lf 12483354682) (lf 14027202705) (lf 14027202705)) (node (lf 9002839869819446395028) (lf 126455917625396) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1098999269854576788) (lf 15234924564) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 8389599349) (lf 114359276273686) (lf 8389599349) (lf 8389599349))) (node (node (lf 102264984453258) (lf 113258623778870) (lf 102264984453258) (lf 102264984453258)) (node (lf 69823216705583) (lf 136354475212896) (lf 69823216705583) (lf 69823216705583)) (node (lf 8523571287) (lf 1044959919260631078) (lf 8523571287) (lf 8523571287)) (node (lf 1711436586065756220) (lf 990896383437815856) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 2751782949) (lf 138547391594586) (lf 2751782949) (lf 2751782949)) (node (lf 5973352521) (lf 102260621656118) (lf 5973352521) (lf 5973352521)) (node (lf 108807751456828358694338600) (lf 6789068428839538032652) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3440943)))) (node (node (node (node (lf 1138823) (lf 3309885) (lf 1138823) (lf 1138823)) (node (lf 1400875) (lf 1117019159478976519) (lf 1400875) (lf 1400875)) (node (lf 13758980235) (lf 7896134307331279798330) (lf 13758980235) (lf 13758980235)) (node (lf 9150666052578913616040) (lf 7010510422517748121612) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 11476885643) (lf 3219847) (lf 11476885643) (lf 11476885643)) (node (lf 11879702673) (lf 1144031961552699420) (lf 11879702673) (lf 11879702673)) (node (lf 123709085573321) (lf 9298276032309361573990) (lf 123709085573321) (lf 123709085573321)) (node (lf 1974385) (lf 990879888884105236) (lf 1974385) (lf 1974385))) (node (node (lf 83417800140907063963435012) (lf 16644087928) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11511308765289750265880) (lf 12482986042) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1108004270019068054) (lf 1022420479841370138) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 8121147447) (lf 14765211674) (lf 8121147447) (lf 8121147447))) (node (node (lf 1297089471455658008) (lf 1116994971095728186) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 104466222612640) (lf 8412526041208705155118) (lf 104466222612640) (lf 104466222612640)) (node (lf 843875) (lf 16845832248) (lf 843875) (lf 843875)) (node (lf 3514795) (lf 127555697705016) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1220741) (lf 3211601) (lf 1220741) (lf 1220741)) (node (lf 12685025445) (lf 14362001436) (lf 12685025445) (lf 12685025445)) (node (lf 114912724033677) (lf 8486529206778466173004) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958115) (lf 127552744914956) (lf 1958115) (lf 1958115))) (node (node (lf 9961593089371192508422) (lf 1105948) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 3959873587) (lf 1144040757645852700) (lf 3959873587) (lf 3959873587)) (node (lf 8855446076609772716176) (lf 1022431474018287628) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1085497268139327664) (lf 103364025614356) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 963853893275631750) (lf 95666437832750) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 105016045559963) (lf 139651667968076) (lf 105016045559963) (lf 105016045559963)) (node (lf 16711885015) (lf 1022425977802244128) (lf 16711885015) (lf 16711885015)) (node (lf 66527500640313) (lf 14765260832) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1351717) (lf 113258623877198) (lf 1351717) (lf 1351717)) (node (lf 13758963909) (lf 8486529190285791756334) (lf 13758963909) (lf 13758963909)) (node (lf 9003074085041039229124) (lf 1022431477910601798) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3326223) (lf 114361960628286) (lf 3326223) (lf 3326223)))) (node (node (node (lf 335889) (lf 3408225) (lf 335889) (lf 335889)) (node (lf 34637904994347) (lf 1008905279020367900) (lf 34637904994347) (lf 34637904994347)) (node (lf 43435743043599) (lf 1144031961552732246) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175177957) (lf 91268994875406) (lf 16175177957) (lf 16175177957))) (node (node (lf 3288604689) (lf 138546786828293) (lf 3288604689) (lf 3288604689)) (node (lf 101716973740197) (lf 131953073193006) (lf 101716973740197) (lf 101716973740197)) (node (lf 14832836757) (lf 1022401787740766228) (lf 14832836757) (lf 14832836757)) (node (lf 2056439) (lf 96767089967126) (lf 2056439) (lf 2056439))) (node (node (lf 14563877015) (lf 963869285229969460) (lf 14563877015) (lf 14563877015)) (node (lf 12685107381) (lf 138552827412566) (lf 12685107381) (lf 12685107381)) (node (lf 15101305037) (lf 124809335046180) (lf 15101305037) (lf 15101305037)) (node (lf 1121531562716496056) (lf 7010609516003201613862) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 56628540203047) (lf 1080981567239487574) (lf 56628540203047) (lf 56628540203047)) (node (lf 8486430125394151096454) (lf 9298167918430513791028) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076870068535266394310) (lf 127558584336488) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3277089) (lf 127557845188696) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1384593) (lf 3408241) (lf 1384593) (lf 1384593)) (node (lf 96218744414351) (lf 963883575726948380) (lf 96218744414351) (lf 96218744414351)) (node (lf 62127843434573) (lf 1144046255204073562) (lf 62127843434573) (lf 62127843434573)) (node (lf 7449927759) (lf 990906276760911886) (lf 7449927759) (lf 7449927759))) (node (node (lf 1812111379) (lf 14362001413) (lf 1812111379) (lf 1812111379)) (node (lf 34638441930791) (lf 139650057355316) (lf 34638441930791) (lf 34638441930791)) (node (lf 48934106587159) (lf 1022408384944848918) (lf 48934106587159) (lf 48934106587159)) (node (lf 8389566517) (lf 6936696432321592819738) (lf 8389566517) (lf 8389566517))) (node (node (lf 102264984453258) (lf 125353251864630) (lf 102264984453258) (lf 102264984453258)) (node (lf 17114325179) (lf 131956697071716) (lf 17114325179) (lf 17114325179)) (node (lf 6510288977) (lf 1022420481317765168) (lf 6510288977) (lf 6510288977)) (node (lf 1139548161054703804) (lf 8560181059691454447664) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 3288670245) (lf 1026943869403299936) (lf 3288670245) (lf 3288670245)) (node (lf 14027399367) (lf 1035945568885194806) (lf 14027399367) (lf 14027399367)) (node (lf 136905372803303) (lf 81373255860236) (lf 136905372803303) (lf 136905372803303)) (lf 3244337))))))
set_option maxRecDepth 524288 in
private def p32917 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x35da882c68d09461ad23c6c68b0f19440e01e80410d6e44063228252a1ff436c01e80410c8a0ac412950fd8d121782502ca050ada27da87dc7310a8a1d5a86fc68f054e1ada86ec5a50e0a181c2df4933926600f402090dd0c9a437c3598252a1f314fc28d4867910a219a86fc64121bd26ae4d4856d135543de2a684f28fbf1f7c0d150f58cfa17323d3c8910f4e01a23f0c845033a208c3f049338c8224cc86fc2b10d75434603490d1038543664328899114d35ee0ae808884e709cc0f6493da1c224f43ad4d15908e1f2e44e87ca98c3155c044493d82ce437a444c8a511121b4a499d0dd21b2318436f86d712661d6c359893d2015317662e87ce927b37746c786e90dbe1934320804f009a01440298d1519ba35ec1448dc90a420994283893ca1e721243e1c89f0f85318625984af18c1367e1f9853898c3159c6f14c578fba0692499c9330966129c29f8c568f7b200442e87bc92671d5435986131265274e2bc89d29267154c0448641009a19340288289009e367c6c78d1519ba35ec18182651265316607e813498af1db462c8c4f98ae15a42b5856d189d315e8798c570aea3182879c5770af2311a62cc76d21e631d4628cc510af63162879c76d188a43c662f856f18a931162b885731889412e0af813c8f5f066c82587aea1df0f8423c50ed8aae43ae2598088900f226440350e98e02222e44c888b0da5212e448884aa1cf1f643dac89d0f6943160ce884b18bb22443ee4c5398a6431462e4c538aee15ec62950e5a0c2205a871c89f0f5d43860b490df81e6022286ec64121b70ac435b50d98dbe190436b86110d6a435e2058756a1ab0ac41d250d38f5e227c3e649ef93de27b404449ff93fa27fc04450d18fca1e92867c5390f5301a43d4884ca19b0fdc0aa85850a721254865c84b11222102864c3930d6d1f9e44887e6942f285450b8088a18f03ac044417d82d602220bdc17d004a05ea862c57918990ad615b82b501112096150868f051513de0ff81c289df13bc36d84f6875f0ebc1d484ec9037206c412885aa1871db439986910f1941763b5905ca18305ac10c80f70111403e3b48171201d42fe412881aa17b0a7414350bb90124186442886e915f1da41ba90608f1322bc40886cb8eca1e243658332a173401c450485f914a217a85bc3cd1b8d418e2cf9062a16b03a406350b3879a1732858c09902f11dfe330877ea15f126c23950ad8836112a855c409011142a63ef90a78f5201a2852c2170c39203e42e880ea12b14ec84a50a38d1e1aea43cc8790c654286345878aa13f1cd43c5479b8f36228a84ec47f0d51426e3b7823106fa0d3284cc2310ca1425e1e2844aa12b132428f50938dba1bc427843838ede08c41c1869921230d24372879290a322c4428508f810202140d5508d8d161e42265c4cb099a00c2845c76f06fe1e42844c76f0e6a0dfc3c745238ede0dfc3c9451d8a461b8c28e50878d0a1d9439283790f11421621184210061420e3b287730f3a42063b287210cfa1e222e8c59f0ba141fe2d3869307b61cdc2f2507d8422082c2e048738b4e16ac0f648598ef618cc45088b110e51e7e3cf8858a0f7153c0444853914a214a20ec41f083a00c283cc02d02f141de43688b4a0eb16a42d580309073221441c47838ac619b43c150738d4e41c645188a510fd41be7f1887ca07319c481c506d8cee41ae3b28788a0d308c414548138b4a19ac81c479da0b222ba22fc59f1026205c3cd879d0fea21ac43c826d0ba2117c31950678fee21b644c886ca0cb0884135487590ea18ca831c3cd0ba1418615f8332a0bf088415f833aa0bb1584386877ca0b7214482cc8b11141415e44287f8a0ab07ac34a81eea0a701440f586952035414618f8069101a1ea643d87a88bab0ea41ef427780a2175413b81ec85f7010410581b303ad0bc617886dd05f5413e0a680ff023e067c826c7c32097227c3ed504981b2066a086c10d02161bca823c2c1069141161ff84690971410e37286f10a353cde1fd83f71e6d410601f8163011140fe2ed8403205d40f6106820b04a140ee1fe83ff089540e63b7822b0ca140de349841b0ca140be028902e9e47081c1018f22a06b04240975033840a0c72000c00d000208040e150318212058c097501fa03e0a52817c1ef005e0f82816c05308060222815cf410d463ce2814c38d1e51409e2d3876d0e661bca812c10905da04ba811c0b70ce20942810c38f07323de280fc7fd0fcb227c3f2501b8416406a80ec00d0002070a80dc051036607ba80cc273202f014410681f0800f003c003800100d20f3c3d1882d913a20b280ac76d0e5a4042809c4a901111e863d088a10ef5404634c83810f19403e19c86d10ab940363b586670e161dfa805c32906560222804c40d0111400e801877b11421e844088887066618bc36950038c46189c36983331116226440a4c7ba00631ea803c8b1102112ee3b282bf0e4a0cec7f88788896b12d404084baa00b1dbc11583610699400e2b68c9ca0031dac337870d06de1dfa7ffc2c105f13ff62d285be9ff71f3c44887b89ff30c9c17a4ff7880e1d5a3c0c76b0f013fd60ea8ff38b4a0f142e34ff191663fbe45288129fdb0af41994feb8ed61dfa7f4c4090c393f9e2f387429fcb1ed444e883c90eb229443a4fe3916222ba30bc3ad07c9185630a80870c2d) (ReplayFast.packedGroup 6 0x12c1e743d580960f522e7c59f0b9d218e45288628f5722c43d54869916221a23f8c87b0fe11fa643d87e88f6721ec3d9486190f621c23ddc87b0f75210e43d8842906721ec4194829912220a23f7c8910fdd1f3e44887ce8f8b22443e24831912220c23ebc8610fad21de442887890cb2214441485d9132225a401c899100520ae44c88649047208c415484f9046213a422c823108920de411883690432174410481f90ba207a400c85d10011fce42e87f28fd721743f54797913e1e5a413c89f104d1e5644e87948fdb22743f646d3911e1b4a3d6c88d0da51eae44386d28c6721dc31940698f5a01a23d2c7ab00d11e8e3d280688f331e8c03440158f3200523cbc79700290cce3b4833286771da419d43358ed20cd219cc76906711dce3b187728ef31d8c3bc455d8ece15722d9c59d0b6516d62ce85b4875b014c1d65139809a44e2159c6650565412e027904a8f1b1db43c650b5809a42d287ec5a721f9259e3318966a24f198c89349338ed624ca8a7c227104942363b6908c8eff1dac3bf50a18eda428284fc76d213d09de1068276a0a7082c829505580a2415283ec5a520f9175602985d48f071dac3c150478ede411a818c03f206140fe108903ea06b00fc81a50118eda40420f5c05103d507b602881ec83df01440f741f380a207ca1f0c05307c10f9602983e487bf014c1ef43dd80a60f721f1c05307c5185e02986168f1f1db43c747918eda1e423c5c76d0f151e4e3b6879283e301440f843518ede0d4205bc03d016d06f62d581bc876316a41d8412f807e04ba064c04d0191033602680cc8bcb169c2f2413f809e04fa0a1c04f0285050602781408197013406540c5809a0312063c04d018d04f6027813c8b8316942e045c58b4a17122f1c5a70bc517862d385e08bbf169c2ef41d78082075a1e3c043078d0d263b7834886971dbc1a5434d8ede0d321a7c76f069d170e2d285c28b8f16942e347858ed61e123bec76b0ef911960268464984f1d8c6134a1580822852888c665222121ce0288872a29b0dfc0bd47958f2a00528a5c0c50136027432851498d463e5c39f8fd69d9f14ac77c4e019c023a240c48ecea28f192411a82330de6133c2688030a28b3cbc7d985851f6d450e3248647014641d28a0c67d0b9d1196075846722710eb623283ad07bd44ee36c86e10ead44e604e80c6a26f01340288288984f1d9c3b48c26a25f1c143038756a25b2de42b68b6ca243014c28e511b8b5619240eb82529fef1c1c2a9875a85670acc4374e779cee09947b345bf8e0a3fdc2df51178e621c1c29f875aa1df00a421190eea1ef132427947618e0e43da3afc75f0daa1d82630c55518c143fe0c1818f1c1943760af815d0eb53bfe20d8474942b01c401181d692e7007c010817892cf1a3424d86ba91471c1c2a8875690df1a3425386ba89431a3430884a10d69204619382f080d7444403547a18ec61e823bdc76311c61dec45088b110220ce442fc17113f101ae01f8041221e01aa3fcc37706e6262a22fc59f0d021ca48a1406b926643fc89b804321ba44fc22f912f00d624bc4b1895912e6196437e82210ff101ae499845f21fe44fc03547f986ee44ea035d12f226e1d8c02190dd00d6250c4cc8a150562440c1bb86851dfe179c7f68a09102e167c390888510de173c0ef897e80d71bfc8979137007a01ac00d804100f219643fc81eb2242217c49a8953128a0ac412983750cfa087c3c4485fa26e217c1b983791345217e0358079003607ac8909137007a01048a047f98ff224c22c3c58710be228a3fcd12f226e1fe44ba837713151fe632c86ff225e44dc01e804122361a141588253043e1e2489b897488bf43fc89b913f0ec6010c86e806b003601e41b8913903d6448488b892f12c625644b3859d0cb2088415f833303be1ca4340881708be22143fc895ca22f43fc89f911722711fe63fc886f0d1a09ac89685cea233179c35b511780d601e400d81eb22420dc489b87630086437488b8943133228247f682b10b3e077c3948681102e440c44285e710de173a88bc2bb0dfe0dc489b8763007a010432c9119126a0ac4129821f222d450688d82b104a6087c34286590dfe1e248a0514383be173a8a0d0831335446689b86590dfe0dc43b1911911e944fe01e804106a644f61588258a2771a143c4c7630f1144a601f8043225144e689b895706e21d8c02190dd0dfe25d44bf89311fda19643d0511b8086437488d8a14a26f010401e9130a0cf419c13551358dfa44ce32c87758ec61dd2890c5a7224144c6158822b04a544be396878ca25b179c14786b6a2573d2c75f82d31f1d44a62a684eea24f00f402184ab08a944960c48d16a2471a3425184768eef1d8c3bb4fed84423fb2890c5ff0e5e43f288fc28f04d5447670d81891e05416634684a30d753bfe2ff86890d6d1e263ba90590f1120ee442883a9c2b382c70a81891dfd382e0c1818f1c15446e32c86ff0ec6268c4a9911984420af488bc3330f431e84408450d8a1a1bca88ac2cb0de5444e3b4822106e60cca87fd0ff222300f402082a1044e094a87fc94d007e010487f896f221f0c9c886c36b05e143fe87f85ff14421a042f3804321ba284c2ce803d00820ac41298259043e08ac1a989a10ed20af44c3872903be0dcc2e790e50665442e32286baa213415c40b510783ee)) (q (ReplayFast.packedGroup 6 0x4b1e41387c300ce018c0908125002607041dc52c58eaa4a8c32f861aa587162435d52c18e26171a23bc8370fa911c62388476a57f18740418558a57b03dc25f52bb80fa156295cc443097d4ade07884bca56b04cc00881e0a567100c1f152b18d2e3bfa957c6d50dc613c2956c6350c86114290dc67124354aae2858ef8a55305a42ac52a78bd231a2952c08700fe12f21dbc5e9076d4a8e3aa861ca543043c82550738caa41ca94fc3ef0f4d4a7631d864f04a14a6e21b84450ca14a6610e840f0eaa187a26ac4d509c21bca3d6d0610f594a5e08a86f2a52b03f40905293836e075a948c2e7025d4a3e10581eaa51b047c945c00b01554a26289813ea50f1d54196528581fe06240905283812602da940c09f02f149fe3f687e2a4fb022c05f80ad21c61eda93dc11f249204d293cc09101ca031a365cfe3200e1b2a93bc6c90d9e49d68358ff19fe20cca939c09501e202da938c21303ad41ce8398772a4df051c93181010f721f3c09a50ab808642aa936c85d0e8549ae38a84cb09e549a6310906aa4cf43642d8526581aa034c7935263811e02fa930c0e101ae39427bdc3f707e23dea92fc3f71b9d49766e08d730b96376283bc721210241dc443502987fa40a292dc85d116949660d781c2a4af05c48ac5255840a0a62929c22b069949461b1922f04561b741a7524f82b60502926c0e70195492e08f92498f861f32923c09302f1491640182d8a4870aec8fe52418dee1dda91fc34b069a1b943228792a47b1ecc3e34433882e10ca91dd0a7109a14d291cc66f06d23faa91bc65d0ef148d6087813ea46719bc7f552318e2a1bca917c66f245b0dbc7f5522b8d261cdc1ed85dea453103c30f52278576222a912c357111d488e1b091c6903f1c3c7f54015903e0052910c71b1115487e07981aa86db1c3c1b68feaa43b089c145521b844e194290cc72d0a9a1d5a1a0c3410de5485e8428650a28f451c1a7520d8a8a48328f1c78f0f221b948f15215883646de34991b6a4271cb43c75211812200c2907c72f0e1147e61be91f8a41b1cc438451a38dfe468a905c72d0e1147c615f91f08e131c24193875aa41319148da520782b204f2902c1d50b81480e83b845ea4031cdc2f051ff8e52077c22f90bba1760c228fec59f0e52222a8cac07b232908d611a834ca3f7179c2f04ff58e223fd28fcc231236947de1ad86ff0eed47d63d588a0a15342a40cd51f38dee45728f8c2bb17ad3fe63848ff8a3df193c12a51ed857e0cd28f5c15f028147a6076844ea3cf479c5f883551865479e1ad835917ad479603f80830355478e3228348a3c302041e351df89e213bc8eec711078d476e26484f0a3b301f425f51d785820bd28eac33f02f5474e0ad813ca3a31f0c3d151cf83aa473633585c6a3970dfc8de51c98d3619428e3c22b0691471616086f2a38722cc3cd8772a383196437e8772a37f026c06651bd845646d28ddc235099546e60e58250a36f0f6c23751b586be411a8d9c7330d221e2a8bdc37d22f546c64188840a35f009c16551ad8a4e1d028b4c79d0ee9158e2b19168a357132427651a9842207aa8d3c10d05c204ba8d2c3c908dd468e1ad877490470ed44118068a34310042018756a33f22743a0919d90d2224a2dfc60d0b7d46563988547010e021404087070992228c816840923290f0633483c11ff9466e18882f2a2df199c8b75199813203128cbc7070aa21d6a8cac4f30a42041c09e51938f3622528c8c41510b1463e8c18756a31b157c2c8518b821e46260ae813ca30f12942cc51858352402a8c1c21d0c31460637c85eb0e8545fe10e861c845f0a2c146822f03dd200640087a4a2fb058c097517b84620d228bcc099019945de086812ea2eb1e944008296a2e71f2c3cc51718e223ff28b7c70b1ff945b62af83c5099214ec38884eca12f126420d86690abe425a8b5c669212d45a6336877ca2cf026406351658932106c23751638e5a1e2a152c54d0ebd0a8e15282a3011145861c0915f8d321e428aec65d0ee5456e3348711078a3ff28acc22106b21dd48abd0b9066d455607580caa2a71a5c84f51518cda15943be514b81ea06aa42cc76304420d6442c51418436186289ec2af05560222898c3df223700b409e50f5821e04f214cc7a510020a62877c51d0a36134409e50ed8a561d02866c221067542ce10d861ca1231cb482fc6970f15413e07480ca88e3190c238502987520f82812c87510d5400e3b19002a04701348a5500f8b4a446a7f6c01f21dd382e25890ec98b3105c80748b18306413a452c03d204516fe2d285be913f0384866489d8e4e42ca44cc76d212112ee1ba84ba912f167c8a048918322382a447c7691fd922360238c58910f167c87a48858cca44f2441c665226109ce028827289ef00e427b487b86e6417a43cc163204921c61c79028866f1da419b45b18b3a16c208fc037023d17362cf85cc838b00e40e241c78072071a0e1c03903850ede01d83b6876b00ec1da43b980760ee2057c035015d02ae01a80aa815b00d405640b1806a02c209bc047026d04d602381348273011c09c4133808e04ca091c037024502f602280bc817f011405f40c1808a03020f1c04903c5079602481e483c301240f04125806e04921ddc03b0775072601c81c883cf01240f34121806e04821e8c04b07a10f4e02583d2879f) (ReplayFast.packedGroup 6 0x37946ed873f1b394dee2d285a726f32ae42f58ab2a6db169c2d581eea59f16942d5821703ad403e03a807f01e203dc80740aba1c602aa95ccddb1ba616146a452058876468620283c6855b0ab410e86b6a1af0c0c67e4753807e1d4a560cd6119ea0b4c6cd4abb8b4a169c55acab5158217a455d502f880a03c421f84be9d0716942d3807300e2186272cc0f12571391e3d3937699bb200414a4c5185f60a1a4b6c0f1096d259637086d9081a435a45ec6e10db24682430c21503ad1ea63c38c4f18a11d4e084809320e917de2d285a70bbb021404186188b931034359851781ee12f2275c6770e3241aa02dc7132409015e02380571c9101663d4853080af337466d804b009239f472f85170bb6177427580570eae1d64289875280af336c66e80491cbe012c73e85170bba13ac972805725123a0a02bc9650b5a015c0248e5f259e39ac66d8cdd009639f428b85dd09d64b942ed8e870b92016c02c873f0bee218442688bd26fe04fa4b2c0570092397c9678e6b19b633740258e7d0a2e177427592e50bb63a1c17d8e5912ca3a0c39f896d26da0b4c0978e469cf306ec16549658092397c66d8cdd009639f428b85dd09d64b9494444eb809639f40248e5f0a2e176c74385dd00ae337466d86dd0e0e1c4496782fb1cd639642758e8309aa139473c89651c8d14663358ffc8a2f012472f804b1cfa337466d851903de00ac0dd93790a2e40bc09f5379809639f40248e5f0a3207bc01592891d06406c72c80570e0e1c449678e6b09d63a1c201861a89d71c44383937d0e7e39e44b684eb05a6391a28cc0491cbe406c72c804b1cfa021c04185191d06144c1f0802d027d14660248e5f041e39ac1088e870106015c293873f0ebe25b41698e4707b3041c0974057809639f466d8cdd00ae1c5428c92e5027a012472f8cdb19ba012c73e871500ae145c0dd85130106056c0f793791ca9015e0248e5f009639f402b83d902ba057c8178e6b1d06176c39f8e8680af0b34004805707b204b49bf8e4710921f0c09143d987b21c540248e5f009639f466e8cdb26f54dfe02b805b02b6057c72a8e830b0214e245ec04b1cfa015c02d84f90a2614d474143d987b2012c73e840107fa021438a84f30992133409f43d9810a1c540258e7d19ba336c08383d91cd60b8445e43d9809639f42008087010a020438a83d8a6fb1cfc2d78a1092cb0b4c2d78964a6f704fc01692e50bba0f829b7d2e502790f660248e5f009639f466e8cdb07b207bc01581bb117b145c09f43d99d06012472f804b1cfa013c66e8cdb0bb617749b78e8725ca1cfc09f88bd07b2022228bc5170a321bca9bcc04b1cfa336c66e851925ca13e474185810092397c2ed8e8726f21cfc8c48e6aa6f3015402b805b0a6e212c9bbc7dd03454dd69728142a05f0214041902ea6e7083c0f75371820e056409f536f8bb617743ab536d82b2057472382d31cd545463869150a6d70b1c1198348a6d317948d485dea6cf171c10b8ffca6cb19c412b53038df24c0a291c72d0a454d8e07780f7089d47a607a91e8a6c3039c8cc535f8d621ab4328535d86fe42329adc6bd07321d7a9acd00b0112184c3af53578e4a41aa9aac02b03ad4d4e34485ff0d694d4632c85eb23354d3e2d387372461207e279844709e10d9e3308367103d48c62649230a69b0d8c3bf46bf856a1af635f86350d794d2e3418a52913b167c44e505ba0b615729a4c69721154d1e38e852b268b1dcc9a1d1930e814d0639a878ea67f0f6c91593310a4a17948258211267b00ac0f5533b879211ec237519f8cf2167c2f7919ea67305740a0533790d2228299ac8a910ca1a92999c37f24254cc61ed87370a35315e3d38c56a65f19ac12a532d8be21d0281bc5a7206d4cae1d985b0917342fc45c906a9fe71c447f9532981b60a5405590e30ff94c069808740a64f1d048ce85cca64b0dbc9885323a0d618ac19953218e864c7e42e8880a63b1cdc2ef531b8d16427a3d5c2bb0f554c66337905ca62f45f43ad531588120f1a989c6770cae122435252ef8cee1c642f892eea6231c343c052efa5de41aa987c25104ae0abc05b51bb8de24b5c8dd834ea15b12648564ff58ce23fd28cdc8b7116a219c42e85b30e8606fc8cd530d8dca0bca985c6550ef14be697c88b6a6130d4c3bc530783aa19ac128486390c621fa936d26d11694c162f885b326021d0a981c5f10b614c064318894a5ff3f8c83552fd84b209540e5822d00614bee1ac8778a5f3219435352f78caa1dca97ac6ff06ae1dd2979c6550dfe1dca978c3c509e948163359204a5df41bc3524c7b98f63222976c61300d60222974c4b5097e03ac23c41138222044c97452eb81ea163c0d552e98e9e1d2437941c385a6070a3a9c15d0ea61d34973c13f25cb044c08886f2a5c7024407280b724f2031490dc41b0d36486a970c0130016116c05f83cf25bf20dc3df52dd8056474a944c15f25114b6e07e812288ab18d4321844e889b115431d844ca5b3112421c86508fc303843f08490a5af0b1c119834ea5ab203c3e452d38b96078a968c66b0b814b3e0ae820f065916de3f681e104b6031221ec5b7087a0f1a2ebc5d70a220f82357c0d9006a011c07e87a30f864b32058c18f01611aae35786ab0ca14b360c78120a597438c05752c981fe060c09052c58eaa103c30d92c50b8d))) (q (q (ReplayFast.packedGroup 6 0x49860719260912f1c8444b488d828a2232443c721110d09ce106827290f71da443d4879807e21e214bc0d5052e4e3c3fd53a981ca52a202bc04500ad473e07293a88e271c4c8e743ad87fe0eb2499c6391265414e0d990528bab0ff42ea48b986ea22e445754b3a3864d5aa46c2c5291952c68b49356a1e7054487954afa17e22b43bb48998e5a4282310c37f113114ce310862724e905f610c817c8a5f086c30f40658a5e019429954ad87ee038c3cc54ab8e221712a27c409289d52a604892790d360312a53c1fd0b5e06bc0e254a58bb60f7aa51c63b08e9528634d8472a93f16ec0eb549d8afe1174248549b82ae1cfc29c549981a2022c22e8583280a3f942485497804e09dca0454958c8a193c23c549381e2110c94154918c6a19141284df1843637c2a47c0a1013e19422e9c0f5097d11a62e9846907bd516e078945aa91b0b0c018528f83664a3aa45c6630ca110be32e8417085d47163b791c4a9130b0c1629084a90f09c4a42c0e92045520e20a842ea90341c435445638e06158a8fad1a3057647d2a3fc6db0dc61d6aa3ec5a90b4e1bb4370851b28f70ffc1ef547996c22d442ba8b6ea8ef1db434c878b0dc219429bbc0d326ed514e10a8395049d4aee931810128a50a3604092ba850b0a343228284a8eb19c4225547381ce459aa38c355066951be32a92f4a8db08b405144bb844212ea9e7c0fd279d4a560a29294a843506422c94208a6f429c4268536a8d7197c2e05297822e4a5aa33c08b28cd51a630a8ff38cd23fcaa33c0d10159519611d8650a8730e9ca1c529ba53602daa31c4010111518604793c8a82f051ca0b545f8096315aa2ec4270921516e21f80b6a77703c49dd5459811a50f212cc40f28a1093e127863d04b149ae0128021003200ac9355457826e515623b83d2a8a73fec099545182d24fdaa27c5bb0c3551360c7928d834a4a343ed528782d64a1aa25c5db03dd51260c4943aa88f100c1f054458a32075aa21c447016d4e369c6819aa88303b405b543f887e12daa1ec0dd085a02b2a1dc08d01594fce39a93f2a843210441f883121c65084a1cc3eb079d50de10e8088a86b05241048133063e4fae40787d2a79f05149f593cea86718ec23c54318116034405f542f8c0e197c35b542d88020f72a15c09101ca02daa14c217205920f62488841107a20a43da83b5001e02faa13c107027d24b649689290111509634b8790a847102c2c78558a843003c056541f8126229294fc04b253d507600c80210111506e00b801f011150661f5845909214a36871928ca5ab4b540925417808e42a21d5c3ab078d5056444886b0ba1504e00580aca82304bc383810ca81f1cc439783e09047012c1d3882285bf0b7c0eb540d85d645f2964c14d2591502e1759030a813025404b8650801300dc0d287db0fba1f0c3d380090241501e2dd83c6a80b117405f540384d202f29e4c45b017d29ce01b93c894c329cc5308357156d50061d385cb07a14ffe045842d015d4c462b09310a7fb057c91a53fb947a29042bc8a4ea7f3132429253f7807a03b4044446788ce11b432853f587d20e9c1e783b5104e20ba9f9c6970f254f16238841b08de4ab434d93c4a7e31bdc3ba51058cbe4412138c27104f619429e6c1fb279916e62dc82fa8f4b1e94407831c83cb1fcc0f250f3824243cc29841c783ee06bc0e353ef843a08542e053ed899214fc38384f2a7d7492409053e99066429c00283ce9c8f037c7235009833a41340904df181ee4022448c8911be2061c6fc53e78e1e1c2c0eb522d8cde1b6491653c3a786064c0c38caea7cb075c12853e38a0e343a058c0d901614f862c08dd8a7bf026483a526f81a649ba9eecd250b0a348a9ebc64927ad4f6e6758d511b220b5467453d981a633529ebc25724e209529eac6a31a814f4e168814f023d4f460a293cf81fa04ca9e6c2ff06394ee62d285a717cb2f845f285ef17c5441e9dc91071ac1496616a9258a79705540a68cf0a793429c3e38120a78f03949e2c09101894f0e68f818519714f066c88193196d4efe020803d04ad319e32486ef0b4a16ac36c825504a21d4c633480da14e1cfc4068320a4e316942d59270a54f038c06a8cd498db15941e34c6785ea075a5f7c5a50b4e31b49538c6697d72fbc5f54ceba77e33ac1678ce2a77f0b441698d52a77b03ac04893bb888602da9dcc20303fa35329dbc03b0072355a868c1af21a14ed69da8191030e337a9dacceb0306347a644c0d901c232fa555cc8915554a363e1928ca74f4e9c65c818f19d54e9e0c893a6a767007c03680b6a76309449d7c2ed27154eb636c8feaa757373c2c28dd8a7530244064503da07a07ba9d3c1931955361e98f86a69acb35946c381f91aed359610381fd1ac94e962c185811b954e8e678858519dd4e863e88134a73f35040c18d22a73b1acc8c1539b95763792977c65325dd2aee2d285a715754e662c6877ca6f704d468a853095772aec9bd93978bde17c45584bef8bd22fba9cacbe30bd62fa29c9c0d1214d4e4681a806f0ea50f660ac83d8a71f1ed405e538d8fb21f2c099538b8b4a16ac4304c898b4a169c55385eb154932166428c830be23222642c5eb0bde32129c4c025016d4e1e68e8d1905a6337a69ec5af1a794e160a38134a707012c0238d06a70302dc012812ea6ff1b84376851ea6fb) (ReplayFast.packedGroup 6 0x1dd431588aeab3715ec51e5599844e0a225d1c3551745565ea158288a4db1cdc34a85e0958f1cec5618ac724d9090e03f807d065908de11b82430ca156560c68e1aab271a0c5da5591870a0e82a69d4d30675562e11395090cca1a3c85190df04a244dcac55581ab021d0aac7c3850739563635386a5295a1d02ac5c21721d5562625586bcab0f167c3d6845eab03179c87586bcaa5f1a3ca6d538f8956165a997c3a5073e0a9c1c2531d8622560225dc685097542763a086a50a4e54ba3fdc22b265d118e39b851e814f105423f909d0d4a10c410385e70152029c98e829507921fec9c78462915f14cc8b4462b914218ac80388aeab0b088497f531d8d2a4c72ac1c17116c51e763ce91c0a23344643a1556b8222050aaafc6650d6d4bfe3d083328c531a24aaf4623aad6188c31492ff0ee556060ec830890c717c443154a98cee52a2a83c6910e66541aabfc635255a114c20284bca33b0c548ce557d84324102abdc1670355491692288a6aaf30de4aa2556f853a55ba156c21529220ab240ac1df102a201c18441a18bde1c7c436885d2a4e0bfc3a1419f833e01740d055779152229c830885d2a1e0bfca9355758bde55ce43d90e508bd557e32f955ea96319dca585571a0360a1aab7c227260d4c062f89301260507c610881f0aadb077ca93556b8ec6222444588b3114e49a2ab4c5ef0b99559e1588966aacb169c30a8de4aac7024ca2050a3854e428a93ac3770d0a088493a548fa91e05daab0c64f0515557e2fc86b6aabb191412a555b8cca094a934d2690ee555662f58896aaaf199412a45d18cfa1742aaac57716a9455e8ab8776aaa70af41108338990717c4641555186b21ddaa57c357295d553e3298876aa9b1cd4379554b808200fc17c536987b61cdc3499368aa931b943c9554783be1742369c7650da55516342906aaa873f8c27555418cee19548b452ffa5fe228293bc8152a811b4e93b86d3111642fcaa0c8b5264549de3179276a95f52bc447553f96f62d8c2bc8b44a1331a3c84c553d8116034405754c38d1e530a267c51f0a3a133c1ef49c18af22702a9dcf3f1d96063c71e434386861942a9cc5f90d7154de24d841b089d492e07e81452495381e0ca8e068f571c7c3d545df8d22177aa9ac0430082171aa99c7350a3554c608d82d8a443167c910552f88f6164aa96c3f30a6d464620a88768d0f19743439190aa57014402985e48fe307843f887d0994b19d46525529882e10c2a93c6750bde1c6c2e7524ba49604caa87c5ef0e361d0a88ac59f2a1d00be016802f22295496830889caa47167c33f8876aa4315743188336aa3f19e4a89551d812605faa8dc8412831546634d846eaa2f0214041861eaa2b20843e9551388fe1a92431d30310c61a92316c55d0c5a222aa88c17116dd53762f094dd0bc9543e393888aaa1b04c42924d878ca617c46c394c0a3f7415c432826b0d4e07648fd41bd858606f2a85c6910e66178264dc697193506f611481bc9937106c64d5509808200f4127550783b217820c0c0290301489e24c841b08a1060601681809e0f1c7c9134eaf8e6e43f2710ceaf1e0e06247104ebb9d7638b40c78f2caa0b0654796550384560b041b2834e958f2b0c56385ef1579427633c909caa03077c8ce4ca58bde1a9a64dc49908e932466528c910bd6326a64fc5f1193d53fe5c58b1503be2b8a982c653260953f620b855ca9f7502405b530fa61e024c12b54f990c61a9aa7bc6350c86112aa7ac3b3260553ce39785e0a0f300a483c54f180d2211424854ef8bce06fc2e054ed8bd2328a434c86910f953ae14382850d36459aa74c5ef191d539e12a942b05095396821904b0a49538e16394bf06a153869b3861d1ff9537e83e81eca33b1c6c33a85ef0b9e46743a14fe98b823fa42e3470f8e1e48baa6ec4030c3d536e15894d98cca1aea404c221057e077c184826b20ae2022986c6d5261946e611491b8a9af057409f54d5a67205040ac82f4a9a718ac83541cb8cb21bf42d941bd839606f2809c4ad2025534633294cf84560942a66d4bf25ad532e2f8926da4da13aa833c1df20ce52d2a64c21d0c3d4be633b865309d617c497c54c78e5a1e4aa62c5eb08bd530e11386650ca1530638085f1296552fe013802b02f152f631a86d50f2552ee36a90a0a6434c8435354b98be2496e1bc94b324b613aa8b4d16920d543ae25890eaa1771ca40ef90bb296952de97a90b9244952d62f4845ea9670c5438f8742a82b167ca0a4009829a0022976c61125d9451e3b79146a9631954a5954a98caa52c2804c14d2011508606e942090470fa44114c678c6e319a9f4c04b27d1467e393919e91731c9445c549d87ee5272970c0d725c11abe0a386aea40f041c90352c5843a4b1295fc40f257d49de3149276916300dc45853578cee4d5aa4dc3fb2935514e10c9452a8c3035ca3053c981ae4f22a02c0d7280950061fa9400a7ff035c9ff525983ee4962156c66505594b360a692cca4fb034493e52eb82c24baa969c1fd25a5070e10081c2a547087495151818e364602a27c217289d529620194a4a93f085ca4f443d881a10f2234c40308d1508e0b49422a4d704ac93542df842a0b7a943c21d250d501e2049406a8970844a25500f8c6e403a981c65326054f5e31b93d6913b19fc44e45d7881e175a932c0d724c9)) (q (ReplayFast.packedGroup 6 0x470285cc3f307ee10ba42ad59704a9000e111800300b11e5e3318854898b13143cb50998b4a5592840c76f213141ee0c79504846708cca71504381ae527280fc3eb25c10d7632f835c9e0f0dacab745d18e421742643c6632a6d198620792a286db1c1c90c42df8cc20db20dbc1b705bd31ce37e9350987b1be48cd4be38dfe47d25efc29d2b4d2f7633186b69777219ca7a4bb58bd6324a563c6c521ca55b240ac2bf102a1b12319d1fd0c65216e1d286bb064656ea2efc7330bbd215625586ba8c5f215442d888b217e18bc19c449b893611ba4a5c08512952ade2558a7d8d16536a532c18f24f9297610983a4940717bc2f58be2929f0dcc56f46678cce54d22fcc5f90b85029e33c80a6929701f425c48e186b2554446fd0b90d89233e33c84830d49224e1b98ba490a71db439a86f30a4a410c40ec15f26dd1b4e5c585ef17211b1615f91128c4f03f493d433384420cca2d1c7372b4508a611481ea8b430ea41e345198e2214622adc6770d490ab69158b56802b0ab400a84f78afa12ee800912c86bb1a24a9c42adab520d641568a4085b7179c99542ad8ada0052112c89511261e6c7f1926883c71c448ad83c50bce46b427641758d1a485a00ad00106ea1c7c15f8769055a1a7c27588b51166200c403885d0f3605d400a8225062a1beca6094b306160c243a285e70bea17cc0a581e328de321c335871122b617047fe8c3d037e0f0c16d80fd14e643cc067848b09fe12fc6e88f06844b400400a822518e6400400a822517be280c15f871f06ea0ab427588b5100e05d45ee8627190e55bc5dd84bb02e22ab2112c01506ea0ab437b94a906b22a8437b82ad06ea52a41ac8015057e1c7c27588b5100e05d42ad8a5f119e29ec3138ff51549088e0a5937a82eb0124023830e82e71c4427a84f1078641ea00ac375055a296c3698375055a13ac45b900117ba1c7c15f822511c2237c111817502e613dc5328627156e3fd4ab78a7d14ae195c20b92752b920d742d085a30029189e1ba84eb116a217445b88670e3e0afc3b4859d0df24be4a6592ef26064cb444580e306320c5c1f984c300b113de0b9837509d622d442e88030e3e0afc18a86fb298252cc3a28ab70bce17cc388866b0b8206fc16d857721e5088e1ba84eb11663fbc45b886720022f7415f84bb066a0cec52b862704461b14532835d2ade207455b87e70df24be42f884f70b651b1615f837509d622cc7f7833b0c5e12ec52b88b510ba201c34f871f0ed20c5437d94b31e0e0c2456385e7098607649368a9c8c631c5427684f1077e56fa112c37517ba40040b882bf09d622cc7f7862309760cec3188afd044608943138853116a217445b886520c2219c33b871f0aba15dc26086c5098e13142bc894b2ade2e0c97c94cb0be24bbc2d980e3062e407c27b494b8e3e253c4a58bb5176e1e5429d93311796549ca8785ef03b60c64ac646d386ea0ab452d94d283c722d442e874510060d5493a82d70da60b640f184ff2b69296e37b94b08c4705c4a3842ad855a188cad483591491295627884f50a960f1a156c623055a2954ad483591485295615f871f06ea1bdc2ad95a906ae0d645ee8787065e0ac4332950920b22954851958b0956069cade8a5a94ab0cbcad4835706b21bdc5ee83750f0e1c7cac78a5d116a217451a88bf14a90ab631182ad2b520d645504fe78366527a156cbdd055a1a3c1538665044e562ca6d905904a20954041807d034e12ac93c80b7074a0a240138325203618a40eb4abd8cba464252ac31106460c94ac042adab520d5c1ac86f717ba1e1c19782b12a12563c1568a5494bb41acabc934a94ab0c4438f88cd14ba2954192957921d622d435e885d1fcd188e31188afa0022e42311c62320022de2311d4d320022f741ba87870e3e0afc19782b10cca4164840958f115e2af4188906b116a201c18491190976077c0b88622a103199415883750f0e0afc197868f044e562c851908104aa069c25588b528564cbc403931d05112af633282b120b240045ee83750f0e1c7c15f832f2b1e22bc188906b116a201c42e8309157a44662bc8bb4957b1c7c25d81df02e22af455b86890df24462840c375210215e42bb8b5f169e1fac5c554d3a0022db2311cabd056218a22add15d0c46156c4508fe3200e534aae6c2b10cca4162ae5c64308a557263b48685044221daae3c6fb29655716243848b00b14cb637c932cab87101c27a55c185f618a480d55bf825a0222adec325265d56ee19290eaab7314ec2c852778cca0ac4127949124ed56de386877eab4f089c128527784a249cca6d4bdd86a6569cad4836f24ee15b45ee527786a60dd415f871f2b4e49dc42e8807100649d418a86fb29660b6416b830b06121d140fe852b03c656d63e9888cab671a6c90e41e3835e078aad3c3532b52569c1b7836b15f92f761b58bdcab63089c34782a1050d56be28f87370ba956b6264853b0a3a147c36a87372b57175427955a98e3e56a28e8d1d1024556a637b862aab4f1becad347eb899214ec99841e38fe61fac0f191810389569e1a9871f06ea0afc369927710ba201c401831529660b643a2830b01fa05141fd84ff26f556960b894fcab470f6c29255a18cca437aacfc66121bd18b60b8862cab3b566c548857914fd564ea6d86b70c0243aa457c6852b2518ae15f83750a66) (q (ReplayFast.packedGroup 6 0x2fd2515c6530db218dc7f58a2b03b60c12515c6ef0c920d242d38ca317da2c941ab8da1053a0dcc5e6430580921b6431b8feb0afa19d40ef872914560c142e68dbf1b82356469f886b02aa03843cd8c5723464342515c29d17a50c160ef86ef0c920d24182829d17620d5c5d2430580923684182853693d31b6431b8feb0b4a169c64e8a2b192630545f991f1194e30d438083570cb235a46d181db0a6d273eb1e87550c6e1b648078c2d139e0cac15b96311915273e370863f0c8e1bb42d3804f009a014c51284730a42273c85b89e8a01f58f45de87550b4e16ac10e81ef0c6e4164a74900f217a169c027898f144a25549bf81df13d235cc67f85071add42f6b1e85a50b5218445de863f0f2e0f1c31b86bb0966087437690410ec1403e5de863f0c6e58f435d84b30b4e16ac10e81ef0c921b6489b828706560e1c6454bbdac8618fc5de86490b4e16ac10e81ef217930b62d285a7081a4e725ded63d0eaa169c2d5821d03de1694b21832706562ef4b1f840d230630b480796471b6d403e4a9900eac8f16942d3840d23061accb22c2631b15322e7f592ec985b169c2d5821d03de35e25dec6ef0b4e322c5de8c0903be35ac1b992231859590eb1e86490c6e0c9c1c683872c834b3c128493d843a1b842d285a70db2460c49e962aac7f58f419392cf0eaa192431b92b9072a0e64128500f92aa403c9ac563d8b4e169430a821d2bfe18fca6d538782f64e1ab1dc40f2c6944968929639831e061466f5637843a57fab1ac21b2a51355e6ad8cb3085a355ab19c6470b4a18dc2d48c6d08a20f1ab18c63f0c6e0e4c35d40b1a1c602c2864c63f0c6e4322b17c6490c6e0ac412856298b4a169c10e9628ac5b207c1e3562b8c7e18dc35d56298812186ab13c2e904a9464e8c98742ac4b08440f65125a24a3382b11c201040a353ab10c63f0c6e1adab0fc6e10db21d6ab0ec43f078d586e2d385a90a260f826b6cd4d0b5e35b2b0cc55f078d34f669e8d2ea9db53b464c4da78b4a169c6d356178e4e173ab0ac67b0cea2f326d3cbe70bd22fb229bcda51b4e1d8c2be8d3901c205543ba8537114e13f488a56139ac636741698cf6ac2316942d39581810201fc30c54e98b4e16a4ac04c978b4e325c2f885e91941325e2d285a729d2325ab07c6a31b154f566a393d51a65583637686d92c17101c27856098bd64262b03c5a70b4a185437086d9074a58163ad840f22814f7e08793deac07103c30c5601881612f2affc40d2a5157f62f78b8cabf703640a6818f0335431e20590c6abf33cfc2c18fd8a94718d4a5155f7998e33dc0c78d48a2e70fd48b95245a48a1dd2afac53f0ead57ce32e86f70bde4cd48ae55f18c22184c04454338c6a50caaf7ce8108c23f3a995c6f7265557b634b841b08f157ae03780731132156439a84c92bc542be3468053009a106c85755e98bd22c92af3c6910e6654aaaf2c401081611baa14c35b2b914a26020942887bb10049448513005a0f72af1c04f00a614924e4c9c9138e00c2af0cb5b0af62d2aa72c6e529c9577e24c844ca8330a7412950ad8ce242b22e8c72103be421c1bc88b7116a418440394190ba1577605b86652811518e0299462abb7090c1cd55d996260de4570533785824cdaaebc11502f109ae340826a8d8f1a143634235818a466411a55d591422144a7e55d387fe0f82831c28f050939e639390628bcb169c39b83db0d26168c37985e525ca39e2aa7c59d2a9d57464508778a0071b3436186c90d9e400aa94c5a70b4a186a7f8c65d2a511e26a9b88a08d8f1e24ae886c71fe1574683586c10f11573e1ba9356ab9319543ba51098e4a4c8a135c3730d8a077c884826aab7f1954a5b55a9844e56a2adec21d065956ee38a928f03d6083c17950638cfe418a310c68b0c4156d632e91a2ab531a6485e55a79fc641b2ad1c093006150be38a8041007e0bda878cc4f21e117862f2942f0bc1126e20d849aab2f0dfc9f95593961215ac582532786b24bfa1e6c71d079a19fc993558d89461642876c71d21d9544e33c9512ab170ac435e558188060f7a933c65924ce4702abcc35f02f555be82b9064a7e33df42d78f42a327464c9f85565879255662f58886aaa30ddc57151819152229c830885d2ab20bfc8c05539802a2c22993c5eb264d54de7f190868f3b1e7484355138be2544aa9ac68d08dd54361bc8a36aa0b2c6c8fc8ad2a9eb1a2433295092b25538e00a8b14a9bb4a74a3a54cb965647e45714bad82f64a0c1158254974f2e9c1ba8baca96715e45a6485b8cca0ac41b5885aa8731994a4886baa8330c3c1e4950ca36350e48d89418a93f17a45c4549d8daa417aa38c0f7097151be392862aa86f0e043c6542f8806085c30f537b914e1dca99fc693267d4d4694781d129b94d2e02580490ba14cde1af834aa65f1a3c15386b8a6571c6c32a85ef26894c7632a9527266e1dca837d06f20d532562f785e919294bbe2a692e18e0e1d6a2dfc7050d161cb42df52b58d2e11ba951c46f24f710041f050c18562555a2dfc65f0c0e50bc89785bf0d6a43043ac5269881a50da90cc4a30b31485e26d8454a3fb132429f851ea1a307dc86847ef8f9e1fbc95a51f5811602f28e8c161206947261648350a35b054407f91d0a3371f1c091519184624722896c1bf2955446617e9220a227179c86cc1cb21b2) (ReplayFast.packedGroup 6 0x2b2455f8618959318fc31b86bb01ea4bb2533c9cf024e18fc324863714ce0c1435b86bb2bfe2afe10b825094cf169c0938c130b4a303460c85eb213236dc1c581271832273c31f86370d3e588435d95ff03ea299c1a985a5181a1be42d38c130bd626244c682b71b1636746a48ddb01be054c9168c1b0cb244d445488670b620fcc14c4a6786a6169c0938c130e36169460686f90bd6149c3a088950f3644d49168c1a939f049c4b8c2b712e20ac44aa497185620c162d38c130b4a3034b048c18824f049c18283891b6d255637085a50b4e1b64b0287588c47169c2d5820d03dd17b655f8d36860b049c182836b15fd0c1618286230bda0df45964623860a0c4c31147a1807e16ac2d48099021200c22f6c2cd0c920c1415b8637065e17b43d092cf039650644aa8855270d255615b83d927222fb442ad511149d1e8615b86e10db258843ac90988c4718fc3248287039636d22f6c30506270adc37086370db2179c86f875917690c16916812706a60c142d28bc517a61bf432c836b06c22e945d88a590f420aec182862317710a5e0c192448397169c2d5821103dd049e18289cf024e368415b86ef0db20a5c68281cb240e0bd20e5c1cb15fd0a5e0e582b71b221bbc2d285a70b561b640238303029235a40f781f30506406480d81f5042233446bf82f31b5603544b88be71b4e17b48ba41cb856e36442d385ab059a0c4c0e58d6903de07cc14190192036020c1088cd11afe4f6c6d58297206a347a14bc5a5011e0a5c2f48b8483970adc6c88315059a16942d583031a0a072c09e808302b2075c67541cb859a0adc6c886e10b4a16ac36c810719d64b3c0eb8dab010e172c6d1961b0eba2e5a093c127060a1bbc19981cb22f6125c5fa8bd906b2299a24bc49706b60d5461c449795920d5c53b41cb97a62e941ad8a58824f273c18282b70dde1b6417989550b4e1b6415b86ef05e6406c0df82f5285e18fc32486370b5616a491681d103960954633834f179a0a2442a809101ca031c0188127283a125c5278bcf17312fb668d8cfb060634725e7c63f0b4a18dc1ac8c31179e30d488986b8979f169461885e921b12f365e98bb106b229620e5d22d0b4a169c147829d05622f145e98bcf179a1964b0a81ca92ab169c80d863f0c9201344aa829d05112afe86b8d30839753e40e549cf8b4e2e32199c63727590c162d385ab04b607cc6bc8333060a077c1b085a704b6273c15b86490dde18dc36c8feb074a0d3c6519361157e2fb46bf826519a12fb615b86ef0b4e1b641ad8bed05e607446334333860a096c15b86e10c921bbc2d386d90666273c0ef8c8f07120e441a78abf1a9a325c65087590562581a6a6cd911a6e06449e0875319d1325e2d38abf0dde19241a782b70db20c0c18a8bed23ae481c3a98d0519fa064c65643338b4e16ac64e43058666169c2d5825b03e60c146bc4c8f8dde488a199cc97057e169c2d28d4d06a60ccc40b90bf20c222b422f8c8f245a36e26a6c2b7065e096cac786d90dc20adc6a687590eb6103c2d385a5056245026a6c5a704b6353465085a503be323c37c8221057e18dc36c8d6b1fd6328c32c9327157d35ae2d38d4d04b632840ef82bf06a60ccc85f88ad1ad536e689a8ca29ad70d4c2d385a5191e1be49169133194535362d385ab04b632760f98d78992f1b8436c82b70bce1d646a68bb4860b2c940ef8bb0856f0c146f28d6b060a18fc3248637056e325a45ec3272716094215bc2b7117a35ac18886490dde169c147838d06920ac464e8c15186a3266394868106e6202215bc8bd1ad632640b583050c7e1bbc31b86d91b72086474183272a962ed435a90df056e102c4aa80889d07086464c816b065a3a0c14e8bce9d071b6431b8d6b1fd63264182863f0d6a437c15b806b081625548054db98c6e35ac182863f0c92325e2d285ab0d6e2ed4194832727c922f664b83271b4e16ac2d2832903ae1b6431b8d6b1fd622f432486ef0b4e14dc1c683491b720d5caf48c309b7336b46b5c3051bca28ac6ac838707260c148648bcd1aa735e4b228db6979b16942d38bcd179e17a45e24c99860a1b8436c87571aa63262650cca11832077c5e848558c7e192431b829d10a9356631f864907260e1c1434d53860a353631b863f21b5329e2a6913a99332ed46f24c938c6e41725decbbd1a7d2ed664b85a50b4e2e3c5da8c9c9917322c1fd83f91b95322e92f8dd8985b16942d4920497f7373c2e58d70977b34c42e58d4693d327a46f24a2b8b4e16ac9b94a259b7216bc6ac49e99af2172c6e349cf931e28940ef8954917b16942d394ec912737946dd85af1ac50c162d383052c7a1d542d289cf230610345de83950b3117de8be855f27110c16182963d064e4b3c29bc6490c6e0942182c9cf1d06584410e85f7215658f419392cf276e16942d39183117a10341f38bbd0afa1d5439d85ab03de179c32486ef0c6e1b641c6839907260d247f589e9060a35cc6b88d6f1a9a35ac6988d6900960554070829d0a6e224c5158bd306e630e2449c89317b128ae1ab835b1862070462b453798362f541ab8bfa860b1b6431b8feb0dde19241a485a50b4e01241828c0d1826306c5ea8bfb0ca61bf415e83571aa6368c0fb8536860b1b6431b8feb0b4a169c5158c8f19322f9c0ed86550dfe0c12515c6d90c6e3fac51587010dfa))))) (q (q (q (ReplayFast.packedGroup 6 0x169c22b85d508122aec6e784591b8902e635a939a80cb36ec03286310172294a55dc6e10db2312c3ab8aba8173169c6dd84570baa02e45f34c4998962aea5fec1f904ca4ca205ccdbb01721bb461686d914fe13c254ec375024d189e0a2862695331bbc36c82f527ad2a369ed88c494ff03d42c78a8c90c7115c2b9953e817336ec60a85a708ae175405c804310c6013c0838d1b2285218e6dd84e30b4e115c2ea86ed0dc214842d285a9080a0f1c23d863f0c6e1b646428a7f273212ac6828ca70f16049c3418862952b27a44ee4863952a2a7454c8a9b0cb2218a53fcc850dda1b842908a910ad62a4a529c5a708ae17542308d3e8c6301946dd8a7f0c6234fc52985a70baa02e4543c63f0c8e11d2529c5a50b5234fc1fe83c7084e305493e8cb08c6336ec2d286370b4e16a45298405185a03d460a83c717fa18c491384ab1a0a2a1c5428ca7039637125fec5a50b5210141e385a70baa126407a8a8d985a18c2529c0b91b7618fc32385a7189202e431f86470b4a11cc54286470c7e02e423985a51b762ff420480430dc2169c4648a530c3624f47fb8dbb081223242f393f72c662a32529c0b90c7e192410d82111b0235bc144826514a52ff605c863f0c8e328c2398dc50c7e169431b85a7150e2ff45424d078d6a44ec9cd4a7f80ca36ec53f8dd30b4a16a420283c7084e49f46834d1b98ce1b8437684e30a35341e60a8cc68c6318c40d54d058dc216942d386d90956163c30a91830eb5325e2d285a70d664502546cc4d151929fe32383c90c7e02e423d847300ca36ec6f086e10c7e1bb426d851b0f162a0453f8577024d301637685a50b521b64b0583c697fb17a435a8a8880cb36ec5fe80651a2e325c6a28c151a82035c02284db09ce350c6028ce11e6e05446a38037031634e412482451a663c8c9ea8298992f32c489284e71a8901965fe8dbb00ca37842738c9699d74df45c78cd19bca583c6e94c979b7602e46f08cd1192e34143238c2d0c7e11cc6758dbb185a136c68d81891982341c65f4d1b9b7630b426d8cef19e2341e22d8c1e9a0b334426d86e10dda146a675ccbd031233b2668cc2d194718fc32385a71891325e6dd8de1185a348c05c8d2108b6325a60fc5010afe307a64bcd210c8e36ec616863f08e6348c26d8d250dc21bb42bf851b0a02307a625c63f0c6e1ad2318c0430dda16942d48085010601bc03e81690c620f1a032c0b91b7618fc32385a7182a0194624c4750ba901965fe80648c6318c461cc6ed0db20efc2788161283a04ba032c6471b76305431f80b908e6325c37086ed1872138c273851b1a4e328c2138dc31b9a36ec2d285a9078e1024a3087b91096375c2d285a70a0215fc6248c4b00ca17ac6ef4ca399a236fc6e08ca31fca410a668cdcd28c21efc42290431bad30e66dd8647182a18fc05c8473192e378437086ed1b76305426d851b245a371c6ed8d2b19ee14040c58c389947035c9314c97982a325c6e94ca18eb6323a64bc5a708ae175422d8dc6991f18fc2d286370b4e1854b1a86ba982b16942d484052c392ff605c8dbb0c7e191c2d38bfd182a323c049945b08ea17545f386e1191e30c437685a71b7618fc32380b90126516c23a85d50a4a30d464b8c9d9b86142c6864c978c7e191c05c84751681323e6dd86470dda169431b85a90db2323cb0683c709e21144649c58f1825311662287a8991f02e46dd863f0c8e169c61684750baa2f9c6dd84db0b4e175437686e10a36319c6428c2d188e307a626c6fd24cd311e6e9857f1bb5307e6dd8c2d09b6311c64986490dde18dc6268c3906b20d4c60f834907220952642cc850a02140c6834c859b82142c6854c6782b648d261cc63f0b4a18dc2d38c491896313432c86fd0eea22a443385b10bce17a42f586b522762e3a60ac0b91b761b8431f86470dda169c60a84751a82175422e8d3f1a8a136c6a192b90a3614042cc8c46986b16942d48093088e4784a214c31809e043c4c74c15985a3512609c0f5181b05a40d54c0981da06aa602c6ed0b4a16a436c84092c592ff66dd84e71bc12f9e22e84611b7d2f4e200961a979f1b843768bcd809e014c2904bc5809a48425dcc165081615625dac5a50b4e32125d8c10720e92e96198830714d12b26221922d0acd1e8602687a094cf169c2d495d2939f47949b6498f8b5616a401e95a290e7083413a8872931b0dac967498984f24662182c6ef0db208fc17a9270856f11740a492ba839717ac2f48b8e824f0adc6ce8305024e0bfc2d385ab03963272189c6a720e257220e5c12706e20adc1898de50c7e19242d285a703960a1c15389550c2925c61838d02860b25c409383710b4e16ac18281f31aa62ea2182c2b7024e0dc4370863f0c9218dc36c828703961d6435b8304824f48b409389cf14ce306c4c486e10db20adc3ac86130eb6262c4c7863f0c6e1aec7058c09222e3fdc60292ed0ade21bc5fe49898b4a049c60686fd0cb2273c5338ac906a61b8436c82b70eb21d6c20785e70e76169c6098989131a18fc32385a9182a18640fa8ba517622ed46048545180a511c3ba846f115254945fe4bb59b1636746a48dd301be054c24690509763169c60986750b4a303432c85e708f64cd489a4ba5824e273c5338ac9071636da564c6e10db20adc3ac875b081e263c2d286490c6e169c7f583a502d2) (ReplayFast.packedGroup 6 0x3ec8c4415d9a3e01946dd8de1185a00146e580e100120c4464585a50b4e16a42ea83fd08ae0f1c273855f084e111c9e58cf109223304426818f108223443d340059a3e00246dd8de1185a322c0f783d502ba01940aa8311000a109c27384950926213402c85050a0233b2282c3d502aa0c4442690cf00b214140c785011979141639d8c48892737846dd8c2d191600240f785a90b4a001421384e7092a18c41e3808501020f540ae806502aa0c4431f8647186a50ac05b8473004a124c01b88dd00b2348427c8507027e33ea249c1550b4a33b466f8ccb08b651843dc87bf10961e9c42285310a7200e44e184930a0a1cf4982463187aa01940aa8dbb185a2834677803700b112566dd8c2d00ca310ca158c88800b36ec6f08c2d00ca18c46f08dbb185a322c0ae81ef000a12544fd84e719d927ee61684e708b233ba24acde11b7630b4645800902ba07bc1ea806502aa00dc03487a7108a1f744fd8cc7088e01648678a0d0e76125434f85ef17d927ee032818f034926b60c2943a909b00dc01c80351a0e32aa1eaca2b191d001603281551b7630b42d283d5109a28342488841109614e46e38831253e00141e885eb13f6157c4d64a0d9b7630b42808dbe91bb060c50d484d9b7630b40328631819e310c644809128850f560aa8531108e20b431880e101be310c6df8d8307aa21cc5fd46318a62213467193e91b7d07be6dd8de1185a01942d285a70b5217541fe902908ae0f1c27c84e7084e111c2af8d1f191205542988ce3109e32fc6778035031e2344034415d80ca05546dd8de1185a16942d385a91b9e4eac070815d0baa0ff48148457078e13e42138ce282bb01940aa8dbb1bc230b49d581ef198a373c0708c8b1b8a012c01a87a30f860024273805919ea13e461192cd02ba03ec09f41ef9b8a012c0328dbb1bc230b46e780e12756055464584e719ea00dc46e40099b7637846168c8b00ca16942d48c5b03de00243188dd91b9e33149d580e109ce111c67a83c7006e0ff46e2804b11bb01643d18c230f8630c49648d288c6336ec6f081ef0012019462d8c2d191616942d484e70c6236646cb8cb719d216140708447006e0f1c1fe8d95009601643d185070f86340c9648c311a3918c66dd8de1185a139c50681ef00121b8436c875d00ca316c64586311bc236ec2738c2d00ca28446e58cf11982038461a88dd0f464f743e192c8942337846dd84e7185a01940cc873f142216149d18cbf088e30d4a15939f27ba310c50dc0ff14e528466f08dbb09ce30b403288dd16ee0384621855f285632fa506c6e10db21d7431f85a50c6e169c01b8c4119e20c1439f86b9141918c66dd8de103de002437086d90eba30b431f85a50c6e169c02286310e7e284450f86b5039518c6660863119ad23766f080651b761e8c03487c3109e526c6788cc1259230d469241ef8c9218dc2d385ab03de081c104820303fa35f46a88d67047e40f20f7c1f50b4e16ac6cd81fb03de35da004cd1f00ca03646dd8de1185a322c46e8a1b09ce002467a4a1b80ca36ec0c784e719e923766f080651b76237450d818f09ce33a250dcdbb1bc230b446e8d1f00ca036401a86e10db21d7462d8c8b1556517c6ca48dd9a3e019437086d90eba316c6dd8de1185a322c46e8a1b09ce33c250dc06501b200d46dd85a50b521cfc5bb8be709ce433c0258cec91bb347c03280d9006a1b8436c875d18b636ec6f08c2d1916063c5558a1b0e7e237462b4a1b94363702555c5a50b520ff41e3855f1555347e0328dbb1bc230b49d24a1b841201940c780d9006a012c94f87a30f621f0c94592cc941b286c0e58a0c9a3708748554d0799664ebc65b4cf39a4e060c6794bb1809e2ec2671c3f70922432c298489f8b4a169ca9486190e761a7c44f4ca782aa051c6854c8f809601246b74c5b82aa311e0a98d98988703849ec4c41806e00e46714c3f8c7e191c23791ce984737649f18dc492e3359c4b88d9297db16942d38c41188617c461f4a9b9536316c6008c2302e22fb25f5c5a727722fac0e585f117d1307e08082228c63111ca15406580ca18c46a44abb843a410253fc2ef259d18c66dd86e10c7e169431b85a70db22aec53f8631183e1024647875b23060e6435d4c1f9576311a318cdbb0c6229fc6f08abb19b618fc6dd86e10c8e1bb42d285a90abe0f1ca1583fd0a3611bc6e38dd31bb6116460f4ca38b4a16a4204961898730d848bd4c05ac1e3792318cdbb0c622aee64984db09c6301431f86470c6e169c2288c150a7640a42378aba982b03b46064a53842e094a318cdbb0c62294c36c8ca3185a102464b8c1501ea1b8432486370b4e30e43ad944f04a530e62d285a908120f1c10e9629064e30e2651c5a50b5210241e380430dc2169c36c8c8f0eb6460c49e90af1191294e53f8a5297d7169c5f593b8988f18dc31f86b5227637946238c4b976a2dda5f3c3fd2c3129fe6dd8c2d1bc118c6021863f0dda169431b85a90db2115c3188405185a03d41e38a7f09e205845f38cdb009a312c25e82b50d6d312e89d84ab27352f9e3188cdb01ea101422b85a50b520f1c68284bd08ae1b84065943710c6049a53fca7f0c612a661cb8a988c63115c32386370c62138c26d8c0508a22aee93c8cda8c631b842d285a70db218c45298c8f0eb6460c1cc962a94a718fc31b8d068c63)) (q (ReplayFast.packedGroup 6 0x34c45de8d3f060e141c69d8c6304f234f48cc93af224a2a5a008c29b198e034402a801110e60e6466640118536067c31881ef26fe299c02a805d00c2017c00284770732350c6988bbd1a7e0e9c28383d328ae20d400881e488ef0a6c02a839919f90a6e0cf81ef00aa0a6c37086310db21d749bf8a6726fa3214600429b8c4617b414d8d13060635e214dc623072225c20cfc19f198d07be66380dd1ba6047c66380db01a2033c20581c702d20a6c667804d03ce11dc25e81ef0a0a005c06341ef8dc21bb40f745058c7e18dcaf886b688ef001414d8cc701b6034466781e71b020e9c680806108ae142c1e793f5105e02a43e18d85252a137c673429b838e047c66380d10536079c66d429b873218c420586e10dda1b643ac81ef8a4a4aa20e3c0551a91047e6638055023e067c2c785891a89067e06e8dd2823f1b84376851f198e015408f819f03de071c67e858d1a1907be6a1858d1bad071e2be80db01a2015402e8061000a07146668d331a7e18c443983a70a0e2ef41e9882d108e14c20e2c58d1bc1067e08f857d198e034406e863f0c8e342466a8dcb08de0184067811922ce348a08fc57d198e034406e8061000a0ecc37686d914ce342466a8dcb0232348c3d084f28233140c60f409182c206aa02ac061000a0364069819f00aa3224654863110e6331465a81e7197a0e9c2e58091195a04646578101023e0f4c23b9384823f079c2858cbc823300140f38cbd074e1e84655850b28aa2232048c0d900aa067c6448631198a034c6548873196a079c65e85cb023201349ef8090823300142d285a700820464504409180aa03640cf80d3195221cc65a8c890c6233140f38cbd0b96013400286e10dda16942d38091007e05649b8851b218e084c5be81198b5e32ca048c0d900aa067c0698ca910e632d46448631198a079c65e85cb019e0014370863f0c921bbc2d285a7012208fc65985af02321efc65d8351164a1e4c54e8c0a8233015406c819f191200940028631198a32cc2d78cab0dde169436c9189196e0bdc1698af4812332bc65581830c921bbc36c8cb9069e02440129189060a0bcc9ed8a3481231efc65d8331147101560cf80e100ba033c00283b30b4e1b6401e824100aa310c1228d5b009a02444398da520ea35c407d81c50b5e373c0e381ef1a4604645d887bf023e33bc6d887c905aa203c45893cd1b2e4b149d241ef8482356c3a9925919dd046607080551a12067c00282411ab607142d78dcf188621cc6b8804d007a024483a82451b4a033c37686490dde348c1a78119030e07bc5d28db083df086c01e86e10dda169c2d48279187e511c81681650a3d071e0708055033e09046ad8c4310e635c40d7804d007a024483a80fb048a017402f80cf0fc61fa43e3811f1a1216dc0f783031b620e346cb411f9b4a00f408f41c581c2067c12080551ab6310c4398d71035e013401e809120ea03ec1228da500ba071c6d881c50fc61fa43e381ef1a12047e6188bb1276a33bc16a811e83df017c06783070b6d07160d7805f0389071e0cf838d00aa03840cf8c4310e635c41228da50b4a09046ad805d00be1bbc2d386d91b2e0bcc1678be1038e1f94405831d279a077c6d88279173d0156069805519b5079e235813a80ab0154a49804d186200f4048907501f6079c0f78d0c83cf067c04880cf053a032209dc5a70b5251ea02ac09100aa42d40cf40558a0a013401e809120ea03ec0cf88730c62090402a805d00be001401d846b027637146878d771a5235841d38bb1035e33d40c181e7023e1f043e387950fd240720f3ccf50482358416a8ac1072636aa09dc19f04820244282845708d61bbc370887300be033c00283b30c7e19242d3873d0f7e1e4c1a88127018a096c09d8d6d0b5e2894a008d550b9620d459287f306ea079a09dc46b009a00f404890750dc21bb42d28b650aee2d5c28d813b0536431a3dfc27901891cf69dd8d0c8c63103464b4505833e0244026803d20ea090407d93bb0a0914e61d383ce8a0b067c439805d00be033c6af8d75035e07bc064825b04f236cc18383d58fe204ca0f7c13100ba0184002845708d632746e18135074e1f4441983ce833f037c6c5415da5921f0c3ed819e80cb081c10482030a0a35f2002cdbb000a136c6f0406381b24b2491e89ac80130fbc853400580ca36ec2d285a91bc230b40028409078e139c21384470012086c0ae8063113e33c40c78cc082bb36ec6f08c2d000a10242d2806503324ae42d48c6d1946179c0ae40099b7600142048de1185a16942d380092c56460a0aecaa5189a2ab2004cdbb1bc230b400284090011018e65f818f19dd002637086d919410016004800500c637640fe8a2b1ae5018e002800907aa00140ae81fd03de00246dd8de1185a019429c8d710b0a018a29cca2b0011141632486371a9e589c9c544939ff64f42031c06300be28ac6728cb5220e4e2c166944c82bb07bc002806300be00246dd8de1185a01949d58cf502ba4e2c16682e91b560644249928d1989125607489888927002400283d582ba09045158d6483df001400493af02bb28ac88340059b763784273800519e201949e5800902ba0f546dd8de1185a372c0708c8b11ba34940f78c35198107be00280651b7637846168c8b279633c46e580e1001205741ea80370f461f0c35792cd1a16) (q (ReplayFast.packedGroup 6 0x1fcc32c803d0086321c03b807500f201ec4dd89c9138a15cc4ff47f3807a010c64387f30dfe1ff48e189288ffb1dc438c87fc93671f8c01f8041008626cc4b48ff30ce2282c32c89ef13d61c643918b8f27da277a4f7c001128e0de44c149eb8dfe00044a38685296e45a44ce835313b308ac9df47fd8cca01ac3fe47e38fc627561b589968d8f08843634997807a010444247e3807e01041b5898305e20c9c3f14939927215e449f4993932615e44cb47fd807a010c4da8c870ff927262af912693631bdc37f896a935726ec4b149718cca01aa494c001007a010caa2906b126e1a0c643893890230d4c40845f98082010c32f85c30bf2179c22f8a1c913700fc020871506be3ffa2fcc041008617e23f1c715007e00f402087e3002a0dac7ff888513391f8e01e8041171e0dac4424795807e4432057c6770d4d0006000807700ea00fc021807900f61f8c9f6889b015e199c4ec89ef0aee24a2057c043000200fc9f68929015e24a439287e3135625c43ca836b13320d4c4b1862b8dfe18aa4d5c00113531c1c4d2c043008247323f1c7e3134a0004494803f00864fb48948561238202ba485c90b13a9269e0c281831bfd243e37e915c8fcf243c3f389d4934b26940008043007e4fb44ea89fd13a12696494890f8ae2242e2bb89ea91370004021803f27da226c49447e38002010c01f93ed12521f8c44dc9790fcb15dc4bd47e39142401c7f189290e4a1f941ba82bf0fc64c8a3f2c97111e91f8e1a987948e7b0a2c82a8284815f27dc2bb89e4803300fc02184c90a7613ca000d1110082010c4e4891f000225c44948997002a25ea000c07900f6187c48c890f12521e1c03b807500f201ec39e803f008624a400080af123e1f8c3f28527099213cc36a8077003204f484a47e58be219dc32d86f90e3200f499693010aee226c44a88650f361a948ae842d13ca14ec71c47e3a6320002057c001125200f402180af0fc626d2057c00112520104021807900f602bc3f289af295626ec30e89a90aee15e44d387eb13491f963c3807700ea00f4020804300f201ec7f9855f089a1d7424c87e513b102be0008929007a010c05787e38abe11343ae84990f7f1e1c3df87e2815f24a400e853b101624a200ec6f9007e010c2778561135226dc2bb86590ee6269c2bc88a90992269483084f30fd61b544d895650a35000600e8001135624a200ec0af003a16b44858a0d0bce27c4acf87f093e300740578a0d0bd6179c48589fb13e200042b349f180ee00fc021807b09de156491589f0940b0c5415d82d693f700740578a0d140a17c4494857313f5283600e85ad000201d403c807b2222187c25f803d008638fc7e5842d1fb528164f5890b921627f62b6892893f744444e340af815e24a200ec041008600744e489fc803b0104021801d13931c448e649bf8e3200fc02186f723e6229c42e874121da149c27984c90fcf15b44e8401d803a000488889af00ea01e403d861f137e282a00ec5e700860104a55890e800324a400080af0bce01047f989fb003a28140208ff30fe1007649485e70032005c00d801d0fce17c42bc89c9140b198c86f47e78fce24a24fdc0af0bce01047f98787007a010c64387f10aee1ffc4ec8a0b2456272e2f78a088fff179c2f885eb13be48ac63d47f193e617c44f6400192521fc400047fd939615e44fa47f1807a010c64387f08fcf15e44e2400192520004057cb770ada27d2000c04100f201ec7f9861f12520004500856d13e500060208f53007e3b3401e8e3f22a224a450289290cee1c64213825b0dee19544e192f720e6229c06d81ff052a21743ff87fd0e861f9c8718001015d270e37b82d505a6464a4e0c07700ea0104021807900f6179c2f894ab142d26fe25f84891fb526ee02080430e22197c2e348dd91ba114a4c4c59d21d124a68b0892892e30d843ca44f58de213d24b0c6d50dc613d24aec6f109e5241e3388252920300fc020910e91bb106c25e48b19bf23a740c28e92913f266433389a0909b1bdc9a34845930e25bc18a8a2c906b0e049f9480b934e15dc4d447f18fe227ac2b989be8fe725742bc89608fe315b44e047e5942e15ec4e247e393a215ec4df47bf8f7e15dc2ba89cc8f7f279c2bc89ba8f2b0a74a84475d807e010c29d84ee8e17195484146678e16199a39ec92d120e15dc48045ed81d617b22d0c3fd0b4117b61ff846b0971172e01a8045272516de13282948a4b415490e81ea8a0b417c8d983e288ef051c9c643d398ba066a0e3c4d709ca1bca0e2c2d31d79015639495868023071c02a81c5019e071c60680108537142c9fa4011802207be00283b30dda1b642764011a45a0154008819f8886159a02ac01100aa067a0f2c38f072a0d240bd419f800a0ecc3238637089650ac6e680d719b1015602a81c7019e00141d986ed0db213cc08fc16900c3162c0d54055838e004403086370c8e00141d980cf00aa009405b844b02c2157c0d5405582c21bbc36c8055025e047c120839705e501860e3801100c201541cc811fa54e333c06b8d8280c34ebc0e38011019e192401283950732229202ac03d0b5616a45e24011998e047c0f7801101b6015469980cf0122017600283b30dda1b642794011833e07bc9bf8a67198e034402a80cf000a0ecc2d285a70c620a6c0088623073233f46668d431a8e) (ReplayFast.packedGroup 6 0x430c1b892fe8d97006400089530bce17aca8589448d8f16d480080190cce28c44d186590ff252da360d1b31441199e2d6807900f6199415891032366186a2dac99706a64004000803d008225bc4978957090e26c444189590d8a42fc4d588ad2265121e800897084d7088413541c5838a272a215c1df1cf107162f885eb143101ae01f80430ec21534378947f071a488a00cc5b508520064360896b06de19bc9df822b133e01ac1aa88da80d7121c2da842900320dbc33793bf0456267c1bb8667141e01ac5c786530c8a087ca84828f0d8225ac342875d111e1c5c390881723f6287200cc5b500320d8c33789d8803316d436081c500320a3c21541c58e3201ac243899d12d21d741aa88d8803316d433387190d82121c00c836f038a227c4b1875d06aa23520e2c07900d601ec2da86670e76187c38c84870d0a00fc37c86530be24be4353932106ee22044ac882b038a16ca360c70f0b6b121c00c803f008216d444d89871342088400a86c7102228b22dac01912de00642da8a2d0df601ac51384870082010c3f38a130cd61fc42e145b58d9600fc02085b50f7e3aa22dac01900d626a45098701144e194c36086cb090e1a1401e8041130e1c94843875d116e2684433886506c20a4c2da86a91c3a10b44db47bf8fca1b2c243801900820b443df838d130e0de47a647e58d821b2c0208f428d830064243803f00860a3ca84835306c21b044d046cb8032121c01f80430d960a3ca84835306c20dac4d0896f0d831b043ae8a2d0e464fb44f247e383123c22365c7e3090e1a1400c803f00821b2c4b7889b064e261c4d082f104420d4c45c46cb8fc600640358a27090e000400d80791352284c32986cb043e08844d08361277e07ac4c38635210e22dc8308865296a02bc51085e729e51b2e00c806b144e1f8c4d48a130ca600fc02186cb0fca21f405785af1d860b541698fab07263e52365c01900d6289c3f189a91426194c2438685007e01040218eb12a124fc416a83610d4e268443e83770d951f8e00c87e314591b1e36384868fc700640358a27090e1fcc50987e325f11fce0358019144e121c02080430cd61c4c2e385c312de1bd43f8c5e724b6261a3f3c6fb003252e44c347e58032121ca9b89868fc70de44c347bf807e01047a382d51d6d1d7615e92748d8f1a1400c889b130e22e44d0406b807a0104442801906de1994363806b14591b1e00c803d00821b0444189a08d831c641a98487003249d415e836b12dd121e00c800120022532215c36f2a11071616781c488531c0c9174293807a0104115836126c90a461bb86c680670d841274019852222847f1801900020a4c019894085270a4c000856d127d0a4e14888a11fc6421c2b6897a8523010c01f82910fc6470497b86f705264fb400c87e6852701044da8ff3141d0a460218429052222a48f9915d121e26c43898a0e852301d403d80190fc61a7c21384bf007a0a4424484291c6a010c7e3842b00823d3c6e88677052619543b2800110ca21dc35286a90bce16bca558a0f1286097c275442985221f8c33b82930ae2000401f804327da1fca149c4890caa22dc45988650f361aa43bc828f06a65422148c019007e010c1488b7727da242a148c019000225043f186f725ee22847f18033a10e25f200ec4891fb10066019801d00320a4400e80190066157c405401d80661c1c38882930abe13744da801d135d0a4e019875d052300f4021880b2bbe1efa019c7e300660a4437a92f6852300cc3f18655052215dc97b86f70dfa27d44d489ec8523006401f804322ba1de437b86ff06a627844af87fd2a9500ce3f188a11fc600cc37a86c10dfe0064836829306ee1f944ca889b12bd00ce0198711134900ce01988a11fc60a4400c8293210e1f944bc4293800224ec2bb893e852322847f188a910ca219c3f186550cee1d9400087150e0e24bc4b1896b0be24c0c27586a70d4a10a412f954e806715f449487ff0e2224dc453885d115221943f186550cee1a7c0008033127e27d445d88c10fe21c6427c86a70d4a1d043a182910526121c0ab8058926f24a43ff8711126e22847f188a710ba1f8c0009087128653044a449378aee15e43ff87110db61b5449488a920c225e429d89770fd6146c1e4898512fe55644c047ff91423f8c00080190ffd23064508fe300022302494c8a11fc6000401f804327da1ffe3ff88c1927e27443f2d0870fc91ffe4508fe3000215dc3f9c93b210e25e23f1c7f30ffe25a437f87e322ba22847f18001128e421c4c147ff8fe61c543ff801911811ffe3f98929171e1c543f187870082010c50089bf0bce52ac2b98a0b0ae21ffc4e349298fe600fc02193ed1183277c2bb89f28ffb1bc43b047f393aa00f402087f306a622123f9c8c10ffa1a143f987e30cba45a438c87230e4a25e44c2803f00864fb2460c6fd0dfe26aa3fec7f30fc6000449786ff0cca197401e804111060ac489f893504a60af410f92fe8fe719943f1865d000200f402087f306ee24bc1ab92f5056222841298851200e087c4608c59127d1fce000803d00821fcc44189348fe70de43fe89748fc7000401e80410fc626cc3f9893712b624e41bb8928927326ec4d78659000224dc01e8041296e24a644189908fe700f40218c870fe624a41bb87fd132524a600089388ffb00f402088828fe7)))) (q (q (ReplayFast.packedGroup 6 0x4ce0a4813292530ac4a7a403d87ee00f2404c809251d1fc60b487f088ef040423b49238de2539248fc6532a2524662be90f0879b1be41e6490f8ede4642485c15b0355218e3c388629203103468248f58dfe50a2477c6f726391ffe07f87fe8a730fa429c41b5858206d2474c3812b51239606891f491c71c548eb48db8e2a4712179c71505e50be638a82f885eb1c5417a48d985620d84a6848d58e2a31ca460c715187922ee11394e691731d8c5f1489f8c8655fa44dc71529a9223e39b933e91171d8c55e48858df24c02441c6ff295d1eae37d87aa90bf0004207821b21c10676a02858321ce06722dcc7150b7121160a280fd0a160f3c9d0403d8afe00f2419c35922ad1e263c4915c905700041e284cd0996107405984528ccf132429f8666900318d431d84728b6f07e440085b6902b005447b481182aa054c3a2480b8932459423893a92559202680d85ff2b411ffe0c593d285ef1c5417b47fda18a14c225bc45308a2101407584bc818f0004805409b88ca032c06384bd096e026c347948a8ff3115c431953f0ad62dba3f9c00124d11fc68478558879f1eec41980bf001e0f3a3f3c14f05a60c723f2c3a707d20ee23cac1332a2a0dea3c9c0b7048e50223a3c4c90e6243e2365c76f05824d3a363c08100fe1872360c57b16a5199e38384f08c9f03644d64625806e00d46f9461f8e3a14ac99645f990ba201c38f83152b8e0c242f39506863f0c7c2e2d3eb0271170e13382651ec9121e7318e5b04c639ca19cc7310e0e57d20f6c29d243a0a148299490838b3afc0c78e2e836b1c541b282f28193052c0a48f9880f32dec58583751641005e0c2801680ef052c09a4075903242fc3cf88ad0aba18943bc406b8cde093c12a81b503ad0106000808902fa086c3ac403f800203dc6f8817d0eb100f60a885030a623454446401b8002013c6bd401986024f4200bc03501b2505a000c01700020ae438a836b2a95000600c80170002262c03b836b0079000601f80c900ea1bf432c80190002006c4a987f904424bfc1ac88e28037006c03b8353007b005c38a954b0dca00f402081c5071a1e4c021c6350c8a095a00dc03f00ea032489a88a1200e010c453885d00ee0c4403c8001003607ac37e86c50e3e1b2c3a1404380d600044a486c5130900fe01f80c9238201d201fc01703da25d4035899f0e3e000449a8019134601dc1888079003607ac06480750dfa16743b18715007e010c45488a720c2217444594c509822c94a8585e70e8e149c279407ba3662c9203bc01700821e5203ac1ed002e010c03a8713133101d600b8019000201dc03a803f007a006c020804300f201ec19c8713142e0dac0e281eb12fe0bc4442828f06e60c4419394c91416542c33d85f914110ce600b800100861c4c4a141ed9136005a064c0c9038b071400b40c9802e4004021871301920ac451340c9802e032414781c586d65422064d00114261a7c03c807b00d6187c8008001129a19ec00c8a31002e006c03c889b134207ac4c3822106e6542c8338a2080d7240400b4033838a3a1a00bc06b11d24004000803f00821b0432790c3067207b40648017129a251432a803312921c6c76689c31ea507b602080430b8a52f42e140178672006c03c800100d6193c86181ed038a005a19cc06b0c9e430c243807900f60ce430c41c59f8a09a47b840c980d6193c86186c1090e07140198a1d0bd2283a019c64f242601aa00bc64f002e01d40008033019239d400d8079000201ac32790c303da005c03a8033019223a401f80411cba395c722826305aa0b4c7328e6f072639a2327c00111ca23a447782bb00d60dfc1b886c12002248c474865511ea1bfc1ab958486730104021807900f626a4335861d0b850a4e327844e80d700644748487145200cc4e6806b114e2174800801914621bfc01f804313f215d44f393ed131628bc18a871f13821d0a035c019090e28a48008a3111d21bfca1488e280670064000866712a600cc4d18221200228c44748357057a121c514865511c60ce497a40338032121c3338a29200228c432a88e90dfe00044a9867b0fca00cc5038293137245742449480806700642438667145200044a9867b11d201dc03a807900f600cc517836104564efc4c5866b1b0e285a019c06b0065199e3339091123d199e36386670fcb0a3c019c03d008200ca363d00112461b04474800111ca195447783150df654043bd86c713351efe32a877b86e652da360c4871231199e47484870002199ca1286c1128e0dfc4c1899d06ae09ac50c86c78e66417a360d0910cce1954a1288e900021b04472865506e21bfca5b867b0002006c03c837f03d625d418a871f2a024c8459285e72a151b061b88001129252dc1bf899e8ccf199c80090911089199e8008487144e4004000894d0cf61a5c3c8837106fe261c4d086c10bf31ca440445b589861572243c487132e0d8433385b5132e0d4c363877b000225244cf8a0f0d8a43942fc477b8032000403b807500f201ec18a871f1376250c4cc8373102a28248d98a168d8f26ec4bf46678cce1b1c3df85b5132e00644d18221057a400400c8a310cb21c041a9877a86732284803885f06711efe00089308d8f16d438085ad132e0d4c8008019000200f4020807900f60aec3638953129a24d432c86650562440c129861b043e) (ReplayFast.packedGroup 6 0x2036104880c98e731cc5bb4ca9829e05340a28ed49947363c6c586f28f671f1c3d994489943271c5d44c9d83a20c8c17843ef993a3f6c1f78fce993b0fe41f58fd4992f1f043e387b50f6650c423f94669917322c06c80e11c45322e70980dd1e4d31b66368e5101a2384a644c48909062cba0a9c153028e3a2a641c04d01ca022263ad26524c23982639c5ef190531b606c80d31bd50c4e32a86f70625281e33b855b140e41ba631c409075216842fd83de91bb237425f4c61840a053c96a832098bb03547294c5b887e501a1fec05307fa022262cc14d0335313e06a80db1bcd31367668c3f1df900260258008901b0fec4064c4984c6099c7204c4581e212fa621ce59205e102c2794979820225e25fdc66b0e0a3ff25f6cbfb17d931062b88569154530fe2ac84f9187b22349249294986b10042898c2d82be15625fdcbfb0eda26ca5fdcdd50ed615f45fd8de30ace109c27c857f1bba144c26d8dc91b7a11649fa4c1f87320904179499b8646266a5fdc57d1bc61ba436f851f17f606ac605c64b0c721dac2b384db23d12fee37486df02b605a428f4bed9baa160c6a54be785ca071a5f1c45b28c24b7c29c40ad81ba1e643d387b50f6250c423e80ac85cf1c5417386f2978b3d740fc8f7297630b4416a8f44863b08340f54019828a0c0400c93eb06392246458819311212e9e18a81df06112e960c5818d1be522c670a88b080170994005484588c221125cfc3eb08b221121dbc461076d2bd67ec8e3d085a3f22562ce6708b63e02560c45d08b239f255ec201040a3d0a3f1c7e31c492aae00a8ac4952315b45484a9d864e4bba54bc3bd00612a260ef88ee94e715142cc4a6d883a40e2535c16701ea1fca518c2270b4a19ac3284a2fa00e3f8c15f8375221128b690190869063132429e84f287a304249234001809a00021dbc0d110890e9e1d3883110520edc1e84123829203f4168812285171b7437884ec813f026404f828a94530fec0aa858100b1289e0298403157528960788405287d28861e3842700c5287e07b86b3081a12e22ddc1b304ee014420485bb046e10741d54a1d821e535a50dc0fd270928660848161206a46f4a8e4a1796220c545c74a1386e629c2508cf1b0b063c0a507c171164d28360b88b08941721545964a09952615dc5504a078e4a1c843918bfe88ef3adc7508e991bfe3ab4746818508ed27d694b89f494031cb44f549ff9486560c59049eb936627ac5bd45859e563e6c2c28f9693fb039c07483a293f7106c349847293f30144108808880ab0aec02a49f789be4c5a431c57d10c527d68d7817e93e7179c19c49f18e620f6c1eb918e93df129424f808893db16843a349ebaaaa2d8a4f3d47913c227963608b4293c315dc2bc8b4093bf122423e8a8893b32aa453d847f150527561bc8a3293a31cc48fe49cd9e123c6c3518f20923311bc48c49b3939a26cc5b749cd8ae215b45a949cb8b0616047eb49c995ce0de456549c786ea2b924e2c37706e62c5a184c7250611270e11095228f531ea42b9857116812466627891890c7218c2b68b429233311448c8c74938329b42b68a6a85030a042328650937f1c349a6475d86aa1d724ddcf491f160b4c75c49598352069c4ac89710aaa163c35f49598352069c4ac897109624d6a4dcc6f309da0ecc00249b78e3a21b442e92210b9a13f43a049b58d02551a4d9c56916c126c618a871f0e8926be3869238935b031c88b49ab810a47624d4c217043a0bda154c4a70552030c40086ba853f030c14f9598934b570c27849a385d60f624d0c219042a093a4cfc2f3058607aa3f7c0fd27a508ee078823b28124a6a1eac0dd289102f60ab82052b8900362d287050de5002e0fc87ef0f7202f4005800d07a904e61808138933b1174060499b873a266610982f291471c94398853f222e1324188830b0262147a19dc2bf02e20cea368c72f0c06228a19ac6d1066920ce0b88832932f105c82d915c932b103425f45d98bb2406a4c9c0f70b920f0425e4477860611da01cc035007200ec01b8ea71bea111c752452386fe482429149918e621514897498b8e0e15344c3c72d0eb5181e303805a930b101425c4983851e41ca307c7050a8a1cc43ab875b0c1a183c195898500a6260c4a049858e6215148774983929a461a4c0c607220925fe1958329129a25ac2cd497d8956562a1b2c66b04560d94a8181d51fea4c3a4bdc37f0f1d10ce01a803b0cba10ca4bcc149060204cc9f5903292ef0c0c92540018002431a4bac00127bd24f6000893c92e30004af8496f8002518a2dfc0010b7d1afe00086be90b7000442d4173800205ca0bac00102e925ae000901292d300048754963800252224afc001291905f6000817c92b700046f8495980024d624abc0012375254e000914685470004151494d800246124a4c0012285251e000913c928b000463042b580020ad24a1c00121091076000841c899700042654941800240b2018c001006102260008088927f1dbc0bd493b8af651e20c0c71507160e441c7893b1ff2238c17886e5058a1c243ac8169042e18443328181283605da0c0c00100da03b40c092fc927704240bc83910716024c332810912734a0412a4425974e0de41bb8bf88143028421249378cb21be48e09181210524d63b6954c92631bb437186e90db64dd2497d3e71fd5)) (q (ReplayFast.packedGroup 6 0x162c6b440a39e3e3b2c0c48e3c801b458c8d9909119e21cb43b6869f0e0e154c2a68c7318ea0034160817b11621bc432186450c6a0b8c26d844f0762580400080a285c7190c322863508a6227c25b83bd014701b4051895e801b458c639876d0e5a1c1c63a863f242600341a289f4801b31cc171915124264054999800d071e1de46df400d8e0e154c2a68c730eda1cb48b18c750de20b8c999869f212222c42a886430c8a18d48d98759067a136c006936304a922c603f88b0867b190c31a84531be2227a171c76d0e5a458c3838c7318ea15442a6909123661a7c19e82dd05c61d647f986192b0222c69528daa867b1cb4909916318e61db43838c750c7e22c419e89f58eda27d2458d2130eda1cb48b1870718e631d419e91510a9a154c31f86430c8a18d48488371202a1a7c1c58389070e339c97382532c02414c0678477116131d631f84d518e931ce639914d242531ce639854d0852159a639d2130a9a424434f84b518e6383c53c801c98e70e2c6398d6c9c1f458c31a854d0aa619140d580f304a938360b282e107492e9610c8ba49c173bdc7b583031f2d2f9e0b28be69c0f0d841d0447396fa2cd47ed43ab8b420eac2394dfb96fa37ec71f4d479a8e2df471f8f411bf7063c7664df99b06063c6b84d75a186103c8598d749beb0c0c7b74df39d0a3e1c1328f6e9be30f14ac04c758de6134c63a4deb868a54726ebc18f1c49002e7948e551bae3b5c0058f249bcf0b1c0184ddf93b2374a6eed21725590f8679f8e3d1fb20f847654dd79e563b5c1818f249bab456c1e64dd1a2b6361a6e7c40f0c3a085ca344dc99a660f326e3c6a31f8d28864ef8e3f1e823b345108f209abf060c0c88f16859735344e682cb0306357a65dccbb1d99371633a867b15b911365dc84e30899351e6a38a450cb229326e1ccaf0ca211046394dbf946a28e451b8a4d0f7e28ca6dac4771aaa313e06f8c4e88ef11dc6da911c99cf19c467384db089d36f60c4818b1c5d36ee74b81951c1d36e633882549b6b11dc0c18db3831e38426d8ce3f1d9a3d040318f209b57485c44f4da79dfa3b7c3518ef698eb18d4ae54c5d98ea31726d2cf831ed63e5c77b8e8101aa05240054da3860e0c0c7c94da19de63b7417f8ee49b330904a554d9785a23e4a6b7cf391ade3c6a6cad3b3128d09e613c904e9b273cfc7dd81871e3d0b86a0882e1038d36460778040803b28ec00e8a429b17061c0c18ebc9b0f2df47f04d8589ca0b926c1ce251c7e1a8c71a4d8189be35a26bfc07300de15626b8cd711d6135ee4d585589aeb430c8bf83a29ae33b343518ec49adf327c7624d6d947a29042ba8a3e9ad74afc6b440ab828e38f40558e849ad33f647c386a31fc1359620584be9ac303a40204d5f9d621a8c7664d5b9e723b140c18f1a9aab353c7944c7398e63cfa699cecb1e7e060c78f42cb939a35340c18ec4801b0224a0e861900460b2c00645c38c0a0222243c5c3090e34cc7bb4d4f9d62060c7844d4da0563ca26a3ca45109a34fe2f88a4a909b292c5218a3f109a293268ac6970eda333c81180c50c7600a4af2927b1a29237620d916a883f052446e42938c7a0a4a051c41f0145347e0c88f149a3b347468f8e2d030a3c4a68fc1871a3d34f651e847f147534ee31b864708952a5e20e8a9719b134ce1348f549a4f257c17a4bff8e3a1c7c38d8bfe99134a7423a4b3599122cd423f8b4491bb0c0c00543e1831e276217bc6972bca0f82161c2c305ed0fe61f583f91efd123646e844c890312042468b4498e743fc74a81851bf52e960b5832c916328cc51c8a3511062932448ca39146a0d5c5264779912222c45d28e071d1d161e6468c730caa161c3bc4cafa24a32c4655d6391956060c6574d23a6562dca172c2e5038d33a633594e085cb0b946744d21a052258268fc1931c1934767968e19031a3c0268ac69725d24ad22e1c5c3090d343e51d84891485340e1278d051a05343658785e91619342601381d684af18dc324825697cf2f9ca0845c78e2216942718d030b8d341e67a83cc9a0b18dc32482549a0705940869291038d340652385ef149533eea3a80b6879b291c5228a3f147a0f345254cf59e7a3ee40c88ec8995318ec8f74ab58c6a557253ccab514f23a7a55acebb032606446fd4a79a0f638624efc69f1569054e0a98ca893b31a7c4ec89df090629e255ad397156933c620083e299df101c1e34ced8306327a674c16522ed1a6686186992ae1339e338845099cb1c449684cdf9dc23e2c1838f5897c3092ca324a038d3e280c2f88be099b300c426583b099af511438881d6993f316482692c8992b195499a8cd6991b325464f8c8c99af1bfcae44cd5881e429265ad445252632d2645cc8b19a932a66548e8902923a6a59acc8916690f861f092b49917037c6454cd59916038c06d8e1691bb102c46e4ccf88e2100465c4cbf82d608541964b7d997e2e042f78b7c999b33347c88ef106063d8a666cccd1dc60bfc76d4ccd86020c1c7ad4ccb97062e049958b7c998b361c5b84cc18a7a251a65fc5f1293d13d636e84f4997b2d3c58d835715d900be2d4802e997731643ed87c3252a4b247684cb98d2e32de23a847108420f8263ac0df18e9317662e8c7482a705340a94c5d81c63172055c08b209202ac3ed4cb58b561bca659c051041a0222656c67b2add) (q (ReplayFast.packedGroup 6 0xcf600684df09ca138c13791b30d3e11242059423067a46cc34f8ce91b0d112600684e509c609bc8d9869f0892103c674861488933604006433d881e4afc3638d7485c7103ca70861485c30cf47e6426f84de458c31a92130e5a00348d9876d071a1a7c27285510eb2171c8a0426fa2c61db4006872d0c7e09bc5f38e0d02ca302417092ee85970c9c1d2426fa2c6191431a876d001a1cb431f8be704a9003617184730b8246cc00684430596112421c826f278e333c24345c1801a11cc1718449059610e4137921307121cb41c6837f08921c0c077824105e2170426e85530aa20102171c473001a46cc34f82e321222a2c6679161278d120e20790b285c7003417182cb08e6120c34f91b3048a03bc941878109b636645be8d6d1e82362c68f8e9889070b2c00684830aae15546ca4483a2c618d4006847305960914381856688e7003416580ef236611cc82f8483001a0b2c077876d08e6417c37086970f2509e682f86e1236631d48b0827888e7187400682cb05c646cc293869f08e6373c3f88597087e09146cc8b7d1a0d1fc630e8473001a0b2c12291510d3e46cc6e782e30a4e456c6658b7d0ca633d4426426fa2be09bca3b44738596187400682e323661a7c6d58597257e090467284728f03136c3f84505a5c6227a241c483087e2582241cd2127890b2e241800d23661db434f85050596417c37092e3199e110c54542cb8a0a120c006869f24f21e041658487a36633c4293856511610b2e243800d05c6120c282869f0f020b2a458c3e118d90b2e8d984db0fe20b2c6808d3d1fb51fc666a861509ba4732282d1b3134a102c3f88d210a091fc64d2840b001a120c17180e9236645849e387f10d2e22c23f8c4870d3e2694006848305c603a420584b92366373c29387f0934b120c17191b30d3e165c6b548b1abda227e7f680b68fe334cc6ea47038e063faa241d091001a1cb48b1863f24261db434f861d0f02120c26e84d3252e37ac379478188860ec2241c54d2122003493c82e318ba46cc678921306fe1e046b78a3d0906290a3c0c78116862d1458d817114211e065608d5a8c3b424490982e31be1170645888f6892b28f42ba8a40891b34cc6b78ac114790b8e17183912366484ca11800d0d3e1fc42c5848d1b9e0e443c8864322d646cc9098d86891b0e443c787910b1618d48d986d524264ecc120885f0b82361a243c06102f50b8e34f848d2366121c6e782e2890f46cc8b0848d001a4f1c07681690a4e1a7c05b87f1012a162c9928495081e335430a89f90cd609441c58486892b1234171c2e30fe112360069213071e1cb4076816925de06aa1f0cac12bdd0f3606b80e31ccd0ede7058da481d30a34078859680c30dfc1b091e2801b003403080e90d3e46cc6e7915122b6157c3f88d4685031b543c740e9a2c201841db828101d2165c24c915481d30edca9d828100c21a7c00691b31b9e456c8b0828d01d2032c06291990f16106c01489612bca2882140c3b700c21a7c00691b31b9e456c293953b05020edca9d80610d3e00348d98dcf22b6149c1468671091a40a4af683cc876f018434f800d2366373ca1192ad0f220e446b4428199360f32074c697113d01868f59161001a46cc3b6869f00c2417ca1286970daa1b94370837f02e60a041c6838905ea0f8424a80e9290a03143bc863b005249ec2378a8b076d0f86030905f0dca50941408389071a0bd48d9800d22c205cc1bf86d50d3e333c5458a79076f1e046df4281801a4584030942520be1b8434b876d0d3e0edc5458c75094a0f84140861d018922165258a47146628dc5638a388c3b00a437186d50cd629521f0d1b3001a45840308173076e1a5c34f905f151650941bf8961205211e4a4a863b07c2335412943e1896e05ec6998d0119763cf21dbd1b3001a45840308173284a0dfc82f86e10d2e333c8b091b30eda1a7c0bd8c730d8e1854335902284f30a3468a41738d2e508c66780e7018a00a421192a280c3003430e806102e61a7c6d58279236633c429385610a9642cc8d983b7158231b20b9c69f1b5646cc95f84db1af50186030869f0c3a36ac2cb83e080c318740b480f300c218741c887910f1e1b8c1cb863523661b548f180f30d3e36ac13c8cf1001a149c4b089a507664aa40bd869f134a42cc1db8885158217040518213119205ca171d42305c535d625c85968c3b46cc8b0800d0d3e36cc6e4840f0c3a1b1c3308d750422032c1bf817b1b6a35b26e4cdb3001a149c34f8dc91516136c6398a85229a46cc3c8863522e20f326e4cdb31b9237c61bf817b1a6635b26e4cdb3001a46cc293869f0f1e1e441d083a30daa1b8c31a816b134a15642cb84b900fe090c1af82e902f63fa46e44db3a366003434f94230fe2162c6b48cd51b660e2c1274db38f2218d48804487890e2b84571932b15b936ae205947084f309e48af904e9af714642394ce78b2e152ca3842818502408a63ac40b1af531ce5428d711a9a322c64f89cc98db2d3c5a6932b1691313e06d80dd1f0507160e28f2e9517102c2c48d7a950b37e46a649a7934e36cc74c49f5805a0f1a442c3b71582028c5458a8517fe22121dbc3ef1dee38d47628fcf076e3a02458c8f3124a239c3df88ea896f313c63643bd832606446ff43b18b1212d2055c0ab1df50d160a681471d190cf62308e7e85c7) (ReplayFast.packedGroup 6 0x11562238515002e136c22a909f1b06137c6b8850f09ba0d044e681891411111e6d38793002e111c29f852709f230543d78b770aca2de45578d228f5f35340a3804717da160c9718f831fb63f1c62e820707ea00ec85387d1111a137c6b847938a7e005c6d3853d0a82136c26f8455213e1e4c60680e71dfe1fe23c9cd71150a30fa369c6d317291df644683cf0fa11c0e1ca87588dbf3cd472a84611349171e6a6869f0f66115c4d240b1abf602c43ed43f99c7e3f547e58e870a72022c96f80be87df38fc7668a651d0d0e9e1f78d71029a00dc21383f9088e1c0c36f8f830b8e3e247c080e10b060e9ca8d46df884e037c36f8fdb1faa160c22c91b08dbf109c10386a310463f3a1fcc3ef1ae2053401b8d8319162a143be86df1f06171c2c183f88efb3f6c7ea858328411b7e10386a311623f3a312c625008e386c7508f411e523ccc0a2888d040e036c8b943458dbe0d140a3819b0c9f1f643ed87cb21c6504c09a43459da60d1432746df9c0a0f4c708464f8f5e193a1e9c14702020f4c09a448d911a434ca2442e582024e120b9c92b2696244a055cb050ae62c5a00bcde10d3e14fc00b80ab099205cc60691e50d8e48a439b8711068105ce34f853f002e02ac60686c70e6e1df434f80170a7e02ac60691e52452039c60984c9182a11cc0b98c3508e221320b9c4f90f2502ae00b869f0c3a14fc00b8c730a8202ac34f82e5186a276446e817324f2317424642e589f214fc00b8c7301561a7c605817328562cd20b9c4e509c605cc36f873705ca19a430a4c0b9a66302a639c0ab002e103c29f869f01e240bc95b8c45088a2a8c636c40f0a821c445604c41a78e49e4141907e986f0d840bd40ab802e02ac34f8c370c3b13248ea861d07461cdc3304c378892302eafc8a428c3b47541a083a30e224a62055c0170a7e1a7c55184c90e2202ac28a8341240e11cc6b280cf0c3902ae34f853f002e15042648aa301562f9c2248de3181628223becde31b0902ae23980aa802f35a400b853d0a7e1a7c95b8c452456374200bc0170a821df460c914b1ad13066903953a8efb14fc00b8c350a821df48a58c0d01ce11c41f08a3c8efb35a429f8017186a1a7c3be8a91240e3062548c69f0a4e1ecc9158a909833005c2a084b721ea1872605c7351b092f9eabc9034802f35a400b85412295005e00b8d68955f48ac8d987f8802f150429e853f002e05ec1af90352a762aba00bc53f17ce138c7e48fe11e7e3bec7c38e3d1e3e0fd4103801697cf150429e8d33155f02ac8ad8aae954334cc50449d9a85611c487a8fd9240e34cc4ec48dd91ba2a825e8c10f248d1df68a8870d096a1df46b24b359e7e3bec7ec8f1f1d0a2cd422b926e954348a4550861495830b8c4fc907e955f291469f8c4c8157102c34f8c451aca54ec07580aa9547185491492a51543084483f477d8efa03aca1947938f26028c00e4793884e2a8471e87931d092a86765888d1df5207639a876d10390b9627182e50e6e0b8a548ca4b1522293254fca4b149e28e400a8a3695234cac52347f98ff254fc431c86316a10676070819c9277115c49d45058dba1412547c58b1815271e1b989c6933b035c4ce42a98d1e0aa209cc1470271233e32a88ce8fcf08043f34a8b828a4b6a541c36b193929e60b08c0889371a3424d4975809a25d2053c657014d07560ea93508007052c00145b7809216da01fc40b007d0a5e37f829694ab00dc8d648d58e362352510c6ff2489284633a95f2867f0cfc1d14341868205ea504ca41148615b452749a59e6a4fd479940ab896e02aa458c04b2151227e320864b08f122164ef8c4c909b3f6405189d88fe3102c3dec0f5097903067e1826701810a56742845d1fb1030606a80c10f7a0a52055c0ab1e7d1f867bc8edf06023dca3d9c0eb2c010d063b783408f271f34871953c8f031e043c98a8f0ada2a023c9c56b0ae62a8a3c0caaf150615e4550400b9e52395406a800a8e073f2c6e38f7c8dd7099470f43f987f21f8230ececb1e7e34cc64f8f1e8b8f3e0c22c8f808b8303743d945058dd61bbc17244878d365584a5044738e224bc2212c42508e630dc1b98c1888e710945e8444dab3a2a7c5518575151d112e2d485a70c8e18fc951433d8c6a18f4143427983a63392137c26f155e310454f426f9412310454841739a760b9431c864b089503a601381b9114900360b9800d09be09bc8b0827920be1b8434b909123661db49e380e9199e102c5dc84990a0909e600684df09c609bc84882792bbe113213cc26f001a137ca12837f02f605cc84881650d3e0cf413c854b0712347445f8946867b09bc00684df284a0dfc0bd916102e642448d9869f067a19841d28353110a112679f8e3d030a3c7a19ec26f001a137c2719091236614646c3417384de42448d9916102e509be006833d08e61a7c8d9826f09061122239c00d067a11cc26f84e30d3e46cc13784831b56339c6bd447388e6003426f84e3067a09bc0b294230b82152c1c884871b2917060b28c08890f53dc3c8447388e6003426f869f236609bc19e8483090e37446734487801a137c271869f236609bc19e8483177211346bd4473801a138c26f826f284646cc6788165284e2bd414dcfd91df63f4c7e484590535112626f8dd082ff024c084817e867b003426f826f23661a7c19e8dcf1ba1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b943ac49959c4e3acc0c48f0a92f33f0c77d8f9d1f0e25e478f426584ca38824c9c0d12575250e0458bfc924707ec1028f5692270ac4aaf48dd96da2c7c1ab8af085cf3414173824e91831b6437786ed13712096042807d0979182e412860a916328c41138c50904b272c412460b93963cea304c60b0c120222046c08d011e37ba442c4650d621ab4a434409881227e2426c26303f233723a8c44317da4b62359c0f70d6626523a5c7510e961bca412c57f1e71208e1808132903b08ac860439b8ede0df414e917b0736093c6548ab5146206da406c0fd04451fc62f888c08fc70d6414847d99fba3bec2838fd28f9f1b8c27647b39e7e064476547af9466543452747938dbe2e4a3c0c9930969125e24b8bd906b22fd2381d1e714c62b0c1ab8a748dd703c494146df96220dd459342e385c62e4a363c21301111abe6508ace8cc3055c406464f84620df441246258e121b947fc461d8d660e922e3d5511655161e5928c1110f62f2a29eca5717462eba240c481172912de4b88756891b3cfc2c08fdc890718ec32186ba8903538c59544779896426221ac435171d110637b9158886b29d45558a6e87f32c4456f8b2715f22e441b98882816702cc54b43d5802a2c2a132c26507aa098c1338de887ab1bac6f6426587aa0624132826304ce392a132ce4d04ca3c121eacc491d560994721409b81d6026a1dbce4904ca3b721d8c40f08161af21b1c021003e05e465788be868b01340298470868315242a3894685c72c9c1bb8ade85bb2dd48a98b4b0ad62da213dc56d16d1002e1b7800a837701346b0413984f6413a00ec3011d6d002e0dd800b07260e5c1c482dd0a7a15041718245003a01344fe82a32332159c7ec84491a1d007622b84f90ace3cfc7ce8fc31c7a3a14a18801d0f7230643e781391df50b8e00585410a7a0b8c026894685c70b740dd841b001611d41228ddc85bb002c1c493410ff10a4e32a9481261506ee0dd829306c605ea149c541052606ec16e869f0016102c28b80f7196641fc1228397257a14fc241915b02f60d7c81a953b11090b7626f869f0016102c95e851701ee32cc83f8293048a0e5c23d83530a4e14fc241915b068a1a7c241840b257a456c6fd8884837706ec34f800b0816145c1cb82e302ca0b72171c00b081606ec1cb8947048a112445f42dda2a62a82149c00b02be013c205894683771a7c005840b257a10ec2208e590a2e0e5c21380f709ba14fc2a084df19662b0483f915b0c4902c633b86751719005e4e38379159d002e005922d002e002c37081bb19a2102c26f869f1cb2301400285a50b4e1b641a98527052602c46f28cc700ca0fd416e85870e06352216ecd130d5e33da058c69f19a2102c72c863f0c8e2f4c4ba92e908f2109c3f88cc71a9202c467b42938d3e002c0dd8cd10816005c72c8c050b4a169c1a985270a7e137c1498cab0b0e4262149c5a50b4e1a7c4ef909883771a7c00b800b09b61b6431b85a70a7e0b8a005c0170a7e002c1a0869f071630348f286c724520dbc2b38c0d151e430c60a81692296136c1498669206e1fe20cdce7704c6099c72f41539d8238c40c48f1880731f8c758400b8d3e0d0430e80170f26005c26d84dd0d3e0d0429f81bb0e6e0b7434f83410a7e005c26e84db0376103c0cd8e590746310400583db13f5002e34f83410a7e005c26e84db0376066c1d18c41081e39641d884df001648a41248ff28017015c62e815303ea085c1088039076e002c24090a91a9e160c72343b1903a48543fc419b802e136c1a0869f0336198439b82dc83370dbc0cd8567002d066e00b84db09ba14fc1a0869f033606ee30a866905c5066e00b81bb084e0fe41a084df0e6e066c2ed93f88337054c64584f908ee066a0ddc3b10d3e14fc1a080170f262a8c26d85410992137420784df0cd210d41ea82e326ce1cdc24682dd0e6e12dc1d191b30b8e1e040dd86f287631a7c29f83410a82005c26e8515186a193c1e983b1113e4dba327c4dd103a1a7c55184db0cd21fe424e8c6c87f3145400b84dd0a7e30d426484df07f2171e6648d2d1a9633e406c8189193d0f5626e84db154611049b3800085bb4a6494382e905ba4b0431c9230833b023c0ce43d381d635921d3cdd71d6106ee23b85c7037641546e1419b99160f4c1d3819b0fb21f6c3e590e307aa3a343278dfe87ab223476983d51c09177e4a1951887a7322c77b8f3907a63c6a2e3c27d0451123683f849d13f10fbe20d9138874f3a8470d8f03091a3b5a1a0c3a70a82452c1a043458b0e3d021a0c0170a7e0e9c205869f1cb20d046b284b5019e03ac22b922b068a0fba1fcd2e512461bca1f7c01709b6150426f8b7d09f23d041fc8dfb0a2631321a2c4db22de159a1a0c01709b6132426e853f074e102c26f869f1cb2109c8ad85650b8e0fbc1a283410e6a1fe21a2c0170a7e0e9c34f840b1cb2137c213915b0aca136c2e383ef09f20d1461a915b084e189436f85df134e1e021a2c69f074e102c00b853f1cb2137c213856509b6171c25b84f9068918965be8db0868b18943d7834487df115c91583ee8b8f456c213869f09f21ecc235922b0b8e37ec54846258c4a3b5a3d7c9a70c4a38021f7cb7d07de3d021d3c017074e1e4e1b7856688ab286c223c7cb0fb257ea1d3c01708aa14fc2238c3509be13e460a83a71a99) (ReplayFast.packedGroup 6 0x58c8c19059096625a4a3e813b003632144e989bc83cb16643b086d90dc21d6c9d781e50c9218dc1cc825299ff055c0aa8d3699f7588c6be47618dda00141d9876083cb15340f2490196821c262bb8b4283cb1c24049800507661b8432386d903ca33fc076956319f624043ab4cff8b2a079637087090c921bbc36c8cff03ca1d6a67fc7092926166267ecd4319c3052c67e4a578092011c67f47098dc2192431b86d90eae1d6c52b839507321c24b204a578db21b843ad87570dda00141d9859914ae03c4221896527662aec3b04a3194624ed468b818b19c1295e370863f0b4a169c36c87570b361d6c206821d0c6203c48c187972766410452b4c49a7863124658818d1a2d36d635d9610897f01cc03684be97c302845f04db3821e54726d8cb4d1af735ec5824dab82f64a048234d998c7e18dc6cc86b69b4b01cc0389528831f352467b818f048a331a6d1c63f0c6e1adc1d18d99ac6e1aea161d28f058607aa3d2cabd0f49362e9248a8a919f1bdc4674d879b420c040c94d8189022e626bdcb1b002a2d4264fcc9f1e752ff65c7852b16b5253e588894f164d2f162b3867117f9248e4918bc49aeb3edc763818b1e39141637285049adf13a48bb4813956a093c654881303ad35b6589852b160d35ae6b5871f0e4a2e5a6b5cb130e322c5a69cd3a7196234e40ca8ce0845b3e747ee873f1fc105d6013801f004a08b40ba4ce787fe25b2665cf671b463bca50dca1b19ce332c7504d65810a021c1964d4d892e353429e4d61888612d26afca1715f125b6221896c9ab70fa41f98dc09a9f0d6c1ac8ae89a9b0ddc2e3835b15d1048e3e181229a9701fc04193809a7f34fc5944d47801600326a2c0f30121061671f8f41030a3c8240dc17b030f061c40d46cf8daa1b3a69fc17116d534f602e92d8993b03b4abd4337971e2d6c5c88af9164e0cdc5b44995993a2652696cb3f1676348e58c8015160534865be8d1f971e2c445c98015164d1b5e012917d0dad34764e883390e8e100c00d4d15a8a60cb2687c4c927f225bc28f4d078afe3eca680d22d0cde5244a044c63a7da318c3a34cbb99763f5a035d00d00d533e640f856699eb05c45924cf3806e00ec7614193860e3d720c3c1872b2a3c0a0c3c18703263842674cf2b1e1e06147154cdfa9260ef2648cc9119be3b9c1818f5e97d74264b098bea99cf357c0c58f02877b07141de8e1b032a3a8266ec4c907fe101428d86d51061333e1ff860a9997061c74c4cc9878a1c442794cbb8d463f7a659cecb1e3e062c7dd4caf83363de47ab82691ccd32ae29d92192b5918f631e910a99431a34a5186ba883f3bec7b78f9d1f0e107c7424c9f9e3a061471d4bfb81de2fea60cc4c91831327664e818d032a3a4264ecdf70316382264dcdbb031606346fe4c9199be0c0417f8ed8991b1c1c40f4bfb97f653ea645c5db2c49322660791da863f1cfc18f4525841e14924a9c51f181e1bc44a94c8787b2274263ccf8d1e1a06347144c7586021cfca1a4c73885a338a288c7190e4a144236bc05d09e61b5ca0440e9a3524a3c07443438ede0d0a112c2250d9131b61fb8118981f1b5436d851e8a231c846074003808e000a18fc301063d1436288850c85c30b8422c845d1cf531460758c5098bb52446444c5188d63042626c5c329e51526947905320d1151e2a485470111170e30185c2905720ac9414c49a78634e25d8cbb11d460b3c75a4c41836603a2602d22d18092efe2f785f1177d30d626495ab2a6530661ec84df0a3d30561fb805898230ffc25e4c0ba7da17543a345b781aa16da602c22b0cde2ad4654865098034e545c74bfd89ce113a5fdc23925b12fd60b0917697db0ffc2e949b18a5626c2467c5ef25ee41c44674bd9837e23625cec6fb136122b645686c48a7b14f41ad835917391836a6681d687831c1430683c0911314042858eea900b18341e18bfa861f2224a0a88050a160c3a361c7230d852f4eaea95b4979707dc8674baf8dee4bda228c4ab0cc61142510c2bb0cba2882415c2af2bb51b0e38c87251801078e36181e290373cbc71781851e2d1d067bd81188e3b38f47dd81951d951b8e6468c908d9f1b8c27946c98dee1d02317c36b128e0b2a03ac22106e601d2316c81b2b490cde37b871d057a18b48fb407586b2130c0b88075066d15763478665044e56c490e942b2b82094a0f1c6cd0d921b3c317855c839b3fcc0f181cd1055298e1ac8a629747401c8f64b35a0760f8a561cfad0a063ba2517c725145d2a763978a9c95830ecc63c85e70a3118b64508851114e1d8c261862c945f0afc1ac83750a6728bc29995d0905719c4415486990d2329224dcc872052126a2fcc2bb0bf12abe0b88335866a5482555caab11dd26dea8782fd136d2aae88c950e954721a4352430d83b20c3245cc6e50eb51cae39588b89543167c45c4a919f6e140c777462f8ed218ba547c4c32b49230637088c0862717bc1894a85ab4e228253ac5e7145929beac08619128210342384a658cee3252531d0030d0d282637b9343248127f6159868d0cca27f450492ed2abd295e6798d4494634ed469c4a1b9d7e3cbc0c18f16915b42fc456930a94130ad44fed0af27651ece3d98fba93f73cbc6af89d99d7e272e26f8fba883f035420f49b98d1a0d144dc95e50d7d26e631d86430d69269e3869232934b)) (q (ReplayFast.packedGroup 6 0x16942d38d0504ae4ebca6d829d072218549be82e5884a36da137c03f0b3207f43778d0527ae0e6417a403f8b321bbc13782e9007e0f6460f82e4807f09bc17485990c921bbc618834f0c7e1b843c5801b0dde00fca6d8c1f073209045f5403f824e006c31f85a50c6e169c35d803f0c2a33441c786df1b6d0ba62cc86ed0dc2147c137805d02c2006c00283b30c7e16942d385a929b618541728947053a10449e38a8707c90b963248637276200fa137c59903fb0e541cb803e83df113401f40b9803618fc31b80b883cb1bb4370851f188e0044002803b0b4e16a453f944718924e0c642879900b21f2c6a18d0b05ca349201fc01b0c7e169431b85a70d761854675401b83fa006c0f7858f007e0794370863f11a61e2c466856d024d07be0f78005076634ec01f804d03fa2a1c0f282e911a62324463847d1b9907be22781fd007e137c0f286ef0b4a07bc7fc826e889f006c01f805103ca18fc3248397226e0e2c6a988c284df285454641fd8db21b843ad81ef807e01bc010801b03ca0e54193938b118a04bc16a403f889e006c137816903fa03d4205808903de18dc37086490db200fc55f8758889f3784137801b0dc21b64227853710be1d6229bc26f0036162c22781690dc218fc31b86d90eb21aecb0881aa889f006c1cc87550c7e18dc35a81e5000a0ecc2d28cd115660c9c9c5889284df1b64370875b03fb006c1cc81ef0c9218dc45e41ef80360794370863f0f5e14fc0f7858f0f1609ba0f7c6e10db207f40f7875883fb1ebc00d875510be23046f084df119507be1ca801a837706ec10481fd1acd06ee6cd81fb1aed006e0f7853700361bbc0dd82f3048219248608954837714dc00d895503de49c4b17401b9bc2006c26f85370b5607bc377893d05f209042d393730c6e1b6400d82190eaa05ac0f2800507661b8432381bb26c6234422741bb8a6e16ac2d393730432006c3aa816b03ca1b8436c81bb01ee234601f896f130506ee00d87550b4e16ac9b9853702d61b8436c88d112ca06ec2d48a8707be079431f86370d6a169c4f48ddf1571260e2d389e911ad25962a8801a91a3006c29b81ef0dde24f417c82410db205ac370855511a124f600d87550c6e07bc29b92710db23fac0f2800507661bbc2d2838d244636b44498a6085ab36b467b82d51ac514de0f783a5064e07bc9c5853691831b8431f85a50c6e169c36c86bb11821d620f7c1ef1bc111369d7887283df006c26f86e10db2113449e81ef0dc21b642268759131a113400d893d0b12259420586490c6e10a42a9825313fa25b24b2c6e10db21d6400d85a50b4e580c10b88ca927b113437086d9127a1d624a4c00507661b8437686e70b4a1b641b58cb4927b24f44a48429000a0ecc3238637048a113c2b348d1837623424a4c54d003524f600d844d119618fc2d286370b4e0c1410b86bb2c0523460028d491ba6336c66383f1085a5262465c1e50e761b8437686ef0db2328c67b8d9d2c2631820d2c1a510e7192431b82528ea718fc37686d918860914aaf444d8b4e16a400d853f24f61d540d281e5000a0ecc2d28a2b13d2224c55842e98c7e079437085450f16112c226401b8036587a0fbc9d310e6323a00dc01b1bc1079e08386e10dda013c9b8894903ce146a00dc05d003607dc9d786e10c9218dc36c87570c62094a0fbd3bb004a0c9c8be401b80ba07dca0593af0036079412b87532572234a0fbc2e903ee017425bd3af04ad07de95c80050766191c31b82e9089e24f402e93af003607942d282eb1346297c53d8aa511a200446238d57038207da174c05d00364ae437086d90eae329c2f393af02c607942d285a7245a2ab455288d3154e1bf425b8aa90cea0ba44c1853685d3079436c86e10eae329c51386ed134614846428a92834b00141d986e10dda1b9c2d286d9042a0ba465a401bac3e069419581e50dc2169431b85a70db21d5c4b28631043a460c82c84b312d204ec00d8bcf190a232a3b0cd5b0009069636c86e1034a1d6a0fbc00500761e8c62b90e31a82345ca2c8cb0834b1d8449e857d064e4ebc39d80050076169c2d583d90022311c9b98a57034a350c6978bcb1a6106960f2873b000a00ec0d28c570fba212c6cf8d5d03ee35ca653c63f0c6e03bc6da4c4999f6588c0ff8d50988f329c67e4ac999fe311c6a149d380960114669493d800a0fc41f98dca8f5f1b8436c863f0eb607941c38a2b298e35643d78db683df18c43ac41e583de079429f863f22c627aa460c2172c051e8610b82f283df1b8436c875b127a587c02e8ce103dd1b5e00283f30dc21bb428f801113a6299c64241ef83de312402e81e50dc218fc36c91630eb60bac64389ea83df01740f286e10c7e191c37686e703de1e843a98c3100e6014caf18c8508f223044eb896d257107be37086d90eb607940f78ac91a6e1b5c02e93af03ca4ae432486ef069e00142d289ff1a3234a42d78b709a6f07bc02e81630fe64ae402e81e5240e34da36bc1ef0dda01740f28005076618fc31b89a305d61b5c9dd92b9227634de37686e10a3e169c2d49447190a2d52670c3272061274e002803b2476055467049bd8a0e2f8a3f9c44301e24ecc3f9493d937a020403680f5127a44ea4dec1e50dc21b64abd875a83cb15340f287610dc218fc2d286370b4e1b648b187570eb625940938631043a) (q (ReplayFast.packedGroup 6 0x94e37b92f711423f8c4538bf71852094ca5840498dee4bdc453885d1152219432a932b11de2844652950f009207e4245847684df1bdc97b88a11fc6229c52783050af213ac2648a3d266209ba262c4c70989169e37b92f7114e21743b186750bde26dc47745a58e3609ca2b9c20508ed150ea9c8b1e8a6f068458144b78af212dc9988d7a896f1bdc97b88a9107210cc38c88a11fc641b4453885d10ca418432a817304a62c3c99588ef14223294a8790b90916055c426447d95fe2c5c0f795c729820b5c2f3912d170911de0ab8c14889f2e5c226c57716b9112e16a8b98886b2ecc60e94b717b5104697b88f50dee2f6a1f2cb392b6a2be21cdd20d190d058e0028163234e1d2a1b1c0050ede236c8bb41db83b6173a199caf10e262d92182ca41147e15dc52742e996de2cfc5e98afe85cb2cc458e95a516a50b565b682978aee2d7a139c6752ad109be51b81a1148d095eafe8b9684a7573c0d08b2483fb0df48fc8361105602d20fbc67726ae41ac3918b0683df2bfc5cb8315162d079e59d847f169907965948375162506ee38c8742834b2cfc23f8b5083471b7445c419f828e068a0c7cd1d222d04ee30b8b34824f0d142ef403f857600fa07bd56b113502e62058cdc816b0d841cd40ad89f224ea053c3611039019612d80a6808b0114056405d82aa1ff201fc379174d006e1ad829680230cf445d40059bc2006c37086ed000a01cc008803f0b16578c9544011800a004402e403f800a2f3c00d8da500a6014402785a7007d017600d8da500a6014402786e10dda16942d395e31afe32144f189d713b627742f593e11779004600d80051b4a014c028804f0dc21bb42d395e30022162401fcc8515290046002859909be157c9d98362800b00fc00280111a8a02e4032805d000a004400d86370db23fac07b819f096e02d207bc63f0c6e04ea05cc03f072e00fc1c9806500ba004400d80b5a6fa07bc5bb406580ba00fc008801b0dc218fc32386ed0c6258d43c584030a36246201fd22d007d017626f8004807f0014008805d02c2452c0c78011007d01760c780050022006c31f86370d6e352426f8de51bb61604625400580ca18dc36c8feb000a0e5c02e406580ca017400283991531019602e80050482067c1cb80650c7e18dc35a80f680cb0014032801b0c7e1924373963b1a7900160028333000a192431b80b904a901960088566807f18dc31f86b900361b842d285a701690016916805d002202e40c7801b000a00ec370863f0dda1bbc31b86d90f1600fc35b81a5024e328c67b8de5198e36741fa80651896036c0c4814f0ae615c469589cf1af201243d390a70f721f44a18888d19b625d4689418f8172006c0fe95ff042e21ca05cc01100361b8431f85a50c6e169c0cf81fd0d7202d63c58cd1024e2e3c63d8de5176a15b42f58c7680bb06ec0f2818f1a72079c05c805d016a0c1412b418f8376079c158818e83df35242c08dda83cf006cb1d805c82771ad409d41e5802206ec916819f056204ea0ddc0110c7e1bb431b86d9037607940f386b7188634120f3c01b0b4a169c30a96370c3907960f2801103761d4cafb803e83cb48b400d8011037657fc10b8873033f00440cf41bb8c7e18dc35d813b803611dc6e985831a9103de6f2801b000a0ecc37785a50b4e224c17c82d517c902d607b840b02f900fe00d863f0c6e1adc9cd401182760ac401f81e5016a04ec31885890b1a1b8437785a70b5600449be839f04e606ec0f3937f28fa30640ac899913dd079e318801b14ce4dc40fb8c850dae2fbc6ec4011807e02d409d80f70c6216242c6800500764ebc0b182192afa27bc1ff8d6328fa07dc9b88011190a35246ed8de5040628a20f2c0b5007e04ec31885890b1a15f411f839315924df40f283d907120d7c0ac863f0dc21e2c00d937128fa127c15182e483cb18c400d80050076169c008937f14ce188c0fb8c85220e31a4a96925c827700fc2c6801b016a07bc6cc83a5003600fc2c680b503de368c12985890c6e416409d87610c7e1adc6cc857d23aa079c0f24253816a00fc31b81ef003618fc35b84b12a5216343cb885b1a9507be2c4858d03de094c22683a484a7006c2d385a50c2a16242c681ef089a4df400d86e10c92169431b825306d60d844a482fb07b230640418a67206a321454d41ef8c9218dc0f78251275e0e920f7d3bb004a006c2d385a50c2a1b84a06937d171e0dac1ec8c1914ce2df46118b5c816b00fc2c4805c807f00fc26f80b50c7e00fc2c5801b0c6e07bcb1d86b504de34e49cd426f803658ec2c5863f0c6e1ad40c7c01b031e4e6a0f7c0b50c7e00fc2c58637258657dc0f740b5807e137c01f863704de18fc00d86ef016a0904b1d82f90d6a2fac01f826f016a090437782f900362e9205ac03f04de162c370863f0f1618dc96183a502d6006c2d385a50c2a3344093864904a208541f2898f016a50ac54382e8816b006c2d385a50c7e18dc961861519a21b843c581270c8e02d4a0e85432bca57821f2c01b0c921bbc1a78a31086909be122826e85d314ecaf0426f807e07f4668863f0c6e4b0c370878b024e14ec22595e083fb006c31f85a50c6e169c35d861483df006c2d285a70c2a4e6a01fc03f0b3209bc0fe82e9021247440f783911b550ba62cc803f04de19240fe86ef069e1b8431f878b0036) (ReplayFast.packedGroup 6 0xdfc61391610932454c84884a323662e3c056cb89096e2b84594859f10ae08846e288768143550c43e4065823a2db408e8a41015a1664032811d16de09bc2a186f70e32028425584a304a62d0c3418b3315e219741ad916906e24012137c4b302ea2daa050c4c90956128c0bd80a107ea462c8188caa814302840bd425386be255c1fa40a18ede41e40c780a10d5a16a43588343068e0e7a056c59900ca047425180ad09462792056cc5f015a3152032c55f094a1664137860f09f604743a3825316d211ec5a18b6b16122ccc3aa87450dee22a43c48839107621940328ad684a704745b4874709f609bc307811d16d62c24599847d002a094a3a3c59904de183c08e87eb16d211ec3a2cb6b166628445b344fb84de04742cc847b187631fc27d860f190113ee32e86f71422457463e88a90fd620e44328c552906247c560951e84df157c13744a5823a2902137c26f023a27942cc811d04de1294361876308f62dac5998b6916a61bdc32e86770c9222a445388a110ca21747f186a920da0a3c1b883a306224ce4363874516122bc428184fb1a221eaa252c599094a127c137811d018e1d7c2f3847b25de2ccc5b4872f0cba156c503887f06e21e6c984839e8dbf0e1c3bc433f871a0e4c1a4426f823a2dba0c7c33f074905d619c9117043a063a08ec11d0b3205d424c93fa82eb04742cc830502ea09bc307c7070a221d1c88b860f13e10a5e0d1922282eb128c9fd411d8b3205d424c811d04871b7c5cc417584860a5c08e859902ea21cc288848090e705d4629485b82e22caa0bac49f094a112c4d68480800b00140ba46ab800a1aaa429c0051add21360028be0868700141a1450d800a1432415c00517f520760028bf48ffb00148bb4751800a1d423a5c0050e951ebe00288848eeb00146c24761800a523a3a9c00529f51c8e00292e68e17001453645bb800a16ea11dc00504751bce002890e846f001411b409b800a026a376c0051269071e00281c68dcf0014aee46d3800a521a365c00510a5195e00290808ca30014a42463f800a486a317c005298518ae00294968c47001446d4467800a119a138c00504e1185e00292968b5300149af455d800a48c229bc00525c9146600292e28227001408944d5800a4b62218c00509a910460029022821b001408643e5800a194219ac0050de50a5e08e859904861b7c23d849f0946129414b844b09921fac3768b3d17222e5458a86d315fa195cae3931f0ab50a5e4d6829684872e6408ec55f023907963ba915911422e8c5d4411d823a0f940f282430af236c2121c1e507ca04742cc8a0b165a2cfc5cb8b5106b2197420b86f70eea078c450868710a2401c572833506e20a741d083a306d615746b28243097107961f2811d0b3211ec25184310a32132499884c91a3e079432a8411116e21942ad85e700b6348228cc44f0aee18fa218c4a30afa16ac27c84c926621c8a1f2c43107ca14464e88339240e318a218c11d0b32127c25280c7135a4bbc38b872f0a2210c46a786e7163a2c1c3158aee8a23166424f84a5135a031c08e8a0b0b5210c6317836b03fb03dc245411d8b3211ec08e81fd07ca10c423e8511096614642bc8b4d160a1bdc3c48ad306fa193c8b390048a3315e459745118af22d345768b4b0e321bdc1ad86770526550414783711c0d11f62cc86cb06be540ca499079077a481ca3d851c87eb001425884b307ea236a218c3e508f62cfc5cb865d082e1bdc2888aff06b656d445488a71072200c42e842f08620ecc05280a7162e2e4c15d847c8a23001426484f90afa1b2c46d8723096612c41fac61706460c944b441fd83fa0f946438c6306710f964f0947885b32d2c101c57516b507f619386230ebd04762cc847b0afa127c25184a503fa13e42649331135a1bb43a9851108222ce41f2891b122e2c446af8b8f15f2197420b88a9114e1bdc1ad82bb1072200c42e874305b20b5c21784310e8a0fd4101811d01520162208c51908222bac59b8b3b114e1bec29b870a8a3319543aa88a910722194217855b0766179c28c8b7c8eab457497986f715f51d4e2cc849f094a07f44d684c9266213e4251857d0e472cfc4938b9717261bbe0248b8c8ddb0014252849f11b6185c363c323064a27ba30bc35f0c620e94986812d0d8d07f62cc847b0dda185c5988b6116ba2c1c37b878903fa2b5230bc4c30aee2cfc5cb865d082e1bdc3b98997115205bc41c8431014a06240c6818706be185a376c4a50946127c23d80c70ebe4bbc2f386230e2e1cbc3738b6116b62bbc33b835b19291b9e2618577167e2bfc58b8b8d0cba2a82311c62306be0b2c096895a8dc32c1415d8aec8daf1b5c5a546df8af22d3a36cc66326a509be5248a41149a09bc52546d796922d345a085a716091ad65a98b0916ce2da42d38b6a8c934bdc8ae8b38896f2cec5948b6b151e2d720f2cd1f1ad641b40f28d23096e150a323c5ab089a18fc2bb85428c7f2c7400a8b06889b11345b541fd86c207f484d41a5834a2e4a31bc73f19d118c61af88e28c470d7c312461d947e15dc520461797322cfc57f81ef14422c5a2efc36b2b2116ae5b08b99172e2dbc59f84c30dee282c4cb45a996c22e645b784c305d1131e6298b98891704b40b6447796120de456b42538dee4bdc4548865107620e45fb8c2904a630843c480651755)))) (q (q (ReplayFast.packedGroup 6 0x2c2458986f7159a08844198a3685ef09ac1c8834105622c4417b8b0a86831cb420c82cf071a0e241c0839106820d5c8508b1086af15f4396800d21220d5a1a0c57d0e5a1064167826b071a0e241c0839122a60ac4588834106ad0db6412836c8a8f2c144678b0e86af0a3c905875b0ebe1bd42f385c9161645141ab90730cf62e6a20cc4190712151c58a4419883210a458a4419871210649888b14894b454c252441988324004603441996220e041c482cf0832194c2c244198832161658a900d161910665898b11159a17c42ce8769051e088433d86a7110221fc42e88750c3e2c1c8a98b0508322c22167c37f059e2c022a3d4bb0efd1296006854285ef150c2a2800c859f161c25282f704d60e341c4838106fe0e4415782ab059e25142a142cf85560abc214872d0b52151c8a9875b0ebe172437a87050bce164c6198c2b17ae30bc2c29145059e43622c9c5e7051e164a2d4c4290e5a0a3c593800d0eb61d7c37a85e70b272cac567867b20e5161e25282f70e5a09ac1c6837f0e2a482c3ac821b055e151c0068b26894b226417bc2b1094a0e041bf82f68a8701942ca44ff8caa13fa17bcb290a862c9a106c20d05ed150e1478acf0caa01ec27fc8692ad913f6123882a894b0dfc03d838106fe2b3c1bf8b2907120dfc1b88b2b201a2c8c38782b115d22c9c18a82bb217509ae1bf88f7071a0e241c0839104d623ccaf384fd094a0d6445f44a589fe12944d3895089ff269c51144a58442077c34084a50fee21b44928921201a531448844fd885224941ac8a3306b20d5c396822109fa1ca40ef8681094a1fdc43685cf0bce1d6438a88ea89fb579c46b426b87020a3c47988e72bce09ac48a44fb821a27da1b4d0dd0e450d0e1b48783068512de6c5888c813f426c8bd829d06fa027caeb44a5873e0e941b8911e88b7013c890444f8a1213f477c444d9fa213fc77a4441a34a221a1d1c00d24150c4e33a83128743193c85184650cad0d1e0328592819b46fc1a380cc86671cc438384c906690bde947899e8337066c7bc42e982c2056c64441cb85d2072c5e385f117910ba65e18bbf17810b6606b845b079d0ad637b93448513019429d801a844b2daca598b9683df18f414441e58d1a11d200dc1e5003601940f4854f0abe136c26f854b03de46cc1bf800d0d6a07dea1282d883df149c0f78305094a07dc1b083bd1b2a0e820fbc37103ee22cc3cd92f725e6470437b844f066507be5b78b61172e2c5c59f84c30dee45744cb88a702de2174a818b9d15fd079600d806503d2157c0f287710f0e191a0f2c7710b5646cc00691610d6a0cdc59c8b8f164e2b7c4a78a0f0cba110200dc06503ca4d742c481e90a9e157c269854b056a1afc17b801b2a061b0c2f38527250e0e8c1b8844d0dee089200dd35d162e293c59f8b6116de540c32e84c3250e0ba457f81ef05761cac00d8d3485ef063c943835f0c4624a439c41e580ca16240f4854f0abe152c17b952f14fa11f45cb8a4f167e2cb437b83590cba21540f242f78d7e0ad43c3952f070a0e8c2ef9286813b0314014809d05ed12b62bb8aee89532e4c252cb5b0aee2da21bbc37714b2284c53b437793aa29a41bb8a5088fb1abc4e28b2c83d31534032412789a207a40934435aa5e18bc232914e87eb167c319407d87b646dc87784710c7601f4208436da1de0ffca3d911b099d0ab62f38b47055a2df21a3c09d07c90d0e1b494cd0cde08ac928930f125e01fc1098bac80cb158403242e588522a7a129ccdf143501960328599015a094c17284ab09464c6c8d99161149a291c51c8a3f147a28ec51b8a330ec6167c33f82210cba1054812842a85cb094c056806522c246cc1728337949a291c51b8a4914962a2451942e5a416293451b8a49147228cc3df8a3484a70184032411d91122b0a056c0ad023a019412982e526362db45a7857516bd0b968b091b300c22db45c88ae316562e2c5ca885b2aea2c520f1c4c92a6502b608e859900ca458412980ad263642349ae84ab06e20b9437b8347066e0d0c20c8b31163a2b541ac817103c61a1a1a3cb4316662c7c5318ad686870b9437b8575066f2cbc58d8ad30cba495a172cb4d16d609be2ba8b5c815b157c8b091b304de4d0403080ac84df252c1bf80ad0e6a43bc84a83ff226102b635a86d7083202b437b8649114221442ba82e5163a2b5459886cd0d0d02b63b18b8f0caa02b2129c11d0b3201948d9920b242622648b1837f0c6a19140bd8253095a12a422180c7130e1d7c38286192282294a129c89924261cb43b6894b06da262c42987f30dbd04762cc8065284a454c84891b322c20dfc08e8b6d0946216c5ca825318d62edc6128c6f2aea300a129c85b0932130c12988190f3e53f459e425390b6128c2c38b91162a2b8caba8b2a823b01942cc91532122128c8d986b500ca1664a12837f184e45841b891532122126425191b308f60474129826f066e353c58c8b03166e2b1c568426f984e094c137833714222d62137c6f709860cdc5088cf5132d094e5c78655086a195420b80ac823b01942cc942506fe05ec8b0837122a6126425191b308f61b1c08e86f70c9222a441c886504a62cc459c8b030b4e2cda129c6f70cba3fc412980a51b8a1a9431b8c9e823b166424c80652122047459d425395be495c593411d882e19742cc8065284a) (ReplayFast.packedGroup 6 0x6647588d55074e524c01e8f82817f3e1c0cc8341240e399c6aa83a729263e0c2c0815507ee14c44259376811f06cca25408d801e2894817868d05ed00e6007815b0072452c7c1403982b6003c0d592071d62023c1ca8f73029e0404784847b006e003c04080e701da10e4733808d1c4a00e493e8a43147a109c2168489090a3df4524804510de1a3455e85bd0755023e0279207011e056c758819910e23dcc7ba81011e1204f401680251a4e0b440c58a34811f3dd40808f0902b604f4088834b1ef20cc49038eb1031628e201dc24f156a32a4458400f801e3e1a004c2090011003e0078edf0afa00ec7c2858b0b12137c7948f831d6203840a680bf021e0d04733808f0a263e041f582d90fbd043e01d8f850a7628fc05fc03b1f0a003c76f815f09f20502047cf29001e3b7c0af808f246a3c22047c14d0306067201dc00f1dbe013c2938065007613e4007924f1dbd00ee0078edf009e149c032815b21ea00ec0078edf009e149c032858d240e3c242be8f8307ee3ac407f90f28077003c76f804f0a4e01942c68f8307ee15f46c7803b0a32399c1e6845d17a23c2404780bf0f72212c157853102ae3dca01dc00f1dbe013c2938065007600e4080c10f23a500ee00792071dbd003e0078f8700763e0c2c48f850a06019422d8904807700ec7c283f70202399c0078f870afa01940298f810a0e407c111403b8076137c7c34101809a040401d41c1a87a139c7be4101801e3e1c26f806480773ac407e800f1e5203842be803b0306402201dc00f1e1203f479480e10afa40240078f29032230dc7ba400f8afa0fe47c1800f1e1204047c3858b1f0a140c1fb8222801f3e1c0078f7d07f23e0c2be858b09ce3e14758850307ee2032007c4191d6205141fc8f83071a15f46c7843f001e14647128c4f1f0e162c1678f84801f0fe47c184191d62051421f838d07e200ec023857d079a1244a788841107e07d43e2882915160eec1da82cd0b5a07040078f432596075c712802b248d10fe22b947308731174733441987f23e0c1c683f10afa0db473383cd08ba20f21c6c427085a0e321fcc58d1f0d0e36ab18e2486db042485843578fb61f0c94a43419b1e481c28c83a6828f051c0a68edf240e3ac219dc5191ccd0c1e7c18f0929263e1a17bcd8f01e210fc3734005a77639644b6866500090abe157816701da481c1c781ab1dbe28642be8f091f0e16342c584e71f061d047c242af9d620bdc1578f0885ef024c1c7839502f205ec08a91c6859f140c67142af83160e547ba421d843a2502114c3f3023108663c589e683fb19ec2f78aa32ad90796349907f07ca41f411441298352069c04440f78a8a1cc409490fb0db62f343af80f70d7a12c425980c681ef07942a281290ebe086439890fb0db62f34195806512d203da0f2c54503c905b65928171148d04a64c88731025224cc97789ed09921c1c398854502c643da094c97d095604a43a4859912b205b4094873103f904a615784ab0b3204a415781e588b62562094c4ab059e05b40948439126614640f289e6859f12ac2c882af825225f430986110aae1d3c2a2816d0ac60abca288d9112ce4e3c00d84c6855f05b42a281fda15e279a094c12903fa2564094816d215e116c4f341fd895616620b6c72d0d161e340178796825325f425586d90a8a1d24850849b13cd03de3af83990b3501061838493280500be02091b3070204a482782f704d60e341c4837f07220a3c15882af134e00bc0b6833b03fa261c1678781068212345ba8dc501ed0d066b0881b066d0cee36a878b0ce61c4438391b303fa03dc167848d1ac213a41de8336805f0aac15782b1008246cc09482f704d60e341bf8391051e445c1ab909f0ce600bc38880f706da150466040f796ea2bcc6628b76805f132439a876d005e1b2c1ef85d5010a20c49038d0e808346cc094876d00821cd42ae82c5055e0aac07b81bd827a343a07bc7150a8204b461a4041856246cc80c812905ee09ac1c6838907020dfc1c880f7008205b62a1854f0a96251a020d04f051e0abc4d381bd008205b40fe82cf096a3044202926b152e02cc20e817b28d90b3e8d983410c162dd456c8b7309fe2de20fed1b3001a580467883e1169505b68d989470a2e0f8c24583e1001a2d2a020c7150e5a3fdc8cb8041241504a617b82cf04d60e341c48381051e106419d82b102da5274094416da2a600340b28adf2366417c5c386e519320bd46af412984d60e442a1838906760e04158838d0d2e454c1bf83910eda07f432883f902da04a43b08585094a29221fcc0850d2e481c498956b09e6409c8148cb72bda26aa0fec381071a0e2419d82b1134e0e448a981fd010a0dfc338866b07f212949038143126227d4279433b8562454c0a082f7059e0e041b8833b094b454c006839104d612941c0838d05ee10641c4837f0b0e2d4c5b18b6b1d9e14ac8008f9b1f6e0c0c46e820d1ed9161e2c3905e8b0b16146c94587a2a60e4413584a507020e3416782f708321ccc2c38b5d0ad22dda2c3c58702e2400419b45878b0e55d456c856915a9161e5ac856916e50cee1478adf0442417c3998b870d02077c83287f516d229247f7833a8b0b13f40c344198e5a3fdc8cb894686db454c39a86910d160db430543578a76150a1a0cb8f16ee003430542f7859e0e041b8841905ee)) (q (ReplayFast.packedGroup 6 0x13403882a7070208ba099c37d07224d8455a8ca908e9048e95791db09de146c38885a0822b1ca44da4103822a379c0bb403196d22dac2f88b6480031fac915840f20fe084439b86932a5613242d1815f0112000423880c3111d000626485a302be48ac29f87370d2654ac207907f04220224253849d000248a4974889f0e22108421183350a6e040c01882c70bc9043e37486db245641fc34995171356106c334847907ca09fc0f2410591be1dda081c71512be0cd2074c04d00a60d14af684be819f0d6446f92fa817f33c49598756811b147460784c92b5e46aa045c081010a021c0de4045840a08243534041a366454c61a403d8082290c8008b79008a2c841ac803d15b222b4585403da0022de4046836b1e0e2dc437e803d0eda0e04045403da0022de40468f0716e21bf4521804516420d6401e8040811b290c8008b79008a2c841ac804115e61bfc046838100790236579900116f21bfc521804516420d640208b0b007a405447490c316ee07648ce8b7281170a741138a4320022de40228b2106b2010401e81ed0d32146412740458ede0d840228ad906fa47e414e81ed26d6146405a805da3ca204a022c04120022de402e8b7b1616290c84388b30f3623d48e0804480bb2c2c1b0900116f201041bf83832426430c56c8b7715122dca022caf306ca2dc2020cb7500822dec345908b0f1601045bd8b7516421ccc5b9868b0cca0ac435b85e7161645844ff957315b101065ba80410f0e0114a9f8665121a0acc25089ac808b1e1c4f5404196ea2ddc02083d5164101065bb8a4300ba0d9457986fb137e2de41ad8777115222848308fe3008a010202ecb71161601744df8b7880bb01743ce8ad880bb290c045835b00b9022e5bb86f9226a229c40191f915e60c5415d8bd905ad01768fc8af28083010456c40458cbe195c347823106fa193c1538465050e4cbc1ae81d90bce225c5b94041a10e2c2a01ecb0b00f252a45bd403982b6481c09e82c505e9004e36a87ce801f004c79480391dbe00f47c2814b008e003c0208eb102c229e4048914b1c4a033c0738f83006a399c1fb80451eea0e541c58f731ef21f8402e91d1025e3c2401680fb132604cc63a8457158a1f447c494a51246172a02ec2cd05de1e92022c0131e52003c0208eb10122039c733816122963e0c0678a791c4a00e476f803d1f0a052c1a98045031a3e1c78484e71efa0e342bf850308ba338a022c00f00263ca40208eb114f2389404880e71cce022c01e8f8502c2452c7c183f7006a00e476f814b1486093c0228f87011a0bb47b98923041206cc7c4805d0f6e438c0e0408d80263ca40078161229629e48f28ca900d62f12020c0131e52003c01e8f8500723b7c0468f75017e38940ca8a43049e03a41688f732af640841c780cf01ce399c04580411eae06cc29240e9823628d431386250a56292a05fc08d1eea00dc0098f29001e479401e8f8500723b7c0238d8f01da327428c8f73073a0b4405f83031eae310407481eb1f121d7c1be83810cc22a7c1e6818b060d03a60098f29001e32747b980391dbe02347ba80bf06063d5c168839d01da046c08180e905e209f451a941f03163c22081c0131e52003c64e8f7300723b7c01e808d1eea02fc1818f57073a363c2dc928f20a617641be838104fa1d6c54f818b1f0e3c2426a9562817f03f409981230f9902360098f2900723b7c07e839507163dcc7bc87e110461f4c40787e71e8609240098f29072a0e2c01c87e11dbe03f47b98f7910461f4c40787e71e8638940468f83020602fc733410380263ca401c8edf01fa3dcc7bc88230fa21eec04580d1008223947ab825b251d02fe0098f29001e0e5401c838b0fc2423c01e8f851dbe363c04d846b0a3a140c583408d80263ca41ca803907161f847b98edf01fa3de441187d3101e1f9c7a187d10f761f343e18821007a3e1463a8f89006e052c02383f701ba429c49181b300ba399c9428f0926c2096c1bd832f02f5017604593c911ca3e0412d8c8a807b004c79480391dbe003c0b48f87007a3dcc8a581ab1f06039c0768e671c4a137c75880fd00ba06547ba838b1ef2208c3e887bb08ba50c202ec0131e5200f401c8edf00ba0e2c3f093ce80bb004c79480391dbe05a4007908f187e06ac0768e2501ce399c8a58f83007a3dcc7ba824f05a21fbc4bb8c971eae2024524403d801e004c7948f8709be3ac40b480391dbe06ac8478c9d20420e3c1ca80cf01ce38947ba8e67032a022c1278c3f00820c9c2148f570a922242009c03d1e12004c7c2805d25423b7a02ec0131f0a3e1c26f8eb1011a389406c805d06ae3162046cf8700ba00f4784800f29263e0c2c18a4280bb00f478480131f0a003c6c78f8709be3ac41d38191292614647ba8f831cce11742c18b4519422dd40058d4713d500f66c7805d01b2034c01e405d9f0e004c7c284df19da3ac201ec33b1c49004e0cc801309f2140c76f9371007a35541d38a1d031e36ca01ec581001e290a009c5810a4e051c0078b5500263e0428e83ed017e017429880e101b2034c4238f831c4a399c416808d24f23df422b85388027160400783c91486003c2c08b550a4e051c6c68d891f0e02fc76f803d13a22ddc26c84e70a3e3df438b87350e6e0fcc5bd8b730a62088c42480130206041441383b92ab21be43d6403d9f0e) (q (ReplayFast.packedGroup 6 0x3ecc22c83eb0202012c28a84f91b5e412c90381111d7e00dc03c8391001e038c2188fab0a7220dc1c78f8f020e053c03440799f623ecc22c8fa926820d2c03c80ab04ea11c2055c0ab16a20dd458d427581ce3032100c3dd1f61041e7c781fb040a082410082131ec23dd47de8f4b020e3eaa123c1011e2d084e7c7820104263d2a11cc2011f1d06be2c4806481cb03946d782410472091c7a58467239e287c12d82a104ea3ef44c285ed1ec23eac7d881af294e49fc969433d9ce250ac33884370472119c13891ce84ff03840698fbb1f664ef473842139f1e36bc0fd820504123d847ba82131f7909de19e8bde846f50c473842139fce16ec162812b05e907961f683f31f620ea47d54107820e08dc1cc8f8e820f07947db80f3042605840838109251205dc7778f17267a3ec47d982750a0e2f8c738423783ca3edc0ab831107e6009401681b304ee084c6d7827f03ae090411b85ad1c5e0e9c7d983ab084e1acc1d6c58d1f750eae1dd88290f6254f42328e70874f38bc75f85b91b5e10b41d38f170bb2185a1d3c5c125090e361918a5d05e50e0e206849d00dd0dee39a909486af1aaca3541238992048a0dcc3a908d210f4a2585db03720eb41f241478436051a1a3c21119f213c21a2d18907490d0e838891e86830c9c2a692ef153a157c312875f261a004c0969581042e051a0f6c37d23f21dbc1b081ec8677194c3f84337899202341ec8122861f163403243078d36027e1b0809e85ef000499842a988361bca13dc4ad15e107be0e3827b18e1071e2b6803c8287071c25380c3055240fc0f7410fa6e247ac0a18141126213c4277802d010a477203ec6910eda1cdc1ed8001111e43bc087807c85df14f451942e587b2425214fc69b053d0b7e5018afa85b3006c2cd400187b6000216bc2df149a0b5c4508fe30082293c51b82d9210e28ca16cc2df149a28dc0208a4f05ae22847f182e514720dd49ab8a490cca2a7c15082d901ee28fc82c959a85cb1dbc16f8a4d05ae22847f18041149e0d8451b908714660df48fc81ed853a07b428c803a85bf0b64020834305c90b5e16b82d9807a0104527856d14810b5e02082d71492290416c8a3b2ace4fea16cc041149e45742bc86fd0dee28f45228981149508be2a6872f0da208bc97742d78082293c16b854d056606a40ba861c85af2ebc52541038e62040c19c4163805e1aea081c4c90e0e445c0b1866680830b5c51f9153147a0104081803c80834c6c52491530e6a13248d98a472002293484a853b240e54cc60580410792292c38a85a5146a21ac3cd92f285af46cc523859f200229343b1872705b2292444c908d14960dc437b8a3722c20b5c51981df0d022904261830e85b346cc8b084950d3e4004848833685af28dc15d82bf146a472c51c41038ad6290200fc01f0205073600f81cc8253007c09442cf803e0d1a159c01f0a850a2600f82888037007c00d40ad803e02b2032c01f00c907a600f81e8855f007c53542a7803e3132151c01f0b850a4e00f89528523007c30440b3803e02ca13fc01f1a4d09f600f8cd884e7007c385426b803e27ba12cc01f12b1094e00f8d1a845f007c4bf4211803e51420f2c01f10bd078600f8aba838f007c4b841c1803e16fa0dec01f12d506c600f8968833b007c4b1417d803e05f20c3c01f27ed060e00f825882ef007c4ad4155803e255a0a3c01f215503a600f82a2818f007c4a64089803e251a039c01f083901c600f84ca80df007c044406d803e031a029c02f211901360268051a0022c52026c76311da23c434b91b3161e01148b18b12808b1bdc32a8773114e2174454886520c2167c33a85ef11de4cac38d8ca52a1e008c02286a502ae104ca5688770fda09740d881e0804719d42f7827326761a92010c5e700b6072a00fc02111fa007c0a34021868a007e0108023009a12fc336801f0e1a116c48e800b0aca1e12026d3190041007e037807100da01cc00f892d120a15dc484402180de01c40368073003e24b401089090aee0554482401f803e4d0400f942503050086011891d004601b403984bd0042014c00f847b117e01bc028804d00e2249449688f70caa19dc1ac82910526418c4734053804603a2010c361004601b403984bd033a22fc027801f00de014c010804d025e52548da404f84a61eca00fc973030e008c029801f009a01cc0bb87bd0ba60e3c20d8391071611e402793bb1569013e028804d009e107a0bbc18700a6013c2c7858d0a3a05da0c3c1c100de00840c3812f11d606f447b836f117e0d54011891d06e201bc036807100e6249437f8655296e239c1c0892d28de23ca0c3c8bf06d6364c45f836b003e4eec0c341c180de00840e09503025d07061b081bd917e1de46c98443276505de0bb8904833b01bc03681aa831f071c17a402392e6008a0a3c053009a0f82035c7390c45008e035806f00da01c4039892d11e6008c45f818f11ce421c459879b23ee470447581472a06205449041479222181c475406ba6ba22fc0358053009a448c846837111321a2c01188fd124223dc0a3826b0dee239c3cb8a6311f501aeaf5845b120a00f42b489088047249416f801f004601c4917932506de0ac49f39439277601aa0c8c44f0899063e11382a10d1e44da0c1c8fd121215d4482417780a6013c3ec41558a76116a0a3c68b2bce) (ReplayFast.packedGroup 6 0x39c0b08283249a03140138025025e019c37282c120be0e12033c38b2b75018e7d7818d1c65017e661818d1b51012e7e180a3089238f40c6804b00be0b341759207072e25e202fc18d0096058407383d9025e3bec01280fb072a03147ce825b06020524506879480b338dc0c68fb4806f00dc701404f881e27e201bc18d1dd9006642d8b6c800b001400481af1e5d002600280191ce203547ba80d11c5e01640048eef00963afc5488241073244ac25b40199b5e14640028e2f01b63dd406e8fb300b23edc02580091dde3afc6d78a91075a0e647c7805f028a423c3d7809b08ca0e4462885d308da3ea4a12851d0da60c7c5b08b5b0cda00645328b5e800b01647db80671a0e00dc73880670afa01647db80091dde012c75f80fd028a00140278fb11522160403b8f2f1f761f343e887d501ea339c3e1884f096e38bc03c85350b960c6cabd8f8e809f00dc73880591f6e0024777804b1d7e0fb44224005806e39c402c8fb700123bbc0258ebf08ae013c0028fb10a0e1df2002c457006e39c4033857d00b23edc0048eef00963afc07e8daf07fe2a4403b8fbb0fa21eeca1880051c5d013e03380591f6e012c75f80091dde14a40278c3c806f019c2be80591f6e36bc2bf8fb3006e0f9c1f682a1013500de02c8fb700ce15fc7d980eb0b023cbc0048a911dde012c75f80fd028a00dc023808f08ae11ac7d880ab0a723eac0348062815701640048a911f6e3bbc0258ebf01fa20dc3ea8076811f012c75f80091dde51cc93c8f171b7a30f2034c40500d101e60048eef00963afc07e8145009e0482034c1f50426059c037406780b2002454882d700b23edc0048eef00963afc07e804f0445018e3cc87cb00ed013e02c8fb700123bbc0258ebf01fa05141fb83f307f60fb40f28fb31f563ef47d8804f055e3e3c03181370f9a1f0c033912b1515019ea038c5b08761c72031c0091dde36bc18181b91ec101660048eef00963afc07e80590afa018c79780692012019c0478fb080cf0164031804b009e3ecc0e2807900ce3cbc034857d00123bbc75f80fd028a11642858b9f026a39c43e8942b10865172047c04b00c6071403c8401011e0904077817d04723d2a047c079001e07e410381ff1ec23ef40478f4a80f301640318f2f00d215f40048eef00963afc0a28037008e02ac0278fb300f21e9c3ee819e815701640318f2f00d215f40048eef00963afc0a28037008e315c03c80e51f6501e602c80631e5e01a42be80091dde012c75f80fd07e23eac80480630096136c3d9406380f2016602c8fb300c63cbc2c1803c80c709d402c8fb31ce2117401e85831e5e3eec0b48c091c5e50c43db84db21c64ffc7d5405980b2304c797405980b23c5c2058daf1f76001471780d900123bbc0258ebf01fa051409080630f82109c3da80ab2b6e159a06ccf1700963afc6d78107196502ae2058c45096a0f4c7178457046d016602580591826013a02ccfbb00b203d408f40599f76290ca498e2f00123bbc0258ebf01fa051402c80ab1f6215a42b781210f821ed4a188e7108d62a02055cf2f00123bbc02584551d7d016679780091dde012c75f80fd0a16111c9c2404b809601647d9816101a63eea02cc9cb1f6e15fc7db83f700123bbc02c8fbb09be0024548804b02c203640d580e71ce2139c7d58a791c5e002477784df1f6e052c05540d980123bbc02584df1f6e052c2738fab06da157c5488e712ac602ac71740d38b1a452a055c0d10afe1174639405982323c5a025cf2f009616047dd84df1f6d012e4e582b30079002602593710156002402c80d3009e166401e40d3815601641598009148502ae004804b00b23cbc055937127fa3afc0ae8f16801301647978fbb0b023edc2c18fb30816012c2be815f09be3afc0a684db19e630b438381af1b5e4ff409f87231e2e00b4089874d2592503c7de8f8f0f8e00247d8406981c201a47d940ab809601649fe89fa8097062402c8f2f01560164797812500b23cbc0258fb30b06038410085131f6213e40a88daf05ae034c73883cf0fbd034e90385190779012e02c8f2f1b5e081402580df01b2034c7ba833d1c5d081602c8f2f024b05344ec404b8402144c7d8804b0a1e145427c815100b236bc7dd84df09b6137475f804f1f5633cc19a8539105e20b43e188270f3204943f281f5258e0b342d692931e9508062898fb107d23eac26d8fba835f036413f8e2e8313062402c853b0b31062602c81ae81cb16247dd406981be036406980691eea38bc738849901c905460a88059031206be0d78fba831301640a884571f66166422c820082a3481c02c8f2f007a160c7d980d7809e0b5a055cfb70b0200f2034cdaf01be03640698f751c5e39c4a1591cf086e11141384059a40e02ac7d980691f6e15fc01e80ab1f66035c738845d00d201642c840d785ae3afc6d78519074d01660348fb71d7e054401b80ab1f6615fc92784f91b5e015c73880d7031238bc02c8205073213f47c78635182a338c10481fb084e3ef47b0862b288108167d48fb71d7e05441fb857f001e099c4ce87b9109614c202cc0691f6e3afc0a8803701563ecc1fb857f249e13e41c783911f1e003c102805883130b5c75f8189048d0e9e6de8246854311ac7d84107800a36f2055c3ad02b6452a034c06900f3162c7dd406982b6452c8f585131f62))))) (q (q (q (ReplayFast.packedGroup 6 0x319c83c858f027e109c856942d053504feab1871c827b42b4a7b821882730dbc0024137966215dc599413584b20b3c25984b100d904962a685988243456c1e2866922d6114c20692b682330dd415f87250a65044e0d381a900120a4435e40cb81961a342084111864e0ac41b583a50166060412c889904b60e1431882c102c20d3c8a5863c820f0ac41af82ca81fb1b744d240df810e037a07dc6fb140903be0b482e881c31ca40ed40dd8ede3012068c68b122503162c4830e81670e74004839e80f31dd468140338bba29ba00ac5510aa601ba004c015072e0e448f1817b002a0e44140839700120e4400a923f006603cc0d5809100f20ac484790c3245e1e449a09425027220941f180fa80f30e5c1c8801507320bd4372878e802b01e41cb8009006603cc1c88091018a005414e80dd02f602ca00ac0c501e600cc0488397001200541cc839111c60a7407080d118360d6c5ea40e19f263b041688ae681a327241ad8b14818b0e5c4d34079802a29c400a80331381005600a81610066487a03bcd87199500561cb83990722031400a936b003a332c14e831c803b04040704015853a031400e8033072e03cc1cc8391002a403421481ab181a056c91787150562545c07780d115f6365c6484015818a0e641c88f93072e0014062801d072e0e641c88015020e0b445744015803a0b4403b80c507220afc07e8113002a0764947831d1e9a00ac0d691d31de604443e387e903850056168814f1ece01e40fd81011e321ffc3e4880f0642005457f4113a186405c7b381df15ed0446168828f0ffe1fbc8668359102e0ac46568bf081fb03141cb83990722041a03bc0c5072e0e641c880fd200201dc1778107841a00e403c40fd818a0e641c88f92818b0e5c0798399072203f414e8107000a044c08091d3004a0444062834b1eba3c3c735833104d22b3a089c39107320e5c07e829d020e064c772410d965210a45954107863a405c9b590c3002f005c23e40fd853a007407e82d100ed03f617f8301072e0e641c880fd0c624dac4e4831d15fe48fc0808edc81fb0e5c1cc8391020e0dcc4e390c31596405c07e4107872e0e641c88ae9041a03f601c8da0803b007401980f3121500761c8801d1d810346806842905f6034200ece8d0732007204dccb305ad023e2c8826b13cd022e07d800480f3023c779403380f20a740d3839701e60e641c882ab0252152c04583d9025e00ac0f580331282026c9a080fd1922047458340fd85560e4403c808b23a20e5c0d3812f02160d2c04d942501e600cc4a08177053a0094062931101f70f8465e409b81e60aac0d38033128205dc0a3839100f2022c8e88397025e042c1a5829d004a031401581eb07b204a42a593110732026c16b8d4f092e14f458a8b2b15fa1c943ae409b99222c0456689c51cda3b9c7888fa71f423e944de8fa280670e4403c808b23a20e5c0d3812f02160d2c14e82ab005607ac1ec81290a964c441cc82a501be00cc00482d71a9a026c077cf931f821cfc7e240df8e220f0ca2294aa80670e448618399054a0e4403c808b23a20e5c0d3812f02160d2c079829d004a0314155802b03d64c4400482d7056200cc8f3408b855604a41cb931100f20a741cc8391011603bc15280fb0786037ca1290c3209e405c84680090e060b5c019cb7d006614f206fc08b072e4c4403c829d072205ec06f40fb81160aac094854b02f60e44367878f072e4c4403c829d01bf037c16b40ef81160aac094854b072e4c4403c829d034e03cc1c88147128205ec36790ef0f1e037c18240e58dba2572045c2ab053a0e5c1c880f3046a04a42a581a7238e1b7437286f10592424c27991e30b1a0ff4045847113cd03460688afa81c30d2c16491d281bf00146a680b281b305ec65940d1976226ea059cf1903163b02055cd4d02a501e616b8399072e01e4059812b26221c5414e857d0722481c06880ab0b1a36ac99b800901b203743c790c3211a1b944a7899b02520f9c38989870c2a2df47ef8f2102323bf206ec47d0b8e005c1ac8b0081b33f047798fbf18da3c62055c3970722034403c828b133604a41cc871509da02cc0958dab02aa004c14e820d015612c42c840ab8e2616443c783ff081a178c05540d1834e152c04440b38e2a0bd437884f50b1613ca03cc39726220a740d380f307320e440a38089055646f42a5807905ea0bc416186e5058a09048e9878f02f60b5c4ca875f001235d464d873f013501e607981a7028e02242a58405077e0e448de82b1072e4c4427382d7240e0e5c14e8399041a1d7c1c8800901662e3c03c809b199a50940f340b3873208b2055c75f1a423f8204dc079084a332a047c3031ecd01e660b835917f101de1cb800480d3157c1e2916b0cd24d9c0de4067827a050426881110dd901562f38054809704340594027804e378c28c40378a760232013cf1f0892012c0518027006d018e2c792a2806f039c9038091249a0e0401b80598a76279a01bc08d13cd009e025838f01460e2c63c80270096039c051838b00b2481c01b80910afa1644235806307da046202fca0f16d1009e07381610716017c048858f004e481c01b8391071e138c2a6854b215a04a4034821705e604bc01280c506fa0e040334069937235a46fa8b1080bf0e2c02f83910dba1b9437882e71039019e57a8d2c804f) (ReplayFast.packedGroup 6 0x61c1ca800918820cb4301937280c7007c076805d043a00d41578033030e0e541c790050012018c17d81b30b72092c2fe94df090e022a031c033072a0e3c802800900c6001414280839a9a066c29e4063871e484c01a832c80bb00cc00f805d006a0e5464e800900c60e540768c9d071e40140414099850a4ea41434033806a0e5480680328107001438180830bee35a2047d4c71ac9020e3818d7103162732031c0ed01a606f405b8025025e32ca02ec01f193a0e54004805d0d7a56240d8821524ed017600f8c9d04b256f2019c01f193a03b41ca87830106342405b401f806601741ca838f0012042c01d824f003e4a3c29e806301ce32ba019c06301ce00d41968395006601741c78009000a494c29e824f156a4a3ca638d4d04c9018e01a832d072a00cc02e838f001201bc031808f00762ad492994c70155023e8be880526a9018e1ca8009049d00d6031807f042a479401a8083872a00243b5805d0f06340405b4063872a001410791e5042a01fc1ca838f134224fc0049563283e14643c1822b044e018a01ac329041e0e541c780091a2a401401a93c7000a018e657853c80bb0e5421489a1065900ee1ca8004806b0e541c78009042a083c13b403380120e3c00fc22704aa18e401d4011802208ac010801f006603b4a0f9563006a4dac8de80b310c20f040364035802208ac010801f0066558c1c783d128fe3232019c34d069e0e3c0d1401f80420044076822b0ede007ca81834f0dba1b9440e8033016e00a401a808700c6074c02e4063810e08ac1a794cf0cd601761e380e4806b00440768033016e00a4010822b003e0d3c37282c923a60a4ca81876f0dba20744d7834d06fe426c9e392d7006a533c33580e50b42468440089e6806b03b405b80290de21b740eb803501be04a41a34035a80e0392019c0210456007c1a786e52a061dbc36e881d0de2207c008401f802203b4115941f006600d4041821718120044ab1809302020084076822b20f2007c1a4837f0022024c0bc81172b1219c4115941f0ede02cc1be918d093208ec34e846313cd00d600880ed0456507c019956300420f4431880350056045c66481d6806b491c008403382ce0e3c10a91bd0659008600880ed04560084019838f24a646f465f941e806705a400880ed045600cc0da88a5283e0094097811f013500ce0b4801101da08ac3b780332a060d3c08f86dd0dca1ff404d403381660044ab1803302d203b41bf8c091926047cac48d6902d2302429d84a88067085c0c1402182d200442a68c088023004401087fb006a093a008c0110042533402e4011849e1fec01082fb0066004409f822b19522ad42a285570aaa00d409481a9018e085c15380fd069e41e403189e6806b0e94a668860806700cc11587fb049e06dc1a4838f04561fec1278033036e051c1a740338022093c3af82170ff61834010c0110596004419382c10e2a1dbc010818f0eb50086a8191f926c200448de824f064e074409f822b2aae36e46548ab50ff61cbc010814502661fe2010d117054a00cc4f34011829a0e943fd80dd045636e4aab813f029a00443728349069e023c471803523f2093c04c9207029607440b09361001e00844f389eb04d604ca010c2cd09f21cdc30a8021029205442e2903282a30c0c5be8f7082972e3c0a58b1080433bf41db802082972b7c5bf8153167100d60a6808f11c6481c12781d104560044372834f1b7203748fc8099074a4d847ce84df0ace04a41f3800f1c563d747728e6b1f3600d40a585b6811f08ac00886e5069e05340a8808e82a72e4c5c886f90f1105165f684790969023e11580110dca0d3c8bd814d074a4d84aab8db919522ad404780f5028a11e45f680c50e3a0b5a047c22b00221b941a7814d074a093c3fd82fb22f64d84007808f000a054c1a4813f156a04cc0aa920113cd05563fd822b2aae057c16b8d83032a35c20a2c22b2aae36e425c80870289054e1278217028b5334409408f9c563d740a989431cd500460478011029a08ac3fd824f028a05468e883a4828b4b5c1a7815503ae1b740418362811f023c008822b2aae2ad43fd824f0c4647e40ea861509b23f82047c22b2aae2ad43fd824f011e178417d8099a3f24a3a047c7fb0456555c0a881452a06093c311876f0e2a185c1608011029a36e406e818f23f2023c80d81cb02f2159c04c8df2811f093c0e8814d027e0e940b084c909b2023a0a8c22b00220534166876f074a47441a786dd1039004612787fb156a08acaab814d11c60bec2f0861500223e7c0a88153800a38ac0ca8eb68023093c3fd822b029a238c17d8db90022053447187fb0456555c09f824f05f62ad42f082d702a6057e5c78b11142e2fcc9ca8be9145a2e820a9c14d11c6093c3fd8ab50456555c17d85e101ba054c37182df02bb0d6c0024153829a238c12787fb156a08acaab82fb0bc218540028e3f032a3b32008c37d002105464ef9379171d051e43c8146829b093c3fd822b036e0d241a78879071e051e1de82d6828b0b7c600413f956a0dfcaa491c6821740c48be810b069504f6325864104d611ba084c10902fe24e2060c0c109de423c8f28211028a1c72060c13f09de152c2c781690012051c0c3838b03ea2584277853b001e1e3c09e89e72856115c0608e84828f04fc0a2cc37014504fe277853b1966)) (q (ReplayFast.packedGroup 6 0x2cc00f82ed0156101ca6e404b8b16163c00480350096138c02b404b82c2012c2a5806e8097016c00480350ce2162c2c7804b17be082c27194f72b31012e0048671004204241c7858b0b1e0e143b6800d2366058c958813b00be012c0ad854d1abe3c2a025c6710e2a46e40e8824f261a012a01ac0352ac6137c0128090806b016c64980350c7a430201ac161181a152c037805b006a085c1274035823e324c6b48c0d0a96047c6498035095246cc8b0809d249900d604580350951022e5a5808b05c1016e08f805b07164dc40048c9300923c7c0138f9d1fb23bec7e18e8506020f3415b405b82c22f9a02bc3ef28e90126175801e805332cc69980a3048a03b4a15800f0492093411e80b700ae00a404b80c11bc63c7c7658e851ea21d4c07f80d503fe012402d816919de138420381870b5a4fbc0e48f9d0fd2053c8cd405b9d96378c7ee8a5507ce0fdc1f691df078e3f647e986db06ae4112024c2cd05a6007c7ce4025809250ac01285910b2e152c07680090422352c0e8836b01564c3462e949104310096024937101e202dc012805b0a4e15342a7854b2846138c27284d7025e01bc389950303a23d446c98fc91bc63c7c1a98505066a034c69f80190e2e16bc504405b81e202dc012802924e615f42ca8161001204bc1b5930723423bec7ee8fc904523c7a024c53b0b22165407a927301de02dc0148025025e1c548d58405234201bc02d821b06d64c1a00ec065018a157c00481a7035201241af9337058200744cd8dab0a3a0ff4935404982f6012402f87931e3101260bd800f00923c7478d86a10d46038c27c857d010634b46b5813f013e03e437b87730fd622a4453883920c2217421981730ae61d0a024c4f90afa34fc00c8a0b0dee19543b988a9107234b404f8579086636c402487eb0085060600f82d682ff18e4326825082c71a2c0b1417d8eb60abc3ab4179a3824bdc6324101a00204020bbd001089505c68008c528033400400c40ada00202b20b6d00105a905ae80088dc82cf40042404165a0021c0a0afd0012995056e80091e682b340045af4155a0022d3a0a9d00115c505468008b94829b40045cc414ba0022caa0a4d0011715051e8008afc81bf400459e4087a0022e0a033d0010acd010e0b68b66807340042b3853b00c900b60b08a79243e555a015c37b02b646cc8a9853b03c6175484f931b0e6a00241c5838f01be00e49778067240e00b401580250e2213bc1ef86150abe021ca208cd70085013e0b4804e828b020c5c7413fa002360209ed00129fd01ae1af806a82734554926859a826747045b2412786ca2e12091c2f720fe0f6c0934119a0022db45b78b1f02322c22090cfc10b023cc208bc38b00090436970875f05b6004a050c67701421a92085c85d1006571ca7780fa8203090c5b6409f96de020c37b86550ee622847f184eb114e040423b8b0903422d9c34a809e8203020c37b86550ee622847f18100820f1a6c5664101963e573c58440dd96ba15a45b5408381062bec08080dd172e1c3c5ca91f9162657649ab88b30f360d948e08b8082032ca40418afb0e1e2e5407ec09305ad020e16680dd172e0b5c0418b6a81bb2dac3b3804101ba2e5407e8afb0dfe23d445388a1200e04048d98b891626490c84484c316b904060208b9515f60d6c5948d3f2aa6458457040fd808203745ca91cb1652024e1ac809280230d8400882b281f334b423f8db081d714ec00640e5a40e048c08740dfa3a60d1206ec9af01ba1dc408640dd827210a406e870f15f503761aa82d681af04841c1916a81a72d940b88b2281270dac002407f8a9a0aca000c3db00024da428e92dd059d01ae046806b00fe0ac431e80d7064a122a03fc2c1011a0ac435e807f00d6041c160808d0c7a0d3c35e848306ca1994a6c9439156a46e4344944f0126186c935840304f901fe043807f01a626a2035c08d00d6137c04740d380de07843d0406b85620ec408382c1011a1af424187150ede0bd44d4816b00de01ac146850d00ba54d43fc406b8582023415886bd0c7a0d3c38a876f00d6165c26990790bae0cd2035c08d056218f431082c10d7a26a41d882f502d601bc17c8107069e47e429d84830ede165ca9a84d30abe45e483c806b01f21a2442640cb8ede11940758657019502ae192832300dd0236055808d26ba27aa055c08d26ba128c4f3408d815608ac160834f01a612cc25384af06ce037487a85670119034e06e82c104560d3c87a80ab01be0e348a580d30946023206fc0dd058208ac1a790f5015601bc1ff851c81bb0c94318816121a9035e160834f2316056447140ab88160b0405582f502d60be410a806f01ea035a055c40b02ca02ac06e806f0362129c5dc931b0ff1037616092eb071902ae97581068137016c1298712811f57e42cb803c81170f8c8d989e68107071c57d808b02f634fc04185611e3d020e0418afa811726bc041cb9523ee22847f18579169a020c5899087060e2b82041cb9506b62ca408c8b1280c704d44c5405d89921bb200fc167003d00ee09a875e806b46cc8a98cb8806732bc03b8acc80230024008401f803e0e54004801102f5007e00f80ed193a00d402e821d0066146409e92788067007c01a8187072a0e3c004806300665244047403380120e3c045828500664014041803a8117007c076805d006a) (q (ReplayFast.packedGroup 6 0x56405a906d02e222bc3468142816b00640a6867d116e418444e9617001a076414f403b864e051c15d806d062200640a6805702921c8405a87050eae1cc40ac803b115e41b445a88070612076409e829f13cd02d6193814705760c4400c814d00ae052433e87210eca021c380833902b200ec457906d0bd222dc45a9061100e490c2e68509061500ee00c814d007602862b8803c80af1cbc02b87070ead02460288019029a0dc41bc80910462054a02bd20f028e1cbc00c814d0eca179c2ff86030bf622bc04386530e02015c02887250576028483688b7116a219c43289890b6613040df92e106c21dbc45785e700320534195806d0e96022416482c72922093c13980ed01e2037c16793130079028602b80510c06181400c814d06e20de40a9869501420cac03680e920d2320c056c0e70169028602b806586e20a5a02bd20f028e052c15e85fb010e1c042ff88af0ca6180c2f3872f003205343b280510e4a0dd483688b7116a219c40189890b6616c426081bf07661c1c97083110656022402b817f09e60d4ca9840578e0e015c27640198032418482b8065115e45840a9867b00a246cc0a4813d2ada04540a89333242642440a58371001a0884230826c803345840a98817014200f416b80d30032052a054c4c905ed028640b82d70142052c8b0801902a50286a6985690ad60564acb800c8033006443d805080cb534c032803d0ad24c6c0ac4065a6ba4c6c0ac94d309860b5c019868b029600641c0806500a2054c3cb887b0c5a037a017c0ad0b29000e055800316d215e45c940038156031c0018715005d000e05580c70caa19e422b853b0afa13e405081a5167e2dbc01b80c505ae3f5c02a88a9107221942178ff121721a9435483b30152179c147820721ee000c9038da68143115c28880ab018e00c62bc809e805f1b7437a87070e22051406a802f006215e45994031828a195433c847f0af200c40508c9506e2488c0b540d5967e2e141a1915c818f115c08040378a76476c9038036817f445c29d84c90e62146c1eb89d1017e031c53940bf893203140724079828e1bec0e640758abe08ba02ac8f52616470457f8359170a0d94596402f8af22bc2006c0ef01e62d0407180d500ea1dbc0aa876300f20034017870706fe405429190c315a62bb41b480bf0eae2c145a4819100a900be03a802f06fe03cc5a0803d01c61a7c03d8b4d02aa4cac8618b4880bb1dbc38a82c10666017404f40f381de038c06a815525ee22a4830807506fe2c148b090c315a62d24ab6845f13e62d32077c02f0ff1038e5a58075005e00f49ae886281ab01d43b781550dee2d3437f8aed05820ccc5a0802f007a15c42918b5080eb2c6c0aa8b0500ea2d44049ca2f05ad01d65828b1b02aa4584569837300ea220c5764075a2c22b4c582815500ea024c37e86f7168e2d340e0832724162d2c88b800c81272c6c082815480eb2c6c0208154805f055416b802f16a200cc05580d307022d0458d8b4315a601d4582402f920200bc3c3853b056606a40ba8b4d0126038c2af80d5165d024e0498b4a81c70b5c01b853b005e2d2c0aa8aed066e0f6447a916d09de22a45dd8b46805f00bc29d80ee805f00bc59784ab231903565a88155169a1bdc06a402f82aa038c5a686f7005e2d4406acb051b6203541be878915a503be4f3802fa11a1a2c01740e381ee2d04031870916a100be84f8b41160a05543b19161005e0dfc44c8ad30f2e2c6c5a68b2f057e088437b865d23662d243408b430986105c1fa409385ae038c049950481c7055458280e306f2296c5a6409381260552071c15502222d2c32a80e316361f8c16b40e38ede0b0407183330f51038e5828327153a0a9453a8b4881ab46f45a680d316a205545828aed0dc20c5406a8ad3210e0de445a88b3100e21743cd8309007e571c91181d91692179c37290fd25e62d2a06acb0515da034c5a8872501de2d2c06a8a8501c503be3b7843481ab1b845768b4d160a2d4439280e3114e21745ce852713ce132406a40e3a5e6055206ac31502aa1bdc403885d0342571c5a485e708c649b4098830c81a70dfc01940c196b615a45b440b78b1600d406090292a6a279a04ec2b3013a484c1b8901523661cb4848920b12f60e2c1c782d702821d7c6a792b3023a2bbc56a94b7163902ae019853b0055018e2a68062813b00cc2a2802a812f1cbc151875880fb2194830869f0d2e20d403e8b2500471c6c0114065805e00ca021c04316b2233c5a0404380862c142d38b48808714ac37b8569233e2d9a020c35905ad00ce8af908d008200cc5b4404180664d040fb4033a682003404e82b3284a4d040068065218601040048043046646f492781f3003e00ca021c009001e0104a129341001a01948618097195e07640558019008623bc909808281573c641338e4e813b0274a129341001a0194020817b015646f400f40ab80124d0463390c3297e07cc019409da6820034159406582724934032409795aa2b5c2ba8ad28123462c8e49188805700ac159408b8012493c1ca803280f714ac0418bfc80f31b941bf92228003048c000405f8dee4bdcabb94b080b7169c03d405789f613ca025c0cf05ad00d601a808102c2012c0d485588097137c01a80ed09ca03cc0258de300f1012e2a68a00806b0b5c048805b001200d42c7858b0096) (ReplayFast.packedGroup 6 0x11c02b803b02a2157c00a803f210e054c31f8100807f051c0238725116a2174a608079010d005601b80df00ae157c01d8151065e011c02887250582057c1af801506f2551419d8086806f534c0238037007e02241be900481130064080804700a2054c01f836104564b5c1a7936905721b9437885d1029100fe01f94bf03da011ca69857702b20144392801902a60de4aa28057116e04048309369029255b405f8150807f00fc20b94d2807f00fc043865b011200fc043859d01a6003c02380510e4a1d9406a81530d0a0de4aa2836104560954a6788b7278e4a3c43b826104ba397a01fc03b02a2034c02380510e4a01cc05380d50292054c1bc954506ca22d40a38807007d00de2bb8158802b1a7c00a4035806e00d2001c69f000500a6014803480c7018c01a4025804a00d2040c0810069039e34f8178803b1a7c00e407b8d3e01ea035c06b006900b601680348093012401a408d811a00d2065c0cb00690396ae6803481c7044c01a40db822200d2068c0d1006903664be803481af1a7c1a040d5874200d2069c2b100690326a978034818f18f401a40c3a11a00d2060c64f006902e646c8034816f4e3c01a40b597ba00d2056c35d006902ae7578034814f18a401a40a5a9b600d2051c8990069028698d80348133259c01a4095a14200d2048c68b0069022e34480348113199401a40858cc600d2039c65f006901c635d803480df1ae401a40698d6e00d2032c6bd0069016637b86ff15f5014e2c7817c800300040a2404f82ce011a015c02b006501261af808c805f14ec0174035809200d45b488af0ec60034029804f01564d248d9909116b62c9c5888b87171e130c15f86f7222a4dea029c049001a00d4457865d0cb22ce484b8b7e809f2da40278b27172600d42bb8b5b0a760042027c32f0092003401a8d1f017e12a2024cb69006a01245c980ab040501262bc8b68806b012416e80348093030401e40159fe6073c8ad8217078a19a4024847309de1ba42668071081e01cc8b5845301e2025400a806f19aa153c81b882480933fcc0e7915b042e1c44095812d00e601a406b40018002054200bc6552611002e1c483530016014c861942524264d043c3828f007a0514023800d0ade2d6c1898b58801700f44d9803d0562002c14e80170012182c1b5808900920f6405c40178012182c122838902420ac41c98085135620941b0823f02f6005c1718ff3222e132429782f7009e34340c2404f86c20a741bb4049999e1472005c00b006b07bc5c940218012163c2c581a9004214ec01a82d70092016406c838b02f635a4051804f047a02649e3808a80b3008429d80350a9604a402c84a9022e00ca02cca8302c901262c580488043002401040478032053200fc327003d00a6012808f0b2a128c02c4025808e00240408037004a18ec32190590f2e00342bc8575167e4c6c5984025804a011c22882d700520d640538b18805302040238049006e00141c58033167e15e4ac6800c804b012416b859109561bac0128028809300241d8858f0d7a18f409482171bc6556c28c8ca1052a0032023c049008e00242c784830d7a0ec41c5812905ae00cc300853b016d0126213800905ae012438e95631965012621380491c7a558c0124049800a109c052818d1e3e05ec83c91d1011a019435e931515e9011e04080371fba002400781990d3e0d4c91b88a9115620e43eb84332172024408d82d7240e3bec0248197008e03247ce80db24a902460408037246e22a441c859108f610bc1d984ee80032e5c0008b5d0aee00da000c0f716d62e5c1588091018a0a2408986bd09062e042f391c10af222a400690610d1a00042208b88812303dc11284a32b71020612c807e80c7020437b806326ba00dc98d803307020b5c2ba8b1d160e238456a408180c600dc98d826e806f00dcae6800c806f00dc04094d316d62d4c04880a10af62dba050cb1f0dee00cc1b8838115ae298c16b4091806e1b049ae8b6e806f0204a698b6b084e00dc2518001263656e45b78b6701422d9449b8b08806f020421380910e2200dc050c0c5022600e2048c00d263602045b7868316d61c64a69865d0dee2d942ce80a10e2a2bc405680c50ee60b5c454835b11160ac40489168815b0204213853b066d02860408b6526362dbc5b5871929a61bdc2ce800d2636109c5b78683006e45740628039115222844458fe320d60024048c00f04be54bc56b4081a9a62ccc0408b6f01220a249c74091895600243cb86bd0d1e1a242f38ad716ce28b45844081956e2cca032c06b06be0234089403b8076015e01e801909ee0532010c361004100ee00c803b0a8a05da01dc019029a00ec069805700ca00ea02bc03b003205340288375029602441bc815301420dc402b80c704621cc4056833f06a20a14a7580c30102133a056c23106560ca439886dd0de20b1c3ab852108062504074873d013202b2050c019029a056405a80a0818f08cc9b940b5818e02d2069c05106ea052a05ac051034600ec00c814d06ea0de405a814a818f0c9c0c082b2807700ec00c814d232a05b205acc3902a500ee028803b222e00640bb403b8032053402b814906220c9c195806d028e0aec01d85e723fe054c05a80c7116a201c45140c78032053402b81490e4241b44578135097502d607485e70032053402b81490e42)))) (q (q (ReplayFast.packedGroup 6 0xb400a81e90352069c38382d7003e025c013800b0cee153492782a50bce005c2bb8b590b3e105c00486550ec61e6c43a915d2616470410f802506a64c1c5ab4017802a2d4c5b3801b110e41dc43583710f36005c059401b8a024aaa007c00b002a1cec0078577013d003e003802d002a007400d8009001e06a40d3802100161cec01380c508ae15f44818b53005e179c2f882ad19761a8c39f8f970136060200ec719001600b400a8baf11423f8c83683711152418439d8027000e0b5c062857d0a7600e43f5801d001205cc0c0800f013e45240174027800e002c59988f9006e00042bb8b310fd6009c59b4037800e02fc09b402d805a04dc01688f9000e002c3f580bf166e009c000402f8dee457445488390866229c42e88650aee1c6432a80af0ab60ad405e81ba805b001c01680010e0e153405f810f005e2c1c77d807f0b22069c0d4849f00a601b400982a51f3a10246fa402f800e02fc087854d0e0e01fc16b801f0fb24bbc1528403075e503a016c00b002a1cec04f800b002a1bdc16b915d114e2174454886510721cec00384570cee19542bb8433005a00840d3859104d611ec35285e70be209e4156402d8e32005437b800b0cee1954003857d005e3cfc047909d1206204423d85f50be6391c354400b800e03940038081001600d200cc0070abe0062013c719002a2ebc4508fe320da22a443290610caa1d8c9a5805f2a4e32940228263020d002e2bc800c800f002c0308007007a0054013805905ae353c01b8083175e229c01d9161005a430c1b885f9160256fc566402d810600545d788a710ba200c016804d0a8d00b604180fb2b8e53040df85e719ca00b201dc015175e22a4830806115ce2ba40828acb070223a486181d92a4e2bda01bc01500b2018406880c3014202548b085e706e21c5c3bb88a711422174803803714121d0c8768d6d062a2bba01bc01515f62ca49128ae0805b005432a806116461dec8b08ada804f005400580a30e5a484c030800705ae353c0028d47070e4b82011cd4f0009002e003803715fe2c5c00a86ff007a2dbc011835300160d8459682d702f61ddc082856b114215a4572800d10a2401c5b0869b044e2abc1b884c905ee56cc14380272036019c3a889068047005401b800700762bfa003c023000e034c01b8015007e2cb48fc835f011a2b9406d8b971ad61bdc02088a710ba00b418887430bce0192016c037004600fc59680070c620d7c04680d300d6031c0164041802a4704093403f81fa0052011d1b3000e0284011800700c200f400a8763007e00348b08041008619748f984150ade22a458e8b5913862b52021c00d22c202443c883710082034c00780610eda15bc58e88ff12062d645988ad5057e021405a81df019a179c95981f11cbe47fc7b480bb062e0c641e582988083028c030801516522d745c48ae1085621ac7f780410d8900fe00380a3007a037401e803f009e2d6201fc00701a6008c048803d007e179c2f5806900e62d5c2b48b64807f034c04c803f166215a4599403f8e3e005437b865d22ba0ad4454852b20c2117c0244023800e024405180d3007a00545878b130dee008c01f8b070ade43b4006889501321e6c8f98b02807f00f48a995928047179c2f5806900e62c32003c03d002a00fc04180070046011c025804d0085012e011803f0106011c5ff8007002a00f4025807b175e005404188a710ba1b242f7804f8ad22d9a025c083002a2d645448049a2c22b52023c0070d221e440038733008e008c01e838105ae01242b48b068093018400a86550ad22c740678ad4808f001c03080150caa2c7c58482d7019e404456b4023800e018401f80150caa008c02386910f220e0458f8ad705ae033c584404780c2020c00a91611612011c5448ad68047001c0308015007e020c37b803d0ec64bdc453885d004615ac0068835009a02a45558047802a195456e804b1649008e01e80230152011a011c715000e13043768015007e020c37b92f7115200f402380230099011e2b5800c8047219483080610106005432a8697106a067403e802300962b72003c015007e020c37b803d0caa00dc3b18b171256249c04f8baf1152229c830886510ba27ac27c8047171a095c05888ef119e543c99585a501c21a940ee815705fa14b42478007244213143d1404793d602a43fc403f807e0e8c4f5403f864e445a01bc049008e00dc0e38015163e2c248fc8ad7210e22cc3cd9135007d012600a81c701262c22023c0150082071c01b8047002a1e1c58f91f915ae036c02e89ea808f0d4c01b80150f0e071c58f8b09013e2dac8fc808d01a62b5c84388b30f36011c5b380ad0265011e00a91f915ae421c16088d5007f0d945b240378f0e00dc0e3816b023100de1b08015006e00ee0ae82d6806f071c5784025802a1bfc13d4019802a009405b4015802a00ec0274015802a034c01b80df065e0144023803f028e057c0248019010e02b48ad8a750291006600a803f028e0124197815f00a200dc06f8019116e418401d8151010a034ca628149011601c201fc051006e037c00a8019116a2174403803b02a20214069804705761bec18a95c70bce456c06c8087007a17ac4d8814902b2022c055806f03b2032c18480c106f2054a00cc085008e421c0a982a9001a15e4a694015806e037c3b780510032) (ReplayFast.packedGroup 4 0x5416b800900162cfc0038055114221440018b6116de2a3c596800f172e1534008400f85ae0054004800b167e0154450885100062d845b784170b6a05bc5478b2d001e2e1438888a72a062bfc1ad866b02162c5a001c0150012002c59f8927000e15f427c8003001a02fc3f586ef0001003e00a82d70012002c59f8055114221445b08b6f082e2a3c2da8b2d02de540c00482d700162cfc5b0801516de130c2ce865d15fe1cac58b400b85ae006400a8009000e002c02a88a910ce279c84b8b850abe202c85683b320524c0c03a8b9680170064003855f05ae002400a916d170a378c02a88a910ce002c1d9930302062e5a005c53b2356004c277871505c90026003800b001200344f38003000e157c00489e7001e0e6c333400f802a002c00480310019002600380090abe126400795b9002d003e16b8015000e002484b8b650016003c47a913515e20d4c06b809e802f15dc0038009212e002c00a8b570dfa039c0038009212e2d5c16b800f9152219c00a86fd000e002424c855f0016195400b800f0001005e454886726060ecc856400f8a9a049400f810c8013001c005802d05ae003c00087070a9a02fc0f4924f034e06a400f92ef054a025c38b85e7002e15dc5838b59001221ac459889720da07641b880768013001c0078001017e)) (q (ReplayFast.packedGroup 2 0x1c019838100c2002401081a707160b5c00291b3013a0d640418b25160207f456740098002001c00180eb0565000e0008007002a0394031800c800300240018007002a002c16b8081000200a414480c501c62e1459f80d300ca179c86c81bf0b3a1bdc01a84170cba02e405280c9165a19cc42c8ae48007) (q (ReplayFast.packedGroup 1 0x141d18022800b001c000803300160b5c015801505b20e2c0018061010600141ac8b1d00b62c02005c003000e03ac000400988f6005400186550002) (ReplayFast.packedGroup 0 0x2400380010066002c01580150006018416c838b05ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32917 : (runProg 6 (evenMask 217) (s32917,get4 s32917 0) p32917).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3943 := (m.poolC true [44] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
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
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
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
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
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
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h46 h47 h64 h78 h79 h86 h91 h96 h106 h109 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s32917 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3550,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z984 4),Z4658,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1853 68),(R Z5478 u91 91),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2699,Z6749,Z2699,Z2699⟩⟩,⟨⟨(R u68 Z170 68),Z3828,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1169,(R (R Z4851 u78 78) u109 109),Z1169,Z1169⟩,⟨Z2036,(R Z5836 u109 109),Z2036,Z2036⟩,⟨(R u53 Z2819 53),(R (R Z7026 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4086 u15 15) u79 79),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1347,(R (R (R Z4952 u15 15) u79 79) u91 91),Z1347,Z1347⟩,⟨(R u47 Z2194 47),Z6186,(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u57 Z2955 57),(R Z7303 u46 46),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z4350 u91 91),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R u96 Z1588 96),(R (R Z5044 u15 15) u79 79),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u47 Z2461 47),Z6466,(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨(R Z3207 u128 128),(R (R Z7672 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3611,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u53 Z1038 53),Z4702,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1909 117),(R Z5534 u109 109),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2721 53),Z6820,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3873,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u86 Z1212 86),(R (R Z4876 u78 78) u109 109),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨Z2062,Z5867,Z2062,Z2062⟩,⟨Z2875,(R (R Z7081 u64 64) u128 128),Z2875,Z2875⟩⟩,⟨⟨(R Z462 u42 42),(R (R Z4112 u15 15) u79 79),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R Z1420 u32 32),(R (R Z4972 u15 15) u79 79),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2239,Z6266,Z2239,Z2239⟩,⟨(R u57 Z3010 57),(R (R Z7397 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),Z4414,(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨(R (R u96 Z1656 96) u128 128),Z5204,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6534,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3341,Z7733,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3691,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u86 Z1114 86),(R (R (R (R Z4743 u15 15) u78 78) u79 79) u109 109),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z1964,Z5698,Z1964,Z1964⟩,⟨(R u117 Z2743 117),Z6888,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z306 u15 15),(R Z3982 u78 78),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R u121 Z1268 121),(R Z4898 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2083,Z6010,Z2083,Z2083⟩,⟨(R u57 Z2914 57),(R (R Z7144 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4226,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1479,(R (R Z5003 u15 15) u79 79),Z1479,Z1479⟩,⟨(R u106 Z2272 106),Z6326,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R Z3073 u64 64),(R (R Z7488 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z879,Z4526,Z879,Z879⟩,⟨Z1750,Z5299,Z1750,Z1750⟩,⟨Z2608,Z6634,Z2608,Z2608⟩,⟨Z3412,(R (R Z7790 u64 64) u128 128),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3763,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1132,(R Z4793 u78 78),Z1132,Z1132⟩,⟨(R u47 Z1995 47),Z5801,(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u117 Z2781 117),Z6976,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4043 u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1317,(R (R Z4934 u15 15) u79 79),Z1317,Z1317⟩,⟨(R u106 Z2176 106),Z6110,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z2936 121),Z7238,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4282 u109 109),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 (R u86 Z1528 86) 96),(R (R Z5028 u15 15) u79 79),(R u96 (R u86 Z1528 86) 96),(R u96 (R u86 Z1528 86) 96)⟩,⟨(R u106 Z2386 106),Z6394,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R Z3104 u128 128),(R (R Z7596 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z938,Z4610,Z938,Z938⟩,⟨Z1815,Z5403,Z1815,Z1815⟩,⟨Z2661,(R (R (R Z6698 u46 46) u64 64) u128 128),Z2661,Z2661⟩,⟨Z3475,(R (R (R Z7851 u46 46) u64 64) u128 128),Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3577,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z990 4),Z4674,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1860 68),(R Z5493 u91 91),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2704,Z6768,Z2704,Z2704⟩⟩,⟨⟨(R u68 Z174 68),Z3835,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1178,(R Z4855 u78 78),Z1178,Z1178⟩,⟨Z2044,Z5843,Z2044,Z2044⟩,⟨(R u117 Z2833 117),Z7038,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4092 u15 15) u79 79) u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1363,(R (R (R (R Z4958 u15 15) u79 79) u91 91) u109 109),Z1363,Z1363⟩,⟨Z2204,Z6210,Z2204,Z2204⟩,⟨(R u121 Z2976 121),(R (R Z7342 u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z657,(R Z4365 u91 91),Z657,Z657⟩,⟨(R u96 Z1634 96),(R (R Z5048 u15 15) u79 79),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2491,(R (R Z6489 u64 64) u128 128),Z2491,Z2491⟩,⟨(R Z3233 u64 64),(R (R Z7687 u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3635,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z4718,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z1925,(R Z5565 u109 109),Z1925,Z1925⟩,⟨(R u53 Z2726 53),(R Z6835 u46 46),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z243,Z3877,Z243,Z243⟩,⟨Z1218,(R Z4885 u78 78),Z1218,Z1218⟩,⟨Z2067,Z5954,Z2067,Z2067⟩,⟨(R Z2883 u64 64),(R (R Z7094 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u106 Z470 106),(R (R Z4118 u15 15) u79 79),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u96 Z1438 96),(R (R Z4976 u15 15) u79 79),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2247,Z6286,Z2247,Z2247⟩,⟨(R u57 Z3014 57),(R (R Z7433 u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u96 Z804 96),(R Z4482 u109 109),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u65 Z1689 65),(R Z5221 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6556 u46 46),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3355,(R (R Z7740 u64 64) u128 128),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3726,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u86 Z1119 86),(R (R (R Z4747 u15 15) u78 78) u79 79),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z1970,Z5719,Z1970,Z1970⟩,⟨(R u117 Z2748 117),(R (R Z6916 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z330,(R Z4008 u78 78),Z330,Z330⟩,⟨(R u121 Z1280 121),(R Z4903 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R Z6028 u64 64) u128 128),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z2920 57),(R Z7168 u46 46),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4242,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1495,(R (R Z5007 u15 15) u79 79),Z1495,Z1495⟩,⟨Z2278,(R (R Z6346 u64 64) u128 128),Z2278,Z2278⟩,⟨Z3086,Z7522,Z3086,Z3086⟩⟩,⟨⟨(R Z890 u22 22),Z4540,(R Z890 u22 22),(R Z890 u22 22)⟩,⟨Z1765,Z5304,Z1765,Z1765⟩,⟨Z2613,(R (R Z6652 u64 64) u128 128),Z2613,Z2613⟩,⟨Z3418,(R (R (R Z7814 u46 46) u64 64) u128 128),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3784,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1146,(R (R Z4799 u78 78) u91 91),Z1146,Z1146⟩,⟨Z2009,Z5808,Z2009,Z2009⟩,⟨(R u117 Z2785 117),Z6990,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4058 u15 15) u79 79),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1325,(R (R Z4938 u15 15) u79 79),Z1325,Z1325⟩,⟨(R u106 Z2181 106),Z6126,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u121 Z2940 121),Z7250,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4298,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u86 Z1535 86),(R (R (R Z5032 u15 15) u79 79) u109 109),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u47 Z2402 47),Z6410,(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7617 u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z956,Z4620,Z956,Z956⟩,⟨(R u4 Z1822 4),Z5408,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2667,Z6718,Z2667,Z2667⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3589,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1006 68),Z4683,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1865,(R Z5501 u91 91),Z1865,Z1865⟩,⟨Z2709,(R (R Z6778 u64 64) u128 128),Z2709,Z2709⟩⟩,⟨⟨(R u65 Z202 65),Z3854,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1189,(R (R Z4868 u78 78) u109 109),Z1189,Z1189⟩,⟨Z2052,Z5858,Z2052,Z2052⟩,⟨(R u117 Z2843 117),Z7057,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4100 u15 15) u79 79),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1394,(R (R (R Z4962 u15 15) u79 79) u91 91),Z1394,Z1394⟩,⟨Z2223,(R (R Z6229 u64 64) u128 128),Z2223,Z2223⟩,⟨(R u121 (R u106 Z2980 106) 121),Z7353,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨Z664,Z4374,Z664,Z664⟩,⟨(R u96 Z1640 96),(R (R Z5052 u15 15) u79 79),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R (R Z2501 u111 111) u128 128),Z6494,(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,⟨(R (R Z3261 u111 111) u128 128),Z7699,(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3645,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1064 117),Z4730,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1948 u46 46),Z5576,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2735 53),(R (R Z6855 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z254 u22 22),Z3881,(R Z254 u22 22),(R Z254 u22 22)⟩,⟨(R u96 (R u86 Z1223 86) 96),(R Z4889 u78 78),(R u96 (R u86 Z1223 86) 96),(R u96 (R u86 Z1223 86) 96)⟩,⟨Z2073,Z5970,Z2073,Z2073⟩,⟨Z2901,(R (R Z7117 u64 64) u128 128),Z2901,Z2901⟩⟩,⟨⟨Z493,(R Z4194 u91 91),Z493,Z493⟩,⟨Z1450,(R (R Z4993 u15 15) u79 79),Z1450,Z1450⟩,⟨(R Z2264 u42 42),Z6298,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u121 Z3028 121),(R (R Z7460 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u1 Z823 1),Z4494,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1706,Z5234,Z1706,Z1706⟩,⟨Z2581,Z6578,Z2581,Z2581⟩,⟨Z3375,(R (R Z7753 u64 64) u128 128),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3733,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u86 Z1124 86),(R (R Z4769 u78 78) u91 91),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z1974,(R Z5725 u109 109),Z1974,Z1974⟩,⟨(R u117 Z2752 117),Z6934,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4023 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1300,(R (R Z4925 u15 15) u79 79),Z1300,Z1300⟩,⟨(R u121 Z2125 121),Z6062,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2928 57),Z7186,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4248,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1499,(R (R Z5011 u15 15) u79 79),Z1499,Z1499⟩,⟨(R u106 Z2282 106),Z6358,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3093,(R (R (R Z7563 u46 46) u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨(R u86 Z901 86),(R Z4590 u109 109),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z1788,Z5311,Z1788,Z1788⟩,⟨Z2639,(R (R Z6669 u64 64) u128 128),Z2639,Z2639⟩,⟨Z3427,(R (R Z7826 u64 64) u128 128),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3797,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1158,(R (R Z4812 u78 78) u91 91),Z1158,Z1158⟩,⟨(R Z2025 u111 111),(R Z5819 u109 109),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u117 (R u86 Z2789 86) 117),(R (R Z7000 u64 64) u128 128),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R u68 Z373 68),(R (R (R Z4063 u15 15) u79 79) u91 91),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1335,(R (R (R Z4944 u15 15) u79 79) u109 109),Z1335,Z1335⟩,⟨(R u106 Z2185 106),Z6150,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u121 Z2944 121),Z7259,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z609,Z4309,Z609,Z609⟩,⟨Z1553,(R (R Z5036 u15 15) u79 79),Z1553,Z1553⟩,⟨(R u47 Z2407 47),Z6426,(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨Z3158,(R (R Z7632 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R Z968 u91 91),(R Z4630 u109 109),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u4 Z1831 4),Z5413,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2677,Z6732,Z2677,Z2677⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3595,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1013 68),Z4694,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1885 53),(R Z5507 u91 91),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2715,(R Z6789 u46 46),Z2715,Z2715⟩⟩,⟨⟨(R u65 Z212 65),Z3861,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R (R Z1208 u22 22) u32 32),(R Z4872 u78 78),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨Z2058,Z5862,Z2058,Z2058⟩,⟨(R u117 Z2847 117),(R (R Z7067 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z436,(R (R Z4106 u15 15) u79 79),Z436,Z436⟩,⟨Z1404,(R (R Z4967 u15 15) u79 79),Z1404,Z1404⟩,⟨Z2235,Z6238,Z2235,Z2235⟩,⟨(R u57 Z3000 57),(R (R Z7369 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z758,Z4398,Z758,Z758⟩,⟨(R u96 Z1649 96),(R (R Z5056 u15 15) u79 79),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R Z2505 u111 111) u128 128),Z6514,(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,⟨Z3325,(R Z7723 u46 46),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3675,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u86 Z1105 86),(R (R (R Z4737 u15 15) u78 78) u79 79),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z1959,Z5586,Z1959,Z1959⟩,⟨(R u117 Z2739 117),Z6876,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z281,Z3886,Z281,Z281⟩,⟨Z1235,(R Z4894 u78 78),Z1235,Z1235⟩,⟨Z2079,Z5990,Z2079,Z2079⟩,⟨Z2908,Z7128,Z2908,Z2908⟩⟩,⟨⟨(R Z518 u15 15),Z4210,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1472,(R (R Z4998 u15 15) u79 79),Z1472,Z1472⟩,⟨(R Z2268 u42 42),Z6310,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R Z3050 u91 91),(R (R Z7478 u64 64) u128 128),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R u65 Z849 65),Z4510,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1736 u42 42),(R Z5291 u109 109),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2601,Z6602,Z2601,Z2601⟩,⟨Z3385,(R Z7764 u46 46),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3739,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u86 Z1128 86),(R Z4783 u78 78),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R u47 Z1982 47),(R Z5789 u109 109),(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u53 Z2758 53),(R (R Z6958 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4034 u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1311,(R (R Z4930 u15 15) u79 79),Z1311,Z1311⟩,⟨(R u106 Z2169 106),(R Z6086 u46 46),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u121 Z2932 121),Z7217,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4258,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1510,(R (R Z5024 u15 15) u79 79),Z1510,Z1510⟩,⟨Z2293,Z6374,Z2293,Z2293⟩,⟨(R Z3100 u128 128),Z7578,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z917,Z4598,Z917,Z917⟩,⟨Z1799,Z5339,Z1799,Z1799⟩,⟨Z2648,Z6682,Z2648,Z2648⟩,⟨Z3469,(R (R (R Z7839 u46 46) u64 64) u128 128),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3806,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1163,(R Z4838 u78 78),Z1163,Z1163⟩,⟨(R Z2029 u111 111),(R Z5827 u109 109),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u53 Z2809 53),(R (R Z7015 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z384,(R (R Z4073 u15 15) u79 79),Z384,Z384⟩,⟨Z1339,(R (R Z4948 u15 15) u79 79),Z1339,Z1339⟩,⟨Z2189,(R (R Z6168 u64 64) u128 128),Z2189,Z2189⟩,⟨(R u57 Z2948 57),(R (R Z7286 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R Z4334 u91 91),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨Z1571,(R (R Z5040 u15 15) u79 79),Z1571,Z1571⟩,⟨(R u47 Z2415 47),(R (R Z6446 u64 64) u128 128),(R u47 Z2415 47),(R u47 Z2415 47)⟩,⟨(R (R Z3182 u46 46) u64 64),(R (R Z7659 u64 64) u128 128),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z976 4),(R Z4646 u109 109),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1837 4),(R Z5428 u91 91),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2693,Z6738,Z2693,Z2693⟩,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3566,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u4 Z986 4),Z4665,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1854 68),(R Z5479 u91 91),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2700,(R Z6760 u46 46),Z2700,Z2700⟩⟩,⟨⟨(R u68 Z171 68),Z3829,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1172,(R Z4852 u78 78),Z1172,Z1172⟩,⟨Z2038,Z5838,Z2038,Z2038⟩,⟨(R u53 Z2820 53),(R (R Z7030 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4087 u15 15) u79 79),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1349,(R (R (R Z4954 u15 15) u79 79) u91 91),Z1349,Z1349⟩,⟨(R u47 Z2196 47),Z6190,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u121 Z2973 121),(R (R Z7306 u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z653,(R Z4354 u91 91),Z653,Z653⟩,⟨Z1594,(R (R Z5045 u15 15) u79 79),Z1594,Z1594⟩,⟨(R u47 Z2463 47),Z6470,(R u47 Z2463 47),(R u47 Z2463 47)⟩,⟨(R Z3208 u128 128),(R (R Z7677 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3613,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u53 Z1041 53),Z4704,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u117 Z1913 117),Z5556,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2722 53),Z6823,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z225,Z3874,Z225,Z225⟩,⟨(R u96 Z1213 96),(R (R Z4882 u78 78) u109 109),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2064,Z5868,Z2064,Z2064⟩,⟨Z2878,Z7086,Z2878,Z2878⟩⟩,⟨⟨(R Z464 u42 42),(R (R Z4114 u15 15) u79 79),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u96 Z1431 96),(R (R Z4973 u15 15) u79 79),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R Z2240 u111 111),Z6270,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u57 Z3011 57),Z7399,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4418,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R (R u96 Z1657 96) u128 128),Z5206,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6542,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3351,Z7734,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3692,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u86 Z1115 86),(R (R (R Z4744 u15 15) u78 78) u79 79),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z1965,Z5699,Z1965,Z1965⟩,⟨(R u117 Z2744 117),Z6892,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z317,(R Z3984 u78 78),Z317,Z317⟩,⟨(R u121 Z1270 121),(R Z4899 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2095 57),(R Z6016 u46 46),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2916 57),(R (R Z7151 u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4230,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1481,(R (R (R Z5004 u15 15) u79 79) u109 109),Z1481,Z1481⟩,⟨Z2273,Z6330,Z2273,Z2273⟩,⟨(R Z3074 u64 64),(R (R Z7511 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z885 u22 22),Z4529,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u106 Z1752 106),Z5300,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2609,(R Z6638 u46 46),Z2609,Z2609⟩,⟨Z3413,(R (R (R Z7793 u46 46) u64 64) u128 128),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3776,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1134,(R Z4795 u78 78),Z1134,Z1134⟩,⟨Z2000,Z5802,Z2000,Z2000⟩,⟨(R u117 Z2782 117),(R Z6978 u46 46),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4046 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1319,(R (R Z4935 u15 15) u79 79),Z1319,Z1319⟩,⟨(R u106 Z2177 106),Z6114,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 Z2937 121),Z7242,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4290,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 Z1530 96),(R (R (R Z5029 u15 15) u79 79) u109 109),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2388,(R (R Z6398 u64 64) u128 128),Z2388,Z2388⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7599,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z940,Z4612,Z940,Z940⟩,⟨Z1816,Z5404,Z1816,Z1816⟩,⟨Z2663,(R (R (R Z6700 u46 46) u64 64) u128 128),Z2663,Z2663⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3582,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z999 68),Z4678,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1862 68),(R Z5494 u91 91),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2705,Z6769,Z2705,Z2705⟩⟩,⟨⟨(R u1 Z176 1),Z3837,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1179,(R Z4856 u78 78),Z1179,Z1179⟩,⟨Z2046,Z5846,Z2046,Z2046⟩,⟨(R u117 Z2834 117),Z7042,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4094 u15 15) u79 79),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1364,(R (R (R Z4959 u15 15) u79 79) u91 91),Z1364,Z1364⟩,⟨(R u47 Z2207 47),Z6214,(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u121 Z2977 121),Z7343,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z658,(R Z4366 u91 91),Z658,Z658⟩,⟨(R u96 Z1635 96),(R (R Z5049 u15 15) u79 79),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2493,(R (R Z6490 u64 64) u128 128),Z2493,Z2493⟩,⟨(R (R Z3258 u111 111) u128 128),Z7688,(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3641,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 (R u86 Z1058 86) 117),Z4719,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z1931,Z5568,Z1931,Z1931⟩,⟨(R u53 Z2729 53),(R (R Z6838 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z249 u22 22),Z3878,(R Z249 u22 22),(R Z249 u22 22)⟩,⟨(R u96 (R u86 Z1219 86) 96),(R Z4886 u78 78),(R u96 (R u86 Z1219 86) 96),(R u96 (R u86 Z1219 86) 96)⟩,⟨Z2070,Z5958,Z2070,Z2070⟩,⟨Z2891,Z7098,Z2891,Z2891⟩⟩,⟨⟨(R u106 Z476 106),(R (R Z4119 u15 15) u79 79),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u96 Z1439 96),(R (R Z4977 u15 15) u79 79),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2248,(R (R Z6290 u64 64) u128 128),Z2248,Z2248⟩,⟨(R u57 Z3015 57),(R (R Z7443 u64 64) u128 128),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4486,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u65 Z1692 65),(R Z5227 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6562,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3357,(R (R Z7747 u64 64) u128 128),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3727,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u86 Z1121 86),(R (R (R Z4748 u15 15) u78 78) u79 79),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z1971,Z5720,Z1971,Z1971⟩,⟨(R u117 Z2749 117),Z6919,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z332 u79 79),(R Z4016 u78 78),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R Z1282 u91 91),(R (R Z4921 u15 15) u79 79),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6030,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z2922 57),(R (R (R Z7169 u46 46) u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4245,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1496,(R (R Z5008 u15 15) u79 79),Z1496,Z1496⟩,⟨(R u106 Z2279 106),(R (R Z6348 u64 64) u128 128),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3087,(R (R Z7530 u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨(R u86 Z895 86),Z4542,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1771,Z5305,Z1771,Z1771⟩,⟨Z2623,Z6654,Z2623,Z2623⟩,⟨Z3422,(R (R Z7817 u64 64) u128 128),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3786,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1151,(R (R (R Z4805 u78 78) u91 91) u109 109),Z1151,Z1151⟩,⟨Z2010,Z5809,Z2010,Z2010⟩,⟨(R u117 (R u86 Z2786 86) 117),(R (R Z6991 u64 64) u128 128),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4060 u15 15) u79 79),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1326,(R (R Z4940 u15 15) u79 79),Z1326,Z1326⟩,⟨(R u106 Z2182 106),Z6130,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 Z2941 121),Z7252,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4302,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 (R u86 Z1537 86) 96),(R (R (R Z5033 u15 15) u79 79) u109 109),(R u96 (R u86 Z1537 86) 96),(R u96 (R u86 Z1537 86) 96)⟩,⟨(R u47 Z2403 47),Z6414,(R u47 Z2403 47),(R u47 Z2403 47)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7622 u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R Z964 u91 91),(R Z4622 u109 109),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1825 4),Z5409,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2668,Z6719,Z2668,Z2668⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3591,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z1008 68),Z4686,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1871,(R Z5502 u91 91),Z1871,Z1871⟩,⟨Z2710,Z6781,Z2710,Z2710⟩⟩,⟨⟨(R u65 Z206 65),Z3858,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1192,(R Z4869 u78 78),Z1192,Z1192⟩,⟨Z2055,Z5859,Z2055,Z2055⟩,⟨(R u117 Z2844 117),Z7058,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4103 u15 15) u79 79),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1396,(R (R (R Z4963 u15 15) u79 79) u91 91),Z1396,Z1396⟩,⟨Z2224,(R (R Z6230 u64 64) u128 128),Z2224,Z2224⟩,⟨(R u121 Z2981 121),(R Z7358 u46 46),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z666,Z4378,Z666,Z666⟩,⟨(R u96 Z1643 96),(R (R Z5053 u15 15) u79 79),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R Z2502 u111 111),Z6498,(R Z2502 u111 111),(R Z2502 u111 111)⟩,⟨(R Z3263 u111 111),(R (R Z7704 u64 64) u128 128),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩,⟨⟨⟨Z35,Z3647,Z35,Z35⟩,⟨(R u117 Z1067 117),(R (R (R Z4734 u15 15) u78 78) u79 79),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1949 u46 46),Z5582,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2736 53),(R Z6865 u46 46),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u86 Z264 86),Z3882,(R u86 Z264 86),(R u86 Z264 86)⟩,⟨(R u86 Z1224 86),(R Z4890 u78 78),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2076,Z5974,Z2076,Z2076⟩,⟨Z2904,Z7118,Z2904,Z2904⟩⟩,⟨⟨(R Z514 u15 15),(R Z4196 u91 91),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1469,(R (R (R Z4994 u15 15) u79 79) u109 109),Z1469,Z1469⟩,⟨(R Z2265 u42 42),Z6302,(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨(R u121 Z3036 121),(R (R Z7467 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u65 Z840 65),Z4498,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1712,Z5255,Z1712,Z1712⟩,⟨Z2582,(R Z6586 u46 46),Z2582,Z2582⟩,⟨Z3376,(R (R Z7758 u64 64) u128 128),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3735,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u86 Z1125 86),(R Z4773 u78 78),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z1975,(R Z5730 u109 109),Z1975,Z1975⟩,⟨(R u53 Z2754 53),Z6940,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4024 u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1302,(R (R Z4926 u15 15) u79 79),Z1302,Z1302⟩,⟨(R u106 Z2163 106),Z6074,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u57 Z2929 57),(R (R Z7187 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4250,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1500,(R (R (R Z5021 u15 15) u79 79) u109 109),Z1500,Z1500⟩,⟨(R u106 Z2284 106),Z6362,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3094,(R (R Z7566 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨(R u86 Z903 86),(R Z4592 u109 109),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1789,Z5312,Z1789,Z1789⟩,⟨Z2645,(R (R Z6670 u64 64) u128 128),Z2645,Z2645⟩,⟨Z3428,(R (R (R Z7829 u46 46) u64 64) u128 128),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3801,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1160,(R Z4820 u78 78),Z1160,Z1160⟩,⟨Z2026,(R Z5821 u109 109),Z2026,Z2026⟩,⟨Z2806,(R Z7005 u46 46),Z2806,Z2806⟩⟩,⟨⟨(R u68 Z377 68),(R (R (R Z4064 u15 15) u79 79) u91 91),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1336,(R (R Z4945 u15 15) u79 79),Z1336,Z1336⟩,⟨(R u106 Z2186 106),(R Z6154 u46 46),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u121 Z2945 121),(R (R Z7264 u64 64) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z618,Z4310,Z618,Z618⟩,⟨Z1564,(R (R Z5037 u15 15) u79 79),Z1564,Z1564⟩,⟨(R u47 Z2409 47),Z6430,(R u47 Z2409 47),(R u47 Z2409 47)⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z7642 u64 64) u128 128),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R Z969 u91 91),(R Z4634 u109 109),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u4 Z1833 4),Z5414,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2683,Z6733,Z2683,Z2683⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3596,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1015 68),Z4697,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1900 117),(R Z5508 u91 91),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2716,(R (R Z6792 u64 64) u128 128),Z2716,Z2716⟩⟩,⟨⟨(R u65 Z213 65),Z3862,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u86 Z1209 86),(R Z4873 u78 78),(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨Z2059,Z5864,Z2059,Z2059⟩,⟨(R u117 Z2848 117),Z7071,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z440,(R (R Z4107 u15 15) u79 79),Z440,Z440⟩,⟨Z1409,(R (R Z4968 u15 15) u79 79),Z1409,Z1409⟩,⟨(R Z2236 u111 111),Z6242,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u57 Z3001 57),(R (R Z7387 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z4402,(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u96 Z1653 96),(R Z5193 u91 91),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R Z2506 u128 128),Z6526,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3331,(R (R Z7726 u64 64) u128 128),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3684,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u86 Z1108 86),(R (R (R Z4739 u15 15) u78 78) u79 79),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z1961,(R Z5686 u109 109),Z1961,Z1961⟩,⟨(R u117 Z2740 117),(R (R Z6877 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z291,(R Z3943 u109 109),Z291,Z291⟩,⟨(R u57 Z1239 57),(R Z4895 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2080,Z5994,Z2080,Z2080⟩,⟨(R Z2909 u128 128),(R Z7133 u46 46),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z523,Z4218,Z523,Z523⟩,⟨Z1473,(R (R Z4999 u15 15) u79 79),Z1473,Z1473⟩,⟨(R u106 Z2269 106),Z6314,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3052,(R (R Z7482 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u65 Z851 65),Z4518,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1738 u42 42),Z5296,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2602,(R (R Z6626 u64 64) u128 128),Z2602,Z2602⟩,⟨Z3386,(R (R (R Z7765 u46 46) u64 64) u128 128),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3741,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1129,(R Z4787 u78 78),Z1129,Z1129⟩,⟨Z1984,(R Z5793 u109 109),Z1984,Z1984⟩,⟨(R u53 Z2759 53),(R Z6967 u46 46),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4038 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1312,(R (R Z4931 u15 15) u79 79),Z1312,Z1312⟩,⟨(R u106 Z2173 106),(R (R Z6098 u64 64) u128 128),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z2933 121),Z7221,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4266,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1519,(R (R Z5025 u15 15) u79 79),Z1519,Z1519⟩,⟨(R u47 Z2308 47),Z6378,(R u47 Z2308 47),(R u47 Z2308 47)⟩,⟨(R Z3101 u128 128),Z7582,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z926,Z4600,Z926,Z926⟩,⟨Z1808,Z5360,Z1808,Z1808⟩,⟨Z2649,(R (R Z6686 u64 64) u128 128),Z2649,Z2649⟩,⟨Z3470,(R (R Z7842 u64 64) u128 128),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3823,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1165,(R Z4842 u78 78),Z1165,Z1165⟩,⟨Z2030,(R Z5828 u109 109),Z2030,Z2030⟩,⟨(R u53 Z2810 53),(R Z7018 u46 46),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z387,(R (R Z4076 u15 15) u79 79),Z387,Z387⟩,⟨Z1340,(R (R Z4949 u15 15) u79 79),Z1340,Z1340⟩,⟨(R u47 Z2190 47),Z6170,(R u47 Z2190 47),(R u47 Z2190 47)⟩,⟨(R u57 Z2950 57),(R (R (R Z7289 u46 46) u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R (R Z4338 u91 91) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨(R (R Z1574 u15 15) u32 32),(R (R Z5041 u15 15) u79 79),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R u47 Z2418 47),(R (R Z6448 u64 64) u128 128),(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨(R Z3183 u46 46),Z7662,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u4 Z978 4),Z4649,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1838 4),(R Z5430 u91 91),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2694,(R Z6744 u46 46),Z2694,Z2694⟩,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3574,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u4 Z987 4),Z4666,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1857 68),(R Z5480 u91 91),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2701,(R (R Z6763 u64 64) u128 128),Z2701,Z2701⟩⟩,⟨⟨(R u68 Z172 68),Z3830,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1176,(R Z4853 u78 78),Z1176,Z1176⟩,⟨Z2041,Z5839,Z2041,Z2041⟩,⟨(R u53 Z2821 53),(R (R (R Z7033 u46 46) u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4088 u15 15) u79 79),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1352,(R (R (R Z4955 u15 15) u79 79) u91 91),Z1352,Z1352⟩,⟨Z2197,Z6194,Z2197,Z2197⟩,⟨(R u121 Z2974 121),Z7323,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z654,(R Z4358 u91 91),Z654,Z654⟩,⟨(R (R Z1605 u79 79) u91 91),(R (R Z5046 u15 15) u79 79),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2472,(R Z6478 u46 46),Z2472,Z2472⟩,⟨Z3209,(R (R Z7681 u64 64) u128 128),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3620,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u53 Z1043 53),Z4708,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R Z1919 u109 109),Z5557,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u53 Z2724 53),(R (R Z6828 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z228,Z3875,Z228,Z228⟩,⟨(R u96 Z1216 96),(R Z4883 u78 78),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2065,Z5869,Z2065,Z2065⟩,⟨(R Z2880 u64 64),Z7087,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z466 u42 42),(R (R Z4116 u15 15) u79 79),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R u96 Z1432 96),(R (R Z4974 u15 15) u79 79),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R Z2241 u111 111),Z6274,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u57 Z3012 57),(R (R Z7422 u64 64) u128 128),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z784 u32 32),Z4470,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R (R u96 Z1658 96) u128 128),Z5207,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6546,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3352,Z7735,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3696,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u86 Z1116 86),(R (R (R Z4745 u15 15) u78 78) u79 79),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z1966,(R Z5717 u109 109),Z1966,Z1966⟩,⟨(R u117 Z2745 117),Z6899,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z328 u79 79),(R Z3988 u78 78),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u121 Z1271 121),(R Z4900 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2100 57),Z6022,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2917 57),(R (R Z7162 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4234,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1485,(R (R Z5005 u15 15) u79 79),Z1485,Z1485⟩,⟨Z2274,(R Z6334 u46 46),Z2274,Z2274⟩,⟨(R Z3075 u64 64),Z7513,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z887 u22 22),Z4530,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u106 Z1755 106),Z5302,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2610,Z6646,Z2610,Z2610⟩,⟨Z3415,(R (R Z7796 u64 64) u128 128),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3778,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1135,(R Z4797 u78 78),Z1135,Z1135⟩,⟨Z2004,Z5803,Z2004,Z2004⟩,⟨(R u117 (R u86 Z2783 86) 117),Z6980,(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4054 u15 15) u79 79),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1320,(R (R Z4936 u15 15) u79 79),Z1320,Z1320⟩,⟨(R u106 Z2178 106),Z6118,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 Z2938 121),(R (R Z7247 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4291,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u86 Z1531 86),(R (R (R Z5030 u15 15) u79 79) u109 109),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u106 Z2391 106),Z6402,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7601 u46 46),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z941,Z4614,Z941,Z941⟩,⟨Z1817,Z5405,Z1817,Z1817⟩,⟨Z2665,(R (R Z6710 u64 64) u128 128),Z2665,Z2665⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3585,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1002 68),Z4681,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1863 68),(R Z5498 u91 91),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2706,(R Z6775 u46 46),Z2706,Z2706⟩⟩,⟨⟨(R u1 Z180 1),Z3839,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1180,(R Z4857 u78 78),Z1180,Z1180⟩,⟨Z2047,Z5855,Z2047,Z2047⟩,⟨(R u117 Z2835 117),(R (R Z7052 u64 64) u128 128),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4096 u15 15) u79 79),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1365,(R (R (R Z4960 u15 15) u79 79) u91 91),Z1365,Z1365⟩,⟨Z2217,(R Z6218 u46 46),Z2217,Z2217⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z7349 u46 46),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z660,(R Z4367 u91 91),Z660,Z660⟩,⟨(R u96 Z1637 96),(R (R Z5050 u15 15) u79 79),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2495,(R (R Z6491 u64 64) u128 128),Z2495,Z2495⟩,⟨(R Z3259 u128 128),(R Z7693 u46 46),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3642,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z4722,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z1937,Z5571,Z1937,Z1937⟩,⟨(R u53 Z2731 53),(R Z6844 u46 46),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z250,Z3879,Z250,Z250⟩,⟨(R u86 Z1221 86),(R Z4887 u78 78),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2071,Z5962,Z2071,Z2071⟩,⟨Z2895,(R (R Z7106 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨(R u106 Z482 106),(R (R Z4120 u15 15) u79 79),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R Z1444 u91 91),(R (R Z4978 u15 15) u79 79),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2259,(R (R Z6292 u64 64) u128 128),Z2259,Z2259⟩,⟨(R u121 Z3026 121),(R Z7449 u46 46),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z811,Z4489,Z811,Z811⟩,⟨(R u65 Z1698 65),Z5232,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2560,(R (R Z6566 u64 64) u128 128),Z2560,Z2560⟩,⟨Z3359,Z7749,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3729,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u86 Z1122 86),(R (R (R Z4749 u15 15) u78 78) u79 79),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z1972,Z5723,Z1972,Z1972⟩,⟨(R u117 Z2750 117),Z6923,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z333 u79 79),(R (R Z4020 u78 78) u109 109),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1288,(R (R (R Z4922 u15 15) u79 79) u91 91),Z1288,Z1288⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6042,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z2926 57),(R (R Z7172 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4246,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1497,(R (R Z5009 u15 15) u79 79),Z1497,Z1497⟩,⟨(R u106 Z2280 106),Z6350,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3088,(R (R Z7538 u64 64) u128 128),Z3088,Z3088⟩⟩,⟨⟨(R u86 Z897 86),Z4550,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1782,Z5306,Z1782,Z1782⟩,⟨Z2634,(R Z6658 u46 46),Z2634,Z2634⟩,⟨Z3424,(R Z7819 u46 46),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3787,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1155,(R (R Z4806 u78 78) u91 91),Z1155,Z1155⟩,⟨Z2013,Z5811,Z2013,Z2013⟩,⟨(R u117 Z2787 117),Z6992,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z371 68),(R (R (R Z4061 u15 15) u79 79) u91 91),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1328,(R (R Z4941 u15 15) u79 79),Z1328,Z1328⟩,⟨(R u106 Z2183 106),Z6142,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u121 Z2942 121),(R Z7253 u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z595,Z4303,Z595,Z595⟩,⟨(R u96 Z1539 96),(R (R (R Z5034 u15 15) u79 79) u109 109),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u47 Z2404 47),Z6418,(R u47 Z2404 47),(R u47 Z2404 47)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7626 u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z966,(R Z4626 u109 109),Z966,Z966⟩,⟨(R u4 Z1827 4),Z5411,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2669,Z6722,Z2669,Z2669⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3593,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1010 68),Z4690,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1874 53),(R Z5505 u91 91),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2713,Z6783,Z2713,Z2713⟩⟩,⟨⟨(R u65 Z207 65),Z3859,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z4870 u78 78),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2056,Z5860,Z2056,Z2056⟩,⟨(R u117 Z2845 117),(R Z7064 u46 46),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4104 u15 15) u79 79),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1398,(R (R (R Z4964 u15 15) u79 79) u91 91),Z1398,Z1398⟩,⟨Z2225,(R (R Z6232 u64 64) u128 128),Z2225,Z2225⟩,⟨(R u121 (R u106 Z2982 106) 121),Z7360,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨Z669,Z4386,Z669,Z669⟩,⟨(R u96 Z1644 96),(R (R Z5054 u15 15) u79 79),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R Z2503 u111 111) u128 128),Z6506,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,⟨Z3317,(R (R Z7711 u64 64) u128 128),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3649,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1069 117),(R (R (R Z4735 u15 15) u78 78) u79 79),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1952,Z5583,Z1952,Z1952⟩,⟨(R u117 Z2737 117),(R (R Z6873 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u86 Z270 86),Z3883,(R u86 Z270 86),(R u86 Z270 86)⟩,⟨(R u96 Z1226 96),(R Z4891 u78 78),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2077,Z5978,Z2077,Z2077⟩,⟨(R Z2906 u128 128),Z7119,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R Z515 u15 15),Z4198,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1470,(R (R Z4995 u15 15) u79 79),Z1470,Z1470⟩,⟨(R Z2266 u42 42),Z6305,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 Z3037 121),(R (R Z7473 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u65 Z843 65),Z4502,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1734 u42 42),Z5266,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2585,Z6594,Z2585,Z2585⟩,⟨Z3382,(R Z7759 u46 46),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3737,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u86 Z1126 86),(R (R Z4776 u78 78) u109 109),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z1976,(R Z5731 u109 109),Z1976,Z1976⟩,⟨(R u53 Z2755 53),(R (R Z6945 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4026 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1305,(R (R Z4928 u15 15) u79 79),Z1305,Z1305⟩,⟨(R u106 Z2164 106),Z6078,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2930 121),Z7191,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4252,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1506,(R (R Z5022 u15 15) u79 79),Z1506,Z1506⟩,⟨Z2285,Z6366,Z2285,Z2285⟩,⟨Z3098,(R Z7574 u46 46),Z3098,Z3098⟩⟩,⟨⟨(R u86 Z908 86),Z4594,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1790,(R Z5326 u91 91),Z1790,Z1790⟩,⟨Z2646,(R (R Z6672 u64 64) u128 128),Z2646,Z2646⟩,⟨Z3430,(R (R Z7832 u64 64) u128 128),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3803,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1161,(R Z4822 u78 78),Z1161,Z1161⟩,⟨(R Z2027 u111 111),(R Z5822 u109 109),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u53 Z2807 53),Z7007,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4066 u15 15) u79 79),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1337,(R (R Z4946 u15 15) u79 79),Z1337,Z1337⟩,⟨(R u106 Z2187 106),Z6162,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z2946,(R (R Z7277 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨Z619,(R Z4314 u91 91),Z619,Z619⟩,⟨Z1566,(R (R Z5038 u15 15) u79 79),Z1566,Z1566⟩,⟨(R u47 Z2412 47),(R Z6434 u46 46),(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨(R Z3180 u64 64),(R (R Z7651 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z970,(R Z4638 u109 109),Z970,Z970⟩,⟨(R u4 Z1834 4),Z5417,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2684,Z6734,Z2684,Z2684⟩,Z3538⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3601,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1016 68),Z4698,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1903 117),Z5529,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2717,Z6796,Z2717,Z2717⟩⟩,⟨⟨(R u65 Z214 65),Z3866,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u96 (R u86 Z1210 86) 96),(R Z4874 u78 78),(R u96 (R u86 Z1210 86) 96),(R u96 (R u86 Z1210 86) 96)⟩,⟨Z2060,Z5865,Z2060,Z2060⟩,⟨Z2857,Z7072,Z2857,Z2857⟩⟩,⟨⟨Z452,(R (R Z4108 u15 15) u79 79),Z452,Z452⟩,⟨(R Z1415 u32 32),(R (R Z4970 u15 15) u79 79),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2237 u111 111),Z6250,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u57 Z3002 57),(R (R Z7391 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z780 u15 15),Z4406,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R (R u96 Z1654 96) u128 128),Z5194,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6530 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3335,(R (R (R Z7729 u46 46) u64 64) u128 128),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3689,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u86 Z1110 86),(R (R (R Z4740 u15 15) u78 78) u79 79),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z1962,Z5691,Z1962,Z1962⟩,⟨(R u117 Z2741 117),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z302 u15 15),Z3963,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u57 Z1242 57),(R Z4896 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2081,Z6002,Z2081,Z2081⟩,⟨(R Z2910 u128 128),Z7135,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4220,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1474,(R (R Z5000 u15 15) u79 79),Z1474,Z1474⟩,⟨(R u106 Z2270 106),Z6318,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3066,(R Z7484 u46 46),Z3066,Z3066⟩⟩,⟨⟨Z859,Z4520,Z859,Z859⟩,⟨(R u106 Z1743 106),Z5297,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2605,(R (R Z6628 u64 64) u128 128),Z2605,Z2605⟩,⟨Z3388,(R (R Z7768 u64 64) u128 128),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3756,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1130,(R (R Z4791 u78 78) u109 109),Z1130,Z1130⟩,⟨(R u47 Z1986 47),(R Z5794 u109 109),(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u53 Z2761 53),Z6969,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4039 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1315,(R (R Z4932 u15 15) u79 79),Z1315,Z1315⟩,⟨(R u106 Z2174 106),(R (R Z6100 u64 64) u128 128),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 Z2934 121),(R (R Z7226 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4270,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R Z1526 u22 22) u32 32),(R (R Z5026 u15 15) u79 79),(R (R Z1526 u22 22) u32 32),(R (R Z1526 u22 22) u32 32)⟩,⟨(R Z2320 u46 46),Z6382,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3102,(R (R Z7587 u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨Z932,Z4604,Z932,Z932⟩,⟨Z1813,(R Z5395 u109 109),Z1813,Z1813⟩,⟨Z2659,(R (R Z6688 u64 64) u128 128),Z2659,Z2659⟩,⟨Z3471,(R (R (R Z7845 u46 46) u64 64) u128 128),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3826,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1166,(R Z4847 u78 78),Z1166,Z1166⟩,⟨Z2032,(R Z5831 u109 109),Z2032,Z2032⟩,⟨(R u53 Z2817 53),(R (R Z7021 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4080 u15 15) u79 79),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1343,(R (R Z4950 u15 15) u79 79),Z1343,Z1343⟩,⟨Z2191,Z6174,Z2191,Z2191⟩,⟨(R u57 Z2951 57),(R (R Z7292 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R Z4342 u91 91),(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨(R u96 Z1581 96),(R (R Z5042 u15 15) u79 79),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2454,Z6450,Z2454,Z2454⟩,⟨(R Z3205 u128 128),(R (R Z7666 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u4 Z980 4),Z4650,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1848 68),(R Z5463 u91 91),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2695,Z6746,Z2695,Z2695⟩,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3575,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z989 4),Z4670,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1859 68),(R Z5492 u91 91),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2703,Z6764,Z2703,Z2703⟩⟩,⟨⟨(R u68 Z173 68),Z3833,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1177,(R Z4854 u78 78),Z1177,Z1177⟩,⟨Z2042,Z5841,Z2042,Z2042⟩,⟨(R u53 Z2822 53),(R (R Z7036 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4090 u15 15) u79 79) u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1358,(R (R (R Z4957 u15 15) u79 79) u91 91),Z1358,Z1358⟩,⟨Z2198,Z6206,Z2198,Z2198⟩,⟨(R u121 (R u106 Z2975 106) 121),Z7334,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨Z655,(R Z4362 u91 91),Z655,Z655⟩,⟨(R u96 Z1633 96),(R (R Z5047 u15 15) u79 79),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6486,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3211,(R (R (R Z7684 u46 46) u64 64) u128 128),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3633,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 (R u86 Z1053 86) 117),Z4714,(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z1924,(R Z5564 u109 109),Z1924,Z1924⟩,⟨(R u53 Z2725 53),Z6829,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z237,Z3876,Z237,Z237⟩,⟨(R u96 Z1217 96),(R Z4884 u78 78),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2066,Z5871,Z2066,Z2066⟩,⟨(R Z2881 u64 64),(R Z7091 u46 46),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z469,(R (R Z4117 u15 15) u79 79),Z469,Z469⟩,⟨(R u96 Z1433 96),(R (R Z4975 u15 15) u79 79),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2242,(R Z6278 u46 46),Z2242,Z2242⟩,⟨(R u57 Z3013 57),Z7428,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u96 Z803 96),Z4478,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u1 Z1663 1),(R Z5219 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6550,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3353,Z7736,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3725,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u86 Z1118 86),(R (R (R Z4746 u15 15) u78 78) u79 79),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z1968,Z5718,Z1968,Z1968⟩,⟨(R u117 Z2747 117),(R (R Z6900 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z329 u79 79),(R Z4004 u78 78),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u121 Z1279 121),(R Z4901 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2102 57),(R (R Z6026 u64 64) u128 128),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2918 57),(R (R Z7166 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4238,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1487,(R (R Z5006 u15 15) u79 79),Z1487,Z1487⟩,⟨Z2276,Z6342,Z2276,Z2276⟩,⟨Z3076,(R (R Z7521 u64 64) u128 128),Z3076,Z3076⟩⟩,⟨⟨Z888,Z4538,Z888,Z888⟩,⟨Z1761,Z5303,Z1761,Z1761⟩,⟨Z2611,(R (R Z6650 u64 64) u128 128),Z2611,Z2611⟩,⟨Z3417,(R (R Z7807 u64 64) u128 128),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3780,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1137,(R Z4798 u78 78),Z1137,Z1137⟩,⟨Z2007,Z5804,Z2007,Z2007⟩,⟨(R u117 Z2784 117),(R (R Z6981 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4056 u15 15) u79 79),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1322,(R (R (R Z4937 u15 15) u79 79) u91 91),Z1322,Z1322⟩,⟨(R u106 Z2180 106),Z6122,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 Z2939 121),Z7248,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4294,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1533,(R (R (R Z5031 u15 15) u79 79) u109 109),Z1533,Z1533⟩,⟨(R (R Z2398 u78 78) u109 109),Z6406,(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7604 u64 64) u128 128),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z942,Z4618,Z942,Z942⟩,⟨Z1818,Z5407,Z1818,Z1818⟩,⟨Z2666,Z6716,Z2666,Z2666⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3586,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1004 68),Z4682,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1864 68),(R Z5500 u91 91),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2707,Z6777,Z2707,Z2707⟩⟩,⟨⟨(R u1 Z186 1),Z3841,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1182,(R Z4858 u78 78),Z1182,Z1182⟩,⟨Z2050,Z5856,Z2050,Z2050⟩,⟨(R u117 Z2836 117),Z7053,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4098 u15 15) u79 79),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1367,(R (R (R Z4961 u15 15) u79 79) u91 91),Z1367,Z1367⟩,⟨Z2219,Z6226,Z2219,Z2219⟩,⟨(R u121 Z2979 121),(R (R Z7352 u64 64) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z663,(R Z4368 u91 91),Z663,Z663⟩,⟨(R u96 Z1638 96),(R (R Z5051 u15 15) u79 79),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2498,(R (R Z6492 u64 64) u128 128),Z2498,Z2498⟩,⟨(R (R Z3260 u111 111) u128 128),(R (R Z7696 u64 64) u128 128),(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3644,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1062 117),Z4726,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1945 u46 46),Z5573,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2732 53),(R (R Z6847 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z251 u22 22),Z3880,(R Z251 u22 22),(R Z251 u22 22)⟩,⟨(R u96 (R u86 Z1222 86) 96),(R Z4888 u78 78),(R u96 (R u86 Z1222 86) 96),(R u96 (R u86 Z1222 86) 96)⟩,⟨Z2072,Z5966,Z2072,Z2072⟩,⟨Z2897,Z7109,Z2897,Z2897⟩⟩,⟨⟨(R Z487 u78 78),Z4190,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1447,(R (R Z4991 u15 15) u79 79),Z1447,Z1447⟩,⟨(R Z2263 u42 42),Z6294,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u121 Z3027 121),(R (R Z7452 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u1 Z814 1),Z4490,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1700 65),Z5233,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2576,(R (R Z6568 u64 64) u128 128),Z2576,Z2576⟩,⟨Z3373,(R Z7750 u46 46),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3732,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u86 Z1123 86),(R (R (R Z4750 u15 15) u78 78) u79 79),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z1973,Z5724,Z1973,Z1973⟩,⟨(R u117 Z2751 117),(R (R Z6931 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z334,(R Z4021 u78 78),Z334,Z334⟩,⟨Z1299,(R (R Z4923 u15 15) u79 79),Z1299,Z1299⟩,⟨(R u121 Z2123 121),Z6054,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2927 57),Z7173,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4247,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1498,(R (R Z5010 u15 15) u79 79),Z1498,Z1498⟩,⟨(R u106 Z2281 106),Z6354,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3092,(R (R Z7556 u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨Z899,Z4552,Z899,Z899⟩,⟨Z1787,Z5309,Z1787,Z1787⟩,⟨Z2635,Z6666,Z2635,Z2635⟩,⟨Z3425,(R (R Z7822 u64 64) u128 128),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3789,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1157,(R (R Z4809 u78 78) u91 91),Z1157,Z1157⟩,⟨(R Z2024 u111 111),Z5812,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u117 (R u86 Z2788 86) 117),Z6999,(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u68 Z372 68),(R (R (R Z4062 u15 15) u79 79) u91 91),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1331,(R (R Z4943 u15 15) u79 79),Z1331,Z1331⟩,⟨(R u106 Z2184 106),Z6146,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u121 Z2943 121),(R (R Z7256 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z599,Z4306,Z599,Z599⟩,⟨(R u96 (R u86 Z1541 86) 96),(R (R (R Z5035 u15 15) u79 79) u109 109),(R u96 (R u86 Z1541 86) 96),(R u96 (R u86 Z1541 86) 96)⟩,⟨(R u47 Z2406 47),Z6422,(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R (R Z7629 u46 46) u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R Z967 u91 91),(R Z4628 u109 109),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1828 4),Z5412,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2671,(R (R Z6730 u64 64) u128 128),Z2671,Z2671⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3594,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1012 68),Z4692,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1879 53),(R Z5506 u91 91),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2714,Z6787,Z2714,Z2714⟩⟩,⟨⟨(R u65 Z208 65),Z3860,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1207 u32 32),(R Z4871 u78 78),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2057,Z5861,Z2057,Z2057⟩,⟨(R u117 Z2846 117),Z7066,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4105 u15 15) u79 79),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1403,(R (R (R Z4965 u15 15) u79 79) u91 91),Z1403,Z1403⟩,⟨Z2230,Z6234,Z2230,Z2230⟩,⟨Z2999,(R (R Z7361 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R Z678 u46 46),(R Z4390 u109 109),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u96 Z1646 96),(R (R Z5055 u15 15) u79 79),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R Z2504 u111 111) u128 128),Z6510,(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩,⟨Z3319,(R (R Z7722 u64 64) u128 128),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3651,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u86 Z1103 86),(R (R (R (R Z4736 u15 15) u78 78) u79 79) u91 91),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z1954,Z5585,Z1954,Z1954⟩,⟨(R u117 Z2738 117),(R Z6874 u46 46),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z276 u78 78),Z3884,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u96 Z1228 96),(R Z4892 u78 78),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2078,Z5986,Z2078,Z2078⟩,⟨(R Z2907 u128 128),(R (R Z7127 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z517,Z4206,Z517,Z517⟩,⟨Z1471,(R (R Z4997 u15 15) u79 79),Z1471,Z1471⟩,⟨Z2267,Z6306,Z2267,Z2267⟩,⟨(R u121 Z3039 121),Z7477,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z845 65),Z4506,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1735,Z5283,Z1735,Z1735⟩,⟨Z2598,(R (R Z6598 u64 64) u128 128),Z2598,Z2598⟩,⟨Z3384,(R (R Z7762 u64 64) u128 128),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3738,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u86 Z1127 86),(R Z4782 u78 78),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z1977,Z5737,Z1977,Z1977⟩,⟨(R u53 Z2756 53),Z6957,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4032 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1310,(R (R (R Z4929 u15 15) u79 79) u109 109),Z1310,Z1310⟩,⟨(R u106 Z2166 106),Z6082,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 Z2931 121),(R (R Z7201 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4254 u91 91),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1507,(R (R Z5023 u15 15) u79 79),Z1507,Z1507⟩,⟨Z2287,Z6370,Z2287,Z2287⟩,⟨(R Z3099 u128 128),(R (R Z7577 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z914,Z4596,Z914,Z914⟩,⟨Z1796,Z5336,Z1796,Z1796⟩,⟨Z2647,(R Z6674 u46 46),Z2647,Z2647⟩,⟨Z3456,(R (R Z7836 u64 64) u128 128),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3805,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1162,(R Z4825 u78 78),Z1162,Z1162⟩,⟨(R Z2028 u111 111),(R Z5824 u109 109),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u53 Z2808 53),(R (R Z7008 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4068 u15 15) u79 79),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1338,(R (R Z4947 u15 15) u79 79),Z1338,Z1338⟩,⟨(R u106 Z2188 106),(R (R Z6166 u64 64) u128 128),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u57 Z2947 57),(R (R Z7282 u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4326 u91 91),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1568,(R (R Z5039 u15 15) u79 79),Z1568,Z1568⟩,⟨(R u47 Z2413 47),Z6442,(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7656 u46 46),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z973 4),(R Z4642 u109 109),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1836 4),(R (R Z5423 u91 91) u109 109),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2690,Z6737,Z2690,Z2690⟩,Z3539⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3603,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1023,Z4699,Z1023,Z1023⟩,⟨(R u117 Z1907 117),Z5533,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2718,Z6809,Z2718,Z2718⟩⟩,⟨⟨(R u65 Z218 65),Z3868,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u86 Z1211 86),(R Z4875 u78 78),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨Z2061,Z5866,Z2061,Z2061⟩,⟨Z2859,(R Z7078 u46 46),Z2859,Z2859⟩⟩,⟨⟨Z461,(R (R Z4110 u15 15) u79 79),Z461,Z461⟩,⟨(R Z1419 u32 32),(R (R (R Z4971 u15 15) u79 79) u109 109),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R Z2238 u111 111),Z6254,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u57 Z3003 57),(R (R (R Z7394 u46 46) u64 64) u128 128),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),Z4410,(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨(R (R u96 Z1655 96) u128 128),Z5202,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6532 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3337,(R (R Z7732 u64 64) u128 128),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3690,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u86 Z1113 86),(R (R (R Z4742 u15 15) u78 78) u79 79),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z1963,Z5693,Z1963,Z1963⟩,⟨(R u117 Z2742 117),(R (R Z6883 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z303 u15 15),(R (R (R Z3976 u15 15) u78 78) u79 79),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u57 Z1248 57),(R Z4897 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2082,Z6006,Z2082,Z2082⟩,⟨(R Z2911 u128 128),(R (R Z7136 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4222 u109 109),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1476,(R (R Z5001 u15 15) u79 79),Z1476,Z1476⟩,⟨(R u106 Z2271 106),Z6322,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3072,(R (R (R Z7485 u46 46) u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨Z864,(R Z4522 u109 109),Z864,Z864⟩,⟨(R u106 Z1749 106),Z5298,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2607,Z6630,Z2607,Z2607⟩,⟨Z3390,(R (R Z7786 u64 64) u128 128),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3759,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1131,(R Z4792 u78 78),Z1131,Z1131⟩,⟨Z1990,(R Z5795 u109 109),Z1990,Z1990⟩,⟨(R u117 Z2780 117),(R (R Z6970 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4041 u78 78),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1316,(R (R Z4933 u15 15) u79 79),Z1316,Z1316⟩,⟨(R u106 Z2175 106),Z6106,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u121 Z2935 121),(R (R Z7237 u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4278,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1527 96),(R (R Z5027 u15 15) u79 79),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u106 Z2385 106),(R Z6386 u46 46),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R Z3103 u128 128),Z7588,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z935,Z4606,Z935,Z935⟩,⟨Z1814,Z5401,Z1814,Z1814⟩,⟨Z2660,(R Z6694 u46 46),Z2660,Z2660⟩,⟨Z3472,(R (R Z7848 u64 64) u128 128),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3827,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1167,(R Z4850 u78 78),Z1167,Z1167⟩,⟨Z2033,(R Z5834 u109 109),Z2033,Z2033⟩,⟨(R u53 Z2818 53),(R Z7023 u46 46),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4085 u15 15) u79 79),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1346,(R (R Z4951 u15 15) u79 79),Z1346,Z1346⟩,⟨Z2193,Z6182,Z2193,Z2193⟩,⟨(R u57 Z2953 57),Z7297,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4346 u91 91),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u96 Z1583 96),(R (R Z5043 u15 15) u79 79),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u47 Z2459 47),Z6454,(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨(R Z3206 u128 128),Z7671,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u4 Z982 4),Z4652,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1851 68),(R Z5476 u91 91),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2697,(R (R Z6747 u64 64) u128 128),Z2697,Z2697⟩,Z3547⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32917 ok32917)
