import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s41104 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1153060609606910140) (lf 140748628738068) (lf 90117)) (node (lf 12013887651) (lf 11677319173) (lf 140751447769168) (lf 12013887651)) (node (lf 32439015923739) (lf 981880384332185646) (lf 32439015923739) (lf 32439015923739)) (node (lf 1126020317460381850) (lf 1044959917650018318) (lf 1126020317460381850) (lf 1126020317460381850))) (node (node (lf 1384593) (lf 3162395) (lf 7674638252865355120666) (lf 1384593)) (node (lf 15637749925) (lf 983047) (lf 15637749925) (lf 15637749925)) (node (lf 1613893) (lf 8043744286519220420662) (lf 1613893) (lf 1613893)) (node (lf 128108474179749) (lf 1022424878559035428) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 11879456909) (lf 3260743) (lf 828752497564123172) (lf 11879456909)) (node (lf 91277957943849737030778894) (lf 138547525812344) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 51132727140365) (lf 125358956118106) (lf 51132727140365) (lf 51132727140365)) (node (lf 1859787) (lf 1022431477373730878) (lf 1859787) (lf 1859787))) (node (node (lf 12550660251) (lf 3457393) (lf 96763332231216) (lf 12550660251)) (node (lf 93091568025198314593337364) (lf 138549069316216) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5973254165) (lf 8486511200076538052698) (lf 5973254165) (lf 5973254165)) (node (lf 1859795) (lf 882782499087351820) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1204359) (lf 1153061709118554302) (lf 140750105313300) (lf 1204359)) (node (lf 125905692598437) (lf 1035926879268028468) (lf 125905692598437) (lf 125905692598437)) (node (lf 33539064504365) (lf 125356405981236) (lf 33539064504365) (lf 33539064504365)) (node (lf 69825364451415) (lf 15234482196) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 13624254603) (lf 3326245) (lf 1153012774809681952) (lf 13624254603)) (node (lf 11745452171) (lf 981902375437156438) (lf 11745452171) (lf 11745452171)) (node (lf 12027736550504451858438) (lf 1035927977907241014) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 9076870068535266394310) (lf 1022435873809694758) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 945853788618670227) (lf 3490133) (lf 792724800056721446) (lf 945853788618670227)) (node (lf 8781505959783715651726) (lf 1144013272002838580) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1062963875027697804) (lf 139653278580836) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16980484325) (lf 124808529150032) (lf 16980484325) (lf 16980484325))) (node (node (lf 12684894349) (lf 3187075) (lf 1153040264211398712) (lf 12684894349)) (node (lf 31339772796951) (lf 9371765739143089799212) (lf 31339772796951) (lf 31339772796951)) (node (lf 103367511432038939215151126) (lf 1144039658134306916) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980549813) (lf 140747017977870) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 1351813) (lf 3547567) (lf 7305631311597431685142) (lf 1351813)) (node (lf 88859811120682653817520134) (lf 1135007170716205110) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1135011022429913260) (lf 9371927873127721943092) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 106389051217826615441096736) (lf 1022408385213284378) (lf 106389051217826615441096736) (lf 106389051217826615441096736))) (node (node (lf 13758505101) (lf 3309873) (lf 1153024869437767712) (lf 13758505101)) (node (lf 97318390292621) (lf 1026940570734198874) (lf 97318390292621) (lf 97318390292621)) (node (lf 7047028805) (lf 12483231802) (lf 7047028805) (lf 7047028805)) (node (lf 66528037642281) (lf 1022420481854636088) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 118209782210711) (lf 3162463) (lf 1044926379995152422) (lf 118209782210711)) (node (lf 797232803100295312) (lf 14362591318) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 62128917192781) (lf 981896876469731404) (lf 62128917192781) (lf 62128917192781)) (node (lf 16040911023) (lf 140753059471464) (lf 16040911023) (lf 16040911023))) (node (node (lf 105014031999119) (lf 100064484048903) (lf 140750105575484) (lf 105014031999119)) (node (lf 100617327796375) (lf 1026915280557473836) (lf 100617327796375) (lf 100617327796375)) (node (lf 1777753) (lf 1022401787203895308) (lf 1777753) (lf 1777753)) (node (lf 17114783927) (lf 1153022669206519822) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 204817) (lf 3244303) (lf 1153029266813255702) (lf 204817)) (node (lf 2751782949) (lf 14630838362) (lf 2751782949) (lf 2751782949)) (node (lf 140200551768223) (lf 117659958689846) (lf 140200551768223) (lf 140200551768223)) (node (lf 811043) (lf 1022424878290599968) (lf 811043) (lf 811043))) (node (node (lf 1187857) (lf 3391803) (lf 1153040262600785952) (lf 1187857)) (node (lf 8707655931444491223180) (lf 1144037459110920199) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6107521091) (lf 123158993305676) (lf 6107521091) (lf 6107521091)) (node (lf 909411) (lf 882808887701962812) (lf 909411) (lf 909411))) (node (node (lf 5973155865) (lf 3408231) (lf 8560145030894435418160) (lf 5973155865)) (node (lf 12550856883) (lf 1144031963700510806) (lf 12550856883) (lf 12550856883)) (node (lf 712787) (lf 9372081008709192351820) (lf 712787) (lf 712787)) (node (lf 974899) (lf 8560009903114404757516) (lf 974899) (lf 974899))) (node (node (lf 15100813471) (lf 138549069406332) (lf 1044942872669552708) (lf 15100813471)) (node (lf 94300641405253634983526424) (lf 112161863598126) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 123159866572952) (lf 140754333827084) (lf 123159866572952) (lf 123159866572952)) (node (lf 2089211) (lf 84668569567252) (lf 2089211) (lf 2089211))))) (node (node (node (node (lf 286727) (lf 69826438225983) (lf 96763197653012) (lf 286727)) (node (lf 29140078370853) (lf 963865986829303854) (lf 140751984640088) (lf 29140078370853)) (node (lf 94905178115550791936065562) (lf 9298194936729743179822) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 68725987057755) (lf 124805307432980) (lf 68725987057755) (lf 68725987057755))) (node (node (lf 1646761) (lf 3178785) (lf 1153024869035114522) (lf 1646761)) (node (lf 1400875) (lf 16912449543) (lf 1400875) (lf 1400875)) (node (lf 97926681079912863791333380) (lf 963870383332311094) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8707908163813707907236) (lf 124805576359972) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 14027202705) (lf 3440973) (lf 1153024869706203172) (lf 14027202705)) (node (lf 97318524477583) (lf 1144052852273938439) (lf 97318524477583) (lf 97318524477583)) (node (lf 100344827939109294114947084) (lf 138553095848026) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9224444023323630321834) (lf 1022431477776384068) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 12550627467) (lf 3391859) (lf 140749300285488) (lf 12550627467)) (node (lf 103916265447589) (lf 98967589650476) (lf 103916265447589) (lf 103916265447589)) (node (lf 12544308438262308438036) (lf 1026940569861783642) (lf 12544308438262308438036) (lf 12544308438262308438036)) (node (lf 2007157) (lf 1153035863212032012) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1335435) (lf 17249059068) (lf 140750642249748) (lf 1335435)) (node (lf 8412490009117514285188) (lf 1144013269854748679) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1423171021246464044) (lf 138550545711156) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 1843297) (lf 1022407285433204758) (lf 1843297) (lf 1843297))) (node (node (lf 11476885643) (lf 3309863) (lf 7969786161343779700768) (lf 11476885643)) (node (lf 1417261) (lf 1026938371710943318) (lf 1417261) (lf 1417261)) (node (lf 14430036163) (lf 1135007169977909302) (lf 14430036163) (lf 14430036163)) (node (lf 1908841) (lf 140752723427366) (lf 1908841) (lf 1908841))) (node (node (lf 1237015) (lf 3490135) (lf 8560118003799113007142) (lf 1237015)) (node (lf 62125695688749) (lf 981884784928833590) (lf 62125695688749) (lf 62125695688749)) (node (lf 14027415695) (lf 139653412798566) (lf 14027415695) (lf 14027415695)) (node (lf 16980484269) (lf 118753900331096) (lf 16980484269) (lf 16980484269))) (node (node (lf 103364831690892) (lf 3416479) (lf 140749837156408) (lf 103364831690892)) (node (lf 31339772698647) (lf 119858310889516) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441748119) (lf 1144040757645934694) (lf 119311441748119) (lf 119311441748119)) (node (lf 8523817079) (lf 6493974567954688507918) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 188423) (lf 3227913) (lf 7674584207470803320854) (lf 188423)) (node (lf 100617059377319) (lf 918836587491065914) (lf 100617059377319) (lf 100617059377319)) (node (lf 69823216705583) (lf 9371972909123995729972) (lf 69823216705583) (lf 69823216705583)) (node (lf 123709622460577) (lf 1022424877887946778) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1215980696489771014) (lf 3473717) (lf 882793494069411872) (lf 1215980696489771014)) (node (lf 103915728511141) (lf 119855693824090) (lf 103915728511141) (lf 103915728511141)) (node (lf 13490512069) (lf 9298077849736501100602) (lf 13490512069) (lf 13490512069)) (node (lf 128108608659625) (lf 1022425979412856888) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 7896026205551489900678) (lf 3342687) (lf 7231952435987167510576) (lf 7896026205551489900678)) (node (lf 1466419) (lf 15436333158) (lf 1466419) (lf 1466419)) (node (lf 12396644407632368042000) (lf 9298167931624653324364) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 62129856913489) (lf 1152999579327774732) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 855771900802187406) (lf 1294469) (lf 891817185998585918) (lf 855771900802187406)) (node (lf 9076653869361651925158) (lf 1144008871808794668) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120967257) (lf 792710506875322380) (lf 8120967257) (lf 8120967257)) (node (lf 66528440295481) (lf 1153030365788028942) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 598041) (lf 3178773) (lf 1153035863883120662) (lf 598041)) (node (lf 3288670245) (lf 15033491552) (lf 3288670245) (lf 3288670245)) (node (lf 1144019321196232862) (lf 126456051843126) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1859747) (lf 1022435873407041568) (lf 1859747) (lf 1859747))) (node (node (lf 5435957263) (lf 3522875) (lf 1044923081460269088) (lf 5435957263)) (node (lf 1433647) (lf 125352379449351) (lf 1433647) (lf 1433647)) (node (lf 14698520779) (lf 13691191372) (lf 14698520779) (lf 14698520779)) (node (lf 811083) (lf 936852083230507068) (lf 811083) (lf 811083))) (node (node (lf 12416458905) (lf 3178857) (lf 882802290296651824) (lf 12416458905)) (node (lf 12550824083) (lf 1144034162723766362) (lf 12550824083) (lf 12550824083)) (node (lf 14430134467) (lf 1008923971792142422) (lf 14430134467) (lf 14430134467)) (node (lf 111830139851395718072385586) (lf 7231916387398939181068) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1008894837821472912) (lf 810742499852582956) (lf 8560226107782356140102) (lf 1008894837821472912)) (node (lf 833265998702641304) (lf 125356003328046) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 51133398212635) (lf 1022405085873045518) (lf 51133398212635) (lf 51133398212635)) (node (lf 68726792364093) (lf 891800691847462932) (lf 68726792364093) (lf 68726792364093))))) (node (node (node (node (lf 286739) (lf 14093884496544365527102) (lf 101161244229652) (lf 286739)) (node (lf 88253503491431971867082756) (lf 819754097153851444) (lf 140753058463836) (lf 88253503491431971867082756)) (node (lf 105015911276699) (lf 8412535051706494795828) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510321741) (lf 124806918242324) (lf 6510321741) (lf 6510321741))) (node (node (lf 1812045835) (lf 3326241) (lf 140747823874074) (lf 1812045835)) (node (lf 3959808043) (lf 17046683655) (lf 3959808043) (lf 3959808043)) (node (lf 8412634141899923931268) (lf 981884782378696758) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 57731273252903) (lf 1022413883576811558) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 3422724115) (lf 3211601) (lf 936838888621211684) (lf 3422724115)) (node (lf 131403519221903) (lf 94568604106796) (lf 131403519221903) (lf 131403519221903)) (node (lf 112713566560397) (lf 15033303136) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584194637) (lf 1044959921273897028) (lf 7584194637) (lf 7584194637))) (node (node (lf 120407194820755) (lf 3539315) (lf 1153024871048380472) (lf 120407194820755)) (node (lf 9002857885867424759972) (lf 8486313016404165951532) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48934106587207) (lf 9372081016405773746266) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121131061) (lf 140746884366348) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 1597603) (lf 17249042656) (lf 140751447654420) (lf 1597603)) (node (lf 1368103) (lf 12214919222) (lf 1368103) (lf 1368103)) (node (lf 139100906021045) (lf 918833287546896436) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332690018385) (lf 1022424877619511318) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 9887652990688889487364) (lf 3457325) (lf 1153018272367902752) (lf 9887652990688889487364)) (node (lf 26941055082509) (lf 117656804786262) (lf 26941055082509) (lf 26941055082509)) (node (lf 8486466154191170060422) (lf 9372080996614564446262) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129454243913) (lf 972874283179769904) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 10256777044238889312262) (lf 3342681) (lf 7674701309857208188966) (lf 10256777044238889312262)) (node (lf 62125695672337) (lf 12483543098) (lf 62125695672337) (lf 62125695672337)) (node (lf 16040648847) (lf 16912449656) (lf 16040648847) (lf 16040648847)) (node (lf 7584211047) (lf 140751984681048) (lf 7584211047) (lf 7584211047))) (node (node (lf 88521357615247) (lf 3539325) (lf 882808887232200764) (lf 88521357615247)) (node (lf 93696104730989123407855638) (lf 11543642156) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 118211661586583) (lf 1144052852273938544) (lf 118211661586583) (lf 118211661586583)) (node (lf 8523800679) (lf 1153011674090078222) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1237127) (lf 3178765) (lf 792716003963699222) (lf 1237127)) (node (lf 127005875298467) (lf 102263507845178) (lf 127005875298467) (lf 127005875298467)) (node (lf 105015911309471) (lf 1144013269855240244) (lf 105015911309471) (lf 105015911309471)) (node (lf 123709555343520) (lf 1044959918455324698) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 96217938927759) (lf 3522871) (lf 8560181050895361425440) (lf 96217938927759)) (node (lf 130304812916909) (lf 1135026961791287386) (lf 130304812916909) (lf 130304812916909)) (node (lf 14027399365) (lf 9298140900131284402234) (lf 14027399365) (lf 14027399365)) (node (lf 1049465172316979368) (lf 101161714286648) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 2214797335) (lf 3490145) (lf 828759094633889840) (lf 2214797335)) (node (lf 3959873587) (lf 17046945918) (lf 3959873587) (lf 3959873587)) (node (lf 15101206733) (lf 1035940071998275660) (lf 15101206733) (lf 15101206733)) (node (lf 13577312605488510992432) (lf 882782497342128140) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 158331889188880) (lf 119857371365381) (lf 8560181070686570725444) (lf 158331889188880)) (node (lf 9076653868811560468630) (lf 8264961095818015064110) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103972048137830297584074776) (lf 1022424876948422668) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 13872496543863466164280) (lf 78071634558990) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1253511) (lf 3293461) (lf 140747555438614) (lf 1253511)) (node (lf 7046832169) (lf 15301927012) (lf 7046832169) (lf 7046832169)) (node (lf 97322144410151951708749891) (lf 139650191573046) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 107598678076773038304280644) (lf 124805307940896) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 3288604689) (lf 3350935) (lf 6936768495413189017636) (lf 3288604689)) (node (lf 26941189316623) (lf 126452763656294) (lf 26941189316623) (lf 26941189316623)) (node (lf 1663115) (lf 123159664394326) (lf 1663115) (lf 1663115)) (node (lf 1958125) (lf 124807186972732) (lf 1958125) (lf 1958125))) (node (node (lf 50031738707987) (lf 3342697) (lf 1153030368069730352) (lf 50031738707987)) (node (lf 31339638579237) (lf 1144037461258649696) (lf 31339638579237) (lf 31339638579237)) (node (lf 981902380672499858) (lf 9298194958719975735382) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2007251) (lf 792710506539778060) (lf 2007251) (lf 2007251))) (node (node (lf 3422855203) (lf 11543830572) (lf 140750776680518) (lf 3422855203)) (node (lf 101717040758936) (lf 138550143057966) (lf 101717040758936) (lf 101717040758936)) (node (lf 104576584825608357357961290) (lf 1022418280012775438) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 114852565098911132447113276) (lf 1044923081459761172) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 1204357) (lf 141304358887615) (lf 936852081955274772) (lf 1204357)) (node (lf 99517413499043) (lf 12080021511) (lf 99517413499043) (lf 99517413499043)) (node (lf 9224227824150619963546) (lf 112162266251316) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12839492374438441861196) (lf 124807857881108) (lf 12839492374438441861196) (lf 12839492374438441861196))) (node (node (lf 5033385995) (lf 3195173) (lf 7305649331493499338784) (lf 5033385995)) (node (lf 12550774955) (lf 1026932874152804428) (lf 12550774955) (lf 12550774955)) (node (lf 1630279) (lf 8486529194683838267446) (lf 1630279) (lf 1630279)) (node (lf 131407277777063) (lf 1022420480646676518) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 12013723795) (lf 3375445) (lf 1044925280483508260) (lf 12013723795)) (node (lf 105015105872015) (lf 1144009973467955246) (lf 105015105872015) (lf 105015105872015)) (node (lf 130305886822541) (lf 126459138850916) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315693613) (lf 124807858077766) (lf 7315693613) (lf 7315693613))) (node (node (lf 8043618172539877081226) (lf 3424633) (lf 1153029269094957112) (lf 8043618172539877081226)) (node (lf 1098981675520925860) (lf 7896026213243641315372) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 48934106488855) (lf 1035953266674679908) (lf 48934106488855) (lf 48934106488855)) (node (lf 958565) (lf 828740400520003598) (lf 958565) (lf 958565)))) (node (node (node (lf 172037) (lf 3260675) (lf 17180622868) (lf 172037)) (node (lf 56628003266595) (lf 1035927978779656246) (lf 56628003266595) (lf 56628003266595)) (node (lf 12685058221) (lf 8265105214304626065460) (lf 12685058221) (lf 12685058221)) (node (lf 53332555800609) (lf 124804636835862) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 11610988683) (lf 3522863) (lf 1153022670414479392) (lf 11610988683)) (node (lf 90673421238059478307651596) (lf 1135024762902249558) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5973286983) (lf 123157785346106) (lf 5973286983) (lf 5973286983)) (node (lf 62129454227497) (lf 96763667791920) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 118209782161559) (lf 3473755) (lf 1153035864956862502) (lf 118209782161559)) (node (lf 97318524526761) (lf 1026922980225876026) (lf 97318524526761) (lf 97318524526761)) (node (lf 130855843971214) (lf 8486466156383682871372) (lf 130855843971214) (lf 130855843971214)) (node (lf 7449927727) (lf 17180680284) (lf 7449927727) (lf 7449927727))) (node (node (lf 105014166282383) (lf 3441023) (lf 936852082760745020) (lf 105014166282383)) (node (lf 105015777091735) (lf 918828889500385324) (lf 105015777091735) (lf 105015777091735)) (node (lf 1108004270019068054) (lf 127558583541864) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 7986798647) (lf 6936768483318561112078) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 204807) (lf 3293453) (lf 1153022669743390742) (lf 204807)) (node (lf 8486322021408760414342) (lf 14362402902) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 140200551866527) (lf 8264979114614571089974) (lf 140200551866527) (lf 140200551866527)) (node (lf 1859683) (lf 1022413883174158368) (lf 1859683) (lf 1859683))) (node (node (lf 10671480971) (lf 3277113) (lf 8560226086891635212320) (lf 10671480971)) (node (lf 130303739076749) (lf 1026943869403299936) (lf 130303739076749) (lf 130303739076749)) (node (lf 15638077641) (lf 1144016568390123578) (lf 15638077641) (lf 15638077641)) (node (lf 893027) (lf 1044959920468590648) (lf 893027) (lf 893027))) (node (node (lf 3825410069) (lf 3424613) (lf 1153024870511509552) (lf 3825410069)) (node (lf 12282405043) (lf 1135019266887614540) (lf 12282405043) (lf 12282405043)) (node (lf 123709085556937) (lf 112158240014412) (lf 123709085556937) (lf 123709085556937)) (node (lf 958547) (lf 8559964867118130970636) (lf 958547) (lf 958547))) (node (node (lf 1297089471455625232) (lf 125354929872996) (lf 972885277826285636) (lf 1297089471455625232)) (node (lf 66524279136297) (lf 9371765740242601426990) (lf 66524279136297) (lf 66524279136297)) (node (lf 1008925627905540248) (lf 124803965747212) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1040507) (lf 720658405899026452) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1253509) (lf 3227927) (lf 7305631313796454940698) (lf 1253509)) (node (lf 12416524455) (lf 1089648) (lf 12416524455) (lf 12416524455)) (node (lf 13624729795) (lf 8486421108292781178934) (lf 13624729795) (lf 13624729795)) (node (lf 130307766132933) (lf 1022418281489170468) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 10805715087) (lf 3227973) (lf 8560081973902582349860) (lf 10805715087)) (node (lf 91276186993368266130636814) (lf 1144040757645852679) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 44535388921869) (lf 14362280022) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941675) (lf 140750105632828) (lf 1941675) (lf 1941675))) (node (node (lf 1270064576834265106) (lf 3285391) (lf 1153035865627951152) (lf 1270064576834265106)) (node (lf 33538930286613) (lf 126454441377894) (lf 33538930286613) (lf 33538930286613)) (node (lf 6241804357) (lf 1144031961552912470) (lf 6241804357) (lf 6241804357)) (node (lf 2023603) (lf 1153022669072302092) (lf 2023603) (lf 2023603))) (node (node (lf 11476967587) (lf 94566926450732) (lf 114355518275664) (lf 11476967587)) (node (lf 34638710399003) (lf 963865985822670894) (lf 34638710399003) (lf 34638710399003)) (node (lf 104576584825607806998102042) (lf 1022431474152505358) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 139104664527037) (lf 891802890870751252) (lf 139104664527037) (lf 139104664527037)))))) (node (node (node (node (node (lf 155653) (lf 1139548161054703804) (lf 828759092217905172) (lf 155653)) (node (lf 8338730055520019054755) (lf 11678031918) (lf 1153049061915164752) (lf 8338730055520019054755)) (node (lf 94905178124558541550665770) (lf 9298140893534214635566) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1126020317460381850) (lf 140752723230734) (lf 1126020317460381850) (lf 1126020317460381850))) (node (node (lf 1646737) (lf 3195163) (lf 7969786158045244817434) (lf 1646737)) (node (lf 12416589993) (lf 1106040) (lf 12416589993) (lf 12416589993)) (node (lf 6778560579) (lf 8265105215404137693238) (lf 6778560579) (lf 6778560579)) (node (lf 134705543946405) (lf 1022425978070679588) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 14026940557) (lf 3293511) (lf 8560118002699601379364) (lf 14026940557)) (node (lf 105015240155307) (lf 139646903238776) (lf 105015240155307) (lf 105015240155307)) (node (lf 51132458639373) (lf 126458467762266) (lf 51132458639373) (lf 51132458639373)) (node (lf 1859755) (lf 1044959920871243838) (lf 1859755) (lf 1859755))) (node (node (lf 14698143899) (lf 3482023) (lf 1044931877553274928) (lf 14698143899)) (node (lf 93091568025196665124454420) (lf 95669054717996) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 6241689621) (lf 1008926170815397978) (lf 6241689621) (lf 6241689621)) (node (lf 1859763) (lf 1153029266142167052) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1335431) (lf 1148555360443678910) (lf 104459779162132) (lf 1335431)) (node (lf 125906229469349) (lf 98964972961844) (lf 125906229469349) (lf 125906229469349)) (node (lf 68723570860085) (lf 126455917625396) (lf 68723570860085) (lf 68723570860085)) (node (lf 1576312652513886294) (lf 127558583386132) (lf 1576312652513886294) (lf 1576312652513886294))) (node (node (lf 10403045515) (lf 3162407) (lf 6789194540624220913696) (lf 10403045515)) (node (lf 12550758563) (lf 981902375571374166) (lf 12550758563) (lf 12550758563)) (node (lf 12027736550504384708614) (lf 9298194941127789690934) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9076870068535266394278) (lf 124805710577702) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 3556941843) (lf 3359063) (lf 8560081975002093977638) (lf 3556941843)) (node (lf 8781505959783715618958) (lf 837769596852715574) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1062962225558880396) (lf 15435956326) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 15906676941) (lf 124808529166416) (lf 15906676941) (lf 15906676941))) (node (node (lf 103364831690892) (lf 3219847) (lf 101161378742328) (lf 103364831690892)) (node (lf 34638441930791) (lf 102266124582956) (lf 34638441930791) (lf 34638441930791)) (node (lf 103367511405016791359471638) (lf 1135032458745413732) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16443547829) (lf 6124994650483552600078) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1613957) (lf 3383707) (lf 8560009908611962896406) (lf 1613957)) (node (lf 88859811120685952419553286) (lf 1144014369366392839) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1564735) (lf 9371954894725486215220) (lf 1564735) (lf 1564735)) (node (lf 12986944728738600517664) (lf 792718203456716826) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 13758734477) (lf 3375413) (lf 855771896305139744) (lf 13758734477)) (node (lf 103915460059301) (lf 1026940570868416602) (lf 103915460059301) (lf 103915460059301)) (node (lf 5973352521) (lf 138550948364346) (lf 5973352521) (lf 5973352521)) (node (lf 108807456308923179341512744) (lf 855785090914435128) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 6715326495144419672198) (lf 3244383) (lf 140748629196838) (lf 6715326495144419672198)) (node (lf 97318457409680) (lf 14631026778) (lf 97318457409680) (lf 97318457409680)) (node (lf 62127843418129) (lf 981896877006602316) (lf 62127843418129) (lf 62127843418129)) (node (lf 2089199) (lf 639588114242846732) (lf 2089199) (lf 2089199))) (node (node (lf 7010483411371519295630) (lf 117656670355463) (lf 140750105591868) (lf 7010483411371519295630)) (node (lf 105015642742935) (lf 9371972904725949218860) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510288983) (lf 1022405085738827788) (lf 6510288983) (lf 6510288983)) (node (lf 16577781975) (lf 1153024868229808142) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 335889) (lf 3260687) (lf 8560181045397803286550) (lf 335889)) (node (lf 3288670247) (lf 15033171973) (lf 3288670247) (lf 3288670247)) (node (lf 860289795624386718) (lf 119858981978166) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1876195) (lf 1022425977802244128) (lf 1876195) (lf 1876195))) (node (node (lf 1140973581) (lf 3440955) (lf 87967239208992) (lf 1140973581)) (node (lf 8707709976289488486540) (lf 1035953267547095140) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6107521035) (lf 125358016593996) (lf 6107521035) (lf 6107521035)) (node (lf 1007727) (lf 1022424880169648188) (lf 1007727) (lf 1007727))) (node (node (lf 10805780631) (lf 3424615) (lf 1153025970023153712) (lf 10805780631)) (node (lf 12282388643) (lf 1008926173902405722) (lf 12282388643) (lf 12282388643)) (node (lf 745555) (lf 8486484176279750525014) (lf 745555) (lf 745555)) (node (lf 811091) (lf 1153009474932572172) (lf 811091) (lf 811091))) (node (node (lf 123705863954577) (lf 139648581017726) (lf 140750642446404) (lf 123705863954577)) (node (lf 11511308765289750265880) (lf 117659421818926) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1794139) (lf 124804099375118) (lf 1794139) (lf 1794139)) (node (lf 2056411) (lf 738678302235164692) (lf 2056411) (lf 2056411))))) (node (node (node (node (lf 155659) (lf 14093884496544902529118) (lf 96763331870740) (lf 155659)) (node (lf 55528357437477) (lf 981880385204600878) (lf 1153049062452035672) (lf 55528357437477)) (node (lf 94905178124557991190806554) (lf 9371981913024715604014) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6241869901) (lf 124805575901204) (lf 6241869901) (lf 6241869901))) (node (node (lf 7379454317793767374980) (lf 3211553) (lf 7674737332057157451802) (lf 7379454317793767374980)) (node (lf 3154485291) (lf 16912539772) (lf 3154485291) (lf 3154485291)) (node (lf 125907840311491) (lf 963870383869182006) (lf 125907840311491) (lf 125907840311491)) (node (lf 9003056068993060733092) (lf 124805576376356) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1204243) (lf 3457357) (lf 7305793448880598712356) (lf 1204243)) (node (lf 131403519221927) (lf 11544018988) (lf 131403519221927) (lf 131403519221927)) (node (lf 100344827939107644646129676) (lf 139652607492186) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1941613) (lf 1022435875822960708) (lf 1941613) (lf 1941613))) (node (node (lf 14698111115) (lf 3424627) (lf 1153049059767681072) (lf 14698111115)) (node (lf 134702859493557) (lf 7527082324569524437036) (lf 134702859493557) (lf 134702859493557)) (node (lf 12544308438262711091220) (lf 9371981937213971415130) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 8389599349) (lf 972854491500707852) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 1597579) (lf 141304291885280) (lf 972891874627551252) (lf 1597579)) (node (lf 8412526037914533249156) (lf 837769595174993974) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1423205656064114732) (lf 139650057355316) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 53332690051161) (lf 1022408384944848918) (lf 53332690051161) (lf 53332690051161))) (node (node (lf 13624369291) (lf 3326247) (lf 792721501521838112) (lf 13624369291)) (node (lf 26941055131661) (lf 1026938369496236039) (lf 26941055131661) (lf 26941055131661)) (node (lf 15503777987) (lf 1144014369366868022) (lf 15503777987) (lf 15503777987)) (node (lf 62129454243941) (lf 846773493613166640) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10256632912558071889926) (lf 3178841) (lf 1153022670817132582) (lf 10256632912558071889926)) (node (lf 62125695688745) (lf 1008906382693105718) (lf 62125695688745) (lf 62125695688745)) (node (lf 14027382927) (lf 983152) (lf 14027382927) (lf 14027382927)) (node (lf 15906480301) (lf 124809066020952) (lf 15906480301) (lf 15906480301))) (node (node (lf 12617728140) (lf 3441021) (lf 1153049060304551992) (lf 12617728140)) (node (lf 34638307680295) (lf 123156845821996) (lf 34638307680295) (lf 34638307680295)) (node (lf 135804250415303) (lf 1135033558257041510) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121147495) (lf 8560009904213916385294) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 319495) (lf 3260681) (lf 7305658333195195957270) (lf 319495)) (node (lf 127005875314855) (lf 963872583764852794) (lf 127005875314855) (lf 127005875314855)) (node (lf 69823216672815) (lf 1035926877858742324) (lf 69823216672815) (lf 69823216672815)) (node (lf 141302345441441) (lf 1022425977399590938) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 9961448974183116652550) (lf 3359031) (lf 882793494203629600) (lf 9961448974183116652550)) (node (lf 97318390243469) (lf 119855828041818) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027399367) (lf 8412679170193105797178) (lf 14027399367) (lf 14027399367)) (node (lf 128108541542600) (lf 1022431476971077688) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 7896026205551422750854) (lf 3375457) (lf 7305739412282139934768) (lf 7896026205551422750854)) (node (lf 3691421747) (lf 1294448) (lf 3691421747) (lf 3691421747)) (node (lf 12396716465226405969936) (lf 8486529206778466173004) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 62129856913457) (lf 720652908340871180) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 855771900802154638) (lf 1294343) (lf 1153040264614051902) (lf 855771900802154638)) (node (lf 9076653869361651925142) (lf 98967723868206) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120901705) (lf 792710508485935116) (lf 8120901705) (lf 8120901705)) (node (lf 66528440164409) (lf 1153035863346249742) (lf 66528440164409) (lf 66528440164409)))) (node (node (node (lf 598057) (lf 3195157) (lf 8560262110191096102934) (lf 598057)) (node (lf 3825541157) (lf 15301640197) (lf 3825541157) (lf 3825541157)) (node (lf 1144019320927797406) (lf 12214730806) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1876069) (lf 87967574753312) (lf 1876069) (lf 1876069))) (node (node (lf 2214731789) (lf 3277117) (lf 140748226543648) (lf 2214731789)) (node (lf 26941189349415) (lf 1144039658604183652) (lf 26941189349415) (lf 26941189349415)) (node (lf 13758980235) (lf 138552156323916) (lf 13758980235) (lf 13758980235)) (node (lf 811051) (lf 1022431477239513148) (lf 811051) (lf 811051))) (node (node (lf 14563942553) (lf 3228009) (lf 8560172052492199690288) (lf 14563942553)) (node (lf 6863008549520194945170) (lf 1026943870946803808) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14430134419) (lf 1008923972329013334) (lf 14430134419) (lf 14430134419)) (node (lf 2023669) (lf 7674638245168773726220) (lf 2023669) (lf 2023669))) (node (node (lf 1335331) (lf 810742499986800684) (lf 1153040265150922822) (lf 1335331)) (node (lf 101717040857256) (lf 126455514972206) (lf 101717040857256) (lf 101717040857256)) (node (lf 52232909905995) (lf 1022407284896333838) (lf 52232909905995) (lf 52232909905995)) (node (lf 14020088513050675347548) (lf 936836688792256532) (lf 14020088513050675347548) (lf 14020088513050675347548))))) (node (node (node (node (lf 548899) (lf 115457101795695841518534718) (lf 1044936275599491092) (lf 548899)) (node (lf 88255274378863047984037892) (lf 837768495663366196) (lf 140753058463838) (lf 88255274378863047984037892)) (node (lf 105015911211163) (lf 8486322028001467220020) (lf 105015911211163) (lf 105015911211163)) (node (lf 8389402717) (lf 103360737280020) (lf 8389402717) (lf 8389402717))) (node (node (lf 2885787659) (lf 3359011) (lf 1153049058291286042) (lf 2885787659)) (node (lf 3154468875) (lf 17046757502) (lf 3154468875) (lf 3154468875)) (node (lf 1026930679425286276) (lf 9371927874227233570870) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 108203214782563847118798918) (lf 828753597545512998) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 5570207763) (lf 3244369) (lf 936838888755429412) (lf 5570207763)) (node (lf 105015105904807) (lf 11678236718) (lf 105015105904807) (lf 105015105904807)) (node (lf 130306155323589) (lf 15033368672) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584194605) (lf 140752723673156) (lf 7584194605) (lf 7584194605))) (node (node (lf 102815008776331) (lf 3252619) (lf 7674701319752812838968) (lf 102815008776331)) (node (lf 1098981675520925874) (lf 6863008545114027376684) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 52232775721031) (lf 1035951067651424352) (lf 52232775721031) (lf 52232775721031)) (node (lf 8389566565) (lf 1153049057351761932) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 7158066364012550996100) (lf 3162371) (lf 140751984590868) (lf 7158066364012550996100)) (node (lf 30239724216359) (lf 963870381587218437) (lf 30239724216359) (lf 30239724216359)) (node (lf 12685107373) (lf 9298077846437966217268) (lf 12685107373) (lf 12685107373)) (node (lf 53332690018337) (lf 1022425977131155478) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 9887797105876965343236) (lf 3522861) (lf 7305739403486046912544) (lf 9887797105876965343236)) (node (lf 33538393350157) (lf 117656670634070) (lf 33538393350157) (lf 33538393350157)) (node (lf 1646665) (lf 112162668904506) (lf 1646665) (lf 1646665)) (node (lf 62129454243881) (lf 1022435874480783408) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 118207768879251) (lf 3359067) (lf 7969849215037097885734) (lf 118207768879251)) (node (lf 11215841098488869093392) (lf 918836589168787514) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 130855844004038) (lf 17046683768) (lf 130855844004038) (lf 130855844004038)) (node (lf 8523751535) (lf 140752723837016) (lf 8523751535) (lf 8523751535))) (node (node (lf 105014166282395) (lf 3359103) (lf 1153029269363392572) (lf 105014166282395)) (node (lf 93696104730988573316399126) (lf 11543707692) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804116066455) (lf 1144052852273938552) (lf 135804116066455) (lf 135804116066455)) (node (lf 8523800663) (lf 6936723447322287325198) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1368199) (lf 3195149) (lf 1153018271696814102) (lf 1368199)) (node (lf 127005875364007) (lf 13691297868) (lf 127005875364007) (lf 127005875364007)) (node (lf 140200551866551) (lf 1144013269855305780) (lf 140200551866551) (lf 140200551866551)) (node (lf 140752589619360) (lf 1022407286104293408) (lf 140752589619360) (lf 140752589619360))) (node (node (lf 10671497359) (lf 3178809) (lf 7969930276531855818784) (lf 10671497359)) (node (lf 130304007577741) (lf 1135026961925505114) (lf 130304007577741) (lf 130304007577741)) (node (lf 14564270277) (lf 9371927876426256826426) (lf 14564270277) (lf 14564270277)) (node (lf 128108541313192) (lf 124806918537272) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 3825410071) (lf 3514795) (lf 828759094768107568) (lf 3825410071)) (node (lf 3691405347) (lf 981896879556739148) (lf 3691405347) (lf 3691405347)) (node (lf 14027432081) (lf 1035940072535146572) (lf 14027432081) (lf 14027432081)) (node (lf 13577312605488510795824) (lf 76971988123660) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1297089471455625232) (lf 119857371365383) (lf 936856480941473860) (lf 1297089471455625232)) (node (lf 1515577) (lf 8486322024702932336686) (lf 1515577) (lf 1515577)) (node (lf 123709622509769) (lf 1022425976460066828) (lf 123709622509769) (lf 123709622509769)) (node (lf 13872496543863466033208) (lf 140747018567694) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1384583) (lf 3326229) (lf 1153049058022850582) (lf 1384583)) (node (lf 7046897705) (lf 15436128358) (lf 7046897705) (lf 7046897705)) (node (lf 13356277955) (lf 7896125297933001785398) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076773038304280612) (lf 1044959918857977888) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 5436088337) (lf 3547567) (lf 7231916400593078714404) (lf 5436088337)) (node (lf 61026184060967) (lf 1135033558861054054) (lf 61026184060967) (lf 61026184060967)) (node (lf 14698504387) (lf 125358687682646) (lf 14698504387) (lf 14698504387)) (node (lf 1941731) (lf 103360737558588) (lf 1941731) (lf 1941731))) (node (node (lf 50031738707979) (lf 3359083) (lf 936845485690978352) (lf 50031738707979)) (node (lf 31339638579221) (lf 1035953269224816740) (lf 31339638579221) (lf 31339638579221)) (node (lf 6241853523) (lf 9371981935014948159574) (lf 6241853523) (lf 6241853523)) (node (lf 2007219) (lf 1153018271025725452) (lf 2007219) (lf 2007219))) (node (node (lf 2886000675) (lf 1026915281966759980) (lf 972891874896052304) (lf 2886000675)) (node (lf 101716906541208) (lf 139649654702126) (lf 101716906541208) (lf 101716906541208)) (node (lf 104576584825608357357961242) (lf 846754801915494414) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 14020088509751603462204) (lf 140748226035732) (lf 14020088509751603462204) (lf 14020088509751603462204))))) (node (node (node (node (lf 1335429) (lf 1153061709118619886) (lf 972880879511109652) (lf 1335429)) (node (lf 125905692565667) (lf 12080701492) (lf 125905692565667) (lf 125905692565667)) (node (lf 9224218816401005428890) (lf 117659824472116) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 53332690034775) (lf 124808529051668) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 9597722763) (lf 3227941) (lf 7674584212968361459744) (lf 9597722763)) (node (lf 11611234443) (lf 1026932874287022156) (lf 11611234443) (lf 11611234443)) (node (lf 12027664485213765386246) (lf 1026920778115612726) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 128108608413863) (lf 1022424878693253158) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 14161207443) (lf 3391829) (lf 6789194543922755797030) (lf 14161207443)) (node (lf 7010555477762724118670) (lf 12080889908) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1062963875027697860) (lf 15301738596) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 8389501005) (lf 1044959921408114758) (lf 8389501005) (lf 8389501005))) (node (node (lf 10805797005) (lf 3449251) (lf 1153030368606601272) (lf 10805797005)) (node (lf 1499191) (lf 8043600165833586163756) (lf 1499191) (lf 1499191)) (node (lf 52232641470535) (lf 9298194966416557129828) (lf 52232641470535) (lf 52232641470535)) (node (lf 7852564533) (lf 936826793187508238) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 303109) (lf 3326211) (lf 140753058463764) (lf 303109)) (node (lf 56628540203047) (lf 1035927978913873974) (lf 56628540203047) (lf 56628540203047)) (node (lf 139100905971885) (lf 963869283820683316) (lf 139100905971885) (lf 139100905971885)) (node (lf 53332555735073) (lf 124804636852246) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 13758472331) (lf 3211569) (lf 7674692299359418548256) (lf 13758472331)) (node (lf 90673421238057828838834188) (lf 1144031962022789206) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7047028807) (lf 125356808634426) (lf 7047028807) (lf 7047028807)) (node (lf 66527500738633) (lf 1044959919931719728) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 100615985488019) (lf 3490139) (lf 1153040263003439142) (lf 100615985488019)) (node (lf 97318524526737) (lf 102265185501242) (lf 97318524526737) (lf 97318524526737)) (node (lf 130855441318030) (lf 8265123241897275113548) (lf 130855441318030) (lf 130855441318030)) (node (lf 8523735087) (lf 17181728860) (lf 8523735087) (lf 8523735087))) (node (node (lf 87421577519247) (lf 3473791) (lf 1153035866433257532) (lf 87421577519247)) (node (lf 101717107859607) (lf 8412697176895033917484) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076770979996205891734) (lf 1022395190134030348) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986667575) (lf 7969786151448175050766) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 335879) (lf 3326221) (lf 1153024868766679062) (lf 335879)) (node (lf 8486322024707362447494) (lf 14630469637) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 105015642808479) (lf 8412553067204515938358) (lf 105015642808479) (lf 105015642808479)) (node (lf 827491) (lf 828750299010629664) (lf 827491) (lf 827491))) (node (node (lf 11745222795) (lf 3309881) (lf 1153035864554209312) (lf 11745222795)) (node (lf 130304812884109) (lf 1035951068658057312) (lf 130304812884109) (lf 130304812884109)) (node (lf 15638143177) (lf 1144016568390189114) (lf 15638143177) (lf 15638143177)) (node (lf 1007725) (lf 140749837197368) (lf 1007725) (lf 1007725))) (node (node (lf 5972893717) (lf 3457381) (lf 7969849220534656024624) (lf 5972893717)) (node (lf 12550840499) (lf 981902377114878038) (lf 12550840499) (lf 12550840499)) (node (lf 123709085556881) (lf 1135019264605814860) (lf 123709085556881) (lf 123709085556881)) (node (lf 958515) (lf 6493947545257412608012) (lf 958515) (lf 958515))) (node (node (lf 1297089471455625232) (lf 10604306544) (lf 972885277960503364) (lf 1297089471455625232)) (node (lf 66524279136281) (lf 102266258800686) (lf 66524279136281) (lf 66524279136281)) (node (lf 123159866687640) (lf 124803965763596) (lf 123159866687640) (lf 123159866687640)) (node (lf 1007707) (lf 828744798566531092) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1384581) (lf 3277079) (lf 7674566195271317061658) (lf 1384581)) (node (lf 15637749927) (lf 1106032) (lf 15637749927) (lf 15637749927)) (node (lf 14161600707) (lf 918834387595395126) (lf 14161600707) (lf 14161600707)) (node (lf 130307766132901) (lf 846766896543399972) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 11879456911) (lf 3162439) (lf 1153018272636338212) (lf 11879456911)) (node (lf 91277957943850287122169894) (lf 1144040758250029158) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 42336231399437) (lf 138552827412566) (lf 42336231399437) (lf 42336231399437)) (node (lf 1958115) (lf 140750105829436) (lf 1958115) (lf 1958115))) (node (node (lf 1270064576834265098) (lf 3375473) (lf 972874282710007856) (lf 1270064576834265098)) (node (lf 31339638464533) (lf 1144040759793533030) (lf 31339638464533) (lf 31339638464533)) (node (lf 5570600981) (lf 1135024762164019286) (lf 5570600981) (lf 5570600981)) (node (lf 2056419) (lf 1153024868095590412) (lf 2056419) (lf 2056419))) (node (node (lf 12013838499) (lf 819750798618968110) (lf 1044949469739319376) (lf 12013838499)) (node (lf 33539064487963) (lf 9298122879135705120814) (lf 33539064487963) (lf 33539064487963)) (node (lf 137453652033738) (lf 1022435872199081998) (lf 137453652033738) (lf 137453652033738)) (node (lf 1153060609606975724) (lf 936838887815544852) (lf 1153060609606975724) (lf 1153060609606975724)))))) (node (node (node (node (node (lf 90119) (lf 2089087) (lf 846773490995822612) (lf 90119)) (node (lf 1351717) (lf 11677319175) (lf 118753564786776) (lf 1351717)) (node (lf 94905178124558541550665754) (lf 9371954891426951331886) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510321755) (lf 140754333843470) (lf 6510321755) (lf 6510321755))) (node (node (lf 1384601) (lf 3244315) (lf 1153018271965249562) (lf 1384601)) (node (lf 15637815465) (lf 16912449541) (lf 15637815465) (lf 15637815465)) (node (lf 6778593349) (lf 8412679167994082541622) (lf 6778593349) (lf 6778593349)) (node (lf 9003074085041039229124) (lf 1022431475628900388) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 11879587985) (lf 3342663) (lf 7674692301558441803812) (lf 11879587985)) (node (lf 97318524510351) (lf 139646433427463) (lf 97318524510351) (lf 97318524510351)) (node (lf 100344827939109294114947140) (lf 14630649946) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2056395) (lf 140750239850558) (lf 2056395) (lf 2056395))) (node (node (lf 12550627475) (lf 3539313) (lf 140749300269104) (lf 12550627475)) (node (lf 101716973740197) (lf 783720901215895596) (lf 101716973740197) (lf 101716973740197)) (node (lf 12544308438262711205956) (lf 9298167939321234718810) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 1728691) (lf 936825694615896076) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1597575) (lf 141304359002337) (lf 1044939574134423572) (lf 1597575)) (node (lf 125906229502117) (lf 98964099989511) (lf 125906229502117) (lf 125906229502117)) (node (lf 68723570860077) (lf 12080513076) (lf 68723570860077) (lf 68723570860077)) (node (lf 1576329145255452762) (lf 1022401787874983958) (lf 1576329145255452762) (lf 1576329145255452762))) (node (node (lf 11476787339) (lf 3211559) (lf 7231916398394055458848) (lf 11476787339)) (node (lf 12550758539) (lf 1008923970718318599) (lf 12550758539) (lf 12550758539)) (node (lf 14430052551) (lf 9371981917422762115126) (lf 14430052551) (lf 14430052551)) (node (lf 9076843046387410583718) (lf 124805710594086) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 3556974613) (lf 3408215) (lf 1153018272770555942) (lf 3556974613)) (node (lf 8781505959233624260750) (lf 12215107638) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1062963875027648652) (lf 15436021862) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 15906676909) (lf 1044959922079203408) (lf 15906676909) (lf 15906676909))) (node (node (lf 10738679948) (lf 3375485) (lf 1044936275599786040) (lf 10738679948)) (node (lf 34638441930775) (lf 112161729380396) (lf 34638441930775) (lf 34638441930775)) (node (lf 103367511432038389123694614) (lf 126451891175526) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 138554908639412) (lf 1153003977508569102) (lf 138554908639412) (lf 138554908639412)))) (node (node (node (lf 1105927) (lf 3178761) (lf 1153009475603660822) (lf 1105927)) (node (lf 96218610196643) (lf 12483338298) (lf 96218610196643) (lf 96218610196643)) (node (lf 34638576148527) (lf 1026919678603984948) (lf 34638576148527) (lf 34638576148527)) (node (lf 12986944728738600452128) (lf 846761398985261082) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 7527046280383705464964) (lf 3391797) (lf 7305793446681575456800) (lf 7527046280383705464964)) (node (lf 95119232770189) (lf 1035947769988956250) (lf 95119232770189) (lf 95119232770189)) (node (lf 7047094345) (lf 139650460008506) (lf 7047094345) (lf 7047094345)) (node (lf 108807751456828358694338600) (lf 882806688678707256) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 7895918115861830975622) (lf 3277151) (lf 1153049059096592422) (lf 7895918115861830975622)) (node (lf 97318457376912) (lf 15033679968) (lf 97318457376912) (lf 97318457376912)) (node (lf 62128917192777) (lf 9298140910026889052236) (lf 62128917192777) (lf 62128917192777)) (node (lf 17114718383) (lf 5903597691702104670220) (lf 17114718383) (lf 17114718383))) (node (node (lf 720663361889681550) (lf 8926461959) (lf 1153049060572987452) (lf 720663361889681550)) (node (lf 135801968320663) (lf 9371981911925203976236) (lf 135801968320663) (lf 135801968320663)) (node (lf 8120901719) (lf 1022407284762116108) (lf 8120901719) (lf 8120901719)) (node (lf 16577781943) (lf 855762000700489742) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 598033) (lf 3293455) (lf 936831192039817238) (lf 598033)) (node (lf 3825541159) (lf 15033475168) (lf 3825541159) (lf 3825541159)) (node (lf 1144019321196298414) (lf 123157516910646) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1892579) (lf 936836690067718176) (lf 1892579) (lf 1892579))) (node (node (lf 2214731791) (lf 3473723) (lf 1044923081460252704) (lf 2214731791)) (node (lf 8707709974640019669132) (lf 1035953267681312868) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1679563) (lf 126457528238156) (lf 1679563) (lf 1679563)) (node (lf 909387) (lf 891816086956720188) (lf 909387) (lf 909387))) (node (node (lf 12416393367) (lf 3457383) (lf 7674728336952530599984) (lf 12416393367)) (node (lf 12282388627) (lf 1026940572411920474) (lf 12282388627) (lf 12282388627)) (node (lf 6107619411) (lf 981902374027870294) (lf 6107619411) (lf 6107619411)) (node (lf 811059) (lf 1153011673955860492) (lf 811059) (lf 811059))) (node (node (lf 15100813465) (lf 139648581034110) (lf 140750642462788) (lf 15100813465)) (node (lf 11511308765289616048152) (lf 119858445107246) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 52233044189259) (lf 1022399588314824718) (lf 52233044189259) (lf 52233044189259)) (node (lf 2056379) (lf 792721498568917012) (lf 2056379) (lf 2056379))))) (node (node (node (node (lf 286731) (lf 14093884496544902529086) (lf 140749299908628) (lf 286731)) (node (lf 55528894308389) (lf 95666438078510) (lf 127550328914012) (lf 55528894308389)) (node (lf 105016045559987) (lf 1135002771931463726) (lf 105016045559987) (lf 105016045559987)) (node (lf 8389369947) (lf 124805710135316) (lf 8389369947) (lf 8389369947))) (node (node (lf 1138699) (lf 3244321) (lf 8560226083593100328986) (lf 1138699)) (node (lf 3959791659) (lf 17046683653) (lf 3959791659) (lf 3959791659)) (node (lf 125907840344261) (lf 9371909859828724056118) (lf 125907840344261) (lf 125907840344261)) (node (lf 9003074083391570215076) (lf 1044959919126413348) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1543675923) (lf 3490125) (lf 882795693092667428) (lf 1543675923)) (node (lf 105015240155279) (lf 1008900885134966828) (lf 105015240155279) (lf 105015240155279)) (node (lf 100344827939109294114897932) (lf 125359358771296) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7584194661) (lf 124807723843652) (lf 7584194661) (lf 7584194661))) (node (node (lf 14698373275) (lf 3473779) (lf 7674692312553558081592) (lf 14698373275)) (node (lf 134702591025317) (lf 8043591158634331406380) (lf 134702591025317) (lf 134702591025317)) (node (lf 1761367) (lf 1144034160576168026) (lf 1761367) (lf 1761367)) (node (lf 8121131109) (lf 76972122931212) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 1335443) (lf 141304291885280) (lf 114355383959572) (lf 1335443)) (node (lf 8412526040113556504708) (lf 12214255621) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 103916399665325) (lf 8043699249423435006004) (lf 103916399665325) (lf 103916399665325)) (node (lf 53332690051153) (lf 792716004433461270) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 7453250302387237781643) (lf 3375405) (lf 792721501656055840) (lf 7453250302387237781643)) (node (lf 24741897609229) (lf 1035945570965700694) (lf 24741897609229) (lf 24741897609229)) (node (lf 127008023044291) (lf 1135007169977974838) (lf 127008023044291) (lf 127008023044291)) (node (lf 66527500755045) (lf 1022424879364341808) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10256777027746147745798) (lf 3227993) (lf 8560136018197622521894) (lf 10256777027746147745798)) (node (lf 62125695688721) (lf 1026920781202620470) (lf 62125695688721) (lf 62125695688721)) (node (lf 16040730767) (lf 16912449648) (lf 16040730767) (lf 16040730767)) (node (lf 1135037413527748780) (lf 124809066037336) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 12617777292) (lf 3473789) (lf 1153025970828460092) (lf 12617777292)) (node (lf 34638307581975) (lf 125355869110316) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311441649815) (lf 1144040757646000230) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121147479) (lf 1153009475066789902) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 581639) (lf 3293449) (lf 7674593214670058078230) (lf 581639)) (node (lf 100617059360931) (lf 1026922978548154426) (lf 100617059360931) (lf 100617059360931)) (node (lf 1432213954964668462) (lf 9371981916323250487348) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 141302345375905) (lf 1022431474957811738) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 1215997189231337478) (lf 3408183) (lf 8560172043696106668064) (lf 1215997189231337478)) (node (lf 130304007577765) (lf 119855693889626) (lf 130304007577765) (lf 130304007577765)) (node (lf 14564270279) (lf 9298122885732774887482) (lf 14564270279) (lf 14564270279)) (node (lf 128108541542568) (lf 972878681226281016) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 1253401) (lf 3408225) (lf 7674674293757002055728) (lf 1253401)) (node (lf 3959857203) (lf 1294456) (lf 3959857203) (lf 3959857203)) (node (lf 12396716473473078722576) (lf 9298185946023162839116) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 62129454063665) (lf 738667307118788620) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 855771350710796430) (lf 1294471) (lf 104459913625662) (lf 855771350710796430)) (node (lf 9076626847213796245654) (lf 6863008546213539004462) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8120901657) (lf 846753702403866636) (lf 8120901657) (lf 8120901657)) (node (lf 66527500640313) (lf 972855591012335630) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 79791760605869320014184452) (lf 3227925) (lf 82469681070102) (lf 79791760605869320014184452)) (node (lf 7046766629) (lf 15301910628) (lf 7046766629) (lf 7046766629)) (node (lf 1597507) (lf 12214796342) (lf 1597507) (lf 1597507)) (node (lf 57731139018789) (lf 124805307924512) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 3288473613) (lf 3309885) (lf 1153049058693939232) (lf 3288473613)) (node (lf 26941189349391) (lf 1144039658738401380) (lf 26941189349391) (lf 26941189349391)) (node (lf 1663171) (lf 139651667968076) (lf 1663171) (lf 1663171)) (node (lf 614443) (lf 972880880249536572) (lf 614443) (lf 614443))) (node (node (lf 14564139161) (lf 3260777) (lf 1153029268558086192) (lf 14564139161)) (node (lf 1482805) (lf 123155906494560) (lf 1482805) (lf 1482805)) (node (lf 14698569923) (lf 8486529212276024311894) (lf 14698569923) (lf 14698569923)) (node (lf 2056437) (lf 7969786150348663422988) (lf 2056437) (lf 2056437))) (node (node (lf 2617548835) (lf 11543814188) (lf 1044943972181180486) (lf 2617548835)) (node (lf 101717040857240) (lf 11677859886) (lf 101717040857240) (lf 101717040857240)) (node (lf 52232909840411) (lf 1022408384407977998) (lf 52232909840411) (lf 52232909840411)) (node (lf 14020088513050675347516) (lf 972865486348091412) (lf 14020088513050675347516) (lf 14020088513050675347516))))) (node (node (node (node (lf 77978150488493595035746308) (lf 141304358953199) (lf 140749836845076) (lf 77978150488493595035746308)) (node (lf 88255274414891845003001860) (lf 12080021509) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 9224227824150620029098) (lf 819754096281436212) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725987057741) (lf 124807186710548) (lf 68725987057741) (lf 68725987057741))) (node (node (lf 1812062219) (lf 3522851) (lf 6493992592248802672672) (lf 1812062219)) (node (lf 11745468587) (lf 963882479369502796) (lf 11745468587) (lf 11745468587)) (node (lf 1026932878448541828) (lf 1008906380142968886) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 108203214782563847118798886) (lf 1022418281623388198) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1812127763) (lf 3260753) (lf 8560226089090658467876) (lf 1812127763)) (node (lf 96218744414351) (lf 918829992099020846) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912724033677) (lf 138553498501216) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389501029) (lf 1022435875957178438) (lf 8389501029) (lf 8389501029))) (node (node (lf 120407194820747) (lf 3375481) (lf 855785090444673080) (lf 120407194820747)) (node (lf 1098979476296319140) (lf 100067101294636) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 65427317923927) (lf 123153356292192) (lf 65427317923927) (lf 65427317923927)) (node (lf 1024117) (lf 720654007852498958) (lf 1024117) (lf 1024117)))) (node (node (node (lf 1089541) (lf 3195139) (lf 6308986900) (lf 1089541)) (node (lf 56628003282983) (lf 1026920779524898870) (lf 56628003282983) (lf 56628003282983)) (node (lf 139100906021037) (lf 9371864822732938641460) (lf 139100906021037) (lf 139100906021037)) (node (lf 53332689952801) (lf 1022431474689376278) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 9887797121270128132100) (lf 3359023) (lf 7674674284960909033504) (lf 9887797121270128132100)) (node (lf 33538124849165) (lf 117656804851798) (lf 33538124849165) (lf 33538124849165)) (node (lf 4899528773) (lf 117660227125306) (lf 4899528773) (lf 4899528773)) (node (lf 66528037642341) (lf 96763667775536) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 100615985504407) (lf 3391835) (lf 8560181054193896308774) (lf 100615985504407)) (node (lf 91882494582086001678942224) (lf 981886983952089146) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 114362766901390) (lf 139654889193596) (lf 114362766901390) (lf 114362766901390)) (node (lf 7584210991) (lf 15234482268) (lf 7584210991) (lf 7584210991))) (node (node (lf 88521357582479) (lf 3383707) (lf 1153030368875036732) (lf 88521357582479)) (node (lf 101717107957911) (lf 138550008840236) (lf 101717107957911) (lf 101717107957911)) (node (lf 1108004270019068102) (lf 138001326563388) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 8523800631) (lf 1153012773601722382) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1630343) (lf 3244301) (lf 7674674279463350894614) (lf 1630343)) (node (lf 6715398561535624495238) (lf 13691314252) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 105015911243935) (lf 102266795671606) (lf 105015911243935) (lf 105015911243935)) (node (lf 140752589553824) (lf 1022408385615937568) (lf 140752589553824) (lf 140752589553824))) (node (node (lf 11745239183) (lf 3211577) (lf 936836689597956128) (lf 11745239183)) (node (lf 103915460010125) (lf 1144034161046044762) (lf 103915460010125) (lf 103915460010125)) (node (lf 15638012101) (lf 9371954898024021098554) (lf 15638012101) (lf 15638012101)) (node (lf 128108407095464) (lf 101163324899384) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 5972893719) (lf 3375461) (lf 8560118009296671146032) (lf 5972893719)) (node (lf 3691405331) (lf 1008918477321011276) (lf 3691405331) (lf 3691405331)) (node (lf 15101206729) (lf 9298194953222417596492) (lf 15101206729) (lf 15101206729)) (node (lf 974965) (lf 76972122341388) (lf 974965) (lf 974965))) (node (node (lf 158336117121048) (lf 119857371734106) (lf 8560226106682844512324) (lf 158336117121048)) (node (lf 31339772813353) (lf 819750797746552878) (lf 31339772813353) (lf 31339772813353)) (node (lf 123709622509721) (lf 1022431474018287628) (lf 123709622509721) (lf 123709622509721)) (node (lf 13872496542763149099064) (lf 140747018584078) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 1646727) (lf 3162391) (lf 6493974574551758274586) (lf 1646727)) (node (lf 11342766245) (lf 15435874311) (lf 11342766245) (lf 11342766245)) (node (lf 13624713411) (lf 8265060179407863906358) (lf 13624713411) (lf 13624713411)) (node (lf 107598678076771388835266596) (lf 140748226584608) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 5436219409) (lf 3424579) (lf 7674638258362913259556) (lf 5436219409)) (node (lf 34637904994319) (lf 1135033558995271782) (lf 34637904994319) (lf 34637904994319)) (node (lf 14698504331) (lf 126458199326806) (lf 14698504331) (lf 14698504331)) (node (lf 2056429) (lf 1044938474623098940) (lf 2056429) (lf 2056429))) (node (node (lf 1270046982567772170) (lf 3391851) (lf 936845485825196080) (lf 1270046982567772170)) (node (lf 33538661834773) (lf 125354929684580) (lf 33538661834773) (lf 33538661834773)) (node (lf 5973368901) (lf 117655798153302) (lf 5973368901) (lf 5973368901)) (node (lf 2023651) (lf 7231952416195958210572) (lf 2023651) (lf 2023651))) (node (node (lf 87650737709102135901454371) (lf 1035922481221517356) (lf 972891875030270032) (lf 87650737709102135901454371)) (node (lf 1531963) (lf 9298077843139431333934) (lf 1531963) (lf 1531963)) (node (lf 104576584825608357357895706) (lf 1022424877082640398) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141304224719037) (lf 828752495148040212) (lf 141304224719037) (lf 141304224719037))))) (node (node (node (node (lf 1597573) (lf 9445881521099734106302) (lf 103360267517972) (lf 1597573)) (node (lf 125906229436579) (lf 918833288956182580) (lf 125906229436579) (lf 125906229436579)) (node (lf 9224227823600260169882) (lf 119858847760436) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 69825498701915) (lf 124809065988116) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 10403029131) (lf 3260709) (lf 738678305993293856) (lf 10403029131)) (node (lf 11745452195) (lf 1035940073541779532) (lf 11745452195) (lf 11745452195)) (node (lf 12027736542807803314182) (lf 1026920778652483638) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 131407143297191) (lf 1022425978204897318) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 12013756563) (lf 3424597) (lf 6936768496512700645414) (lf 12013756563)) (node (lf 8781505959783715651750) (lf 1008905283181477940) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 936861435992506508) (lf 15301804132) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8389500973) (lf 1022435876628267088) (lf 8389500973) (lf 8389500973))) (node (node (lf 12684894363) (lf 3473785) (lf 936849883737489464) (lf 12684894363)) (node (lf 34638441930803) (lf 8412535047308448284716) (lf 34638441930803) (lf 34638441930803)) (node (lf 52232641372183) (lf 9371981942711529554020) (lf 52232641372183) (lf 52232641372183)) (node (lf 958517) (lf 78071499751438) (lf 958517) (lf 958517)))) (node (node (node (lf 565253) (lf 3416479) (lf 6493974572352735019030) (lf 565253)) (node (lf 88858040197222780681601030) (lf 100064484524086) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 16980091061) (lf 9371909858729212428340) (lf 16980091061) (lf 16980091061)) (node (lf 53332287299617) (lf 1044959918186889238) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 112711552835723) (lf 3244337) (lf 7969840204539308245024) (lf 112711552835723)) (node (lf 97318390292645) (lf 1144031961552699399) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436416069) (lf 126456320278586) (lf 5436416069) (lf 5436416069)) (node (lf 66527500738601) (lf 140754334122032) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 118208171532435) (lf 3539291) (lf 91265774092326) (lf 118208171532435)) (node (lf 797232803100295312) (lf 102265185566778) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1712209) (lf 8412697194487219961932) (lf 1712209) (lf 1712209)) (node (lf 17114718439) (lf 127558583386206) (lf 17114718439) (lf 17114718439))) (node (node (lf 105014032031895) (lf 3506559) (lf 972880879779774524) (lf 105014032031895)) (node (lf 135802102669463) (lf 981879284283686956) (lf 135802102669463) (lf 135802102669463)) (node (lf 1108004270018969750) (lf 124803965157388) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 17114783975) (lf 792711606051405838) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 598023) (lf 3162383) (lf 7674701301061115166742) (lf 598023)) (node (lf 8486322024707295297670) (lf 14630821978) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 140200551833775) (lf 837769594302578742) (lf 140200551833775) (lf 140200551833775)) (node (lf 843875) (lf 846764697520144416) (lf 843875) (lf 843875))) (node (node (lf 11745353871) (lf 3326265) (lf 972865486616985632) (lf 11745353871)) (node (lf 6936768500368374268044) (lf 123153356161031) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1663051) (lf 117661435084876) (lf 1663051) (lf 1663051)) (node (lf 893003) (lf 140749837393976) (lf 893003) (lf 893003))) (node (node (lf 3825475609) (lf 3506533) (lf 855780692398161968) (lf 3825475609)) (node (lf 12148170915) (lf 1008923974879150166) (lf 12148170915) (lf 12148170915)) (node (lf 1008921229187940496) (lf 1144026463994773580) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 974947) (lf 6493974566855176880140) (lf 974947) (lf 974947))) (node (node (lf 10805829785) (lf 10604290168) (lf 1153040265016705092) (lf 10805829785)) (node (lf 66524279119897) (lf 8264979110216524578862) (lf 66524279119897) (lf 66524279119897)) (node (lf 119311374549144) (lf 1044959917515800588) (lf 119311374549144) (lf 119311374549144)) (node (lf 1007675) (lf 936831191234035732) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1646725) (lf 3293463) (lf 8560009910810986151962) (lf 1646725)) (node (lf 11879653541) (lf 983045) (lf 11879653541) (lf 11879653541)) (node (lf 14161633475) (lf 9298077847537477845046) (lf 14161633475) (lf 14161633475)) (node (lf 134705812644037) (lf 1022420480512458788) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 14026940559) (lf 3211591) (lf 7231952429390097743908) (lf 14026940559)) (node (lf 91277957943850287122169870) (lf 139646903238768) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 51132727140421) (lf 139652339056726) (lf 51132727140421) (lf 51132727140421)) (node (lf 1958091) (lf 140754334220348) (lf 1958091) (lf 1958091))) (node (node (lf 10671579283) (lf 3408241) (lf 972874282844225584) (lf 10671579283)) (node (lf 33538661720085) (lf 10604183664) (lf 33538661720085) (lf 33538661720085)) (node (lf 6241853509) (lf 1144031961552978006) (lf 6241853509) (lf 6241853509)) (node (lf 2056403) (lf 855760901188861964) (lf 2056403) (lf 2056403))) (node (node (lf 11476983971) (lf 819750798753185838) (lf 140751447752784) (lf 11476983971)) (node (lf 33539064422427) (lf 9371909855430677545006) (lf 33539064422427) (lf 33539064422427)) (node (lf 137453652033690) (lf 124804099964942) (lf 137453652033690) (lf 137453652033690)) (node (lf 9445872513900345131196) (lf 1044925280483049492) (lf 9445872513900345131196) (lf 9445872513900345131196)))))) (node (node (node (node (node (lf 155655) (lf 69826975096895) (lf 936845484885409812) (lf 155655)) (node (lf 55528894275619) (lf 11678048302) (lf 140751984623704) (lf 55528894275619)) (node (lf 94905178124558541550600218) (lf 1035923579323858990) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332555817037) (lf 124804636262420) (lf 53332555817037) (lf 53332555817037))) (node (node (lf 1646745) (lf 3277083) (lf 1153022670011826202) (lf 1646745)) (node (lf 15637881001) (lf 16912523388) (lf 15637881001) (lf 15637881001)) (node (lf 6778626117) (lf 8486466144289054965814) (lf 6778626117) (lf 6778626117)) (node (lf 9003074085041039229092) (lf 1022435873675477028) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 14027071633) (lf 3375437) (lf 8560136017098110894116) (lf 14027071633)) (node (lf 105015240155303) (lf 1144052852743716988) (lf 105015240155303) (lf 105015240155303)) (node (lf 100344237589254090412032012) (lf 14630715482) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1663147) (lf 1022425980218163268) (lf 1663147) (lf 1663147))) (node (node (lf 14698111123) (lf 3359091) (lf 1044931877553291312) (lf 14698111123)) (node (lf 103915996995749) (lf 6715425585324827770924) (lf 103915996995749) (lf 103915996995749)) (node (lf 12544308438262711205908) (lf 8486529214475047567450) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 9224480056518695862450) (lf 8560226075896518934540) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 1204363) (lf 141304291885280) (lf 107758448312340) (lf 1204363)) (node (lf 6641602578041397330052) (lf 1144013269854748677) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 68723570810925) (lf 12080578612) (lf 68723570810925) (lf 68723570810925)) (node (lf 1576329145255452758) (lf 1022405086409916438) (lf 1576329145255452758) (lf 1576329145255452758))) (node (node (lf 13624270987) (lf 3227943) (lf 7674638256163890004000) (lf 13624270987)) (node (lf 6862972516324592599178) (lf 1008923973335646294) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 127008023060679) (lf 100063612108854) (lf 127008023060679) (lf 127008023060679)) (node (lf 9076870067985174806694) (lf 1044959919260631078) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10182836929063844724740) (lf 3424599) (lf 7674674288259443916838) (lf 10182836929063844724740)) (node (lf 1450033) (lf 918834390145531958) (lf 1450033) (lf 1450033)) (node (lf 14027415751) (lf 138553901154406) (lf 14027415751) (lf 14027415751)) (node (lf 16980484301) (lf 140752723771472) (lf 16980484301) (lf 16980484301))) (node (node (lf 12617777306) (lf 3391869) (lf 140749837140024) (lf 12617777306)) (node (lf 65425170178103) (lf 117659287601196) (lf 65425170178103) (lf 65425170178103)) (node (lf 119311441748167) (lf 1135033558256975974) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023543) (lf 1153006176531857422) (lf 2023543) (lf 2023543)))) (node (node (node (lf 122887) (lf 3211529) (lf 7305649325995941199894) (lf 122887)) (node (lf 127004935774371) (lf 12483354682) (lf 127004935774371) (lf 127004935774371)) (node (lf 69823216705591) (lf 1026919679140855860) (lf 69823216705591) (lf 69823216705591)) (node (lf 141302345441489) (lf 1022421579353014298) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 1171471) (lf 3424565) (lf 7674728328156437577760) (lf 1171471)) (node (lf 103915460059277) (lf 1035947770123173978) (lf 103915460059277) (lf 103915460059277)) (node (lf 7047159881) (lf 8412634134196832010298) (lf 7047159881) (lf 7047159881)) (node (lf 128108608659657) (lf 1022424879901212728) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 7896026202252887867526) (lf 3318163) (lf 6936804530807277813808) (lf 7896026202252887867526)) (node (lf 97318323159184) (lf 15302115428) (lf 97318323159184) (lf 97318323159184)) (node (lf 62128917192721) (lf 9371927886321861476428) (lf 62128917192721) (lf 62128917192721)) (node (lf 1958063) (lf 6493893502061884063756) (lf 1958063) (lf 1958063))) (node (node (lf 855771900802187414) (lf 1294341) (lf 8560172060188781084734) (lf 855771900802187414)) (node (lf 7010591510958326464662) (lf 1144008871808729132) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526963769431) (lf 1022408384273760268) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577650871) (lf 1153029266276384782) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 335897) (lf 3326223) (lf 8560226081394077073430) (lf 335897)) (node (lf 7046766631) (lf 15033171975) (lf 7046766631) (lf 7046766631)) (node (lf 1144019321196298398) (lf 125356540198966) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1859779) (lf 1022431475360464928) (lf 1859779) (lf 1859779))) (node (node (lf 3288473615) (lf 3506491) (lf 140748226527264) (lf 3288473615)) (node (lf 8707709976289488437388) (lf 125353252028516) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13758980291) (lf 13691125836) (lf 13758980291) (lf 13758980291)) (node (lf 909355) (lf 1022425979681292348) (lf 909355) (lf 909355))) (node (node (lf 14563877015) (lf 3539303) (lf 882802290162434096) (lf 14563877015)) (node (lf 12550824099) (lf 1135026963469008986) (lf 12550824099) (lf 12550824099)) (node (lf 14698602707) (lf 9371927891819419615318) (lf 14698602707) (lf 14698602707)) (node (lf 679987) (lf 6789194529629104635916) (lf 679987) (lf 679987))) (node (node (lf 15100813457) (lf 783720902088310828) (lf 1153049061109858372) (lf 15100813457)) (node (lf 101717107974313) (lf 123156980039726) (lf 101717107974313) (lf 101717107974313)) (node (lf 52233044189211) (lf 1022401787338113038) (lf 52233044189211) (lf 52233044189211)) (node (lf 2072701) (lf 828750296124751892) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 548875) (lf 14093884496544902398014) (lf 936849882931986452) (lf 548875)) (node (lf 55528894341157) (lf 1135002772669693998) (lf 17180639324) (lf 55528894341157)) (node (lf 105016045559963) (lf 100067638165556) (lf 105016045559963) (lf 105016045559963)) (node (lf 68725718605901) (lf 124806381305876) (lf 68725718605901) (lf 68725718605901))) (node (node (lf 1006739467) (lf 3277089) (lf 1153035864151556122) (lf 1006739467)) (node (lf 3154468899) (lf 17046741118) (lf 3154468899) (lf 3154468899)) (node (lf 918844288368394372) (lf 981884781841825846) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1892455) (lf 140752723410980) (lf 1892455) (lf 1892455))) (node (node (lf 1812111379) (lf 3178833) (lf 891802892347424804) (lf 1812111379)) (node (lf 131404458762415) (lf 1026915283644481580) (lf 131404458762415) (lf 131404458762415)) (node (lf 114912724082829) (lf 126458870415456) (lf 114912724082829) (lf 114912724082829)) (node (lf 8389533805) (lf 124807723860036) (lf 8389533805) (lf 8389533805))) (node (node (lf 102815008776339) (lf 3506547) (lf 8560136028093227171896) (lf 102815008776339)) (node (lf 846777897163571364) (lf 8412526040109193527340) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 52232775721043) (lf 1135026961187274842) (lf 52232775721043) (lf 52232775721043)) (node (lf 991349) (lf 140746884349964) (lf 991349) (lf 991349)))) (node (node (node (lf 1597587) (lf 17249059040) (lf 1044949469739221012) (lf 1597587)) (node (lf 8412526040113757855876) (lf 12214902838) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12685107381) (lf 8265060178308352278580) (lf 12685107381) (lf 12685107381)) (node (lf 53332690051105) (lf 846759199962005526) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 1155085) (lf 3440941) (lf 8560081971703559094304) (lf 1155085)) (node (lf 33538393350181) (lf 117656670568534) (lf 33538393350181) (lf 33538393350181)) (node (lf 15503909063) (lf 1144014369366933558) (lf 15503909063) (lf 15503909063)) (node (lf 66528037642343) (lf 1022431476434206768) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 84023517546404981246148614) (lf 3277145) (lf 1153024869840420902) (lf 84023517546404981246148614)) (node (lf 62125695672361) (lf 100066162311222) (lf 62125695672361) (lf 62125695672361)) (node (lf 13624729743) (lf 17046683760) (lf 13624729743) (lf 13624729743)) (node (lf 1957999) (lf 1044959922616074328) (lf 1957999) (lf 1957999))) (node (node (lf 88521357615255) (lf 3506557) (lf 7969876248729490063420) (lf 88521357615255)) (node (lf 93696104730989123407855654) (lf 126455380754476) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804250415255) (lf 138546787582064) (lf 135804250415255) (lf 135804250415255)) (node (lf 8121147447) (lf 738668410388643854) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1171591) (lf 3326217) (lf 7674638250666331865110) (lf 1171591)) (node (lf 127005338427555) (lf 102263507779642) (lf 127005338427555) (lf 127005338427555)) (node (lf 105015911309487) (lf 1135006070466281524) (lf 105015911309487) (lf 105015911309487)) (node (lf 140752589619408) (lf 124804905287706) (lf 140752589619408) (lf 140752589619408))) (node (node (lf 1215997189164187654) (lf 3424567) (lf 7674737335355692335136) (lf 1215997189164187654)) (node (lf 103915728511117) (lf 119855828107354) (lf 103915728511117) (lf 103915728511117)) (node (lf 15638012103) (lf 8412697184591615311930) (lf 15638012103) (lf 15638012103)) (node (lf 1049465172316979368) (lf 1022435875017654328) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1677910037) (lf 3440993) (lf 7969822198936891752496) (lf 1677910037)) (node (lf 3557187619) (lf 16912728188) (lf 3557187619) (lf 3557187619)) (node (lf 14027432137) (lf 9371972922318135263308) (lf 14027432137) (lf 14027432137)) (node (lf 13577312605488510992464) (lf 792710503452540940) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1318945) (lf 117658348478550) (lf 140750239793214) (lf 1318945)) (node (lf 9076653869361651826838) (lf 100067235512366) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526963769417) (lf 1022421578413490188) (lf 66526963769417) (lf 66526963769417)) (node (lf 13872496543863466164312) (lf 1153040261392826382) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1187975) (lf 3277077) (lf 1044917583902113814) (lf 1187975)) (node (lf 3825606697) (lf 15301640199) (lf 3825606697) (lf 3825606697)) (node (lf 4765294659) (lf 138550679928886) (lf 4765294659) (lf 4765294659)) (node (lf 64328208785445) (lf 87967574769696) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 5435957261) (lf 3309887) (lf 6789194542823244169252) (lf 5435957261)) (node (lf 34637904994343) (lf 126452763590758) (lf 34637904994343) (lf 34637904994343)) (node (lf 1794251) (lf 119861129461846) (lf 1794251) (lf 1794251)) (node (lf 109412288176133264657432618) (lf 103360737542204) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1269787) (lf 3309929) (lf 7674737344151785357360) (lf 1269787)) (node (lf 33538930286643) (lf 1135030262003892320) (lf 33538930286643) (lf 33538930286643)) (node (lf 14698569875) (lf 1026938370838528086) (lf 14698569875) (lf 14698569875)) (node (lf 2007267) (lf 792710506405560332) (lf 2007267) (lf 2007267))) (node (node (lf 2885984291) (lf 11543085063) (lf 140750776664134) (lf 2885984291)) (node (lf 833265998702641304) (lf 11677925422) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 50033349713947) (lf 1022413881966198798) (lf 50033349713947) (lf 50033349713947)) (node (lf 14020088513050675216444) (lf 87967104499732) (lf 14020088513050675216444) (lf 14020088513050675216444))))) (node (node (node (node (lf 1138821) (lf 141304358953151) (lf 882808885621522452) (lf 1138821)) (node (lf 95119098552483) (lf 12080685108) (lf 95119098552483) (lf 95119098552483)) (node (lf 9224227824150620029082) (lf 102266661453876) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8389369933) (lf 124807723646996) (lf 8389369933) (lf 8389369933))) (node (node (lf 2885902347) (lf 3178789) (lf 7231862355198526914592) (lf 2885902347)) (node (lf 11611234467) (lf 981896877879017548) (lf 11611234467) (lf 11611234467)) (node (lf 1026932878649892996) (lf 9371954895824997842998) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 108203214782563297027211302) (lf 846767996055027750) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 10403111059) (lf 3342673) (lf 90166262464548) (lf 10403111059)) (node (lf 105015105904783) (lf 981880386882322478) (lf 105015105904783) (lf 105015105904783)) (node (lf 130306155323533) (lf 139653010145376) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315693645) (lf 124807858061382) (lf 7315693645) (lf 7315693645))) (node (node (lf 120409073901723) (lf 3408249) (lf 8560172056890246201400) (lf 120409073901723)) (node (lf 1098981675319574692) (lf 7527091331768779194412) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 52232775720983) (lf 9372081019704308629600) (lf 52232775720983) (lf 52232775720983)) (node (lf 8389566517) (lf 792711602964168718) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 106501) (lf 3227907) (lf 127550328897556) (lf 106501)) (node (lf 30239724199971) (lf 1026920779659116598) (lf 30239724199971) (lf 30239724199971)) (node (lf 16980091067) (lf 8043744285419708792884) (lf 16980091067) (lf 16980091067)) (node (lf 53332555800657) (lf 1022435872735952918) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 9887797121270329483268) (lf 3457327) (lf 828750298540867616) (lf 9887797121270329483268)) (node (lf 90673421238059478307651620) (lf 1135024762768031830) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5436416071) (lf 119859250413626) (lf 5436416071) (lf 5436416071)) (node (lf 62129454227529) (lf 124806381666352) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 118208171548823) (lf 3440987) (lf 1153030367398641702) (lf 118208171548823)) (node (lf 11216124826914795094032) (lf 1008908581716361274) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 130855844003982) (lf 8412679180088710447180) (lf 130855844003982) (lf 130855844003982)) (node (lf 8523735143) (lf 127558583386204) (lf 8523735143) (lf 8523735143))) (node (node (lf 105014166282391) (lf 3408255) (lf 7969930291925018607676) (lf 105014166282391)) (node (lf 105015777091751) (lf 139649520484396) (lf 105015777091751) (lf 105015777091751)) (node (lf 972895731106496662) (lf 124807724097604) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 7986798679) (lf 6789194530728616263694) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 139271) (lf 3260685) (lf 828744800982728726) (lf 139271)) (node (lf 8486285992611741450374) (lf 14362386518) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 140200551866543) (lf 8043618185729653817398) (lf 140200551866543) (lf 140200551866543)) (node (lf 1153045214162190496) (lf 792721501991600160) (lf 1153045214162190496) (lf 1153045214162190496))) (node (node (lf 96217938911371) (lf 3227961) (lf 936836689732173856) (lf 96217938911371)) (node (lf 130304812884133) (lf 1026943869269082208) (lf 130304812884133) (lf 130304812884133)) (node (lf 14564335817) (lf 8486529196882861523002) (lf 14564335817) (lf 14564335817)) (node (lf 909421) (lf 101161714303032) (lf 909421) (lf 909421))) (node (node (lf 2214797333) (lf 3391845) (lf 1153022671488221232) (lf 2214797333)) (node (lf 3959840787) (lf 1026932875830526028) (lf 3959840787) (lf 3959840787)) (node (lf 15101206673) (lf 9371981929517390020684) (lf 15101206673) (lf 15101206673)) (node (lf 958563) (lf 1044912086343385100) (lf 958563) (lf 958563))) (node (node (lf 158336117121040) (lf 123155906617440) (lf 1153035866970128452) (lf 158336117121040)) (node (lf 66524279136309) (lf 9297978763947629002798) (lf 66524279136309) (lf 66524279136309)) (node (lf 123159866687688) (lf 1022435872064864268) (lf 123159866687688) (lf 123159866687688)) (node (lf 1024123) (lf 1153049057485979662) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1187973) (lf 3211543) (lf 7231844337501482516506) (lf 1187973)) (node (lf 11879653543) (lf 15436144742) (lf 11879653543) (lf 11879653543)) (node (lf 14161584323) (lf 8412634131997808754742) (lf 14161584323) (lf 14161584323)) (node (lf 134706081112293) (lf 1022408385884373028) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 9731956877) (lf 3490115) (lf 792723700545093668) (lf 9731956877)) (node (lf 34637770711055) (lf 1144040758115811430) (lf 34637770711055) (lf 34637770711055)) (node (lf 1679437) (lf 14362214486) (lf 1679437) (lf 1679437)) (node (lf 1941707) (lf 1044959920737026108) (lf 1941707) (lf 1941707))) (node (node (lf 1270064574753816586) (lf 3457387) (lf 8560226095687728234544) (lf 1270064574753816586)) (node (lf 33538930286629) (lf 125354929750116) (lf 33538930286629) (lf 33538930286629)) (node (lf 5973368853) (lf 1135024762163953750) (lf 5973368853) (lf 5973368853)) (node (lf 2023635) (lf 828739303424589836) (lf 2023635) (lf 2023635))) (node (node (lf 11208532131) (lf 94566926385196) (lf 1153040265822011472) (lf 11208532131)) (node (lf 34638710399027) (lf 963865985285799982) (lf 34638710399027) (lf 34638710399027)) (node (lf 104576584816600607743361050) (lf 1022425976594284558) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 141304224653501) (lf 882795691481792532) (lf 141304224653501) (lf 141304224653501))))) (node (node (node (node (lf 1138823) (lf 1153061709118619838) (lf 1044938474622779412) (lf 1138823)) (node (lf 99517413531813) (lf 1026919680013271092) (lf 99517413531813) (lf 99517413531813)) (node (lf 1548349) (lf 123157382692916) (lf 1548349) (lf 1548349)) (node (lf 69825498701911) (lf 15234465812) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 11476770955) (lf 3309861) (lf 6494001599448057430048) (lf 11476770955)) (node (lf 12550791339) (lf 1144026464464650316) (lf 12550791339) (lf 12550791339)) (node (lf 98531217821732469624815622) (lf 1035927977370370102) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 135805189808295) (lf 1022431475763118118) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 14161240211) (lf 3473749) (lf 7674638259462424887334) (lf 14161240211)) (node (lf 8781442908838841073806) (lf 98966650617908) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8707800064226900869260) (lf 138553766936676) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315497005) (lf 114355853819984) (lf 7315497005) (lf 7315497005))) (node (node (lf 12684845197) (lf 3506553) (lf 8560226100085774745656) (lf 12684845197)) (node (lf 31339772796967) (lf 8486322023603420708908) (lf 31339772796967) (lf 31339772796967)) (node (lf 103367511432038939215151174) (lf 1135032458745348196) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16980549861) (lf 1044913185855012878) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 1155205) (lf 3514795) (lf 6789122477532624715798) (lf 1155205)) (node (lf 88859811084653856798556166) (lf 100064484589622) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16980091053) (lf 8265123228703135580212) (lf 16980091053) (lf 16980091053)) (node (lf 12986944728738600517712) (lf 1022407285701640218) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 11611021453) (lf 3260721) (lf 846764697050382368) (lf 11611021453)) (node (lf 103915728511147) (lf 1008926172358901850) (lf 103915728511147) (lf 103915728511147)) (node (lf 5973286981) (lf 12483166266) (lf 5973286981) (lf 5973286981)) (node (lf 66528037642313) (lf 846777891659677752) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 118209782145171) (lf 3195229) (lf 140748629180454) (lf 118209782145171)) (node (lf 97318457409704) (lf 13691502668) (lf 97318457409704) (lf 97318457409704)) (node (lf 62127843418185) (lf 8486484170782192386124) (lf 62127843418185) (lf 62127843418185)) (node (lf 1958119) (lf 17180680286) (lf 1958119) (lf 1958119))) (node (node (lf 105014032031887) (lf 3539327) (lf 1153040264479834172) (lf 105014032031887)) (node (lf 105015642841239) (lf 9371954890327439704108) (lf 105015642841239) (lf 105015642841239)) (node (lf 1108003719927611542) (lf 1022399588180606988) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 17114783959) (lf 1153018271159943182) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 204805) (lf 3211535) (lf 855766398747000854) (lf 204805)) (node (lf 1384489) (lf 14630469639) (lf 1384489) (lf 1384489)) (node (lf 140200551833759) (lf 112162400469046) (lf 140200551833759) (lf 140200551833759)) (node (lf 811075) (lf 1022421579755667488) (lf 811075) (lf 811075))) (node (node (lf 6420178585566483398790) (lf 3359035) (lf 972865486751203360) (lf 6420178585566483398790)) (node (lf 8707709976289488486564) (lf 1135030260460388448) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6107537483) (lf 119860458373196) (lf 6107537483) (lf 6107537483)) (node (lf 892971) (lf 855787289937690684) (lf 892971) (lf 892971))) (node (node (lf 5972959257) (lf 3359079) (lf 855780692532379696) (lf 5972959257)) (node (lf 12148170899) (lf 1026938373388664918) (lf 12148170899) (lf 12148170899)) (node (lf 1728595) (lf 1135019264605880396) (lf 1728595) (lf 1728595)) (node (lf 974931) (lf 7674566187574735667212) (lf 974931) (lf 974931))) (node (node (lf 10805829777) (lf 10604306552) (lf 107758448508996) (lf 10805829777)) (node (lf 11511025036863824265240) (lf 9297996778346138517550) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1008925627905540248) (lf 140752723214348) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2072827) (lf 1044917583901540372) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1253521) (lf 3326231) (lf 6789194537325686030362) (lf 1253521)) (node (lf 12416524453) (lf 1089656) (lf 12416524453) (lf 12416524453)) (node (lf 8338874188302428700867) (lf 9371864823832450269238) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 134705812644005) (lf 1022421580024102948) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 10805715085) (lf 3227975) (lf 7674674287159932289060) (lf 10805715085)) (node (lf 91277957943850287122137102) (lf 139647037456496) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 44535388872717) (lf 123159932829786) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958059) (lf 1022424880303865918) (lf 1958059) (lf 1958059))) (node (node (lf 10671579275) (lf 3441009) (lf 1153040263674527792) (lf 10671579275)) (node (lf 93091568025198314593337380) (lf 139648580960368) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6241853461) (lf 8412724223781565628506) (lf 6241853461) (lf 6241853461)) (node (lf 2056371) (lf 1153025967607234572) (lf 2056371) (lf 2056371))) (node (node (lf 12013854883) (lf 837765197128482862) (lf 1044949469739335760) (lf 12013854883)) (node (lf 34638576115739) (lf 981880383795314734) (lf 34638576115739) (lf 34638576115739)) (node (lf 137453651968154) (lf 124804099981326) (lf 137453651968154) (lf 137453651968154)) (node (lf 1153060609606975676) (lf 1044926379994693652) (lf 1153060609606975676) (lf 1153060609606975676)))))))
set_option maxRecDepth 524288 in
private def p41104 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x266c467537d8f364dee4cd898b93161da2462c9a911894de6444937793422172496c1d3125a4dd64c9888ca6e7259447248539346214a9b8c16b26df04140454ad9820e022a561cac31582022a56bcad715b2022a9b6c899108d4dae42489931225226e4c9889aa6d303f4045536782da022a9b2c28d084a101a9b1d21f0f2a1b743f5536187a20f2408b816502894d7e3f1874309de208c3bb85faa6931f8c2ff85fd0dfa4d229aed33d0c021c242b7856d05364d6e14b8032a6b30604915c43324554d5e1b4836725d94b5647488f31279494e3ee8447126924ce929893292e704140f449279336249a377c6ef0e9e4b544b953558212022a9a9c8f311d125964c18964a5731f7422392b8a6a31bdc37885330c8e16da4d9c9b311be20363ec880d0ec2100a9a7c94d0c854d3692c89a4a6971d44193831ca6931ddc41153478aca186c2f85345821215749a1c089068d4d063c18708a67f1ec439b880aa67b1c043c08600a6770a0c1f9533989ca146a99bc4d501154bc63f293330836486c1b3836925e149363f287ff10021dcc92648819342220299ac88f1097212c03653338fca1c1c15182a524314cc644688d79326235a997c2810da5236e4a388daa65b15942d0532b8fca115c41053298e66202a4bbc9770ddd4bbe3df881a8c071f943c2836706d24bbc30149a78fca17f43c2841c907b20f44d3532786c24b1a421c843134a1fb2992c29f0e114c8e3f2829f08ae1d14411877908394c8606e85368bb706042ed531f8fca0a7c22b8745082a1de4411531b8e564c6a98ec29908664c6e06182e2a63326d449948118fb22042923c4af242d25463f29246926b1ed440747598fae26cc4db8843107a269449a8758907f20fc4a847598bea17cc36e87590fd54c5e08b814aa62b1ccc3da880aa62710cc19f52bd8fca0d8495e45db8fca0d8422884168baf175c04385daa6231f9422c8822a61f1f940cb921886874abc45a433f8686020419f45bd8f8e05041e845b78b7a1ddc2db530d8e761f643da844b10194c2e27884ed00654c263ec87eb258a4c12983c4af0f861a9c29d8533063203f406f53058fb21ec439b880c8d2f197434b53038cca1cfc25787c30d4d4c0627292d2a5ff1c6c3f9c7950fe54bf622e881ca5f709ec13a8686a5f319943348256a5ef210c4b986eea5eb1bbc4d289b512e524ee41f893aa5e726a449a52f189ea4bbe2798032a5db13ac2738032a5d7202c928d25112694ba6055847d023e00ca973c4350e520b7a972c6ab0d294b8e4b189b8a5c3199c33480329217260c48552df8e4e200296ec75125b7269c4d4897ca5b348744bd52d78e264b0c3a888b525ab26d44bd52d38e564a4a968c5630c1617c2967c733259b1f6440652cb8cc61e7c3908686a593037414f845506414b1e3e3814107954b1695789b291731e142df4841908222e24b1c99b12c54b0e145832905f50fb61f686eea58304041a252bf8dde24e44c18976a57b114420a52bb81860b9295cc35108054ade14883510815202e3ec880aa56b14f43a74907926626d448352b382da0fca958c933255f26d44d248b7930622da956c8b7130626ea955c05304aa1d0493752a987c601b446c884b92f2212a34cc3650f0e046c1e5430b80a61a641858256a54f010413a81f704550e661dc83e8871f0e3c3b98398a54b014c13b830704a905ee0ab810f024e075443589a3111505e60bd800b02f14a8e07581d0a5430d6c20a529f86b20f2a90bc7c5242d4a763bc87850b694a6e34d84cf25014a66332869d0e11433e0fb8228a18b431425b84b5218d431686784bd21894a5e39186cea52b07f415352938fca0a64384529182da136c945528f8e7e4a362728708a503014c940528b80a609e4045528988c61d14233528784de0f7a942c2950e5613a4384528381060204037928184b200c4258527f80aa133c045527da1da1d3486d527b859e0d1a93cc6650fc21ef43c35277833a0e5a93ac72b05bd49ce26c86d29133268c44c526d80a649b2937c27524dd0036006800104221c6410a527182d207a2937c05303ee0962936c2590036022a935c00f000a0004036849b108a23ee4d088fa8ab31564045526983c2194a933c7df0e421e7c3fe526589b2022a931d2610fe2269442188df130e100c3758768a4c31b6436f87690806497e4c5899b11c548f63f1923ca4bb01fc2ec525b8ac2170c2cf41958e8e14ea0c8c191032a00ca92cc9b511bd495e3ec83510f6a102c91a880ca4ab490431f5253936a252a928c83d136d493e0a081cca463196c3cd87192461493637c8414a49705042dc52498b8618fa342c6630d09491e20b84190ee61be4401524590f2264c43052438fc613a43005241a43a252a91fc7e30ace48f627785faa44b1f8c912523b8f2e1c7421387eca47313a429152378fb2203c40887550dae1fb291ac9b711c326a44705233869a100a918c20f0ce948be26a86d2a45b1f644998935108620f44d289b70fd61b5c405522b85321062914c3d70fa5243e42e89a1121d489e1b0846aa44b13bc911c5670c0548863ec873b051620344bac6ef136e0fb64d4897487d70fb404283eaa43f1f6c2b1860d0be148764da89b2a43718043c2841aa43318042b6856f0065485e332874104a61a9a90ac7c110451b3603f8085068d1b2e36580890d99) (q (ReplayFast.packedGroup 6 0x4e0292bd3cb26c1492e3eb9362a4670ca496b52198fc6486236dc6db24c1486e3f2921a936b111c92b49a98cba4f6a4d1c7c7249526863f092fc93371f74919499980924e124c9c65d273d26460299392931f0a0c9b7498d8fb24aba4c3c7dd26c9260e3ed9346873305941cc49818e6a4b0a4bcc72b257525de22292b6926b1f6449a496d8fb64b424b5c10124f5101e3ee84068ce3196c33841278072049a349c65d0d25084e01d8212842b00ec10a421180760842244c03d091102d601b80b4816300dc05840b3806e02ca05bc037016d04be024812e825b01240964131809204c2095c0490255032e02380ca8193011c06440cf808e033a066c047019908fe025823e8483012c120423d809608f2121c04b04851276026849c893f013424f449b809a126a251c04d0945128602684a0901f1f6440746958cba1a5248dc9a91235255e4d48956912726d4449484d936a21324afc9b512bd248e4da8922919726d4465483992f220e244ec9791139215e4bc885692a725e44b648bf92f222fa431c97910c524564bc8914920325e44804837932620da47fc99312d523e64c988f8914f264c4534879932621e2436c99310d923ce4c988fe83eb23cc0fa48d191e62342459c8f31165213e4a9884e9253254c494492192a62482486c953121925c64c1897692df260c4c04471933611c24acc99b1331231e4cd88c6923b266c48e494993362562478c8f11291251e4788970926323c4498491791e2245a482c8f1120925064a3896e91df251c47748ed928e23b2460c947118122a64a388a8913f251c44f4835934620d249fc9a3127d220e4d188829067268441948f793422502451c9a111451da64c8876891eb263c3b44895931a1da2449c9870ed111c647a8470909f23dc23841f5912a07d2426c89303e901b6427806c908f21340364845908e01b241dc84500d9005641d8014907320e400a4837906e005241ac83500294fae24387170f32142c05782e5040a19d2474c8e911e626fc40952e58e62197497244038fba100a205c7dd081510163ee840488131f7420447eb8fae1faa3f8c7d70fe1204e3ec88128beb1f6c2fa45f98fb617e22f8c7db0be117ce3ed85f28bef1f6c2fb46738cb619ca33ac65b0ce94e0e0289382a63b1cac98e522b8fca48aa9acc7e526b14cae3a2932aa5df1f84977430b84ee0c2a955c27525554bee33192faa5cf0a6497352c98e8e4b2298bc051262d4b7e3ef92dea4471f8c91152a18fca4a82867c275219d4a6e13d929aa4e70a1c939425580a6095212bc05304ad0966029825884bb014c12e44b180aa12c240fc7e1103d20763f0881c90431f84410481b8fc2206a411c7e1104548563f0921484b7014c12d4229808208a22ffc7e30bfd17f63f185fc883b1f9420e45fb8fc617ea300c7e30c011ffe3ef87fe840719a4101447f8cce11fa353c6650d4d05160288144828f01440a3414b80a2052a0a4c0510291037e02780de818b00fc062414380a2050a343c6630d0d1a2e331868a8d4b199435246a38cca1a8a350c6650d41089e0208226845f0104117422b808208aa116c041045912460218490891f010c247449580861252249c0430925125e0218496882b1f9420a44178fca105a20cc7e50831106e3f2841aa4771f5c91d46898cc61a22346c6630d19200e3ef880290031f7c40047fd8fbe1ff23fdc7df0ff54f3602093cca67b1f8c99e52f980a64be27b2c2b3055e3d92419c8330029029606f80a5014e1c2289cd1450e9a44e29f4d18b22fe1f348ab53e79a5a2fc41948bb4a7cb12c4333847b0f0d4f7e3c3812127bd4f8e38182a505461e1c9f0c5690ad600ca9efc7030e0202b497053dd835a069c04e80c4a7b71cdc34a53d9809e014c18f52ada55a0c029ebc719041e0ada9eac36108a216f29e9c0550b6d35c63d887b31ae14f4639d873718114e0601584f127014f3e2728536a79b01cc011822aa797014402983d090871f5c42153c9a43a25529e2c65d0e721ee49e253c785224f0e22493c2a78b08ec34a53c38e7626ce3eb89b2a553056495453c18c2e29229dfc7930e2a196c3eb89551186269433a83830b061fc29dec7930e2a1fb63eb87eca7770a6417048c9919222c64c188b0a7734424810837b23211fbe3eb87eea4670a4491953b7857e1c22957c5650c4217ca4d9c7ed255e26ca46fc6211015210e42188dea76b169c3c353b38fba0a442228402a76301041ad842f072d256e1bf895b130623229d7c959133622ba9d6c8b711c9262e4cd855f13154eae261938aa4bf497c3b448b5936a22d29d4c2611d4d4e2e9c5806ca74f01b49c580b6a74b01dc03d833c920f241c28253a39306256a42ec0471342217406453a18fc21f941868468a73f1cdc3494849932621240364891922e074c4788890a73b15349b5d36b00d94e6e589844916614db6036936d04214e663c987150cb60e541c98205083e19cc3f6939792b2266c4d5539582ca022a9c9c30704ad4e462d681ca90eb268443a536f82d24dba4c4c9a913121da29c7d38f1746108c5c4538f884a109c60b538d83a64dd69ba887890d7268c435538b90a6211a9c4c88d03b54e1e30b8d3aa70b04340964d858c4233c26a4c60d19fd35166a286050c1635226a2cd850c2235129c1c16702854e06258853aa6ff34d42248bf0919f) (ReplayFast.packedGroup 6 0x226c42a80b0ab87218c4a255c1913e21c2adac08f2b6956fe429885eab7b1c9438482c50d0d554e0939553025956ee25786d2ab73023c06555b5819256d442f55b7822a05dc0968879110956d642980b2ab6705dc4408850ab631e0c3ba83cc901b1f74ad7897111ca26ec40655af8eba1d94ad6d2cd2b5748d420155a984fa08aaad3d2dd0fd555469859550ab4b09fc11455a38f2a184c3f755a1820a49c2acfc1512afa0454acec86110f204b299bc043266d566e261863d01e64e72accc681092d565e9c78c292b2b2ed42108cc2ab27026c062559189ca52126c0cd270c2618346c0558f92b21f42ac6c621293d562e3d685c70c36167a6bfc61f0c4235faac4c6d72599561e30d917cab0b224c4ca558386a2498aac0d3970ce155fe3b08402aafb0254064557b90f204aa7fbc039007a00ec7fb55798e760a444d955779e2a3a843488f2ea74303ec18693a1014955d61dc816507e155ce38e87950fd955c6a1d87ee91e323c443f556fa7c216e2ab6c7b1260a4b8c4c9556b8f0a16e2ab4c12100654b4626492d0aacf25644dc556583da0842ab1c2cb04515586342944525a1557e18680fb06794d063f2829f0e8e4d0420d555d8ee6106aaa2c3612a89556e2b08586aab3058c0a455578e7e09443535555824e554e4358876aaa31cfc384554f8e76204aaa6c7a108620d6c3fe954b8df2106aaa4c34b29d5543e14f950ea82b1e54a0a55158e2e5452aa3c07f06895516227829f0839550e26f850aaa831ea4407553f8b8617246ba553d84a60f42a9dc117028954e63af86e50be154de14c8433082920763e08453103954d639487fcaa671cfc3e184af0d4154c626d86d4aa5f083c3cd8672aa5b0d2c9bd552b8dda102aa94c65b26f5549e211899a93431f043a289a0aa4b1eac9bd5523852a0b8aa90c7a30f0d547e14a8708aa3b03ac05b551b841e0dfa5dcc71b17712f0638a871d178154662b185f2aa2f1d1422b8822aa2b121c33a5513844a0e5aa88c42f06b65294a74550f885e4a82a74c42f29d154361ad93e32541542e92885f4a8371e8ca0d55098fd64b144075507a7c6106aa82c5512a071394a47c73f291d54063d18684a9ff1ba42f854ed8f2e1c74a7654fd813600caa7dc71d0fd553e639d8c06a9ef17142d054f58b8a1612a79c71b282d53c6112868697731c745dc54ef8f861a8aa76c4270fe153ae32e87b926f553a61ad8416a9cf0a9420c54e58d521a8aa71c6d90fd5538644989a4a66b4cd40e854df90922182a6ec08929b702142f053fb8f164feaa6cc70705c5535e0b38148a9ab09e412d54d38d521a1aa68c16b0bc2533e04181e8a99b1b8440554cb82d20fc2a64c07f0ab9531e1ad8392a86310cca1854c58c9a191c86f54c385ae1c22a60c1630285513e2b0944ea97f0894a5ec7250d1952ee36e87eaa973063497854b789d25212a5ac18d248552ce39494b1887e200aa57c7470e1152b64ac88e2a95715842c252418f66170c40792410c8552a614c8414a94f0d6c3c354a588360a7c23554a3923a25649bd858706e61f4a9b5c4c504e64dac2a554a1927626f4407549f8f521e2c916549d936e526e41e87eaa9331c543c987ea92a310dc4a8549785324a82a4ac21905bd51ee2b1947aa92713a42fd5491893216d2a47c4af0a6552363ca87b30b86522ea408642a91311dc24754878f7a1cf440d54858e56030c29054838f3a4deaa3dc7950c1a48b6925922d0be226dca3d5481929a252c41e921d28ff1fac36b880aa8fb48742f8947b8dca202aa3cc6a909321a82a3bc93b0be551a635086a50de21d0497d946904a951d635494738b821f3aa38d2c50fd951be3a086a0a8db07ec113546b924226baa34c1f70d0d519e38b85c30f3215843089465890e518e2c2850528c3242c48f545f8f1a15942e29398a8bb1cf43de84cd28b7136c35054598e7a1ef435386a128af09ec36a545584f60952a29d2f30be1514624c8532a89f17142cf544d8e421e7c3fd544b8f9e51264af8994a88f136c8f554458e4612343425443931226daa20c29f064950fe1e98390a81b1c84a065399890e4e62a1ec0a301bd50ee41e8996a87309fc1f8543782da1782a1ac2870d9d50ce3c686ad0fa150c614c841aa85f18242e1934fa4964d3aa16c959126d50ae217841aa853211c454823ca84f0c84191829d04b1509614f8414a8471bc43425421908e230419b541f8d5a4d8e38b9362a733182c9cc896ca83b154432a541b844a0e42a0cc9b725e625b2a0bd2b10fe1505638e87f0a827121c8f1524ba5e620f49255411906a217aa07c12f10ea20eaa06c79f0d09502e37b87faa81315442728532a80f181c26f8982a80b1d1497753ed8c0e4fb2a01c7451041500633893ff8b0a4ff6490895ca7f718549fcc71b0fd54fde3a192eea7eb171c90453f38b92181431f52498c2649229f8c7270ff54fbe2b2860f27db137c2f853db89321a4a9d3c27d045d4e7e14286cea73316149c9c91d126d4e1608b8142a7031e3c2e487cea6df16dc2da856b02854d962b385faa6c7121c33853618e2a1fc29aec5c70f9d4d1e148840aa60f0a1436952fd8e86206a96bc9270b3d14d637e8534a5a311cc25852c38b8a1f3a4b6c4df12d94aee39f9306a56f00dc9d352af8fae4e6293dc7e326b9498e3eb9262814b013c0525261803e))) (q (ReplayFast.packedGroup 6 0x198c33482810455500638b848728015b0630d85650be55afe1788334ad7b214c05856bb89a21242b5cc6011a0d5ade7468e2306f63b62b5ac4d1020614542ae56b38cc6199403a80730d9d53c60b6808b050653c2b01d2a7063953c613f82e0a507095c1e64f2d84fe08aa147cf191e5a166471d4239837e14ea0fac28f0472081c1a781f495d30a1c1f44aab887e2a963cf880294df062c0c38032944b1d0c90a49c58e661ea496649c38f4653c208ec0ab023a066202ec04900ba3e9234fc84711b64a1a34ec6f10df20c8234cd2a72d62195e39286848b67059c2d68146894f0dec7d0405d80ba01347e484a70b5a3f3c32b8fa10d323f1c23986830f4619f42d98fd68d333e840268fc9094e16b42c08fce8d0711cc2494657809a3f2425385ad1f9e13247e385811f41129e2538fcf1f4215fc7e945b380ba012c7da96031f821f34512858106f63f1c7d886830925129e0268fc902ce076202ec04d1f9201740f1c1670b5a076626685dc80bb012c7da805d04f209ec7e086571f9d01767018e05009a3f240258fb500ba3eb40ec81e31f82012c7da83bb02c60fc20ecc163036e0f0c0a48143023207620f1c3d300ba3eb40b18fcf00963ed40268fc91c0a380c2538083020e3f2c34c869d0b66584c7ea81430c62078c533469d828e4a0c34f96128d3301441e283c10d3207643c393e508f615c434e88ff89de14da253c05d1f5a058c7e7804b1f6a01347e480511c0a380c25383c103b223fc04589c30b8a271247fcfcf009a3f2426786578cae3f5a253c04b1f6a01347e48e051c06129c12c802d03fe07640a344a79f9e012c7da804d1f9201447028e030d361a7c7eb96130f9a051c4e284a7011507662d885b30f0d01767e7804b1f6a01347e48e051c0601742d885b30f0e0f040ff81d904b209ec13c8fd71f82195e3e68a8083b301342578fc880bb3f3c53781cf00963ed40268fc900ae016402d8aa50cae1a3c34d869f1fae01741cd83bb1f821f341f188d7271101767018e052c2629bc0258fb5009a3f2402b805900ba016c5558fc10f9a051c0438fa103b216044468fc711fe11cc362866b09252aae0b29603028e0d7c08d87868caf3f3c0258fb5009a3f2470292d11f8e195c937929b1f621a2c7eb866d15561714574465780a20f141e093e50996195a56ec27904b12a967e78aa50b8a2b72537c6331fa927be50c89ef041e29bab58c1f7044d447617b911cad5f09dc14286a4ab171594ac5441586ce0a8c20a54558d4e515435056ad8d1a0a0434256ab8e46122c34656a98e560b92b18c78d2c615a9e08081090a3d5a3e07c943c8c07065c301968ead4b13a42ff568f832e5a3a301c7850c055a8e2299214ad43121cb28569f8f6a4b32b4ec27f045d5a6e2df81670bc15a664318886ad2f26543e954f38f661594b4953efa7de183ca795695a8e2202ab49c60924595a460b18144ad1f4ccc20e568da56217dab45c74326215a269ed8532ad0f1faca1d87cead0b0d2c3dd8892ad0712bca9996790b7e1a9c9c1827b005a0952b40d6610e9d59fe24c853d0a6559f64af89a4acf726b44b7874e8c07180427a8602acf312bc3e185b491bf1ecc46f567790924e22b3ac72505c559ce35a87cea51f19949475671a6a626fc966566f832e17f2b17d62f0ce559b60a085b6acd758bc3e756698f9e5124349566786be0e5ab32d2cd0dce100a2bbc8c712b24dec1c085770fa5598e3e8966192b225fab2fc361082959761078895274619cab2dc7cd0b0959664b88894acaf559c9665655a74624e2b29d64f0a15594633885052c9f24344ae564d89aa125ab25c34b112559262408504ac8f1f843e0964586b21e1ab21c7330e2259062a0874eac7f0a34201563d8d520c9c3a8563b83ee0952b1cc551267150fe4dd89b92746256433987d1040a50fab12d625137558de112872505bd255e4ab897cac6b563c4dc56338d6a19ccb1787d0ac631ad4338562f92ae265ab16c16b2c57041c0f45629a43a4b324c2c8b31309589e1af8392ac4b25bc3a85623a43a202ab10c79708461fb2921c567248553c639294f0aa1b1f94a86561f8c2658763ca87ea91a34f1411d896711a20ecab0dc14508be051aae4d5c9091d58661bd8210ac2f4a3c2585615828e584e08d81190f0d579e27287472bcd584624d8867920a219ab07c02d005203e40da816301be09340a1560d82ce16b40a245258a4a1bdc28e489181e622442a4560b86ce0a8c20d5609824e0f7c46d8870ac0f1a4411f56058e4a1a1ab01c16504f20eec1f756018d2208fc250890511554a36249848f0e464a32affc875025557f601b80ef107557ee37c87070a4157e626c855cabef1e8c3464539920a21fa29ac5350a71230639e8822866b211c4608334aba3574444b55f58da657ce04285deabe304242ae5547810a551aaf7c12b002208f2af6c1830bf94f3e3a193ceabd71d142308820abd31bc437e8520abcf1caca8f55e582d6177aaf1c74d2425578604a885cab4f1c3cad355df89762122aeec089068922e63e38141117216f2aedc7c50e82094c35155d98dee1c1c16f55d78e52145e3d08802879f143c28b8708878f0f3c3bc83c6abab139429055d392ca2252ae8c8a3047d564e07b9592ab9f1a0424955cd823a1e1aae5c1fb045557262a885d8ab8f049c00580b0ab8b) (q (ReplayFast.packedGroup 6 0x55961309564ac631c34b18581f8e422aaa760c6f31d81555e3e29556ab73038cadc556384fa558a5dcc70f17712f063878bc093531ec44d44999829e26624c9c7b11325264613b899092ef1f744bb496b850625aab7fc0f72dfd58ee13a963a80bb011c02e468389921a0ac0ec45f144923063de88c0a97f1e8ca5f52ab83ee4aaa867c041219d606e3a380dd064959c62239671257160663de945492eb19744ba9304afbb57340558198a93b5274b4f535b86be5f7293dd2ed26ae061420d418ba8e25a7a0c3c0c30cc613a493d85230e12061c0c5848b26b5605e21f8800b02b4d4c4d887eeb027077c0ee808aad571e8c11289792d560a6c14b966700654b5696a84088daf1b5c36f95acb0231f14353580f89b617829b3c28326cd603613e82cb068d602e13e8226919b262446683aeaf53123cbd48492b013130c07a883ab00f135c2ee58058e4e200abc6c4d52f19600e3a3943cb003164c24d5501844e540411457ff8112020c1a357fd84ce19b4bfdc1ed04255fe637b8536afef1a0411557f584e6058442457f381f650f2487c90f0a915fc637f87070a755fbea2c86caafdb010c08185150116009424857eb917e223abf4c201054d5f9e14086d48a27144c33c8496afcb05ac2f057b382065eca932c28524c95f8e05580a90e115f86083855cafbf0bc4b8d57dd86ba00ca42ec85d03a52b660b18ad8a94f1f94a5357db86ba0d7c98557d9a8624a4cbebc189030a4b82a55c61729554b6e96d875286474ddc43a80c9001604aa18dc3230dfe0c6abeac45129d15f4e32e873125ed2a963908aa4afa354dc394877310054a8695087a12f9f1be440157cd937e2042be5c163028a15bc2fd57c98436080a28ec51d0a421c8c34157c786c25092be2c6670cc6124abe1c70f2c415f063c59694af7f0a444da575d836617faba9c4bd2eb924464889752af7b212c49785d0af7714d4968977d09ca1cfc29b57b9891e5df423a8532af6f11cc94657b581e659dabd9c51501895ec6acc84b0ab9b047cae657af8a025eae04797aaaf5b14ac2df57ab81c602cabd4c7230d0d5e9e1628708af4b11bcbbb57a38c5a179c31157a1807a12f442555e183a65784444579f899a022abcec5012b691286250979b920a01b2bccc31928795e5e44781d2a9bf537c06457958c521782173c12710e2236c1f242dd85ba1be417357938b1a1772bc8c12f0a7314e424f578f90f6240424d573d82d65cf2bc6c6810da15e2e0b683f0af1311bc24d578789aa124abc2c2270cae08aabc1c4d30bb95e060b6977f89b61772affd5ff03a15d8ebb18126aa430d64a90446d805e11b40a2858d09355df623984c9091d570e074862d0bce0324ae18624aef714040595779812202cababc7bf2e6d2446489891111e6214cbab9777896e126a9c6c151271a04b2bbac287011521f646d887caee7038c28195b4aee3038cada576f84f20fa2bb6c0af03555dae37b853aaed306bca9d5767811e038c0645765ac260512bb1c86b11160742bb0c4d70bbd4af614c92bcaebf06ecb9f575d88de167424d485d90ba22224f2c7c1103d278e4f289e301155d6e3a18820aeb3135c32485deaeaf003c05955df809a577abaac017003e022a1c6c38d070a1e1aba9c4b70a91571e42995c6aea301fcba7c0830bc15d3623a8490ab331cfc35140a18a2a566204fc09f01421c22ae7c4d52b9d5d2e17b80caad6309d4b585749911a0742ba3c08101120314015848eae8b11bc348849cae8706fca1e574185a20cfab9fc1672a755cf601f80ff01155cee294852d0e115ce626b86470ab95cde3a18822adff1d1cb7f55d788be118412a53878876575a6a2d7371a8a184c9c357378c1a351211cc74304722082298c52f0a621c22b9ac59902595cce087837b024d5cc604280870d361b4ab83c2652e0d5cbe33f92a6ae5b012cb95c84711b60f7ab94c8a904815c9e041808109265c96018822aae47045c9c1525d81064972a67c16b299e5792b90c02901bd5c7e13081ed04295c760789676a4cb042493244bf807a12fc425571b812a032ab8cc7a10f3e08aab8bce0d0d223862b8acd0d0d56343ab88c0a325c1567e072959e9d831c0cb884e7d96a22cc42238b249cf3111c6324e119cfa39e4760837d1c215c4e0728df8ae230b94b7b82e2ae1f1d3473354b18e521dbca58570d86f20564093570b829e04340954aed95ca4c1457657098eea1e0c0dc81b507a15c1e1d183deae0b1abc68c56f389ae17826acc6652de6121c6ac86ab1aa55bce35a86ad090e3542b77d6ef1e2212f479253a9ade64ea4746570386fa5592b80c0f72dff026c06f56fd808200fc17256fb81d65be604880b0adef198c33495a89cfb39f470a83771c1539f61bc837b1cf95bd61cb83eaade709b41338e76ade300f401d8e80addf13142608f08a6db07b49b656ed81d603cc6ea55c790d6571ab75c039007a385ab74c0fb2dcf0c341a25661acc21d42b5fc74d2d7d3a467488ebb04c63a9a748c27104ce3a42b72c16d2dc713342f056e190f604b2b6fce190b32381ab6ec08100fe0fcab6dc08701120fcab6cc64d0ff55b5e2f38e38adab1aac6924c4b8d5a312ab69cc21090e3062affd5ff11115b4633186691e595b3e92c88c2ad9b19b473056cb82a204b2b64c7750f0216e2b63c0d30a6d5b1637685f6ad87) (ReplayFast.packedGroup 6 0x15fc7685931ab0a628ac97c5670f0d550e3059542b25b05040e3586b8062122cc35592b86ca00ca961c78f258564a63a384ef309a0a74c1f46a58f8a1a92c51c78f314553d62b094f4b20b1e3cc8259278e8e13bc3845925890e58c2c91c2530791618eaed9863242d64863938516b23f1d1c29952c38f5a4b0ac8ec0f301d645cc28a8f6eb237021cc8cc0850da9594e24396532c61645e389820f0d6a58cc339876112b564564ab874eaedb1c3426f8487315e58c40b7895d121a5db4285591383065a9296ad2d531916446ac981a4b21f3b54b4b493d927a6322c30c6a330c21a9ac86c7b726f54f6e4b293daacc31c3435a96613065642ea5f98f92d560a5cbbe9454b21322dc4b782fb0ea2539611894e4b20f078c29a56a984620f4c1e4534983064d222acc0c32d521562c82c65d0f5661d2c81c6a9138561061ae9840b2031cf43de86a2b1ff17142c358fd8e86633a49ec7dd126e24f49bd93530dd6102a2bbc78f0aed63ee269848eb193182cc6458f9ad5662f2b54c43903ca634a95fc60b09be4afa2acc72b0dfe57a4b5496fd043e1562c20c2973081633e27298ceb1ef11dcc7358bd8cc61c94a5f98bd31cd63d614e824f040563ce29998f18a4a132428e58ef808200fc16e58ed8e8a117490a40c18a3a030405d80deb1d708c435158e5abee63943435521a97e270ca9098e988ee6392a7bc7ad29ed639ea5f89c331cb135424758e38e221c346a658e18aa25752c6fc02f03316376ae68198aa271e8ca8958db890e631ac6cc4552a1d630630598c0aa5b1ebca9658d78202031295fd2bf31916356141833cb1a7030c0d65497885a525ac3ec23b30f963463578750b19f154429b4da78bfa17fc3c287070835367e6d78d9f0d5a369ac66c6b51b55632e20e86ff0e0e208c28cc7770c01144628885190e1163063cc8487318263262b198c8a7d74e8c48593eaac671c34b1958c989be17dac63c70d0d6a6314b1858af8c1662bac62c9570ea1630e4498954b183595433a58bf89ca4c82c5ec4750e1162ee2f69180b1731bc437e851ab16f11d424a58b585060fc2c59c4d3092562c63939638b15f1e6438686b50ac6121c26f86712caa17dabe7d7cf083562b639a8750b15708741c858a9843a00cabe3c44f2f8d5926b248684b14f11d424754a5a94a105ac52c6870d1613242398723091d628e3d685c50fa5628602a84ad0065627e1b092c727aa09e412b589d81121772a2dc5dd03b2516ac4dc6fd0c0161c6867831d064a09f4c38589992ae54bac4bc53d0a4962564af897ab1271d1c18e56898d5e5a22c48c6cd2ffe1772c47c285068d54f63e2953cb07f60fc2fd4ed59daa3b44449588d8ac617dac45c051009e072ac44d77d0d0a621e26796acb10b04241a3447d88fa15c24d3c197134e1c1c2ff5883a70616fac40c48f2d5b5ab43698684b0ff060420b587d8f561cc4357869528921f42c3dc501122161e67669877932e61d63ed8563131148be97d8687245e1a32c39c3f1072961c607d8346b0df0604c33586d81ba0722c35c68d2d5a089aa11d4230d4161a60c09544b0cf0d84228841ca6431d1c9905865853e115420e545391be15943109453136d618e1439861899e1b52a4ac2972929617e9d1896f0ce60abc3a8585d82ca0512c2dc2530f8a576c1e486a907a61f42c2cc741063a58f435158578d521d42c2ac0d30a69614e06181e10351614614e824d0405613e38a87930ce561362b68a6f0bfa17fc2b784f50065612e12882028adb15b4c24c4f30bf5611e27480c3308b1cac2915843808201ec03c83f1071d5bd6b7a839088f700c423d9818b0830864101583f8f021c22c1dc1810ab70d6ca1845598ab6156225fd625138a0cac19689bb097e22dc0258047060112fe4e289bb274658c44dc89592c4a1ad43d4983b0f9e058425f88d9250d60f614c82deb0771ad4c1cd63513895896399870d138a1ad4b12583785164f5ac1ac6ad27894d2e3a095db04a61aa49a5565f8532597aac8c5512b2160ce3cd86b52fb960c62b39492ab531cacb5495a905c5598eb318750b05f559c4e2582d884e0a2c194923b27ae22ce45989b0a8e351c4966582bac424d34a93563f869a1084b1f57dd87ae1ebc3e855518cca5542a83c7e52a0d4aee33292ba92eb1f644ba47058e0a5f72a4ec70f2939062e387818a8143135c050491181de2442bdbc4c92f6d4d3e302934eab93132cae4560982b25822b00c4bb2c0160a626986d4ab7b198cade55bb899e56eaacdc15f2b35490630f9240a7c71f949f153e580aa4f92b38c7b52ce15aae21c96aaafeb131cbfa55b581d656d2a55c79529554e3608a938cab870254ae157c18f525f02bcec0e92f39609e0a881d2abeb136cafa48d18f722342ab0c7232ac156be37095aea85f186ca1753998f324e62919c735246505ee01c817ab0331cf4c0c569f8e665a7ac00c4b930015fb626897ec95b3014456c57d1887e5f42b99c1592e656096074957cb04703a4064574589825d12a90c6632a415cd60aa9734ae070984b8141f58cb607d2b03c2672c0d58661359618a497183492554338f5650ca426c6611099213e32f884e88e3197c2384aab8e462aaac06c10130195e36140978cafef0a04bfb451389b2144a983c4d9260d145e21e8516a54310c4950575982d65d62c10c7bf2a2d)))) (q (q (ReplayFast.packedGroup 6 0x697c60f834d33de107cd2d5a5fb24210f46709267324a3432956ccff0ac6695c3d488050fb236143c78d110e66695441792ad183e0d34d2d843f17565974d2ed44d1a1959763d487d90cb61ad4b2e5a5bb4aa1e3c9338d0d0cb61ad44c48895132e4e8c3e787d12c6219cc2be837723814ab6c908ce10c16137ca298b45255a33c2c9ec7d90cba1cdcb2c56538e22137cc57965302de64f2c4cc7350d6a62643a85a59a4b22552d2bcd17303a2d12d2ac7130e221c345d58ce1155634323fec7a1087a1ff2d29cce13242307ad28da1b0dfa4d92d27d6a9328d69364db88e12c7d36166c28d14b49703740e55a49a6ea04c2d23c725254d4b5e96b89b8b48b29a45329958b4871bfc1715a3f81865d740d44d85b47e3612d20c82b240d68fecc38b44ab1356243f55a3d8bae20ac6789a378b8a472a1eec78f0b9a0f743e956e58d5a26a2a3ad53328ea59e26c2d6e51b0a11445a24d85b46e68f467f85630c1a345c6c2949eb47b5b941b08a65168a4f540a092c72faa06040e396dd2db6077494553c3884a0a3438e93c296bb18845ae54bba5e620f4a5d988cb4771124d0056e5b46e1e3c65c8cff1a2e158c30687a928f618845a28cf12dca307c3d48a6914ca1e3c956844308b62f9c39d92cd136e20f4d169499346a338468696ab17555b963d487d708460d343f7926313561124a928be7248e343a956c7c7028229a45328359253e0f44b7282310ee24ab40e681cb02fe49dc0fb93e0a55b031c06e8be708921cec14892ad25995b962dc96e50b7d68e61a6829108111a7e137869eb46f1f04a3cc83125f9167e3d685c50ac2249c4ac859f28f24b0ad1ac4252ae560562119814b46720c49fb5a31869a5384b104bc197821faad17c18d286168b630b93f8afbf039cbef592b86c664aad14c18324494a2694492ef030668a2d15c79f0d0d68a637e9222b44f1efc3c35289b3be4a249774987a69a261ac54d8e5315168962688532b44720c440f4da7831a369ad10c18d0836687e3838600b43b01041cb5a1b8f7e208ad0cc4af0f861cfca2a5a17883a1de44115a15905e1ffad09c19d03954bae975896cb42327149e49924a49f116c927545f8c42517ad07c0dd0635683641988970421682e49d896cb41340e4903858123c5681e0cb9864b40b4dec97994feb3df1f64cf745db886e176acbfc7dd11c265fad01c62128f5263631094a11319680639d92ccb3ff116cc2d59fda43a2712cfdc18d2d4967e6399870f28e167de39995a6b3eb1ad4b18857d0f9d58a6b1489a4b3e7116c94f59f18ee60d24401841f08051a5e9718696accb238cb3259efab5e1da49bd93532ccb26e4b3259eda60a64144db55af8dd656ba180c0c7060167ae3569433289226a2cf4c42f2f8d6056c0a899ab3cf46fc8d9858120415f560c097d4b3cb09dc19e59e38fc21d1499259e1831a53a2cefc7bf103d577604195dcb3bb17ec3bb8822b3b715dc4d559d98e4e675e21b8800b3ab063499958cb88b2065cc65597fb2fe2622ce9c7bf2621672e14a931aafb304a4ce5421988720d6c14c97d912f2086493d59d189a2125ace7c45f2429673621a965eb3970f4c94f594b8e865a8a7e6c10d029e652a7c5cf8b2ee23f32ce4c4372f8d671e0b581e8b38b603c26d9918ac971ebcb2559c38e7a1a82ce0c7ad2b0a4b0aa8fc7292962547acdfc4d3092d66f629e8534b26f64dc09659bb8f7e66a2cdcc79f336f1c8434659b18c2217243c799250d6a66c49d1875f133a1f3a49ec5631279639602180410d19529e33194a6b15362a4c7259b588b2663aa83c1cf0345529ea53835b0ad2541cc728189043a4f82cd9c7bf0b6966c63c7848727fe6492499c93312d966be07c80a4b35b11649ac59ab8d5254cab24c6a92c9166a63a2846110454e662b19398a86f5b6ca1b59a78e6a5982cd2c34b1da963fe2b098feb34708141c754f78ac253dacd0c6a925856676cce89aab33f063414f942ab33b2564c51599b8f9e15f4338565ba6c6121cb2d55258cba5492cccc5c5332f4b0ccb9d9730b094f8e3e393e288d70604235599582ca4ceacc9c0810da166462e585cd2ced663e0c094e8b31b1c043c3598b8aa21942cc4c45b2695661e0c19940b30b1cfc35059838872506acc0c561321965fe3758765080565f629e8650b2f716549bd5859849e6162cbcc03f034954663069518b11b1834c46542b86b650aacbbc4c5109165d63a38536b2e71aa42408684b2e313142a458bf8aa262fa20cc455083165be22a986cb2db05642c3596b8f9e15d4b18596980a6015435359678e0e0b82c68c73131a1659635792c2ab071ebcac1596382de64b2cafc7af32bd658626f8508b2bf0d2c2bb595d886652e2cadc7310d5e1eac34a5959885e52e2cabc7250d116556127818308c5654e0c69224b2670d2cc995951a6f2074aca7c151112165363918684b29755540955949821e049a47cc039007a1622244c91311f21222ca3c6af0f561f42ca2c1e13259650e22188c0b17717a4c5d590d8cba6432c28c36330a1650627785feb27f13bc99053fda7fa19d2c62c7990e2263149b1593d815e068a3a4c4870f32196c26f860b0e224e8c485897126c61d24282593b88b654f2c9cc7190ce164de41c887aac9f593caa158778cb661dac9ac585124223d2c99c78f118e25642bb83810fa6) (q (ReplayFast.packedGroup 6 0x58fc47188c706fe083cd2e48378d8e6b5c9338d0d0cb668fc65c83510fba1ebc3c792df19c220dc67f856311262554a0f94871a1d20de3639ad724ce343496f8ce1347e1ebc6c2928919e21714d5c8d108d9325643c7865b32d51b1ed6b8cb90fba3c142218d8535ba699c67f856335ae68fc6889a551e0a205c40c87e119720d443ee8a6714c629a453287af088636143c78b4508c22f9c148873534a634343cf8721300a338426f893d2cb205c40b9865d0cbe1984687883728d2223435486c90d8e0754716990b183e0fac1eb98131cb538b66888be70e6a1ebc2218bab067e0ca491996631cae0ea40db8e2cb4a76b5c688873519720a44d338cff0ac669541a887dd0f5e1e3c32d98752cb2265c26f983334a5699ed6b8d111e0a32e41a887dd08863614d339add883e10fc21e8bab183e69a61f59a692c7d699e5528d0d0cb61ad4ce09a66b5af6b5c5a25adb8bf61ddc40d5ad790623454d1f8cb906a21f745348a650f5e3c14221878f08c22f9c148851919fe158c30695830846109460f8bab35ae3434b558ce10e36137c688873535b33ce4b2c5ad79a2a18342b18cb906a21f743d7878f354514660c18518b4d364cc4715a3f99723c146c28d1708ce1194d1f9a69083e56bc21e8c1eb4d368fc68b882f24ce343432d83510f5e3c14221878f34d233fcc3a89b7138a3442d1fcd1706a21ebc78284430f1e3454b358bab052a68fc68686630e4a69f467f99278fc6649ad6ac6d728e169f62b19a7cb47f0d44221966b17561c54d1f841f277a51c4d69c9a50dce496495c5a3f88866b443069a3f19fd6b46d438d10b47f060c30b8ce109d268fad67c6af047648cad66c291357d6b2e3a3951eb2d765ac9bd5ac98f8651a2b32d6650ff56b1e9629498b58b0d4420559f58f1e67d2d61c955283d075e32f866103ae39aad60c88903a91466277851925f96afe2019abda69a1fc2d3ec60d2c5369f436c86e12c521faad5dc60d35456ae63c7848723296ade38787d70f1e1facd5189ad13564e8c4ac996ab56b1ccc0c558eb8e7a1ef4c755ab3918e0dfad58c4232b5d6abe1a8966ab55b62843535aab826e1782c7fc78f31fd64ce3d783d73265664e0419992b5531c3c3f55aa7841e58cad52d2f30ac617dc3749874b547196ca70949888ff12a423f5aa188966802ccbc5c50f1e665ac98c3d71d9b3b34c9854698d0a5df4a345a9fb1866492d26da4d1389657e27498052ccb1dc42fd55af87ae111c1a887a90fba5994ad7995eb53b698c4e25671851a59c2d4dc6af0f5e258c4ac995b07461f42d4cc8fb2eed034604080d1284d159e2b39a852449075e41c81d6a9ff26ac4d2937b263253fad4bc7af0b8a628c1d285a083af223c0eac1d500c2075ad47c65d351d6a561ce87d0b0b30a74c2c5a938f86159c2df85b50d426a4609b980eb51f1abcce05a8d8d5e6a2e4bb93732789526ea4d8996b51315cc9bd5a878e665272d41d26f06396a0614a9636ad8b5b142055a23a4a668144dc86e126f565ae3c786b532d561e62bc9194acd70a342129a35269a100a8cac6b52cd658c2782da231e0a4654a86c4371b4d46568ca8f053446493621b924ca32b33fc4178f0534464654c3c84372a1961e667885c50bae361463287af0f1e0d241ad8c1f07d60f5cc3c98a2aa1b105c0c08b44a32b34447829a231b0a31945348a650f1e1efca868c1f07ae2d1446099bb1a1e61f45f34f05b446361463287af0f1e32e43ee83513502345c2239a831a222714d318f05137234344ac919526f5507e3c7941eb50b1f0c25796792e4616fa8cac72123296a0ed40882ea32b688c6c28c650f5e1e3c28b8c1f07d60f5c3e9857323296a0665c8d8518ca2304687865d06a21f7468886af33825d5c6785a7f84f6096ad1ec23b32b5688e5348a65347a69fcd1e8d15344620ac6c28cff0c1a2d14632818129d2307c1f583d7234d69fe3018b44b47b3454d118d171056361463287af0f1e32e41a884471e0a68f491f8cff0c1a158cd3e43fd87fa25c2d3ec7d713124dec4db89ab2b11688e68a8d8518ca1e3cbab8cf10ac269f465c9a2311822d143bc8d0f0cba1f5ca9b99b51756307c91d964b134969f6bab8cf10ac234543eb8d8518ca1e3c1a89a7d19fe1834d1188c10ef2343ca7589ab346a52643f78bab1a1a107c2119513183d69f66c28c6506a25d5c67885611a2a1f5c3c788c11a1e53ac4d58b45322668b46705a7b8d5e1a4ad3cc7a92651494692888deaa1b1e84218950cb4ef1ccc46f5a058fb6202c4dc9a05136d69d61a699c18f1e1584ce05a73a46a2712d38c6650d963d02d37c70d065254bcd2bd3af27ad66163e29984b3331584ccc5997912624644ca9996ad9f11244e255ad869a0a3410784092d9e0e0a956c4490e760a44ad64d859b0a4ab4d2b5a6b8d6a1c343d4878f34d569b61949624b4d726ec4dc9a632746256433983710fa1695e65c85db1689597648a88d8a55b4ab4d2b8d111b0a20143c79a55105e51346869a69087a10fc60f8bab069a59742b09a66b4d320144179a1510021dc437b85fab4cf48fc6785a65a6f624dc2f853938b0e4e4c2f85a638d6a196c3d487d90f1e26ec4dc93a312b265ac9bd5a6181ba1d1cd2fd3210e0e0c82d2dc13f00654ab6d2b87a9100a1f646c2878f19fe158c9568443105e34444e289bb2746) (ReplayFast.packedGroup 6 0x3684b208d4e9b3b18142b185c90d5252dc6d086af2a663672a5bc78f0d6a64d46ae525398a231245e1c65b2b0a59ca531ca6324a6111422181871a16061c1a887dd07362f0c21f843d18562edc1f58b5117e60a34c9981e111c6506e204816f30d92f0e2b1878f030e1ebc1a88aa51786265cc3a865b1a41494e3c787af06a2298c929941b0ac665fc4cb8bc2a4a7061c3ee839b087e10f46159a69176d2f0e3c781870f5e0d443ee8aa526360f5c9294a63883e298c5e1941b830e342a5e1c41f154a1e3c0c387af06a21f742b1931b07ae1084929987717854c6e6158aa5324234846978a6719d9494e3e88ec39a421ad46974a63954a1e3c0c387af06a21f749c38d211a1630ac697865b0ac6298a61dc18303891fa608695528ed30a44201418798761e3c3f48187088e1ebc96686e10dce2714ad783510fba34142b18769169607849a9840b02de069a73ac7c3347d30ee3f48447030e494c4e28a6b9a22187468247e9830e111c3d792cd0dce1e3c3f4498bb526159a3f4d94109de05bc4c541878f1e30ec3f48187136e2384ad784470f5e0d44c908e75154a145c37b8ec3051a102c0b785ff14d6196cd4e98751a0929ae3148351088e26e446783b3136e29ac6718d0130ea182c0b98171168e07840eb4ec397626a745d64e759876061c3d095af100a685261dc7e9030e26dc47095af088e0d445528c3b353a2ec4b1f8c2498772eb4b1f8c208fd3061c9c381870e5256bc3f4878910051fa63f485e307360fac4dc8959119e26dc22388050f5e0d443ee83f5187654a4cf6987507ae5f7432d8ec3075e628c3548cf31a32119411895d29877061cad78aa48fd3061cad7844706a21fa45528c3a8fd3061c39495af10061bfe3b8923c830f26dc41e84470f5e0d4473a878b35be061cd3e9a2d17522e94c898b0a830f39d43c583510f5e111c0c39a7d0dfe111c1a887e918773404d4e8d048fd31bfcb1e87e907a61bfc3c589b7107a26ec9d189b92b5e1ebc1a887dd1876338c32d871529324dec2bc99a30ce930ee3c589b7107a68b23f4c6ff0f1626dc41e89b912b21ebc1a887dd0fa668b4671865b3512526237fc78b136e20f44dc8959088e1ebc1a889c30d521f441e986ff34fa1fa237fd5af0dfd1fa63d1872531ca2984d1696ab19bd1bfea0d87853092524cc7341879cea699c211878b136e20f44dd896f2b5e111c3d78351142e286cd3e9a2d183a30643f184e9296e1cacb1e96290a7a061c3f486ff0e5e4c6cc1883270ea630ead75c29704a96b760f081a6b15711cc248552b91c24bcca954e75b5ba2994c5583510f5e111c4dc88cf076626dc4708805150a1e3cc3a8b4f0dd6197c33081e1081605cc0b88833111207544148e74b5bb6b74c55cd0935d662ac4dc597d83c265f2c55c9592b5e1ebc1a887dd150e2a2c67d878f314615841e983d726f62d3c614865b309a57b468f835d0ee262aa914c7af19f648a46145aeba47e3422d74c0dd03856b9e2a087110ea56b96399874eac53111c1a896290abe17eaac4c997132a20f490e9588b5c75fac0e8563d89d252dcc2384d1092611dc2fd43b3809601241d95637938658f4b1b552baa5617e2d70c1f72fed6b7e2129a66b5bb1ebc3c789b4b5af1f7439d829112e16b563d087feac931c4426f85412c921d3ac9bc7912fb9228649888a0846f1ebc1d783b10fa608dc0aa9936b4471f74146871312e126d61a887dd0c0a18742b19a229317111c1a887dd081626d42fd88e30dc2262a914c5c7245159ce3c69672b5971f7cd655ad38a8218faa0cd41910256b4614a82deb563171c31f5a93895e6a4ad50c49913256a7e9a989bf11ce24ec2b2862110261b942fc5a678f5e1e2c36b5a5d8c3a4fb2ae8c1ed2ba20852cccd44d1a3556bead7841f0f1e66643d78351088e67bc2b18d0934ab157c91e5a5390ea5b2aad7c43d0f1e107c22387af06a267bcad785630ac23074d22d23f183568fe25785beaa53307461085632a5166663d786d6a81717f42ff877128151b5e1a884470dae1fb4d699ad4b2fb060c0d355d38f861d0435142cd8ca6601c32a42bd857a0b343844d778ea21d3cc0487ce989f1974ae993c49877111c1a887d90f5e1e3c61d8c4f1aee0f5c2b098a3132e26544c4921d0dc24b3261dc44706a21ebc3c79ab1163e30ec2b096290c2e644c618596b8dee17fac9ac65b090e64d2bdfc73b2f7d59d624c99bd0ea555360bf80d703913c160be813d038d255e3c786b533ea255c72d43538cc20d4c4494e5b8f9e1d3c2e0997c9c5b1c8c9768e2d0065395e14c96749c5b122c28d4d859b0a29946324d0d8f1e66621fdc83d29760fec3f74a659e0a1b1c7168a650d8e10dc72d8cff0ac6345c3ec8a651cae1b1c3d78f050f1e499c6868b450cb611545f39aa1137254b460f81812a99396e532950d0d8d299672d8a65083e345436387af1e0a1e3ccb58cff0c1a1fbc4d28b45243a1154d508be6b2d71b1c78287af32d66a845f38455168965ae532841f1a2a1f5c3638d851372691460f83eb32654a2614c833c94cb299472dcd171e0a38b43634a659a2a1b1c5348a651e0a1e3c72d94b919fd396e221860d35a1395e3638f05105e38b622c8b4494cf1e3c32d9a9e94c75614c1948378f4662a2363c837083e1b1cd6b8cb906a23c14221878f087e10f45d58c1f07ae))) (q (ReplayFast.packedGroup 6 0x1ebc1a88d051a1215e453285c90c22337cc908c1d07ae1f4c4ca88cb28c62f942228ed5075e340c118873d095e1a9a2bcca6303ae341411b878f0f5e2094462944d0ae615e48ca8d00a53b50ec9c05011a93259f4c1a4ed58f5e1abcd1e944927011ba606182dc846f298c0eb8d05046e1ba4d198a650abe298c0eb87af07363b54680879f2022198c68187310d5e4e044ce8965347a1a4c5f2849933761f843df87870b7e4a740b39613028540463cf8a6303ae1efc3d7839b0e7a49e480886a9270225644608443296e238c390829133e14046390879f34561a8cd64827503ee648455582269dab29942e4878f0f5e0e6cd5c919519be15ecc908c1d07d60f5c80846e9846e157c53181d71a0a1e3c3d783510dd23424d5b88cd135a26ac4b289591daa340c39886af0d261f3c24c85c133653b5653181d70f5e0d44d5b8d010f1e2304221966b17523b5457f87cf3206307276ac55f0b8259e2374cd05104a521ca268d030d961abc908423794c6075c68287af06a208dc53286e90cba1b643708d033466298c0eb87dd06a21ebc3c785c9178634043df8da11daa52de5f29463b3762d0a6d0c7210f3e17243c7891d12b2368276ac7210f3e0e6c471897f2766107cc02946919be1aa4b2046e98fba1e3c68285c9178634049bd8893135624644ca88cd0b0a4e0468483b389021aa4a06423794c6075c6828a5d14c21efc3f0878f0f5e0d443ee839b118a3424d51870f1a0223344d689ab12de4deca7586e11a061cf446084432cd6560c5d4841f08463074119d637052a642a0ebc78f0f5e158c3ee835104661834d5187e7119a26ac4d2937b26321ba4c46817302e268cc3ee83510f1e1ebcd5188cd135653ac3f083f50736075c4e489cd168e2d2439e88c10886118cb3595831616108c14a98f91635075e314878f0f5e1f741a89aa3119a26941a989ab29d64dec4ac88cf123a26b44b787bf03c266ec76a81d715fe161c0bd8e6a83af66ec31486e10cbe1b643c788f90f5e0d442c685cd046e230422183b303ad08de3d7835117d629d42228833046e0f643e68d769dab1f841a8839b14f629e468d8bed1a461114c0a873d2cd63094c858bb0919b1fac3f793f929f61c3c2118a7b14f2346c6128bb12d56339a119c2330c0a36142b1878f118a34b44668b4e9d270a343899658919b182c6758a89150a18146c285630f7e1e3c3d7835107360784cdd8bf1088a0a4439a95531a3e1c8c2f4865d0db239bc693840b0e7a2394471896f119e256472d86a90d4608c4b1d83af0d0e0f5c3d18c288bd31f749bd889511c6102c201816f0bd2107cd119853176923163df87af06a20fd41cd8825280a513440d881f0de2110c23188010ffa49a420f85c132fe265c49e4233846629943d7878f0ac60d443ee88c51a5a2d3c41899bb290e2fc44668d26918b17243d7878f0ac60d443ee839b118a66ec5a58e93167e574c26f87110a821e7c39096810cba1b84b1e94629d2717243d783510fba0e6c393992107d62c6c76a83d70f3e3b44b4048c58b921ebc3c785630b1a0d443ee839b296e574c3cf87212d02197436c86e90cbe198437094630d524e044ce8997132a242c4b7891b118a6a9446588f90b0a161c0b9817109021a34102963b2fba0facb2483d71d260dfc02583f9106a0ec443b8998ac933064b248c24afbb087411297dd2c921d44c24cbe106522e92beeda191a45518ed64868519ca348c240854128c55a062e485630f1e61d492955d3aba6196c32e86d90dc2346c6718d190a8254ccb1ec6a92c535a049c055d38b92158c3c79875132e4e0435495af1a361abca998d18ab5f1e3cc9a86b519cd52de1a8839b32420fac76a8aa5303e107c19f94b71da23ad41eb9571984a2f2c1948b88a96f158c3c787af06a21f74c3a937b132e238c3e993b31eef0f5c5e54ed587360fac2b1878f0f5e24f44cb899530ea3b5432d83d7184124f63d787d307ae3094b398c20919b1abc62742338c521ebc3c7856306a21f74a5b8a85151234b45a781e133762fc422282910e6a08cc67584df0e2224f4b2c817302e2075a119cd2d17e21cd422287af0f1e158c5a781e115122a145458a870c520d443ee839b2aa6347cab880c32d5630a41f583d71da23b5485b88cd1eee265411980eb33221f4aab8cbf1088a34b45da9acf2a0a349aaa9c78f0cb61ad4386987512fa265c72d54b78c521ebc3c785630f7e0d443ee83f507362094a02881f1e72110c231987526f6224c0f09269132e238c49b891921ce17043e996c50b0e0f5c0bd4aff8f5e0f5c21195710fa5298e0c38d0b14c62bfa9d9c35127652bfe0c394b715fe061c69a841f0ac61e3c3d783510fba554c3f74aff830e52dc57f8829238139be330865f02e605c42f38833358239ba57fc18715fe52de3068d3495ff158c3c781870f5e0d443ee8aff2a52554c3f593f90e1e357257fd4b70ac61e3c0c387af06a21f74a948423084a2bfc38787eb2aa726ac9bd88291e712bfe57f8afd18a25aac5e35529830e34d2a5bc7dd06a21ebc0c3878f0ac634d4d5d8d20a4a7224c4cb89191b4365cc9c04d4f87ae643a531ca63030e342c5328d4f1b3b20bca264d4f8c0a158c2e4878f030e1ebc1a887dd0736353c92983d70fa626541f58ed49a9f1e3c28b99210e1636749c0899d132e25bcc3a865b0dc2) (q (ReplayFast.packedGroup 6 0xfac76d48c595fe17a46a782230f5e0d443ee85c51852513461088c518492bfe11181d71cde183457f8cee9cdf17a46a781d70f1e306c1eb8cfb25be513420f843f19e62e9cc8b8cf694cf0f5cc518997107a262436c962094cb17a46a781d70f1e061c3d783510fba0e6c1f58cfd18561584531c3d731463b6cac245e98bd2353c11181d70f1e1ebc1a887dd07360fac5338a630ac217147378a650bae1844c988c189cdf075c11185e914ce298c6a78ecd0c2e30647378ce69d9b299c41282230bd2390c675860b330e3422531ccdd0c22185c5314a678bd2088c0c38ced0c16342ccc38b5094c7299c6c245e99a9e088c0eb878f0f5e0d443ee839b07d617a453285d70b92181453199131d9a1584c988b1a9d9b075c2f485d714ca1724111860514c62bfec898b4094c7353c1cd83eb03ae1e3c3d783510fba307467783d70ac23b322f4ca6309ee088c3d783510fba0fd41cd85e90bc6644c57f81d71681390e4128b4e8bd3353c11181d70bd2183460e8cef1cde34122f4ca63104a088c0eb878f0f5e0d443ee8a671c8634242b08b4f2b2217a2737c3d7333a5f0a531cd4f0446075c3c781870f5e0d443ee839b19fa0fac615856107ae628c4cb88e1107a262432d86eb0db23484b108d351dae2a9420f8a630812644c2f38d0a9c8748a467d4d4f8446353c53286130c2217243d783510fba390c675843d154a338c4628ce69c87088c6a78a650c261814c908d0932262d3a6a7c2231c86185c306902903ae1ebc1a887dd1a9e294c52a8cdf19ba339cc2685c5351e23140188ce519c6639c4608ba5088659aa6a7d0290446390c30b860d03ae1ebc1a887dd07ea0e6c6a7991316822bfec8989c90b8a524c3c0991316962734d4788c5309a2d2457f873d1cde23026a7c60d0fba29745308cef1a0a1714d4788c51a063404b558d4f1751390e72195d32052075c67d83510fba521c914cd27351e34b2721d0290446075c3c787af06a21f741fa839b14ce20942e28a87151634b4d4788c51a4e347c332873d0f46390c684984d118215b4014802d06ba087473798a90dee1be42ff9955040539be3f084e932261c8c384829d08c5390e5458a870ac20d443058ceb2d562d3c2f4cbb5051a1cf46968a89150a18a40f088c1088611845f893e7067e1cd42f48e6f1c8606fcc6750298446061c9148617205233b4c898b50a45348a4ae99528a453061c0eb8cfd0ac21ebc1a887dd10520db421e931aa053061c1118f1f9a1618343058ed19a6a64846764eb5ac766292111c2230ac2158c0eb9a5519dd39ae0fe825c94cf209467d48cda90e308a119c8251a59088e11981d714ce175c794878f04461ebc3ee835135464dec4664aff9a02338cc898b4694cf1e3c11187af0fba0d44d518a67119b26ac4664a678f1e088c1198aff0f5e1f741a89aa3253a075c48e892712b24deca7588f90b0a1f4c3e784c107b60f643548a67296e3ce43148f290c8e192c78f97b51cd5299e6798c1b19ea270c75a8ba684671e3c11183510f5e075c94e85c514ce1b643f589ad12de1b8432e87dd35461f841cd8cf719e6295c52c8cf50e7a1ef475a8ba704660fac8148c1a846710e41194eb586a2353eca1966a94cf1f74d51937b13564fe43f794fb084633cc52b8a5918363374b558ba6927b1cf43de963b0d45088e53381d70f1e1ebc1a887dd24a6353c53285d7127a34b44189a8f17863cc46938d1f1312088c4cb9228927b3ad4794878f0f5e0d443ee8989132e554c49e4eb58f5e0d443ee87a1087a64843c78aa50a2e4e1c79486f1131267044cb86a92b5e628c68d83d3351e0e3c1c994e11a31353e533929d0f1e1ebc1a8839b2c523ad41f58d4f18513ad63c7929d14ce58a43ee83510f5e34b45e18d1f24a66a3c6938a89150a075c75a8ceb044618a47948f390c8e192ca2e8f1f1cd617742a1853f029a05b4b3b83d91da1088e3d1929d0f7a1cf43c787af06a21f7444999c112321aa42c286a309021a2c10e82231182575c5a74eb58f1e4a7453396290fba0d443d78d2d1786347c3d19253351e349c5458a8703ae1c8cb5599971e52624475a88c127ce11845a756298f5e0d443ee88252b063ce44c48997127a574e21e9ad4a4a7299c94e81d70f1e1ebc1a887dd19ee33ec5e18cf30f3e1c84ac18a650bae3ca49295583904a5132533c5c91b0a171494e81d70f1e1ebc1a887dd19ee33ec412944d1e7233cc4c48a67132e3374c19992118355186a30850aaaa71e7c39092538b921e3c4c49252a9c3433c3bc86a2a96f013402485a2a8c724744ac8d0ca53b061c3ee83510f5e1e3c69781d719fa17142b08bc31a424a7469a8829119a3ce4a70529d830e075c67e85610f5e0d443ee839b0f3e1c84ccb851707d630ac814c3d71da13b563098cea92af255ca4c4d5b8e4263926a6cd5b0d6a35326d0c57d2051298e0c38b5093171cfc4c549578d5a4a72465c0dd032915e637b88028ae71cc4357962883af48fc0eb42379b4224da0ebca63046e15e43098d850c2e075c3df878f0f5e0d443ee83f50736298452e8d0519be1c3c4658be5088a1cd4c15966b183a2ea421c85592d56208c68084630cb623140f085732b0a255a465c57914c6075c11b861719be184c6c287bf06a21d1441184432cd656445d448c58f1e61e45e14579846e298c0eb87bf0f1e) (ReplayFast.packedGroup 6 0x340247ada2d33e2361447a8a3715da66cc3d187712a1e335c6679305136e20f4a5b9493198d28de57699b30f461dc4d2f89b7107a52dcd1a8a372bda078469e8bbb0872634a51bc7a315da697c3d18d01336626dc41e9a35296e075c3d1876f34ce31dc51b92851739699e3b58773279666cc4db883d346a1e8c3b79a67250a2eb2d33d9b3136e20f4a5b87a316ad4a1621c9284b4bf1dc4982923d1b0d2bb63d499b3100a1e8c3c4947b34fa1884d2f81d707f626dc9828aed15c62dcc6b6956f19310fee30683fab4bf66cc30687a30f12697c5b98b392612525c38e8b0eb4bf66cc30687a30f121dccd2f9305261226dc38d94bb02de6194c5f8cc6b4bf543c65e48f58f463464d1699f11b0a23d4cd986170f465a2247ada2d33e236143d1877111ea509691e8d0091eb66cc3d187890ee623d414f9425083a107c0b787ef134a4c64c649689968e62fc67148f58f4632ec3d499b30ac61cdc32e87d70f461e2447a89ad135626944b2952526320ffcc64988d09ba338c3a398bf0aa25a245ba48f58ac61f5c3f587ef0dba0fdc1fc88f512766232d16c7a317d167c6d1699f0b4ab1e8c6905a3f8f56512c4d45a2d8f1266cc30985c9338668ae3d18d1ab3eb681c68059f18f463462cf6c1d7197967560eb8c66b3871eac38786af2d0d59f6387995b2cfa1faabecc7890ed6249c4ac85a12fb21f4acd9c7a30f42347acd2c4252f81668e4dd89b927462564c99599d8e1a1ad4ccb4d4f998e353c63b56358f5258d4d3c59978ea2631c4bf857d12b259cacbfc76b2e6d65ce68386b51a0108ce119860d1a09655662f9943a926318a6d1c6af0d56368a285c2ad0a1564d6d359a78b2671ea4cfa59318a824952c93c96d2caa5382a45c6130f2a17243d4948ab22f1d0c29952858ab24a12c87c533321713342585903a84209bc13887d0b1bb5f8cc6e58e7820a0d1abbac4d92ee9638e27788cab1531814c48c61b240961e630f98778f664ca2c35c45f13c9612e14e9926b0671874a3d58278c3a4baabe1c61d2f6b204492589b6aadf05043e3874701ba116c92781cb2f6a5f0c1268249302e55bcb3685b9015212943c28321131e0f2ac0bc16b01161334beec4d70a695f0e22d88b90b7a606c25482a132555ed606e8747020e0414d2f576d8d524d8ab96c82527e15a062579888a9371e3c387860d29364b0ab32d2c32ace237a9b6c26126d957be43c88a72bdd4de6072982726f25c6ab2cc433083159262d58534ac8304041a3563d83026192b14d363090e593a768c5630b09299e35486888af3075c66293411a6a1ebc21b8a8f152615e46858aa51a421e3432d87db0ac6299c78f8c2b2c9625544ca99f51a5d299e0eb8cc5151e2a4c9a08d350af2342c2b184372c7a06045528d210f1a0e6cb208ed119da299cb149805132a1dc4c51943319fa6a14694564183ae33145478a93268234d42bc8d0b086e2a94690976d1a5d58f60eb8cc5268234d421b87af154a34843c6963d2856106c5338c2b0ee6200c3948d2f354e2edab1ed3411a6a075c6628437154a34843c687af0df20a6428b8bb714ce30ac10796331a5d15e6cea8578ac6f64440e448399072221c0ba4419853e060420c56298f5e0e6c1f58a67334a30aa9a0d34103ae3314aa9860d1a15554e0c69940a78b53b4213820f356626aa235d53708d650c29a0c78b03ae33143d7934119da4fe44d689ab2746256469793c5085e554c1e999251a421e8ca6355538fce20a4697878b0fa2651c3548d292a6633f4aa98b50a78b1e2c3d78a670fa21f4cca386a91a521714a998cfca6831e2c9e289ab12b224749a086a91a5e3b0c35787231a5254cc67e8d0d31461e8c53353c58fd61c3c69753418f16075c66287af135a26ac9d1896512b264dc3e88c2b07a610bc9a087231a42668cc27534183ae3314c9b8c2b085e13943f28a93151e4f1414f874726825f5c38453c583ae33143f2839b17e64f14694928f054668649618cfca95f0a7ca5755d192b21e2c3eb87af0d5a50cc3e799390d2a15d41cf9524ab5f613c9cb9498a7174e2cb7d4d91abda3642ac2c4df12e1554e3c587d30b82171c9348d16aa5f4b2cb5886a2aa5310f4552551f884630aaa8ac2612ba153ee3319a70a50b1f8c94254f38e4661aaa75c61d29e553863cc9514a96f1e54d1654a38fbe547a9b1c79926c550fe38798e2a8170d8cc25521b8e3254ba76bc8251dad15e621b818d08361dcc2bc921aa6e749fc045804f0a694c6e3c6943ea53b1e44a51525380765cb2914c0810da9466626f86070a11256e38c952f041e256a814d3b326e668f276bced70ff659943b586fd10353b5e37886f735b53b363bb85fa9cdf1bc49774aff8c1a185c6a04a6787ae30aa532c1832815298e3949816919b1ef4ce148c589d21c9cb3245e985020e3a0ebc8cd03ae158446285e91a9e088c3c787af06a21f741cd83eb14c6306430b8c28919b17a4a2681d70ac217a46a7878f0f5e0d443ee839b07d629945318c210cb6670435688cc83af075c11188c514ce185c66e4a6783ae088c6a785e9118a306c1eb839b07d6337467d860b289a33bc67984870ada12548cc48c595fe15843c787af06a21f744628a67044623143068a650bd2353c60e94930eee4bf2462caff0ac217a46a7878f0f5e0d443ee839b118a0f5cc5189971312))))) (q (q (q (ReplayFast.packedGroup 6 0x1dacb7296a928654cc60ae81db26620f7aa5dc7a129762d3aaaac2ad0b8a1584bec54bb855a1564a5a83f71696698cd3c54b5855a1ea4a3d85590e2a1e243b89509101e185ccd18ce72923524c682547986620cbcb9554758f5269e4ab39672a8ab1e845a74dafa58a20426d2c5c32ab51b5e21286d69b2b11244084d93a47a341a285c6ed0a1535ee73a84af291e555c09f930a9aeb05bc26e988c9ad7204440786e72afd353e383852f0649333e1938320992b158464a45898ac6121c305858899971dc43b585be994f04340a79554992b170c2c24c4f890e593ca704c0d913a23625c0c7710ed6620c2da4b798d562de25b6c6cb2425262e118959891435a0c69242ad8dfe341c4c587a30ee21dac15688a116da36545be98331aea1ed43d88ca7181a348a5b6c98b055a22842ac87150fb21e243b98771170218743108b6d1ad6158c30692852932364c4d687b126122594d51844325ca08c41d585bd19292e0645085590c1a52645c089ac981b1cfca9984af248e555c12584db2cf12e064b78b810a7a22844c585590c1a52644d29319243e1374a3d87b116fa33e4a478d249703262c450873328f61ec42ac871516fa1d3c3548cf92a663492483c70d0c0a121c26f896d0a82241a4dac7b513692df63d99a0287fb491ca2a42ad9a9e31b4450878906da1e842ac898b1a9e0ab43b983fd08962d346678cc117de33a4bf3986487fb262c450860d0f126a1c69542ad8fb2196c1fe82ad1b5e32b42b187330f6a111c1a8937b112626e44aa88130c4235eca8295332eda357a156cb7d055a34aa5becc0d16f90ff632d8b810e2a0ff41568c0d8c1a332c59743fd8fb2329c6d285630c1a1ed422383510e6e4dec44a926311c624dc4dc96c5102617b41fe42ad8e661c54314865b0ac61834a4c89ad134a4c6490e925911be34dc1568ccb18f662fc5ea4b818fb2196c6d78cad1b56158c3da83510d56224c6278b8112aa30349b194749a9f1e846a78d30a8eb62fc6af4d4f9a9e18a44c5855906da1e243b98d2b0c1a52644d689a512ca487446f8cf9055a33a4a828d250f624c149728443046216f45a654558e7e1e8c3b8876b2cf212bc2e995570495353e4c587331a5534de2249ad7259a20443b085ed2d89333ec5f8bee9997111cd434c858e6620424c5c98b169922863d08d30855b26ac48e89ad12164e8c30685630e2a1f5c243874929c24d8caa185890b0a07bc35c86b7055a056c10888a10ba1316e30b9363272e1fc24c5c98b1a652eee3d1845b2d05262e3b58b57335215643d08d2b1a621f5c5f79737303a5a2c2218c6d19820a441a8966b1766262c683860d293226b43a4959119d12d5e3d0876b28f12c3e0878a9982ae5d8a4c5c7712bd915663d185591a3923d63da86d68c0726ac4ac89ad12ca1eac3c487730ed61a54b5487d08ab366cc3d1877311ea52443d485591b0a60ccd15870f2c3e26ac4d28959243a4e04c3c86a91532180caed8d01340e262c6424603b45a66cca4885591b0a1cec3d48603259a26dc41e961f0e1e68aa301d4910e7615646c285c93366184c3d488f50d1e0db43c484430892112c301948b101652044dc89b70c7e256441e93810fa6587c13984c502ba1c3c36183df128e2372301d4910f5266cc2ac8d8530661e8c5878997107a587c3878b751a02180c65d4b0f8ab23614a48861f0f5266ccc1985c911ea1e8c3c487730fa62a641e98b0f1a02180e5388a6d0c052c3e62d92c719952a6654d8b5e8ab32a644d2921d297652443d487a317d21cec2ac4a9b8f121dc4a3a424b8d4e1a84a2a824b0da92a663b8923d153266cc3d1878915362d5c6679a3517752a6e54c99b3292252dc3d488f50f461dc41548a9b28f6188458795911a9e34dc0a08e7495371e8c6804a99b36652dc3d18a990552156c0c08b0e84331cac10c4a998f121e8ccd9842f296e1dc45ab8d01296a063454d8a9925e12d5e3068bc08717113cbe3838b16ad52ee3d199b329765a243b999f5168d5a26c30816f198e5a22c30c77330ca2d1abf3c16f198d52ee47a87a315da52ecb41d86316ad52ee22d8b46a923695447a87a311821cf43b5949126222d1aa48caed08be2d1a9edc4cf2fcd4ac6387961e990b332c0eb8c84a50b54ccb3c9a911ce935de39f9682843f58ec10f9860998f632463bd2b1296d2d5e3b9876b3245261e4c39a34961f2d5cac88b0e8ab34c349668c6708922d1cbea8cba8433156410c4b9d8e721eac32e860d0ac61f5c38786af2cfa670c3f595a72936012c11a85cd135a26ac175896512de25c448e89590d261d3c27088f9353235da2c5c039007a162a1fdc7ab34fa4c141fd89b691eb23d4cd987a31a321ce43d587890ee21dac5ce8d010c1a31dc68d85c10b8a1c3c3578cf30fd616d49ed89ac98ef670c68d4b9d8f561e243b8876b2926338c30b94b71a3626b4ce186af12ca17042e28693292233ca59cc7730ee210bcd104a37a87652da47ac7a317d21dac51b973711ea695251bc8f50f4628dc57687a308ba3482576d9d5197528de22b8d2091eb67c46c299b30f461e24d1688f5088628dc14f999f285611540b78d010c1a52ec5b989b7260928de22199b30f46346498289b7107a52dc51b8cc7317e2ce251bc83d08861ea4cd98789146e0fecd3e4a37b36668d4a5b87a30ede338c5388bad250a) (q (ReplayFast.packedGroup 6 0x63646044bfb8b7a2f345ef838b0c421e845fd43ab8b7a2f345ef838b0c421e841d58bfbb1b22fea1d5c5630756182c66443ab8ab20ab43568789283e0eac14f8455303608c4d1f43aba83e156415686ad0f52196c3d087890f9e68fc4cb8995046261d490e93d5260a0eac5eb541f8e6e156415686ad071618746c287a90cb61e843c487710ed61704a5c85b509321a4c4b0896312ca61d44dc899d19d662fc5eb8ccd8f526a549824cc98ab20ab435687890ee21daca0f4bdf855a0e2c30e8d850c42158c2ac87a10f121dc43b58bdf199a62fc664860b18e632f4356941fa83e50044aa85c112be6a842da4c738f121dc4a9996790d521704a004bcd8b7a0e2c15687a90fb215643c4950f2c4618742b186210c1a3614d519499135625645e68cbd153632d25e6c2ad0ab252644d58959135a25949d187150f521e243b8876b0d5a1cdc984941f13265b943e7844309320eac2e086030b6a31cc5e65623996e543ec6c85bd17ca0e2c156861d0ab21834a4c89a52a1e1e241b687a90fb2158cd5189ad274625bc4d58959243a55545f6555b8ace0f7aaaac7150f521ccc35a948b2c621d443a79673138a613c3e8848504d203d42e6839d0a9259741ef550f855a15643069499134a4c644d6896f071618746c287150ee661940b7988d198e1b94a8786b50ea20c9c964550fb17e339a639d8bf18e5522ec928b35a72e52da2decb35055a0e2c2ac85bd0b8a1884bea87a918c64c344dc89592ce634122dec2ad0b7a1ea42ac87892916543c306949913562564bea8c61153631a45ce8c6aaa1f522cbea8c62a9170ab42de85590e76112c986947b29165264cd18d048b7b0e2c15685590f421dcc3b894910c4233eca878c6f08a2050496385bd1cea0f4c11899eb1a4d543e15687a90ab21e8498689bb137225944ac98351536349aa48c7a11a11522e39d87a9135626944ac921d261a4b34221950e966b1e846618b3507160ab43d485592916112c65b8c550c42183465a9499287651f2a45c73b29152cd639d82ad0ab2110c59a948b996e51ee3d4860d358e4b32a25c44b350d2cce90e930c962f1ab4a2589929347267472d46bd8e8e1e8c3b8876b2cf212bca9985d328ae1a9a322c2bb01da0ada2b3c6bd04d6613a2a5c54b0c8a03c407582b88a9703d407782b887170ab44d185590e2a0e2c27b87a906da1e24a488b1734f2159c6c293c72c3e184ca4589ab290218fc4ac80f30fa61f3c0ae86bb0d7a0f7cb2e854a8acf159c1c582ad0f52268c58b880b0e7669e4a3d8771292662fc5ff4b178ee20e2c1568559134626dc41e949329322ccc58b550f98c651f46775491855a268c2ac8789292269e439986b534c62ccca4e839d2c692c5e3d48b16aa1362fc5f2549187160ab44d187a928f61dc4a4854b5a96a191c32490eaa96b480432590d6a8fb1e243b987712a11517e36584db0e7e6464a2d52e3a63251f24d1c7a1055a268c67d85590b8a517a4d1c7a10716159c1568559134631bca5a87a9317e5414a878bf11a4e4f4440992e3306952d63d082ad0ab24f1ca2f49a38ace0ab42ac87a10ee2268c2e0945fa8ea34b21c5c567055a15643d08771296a0e2c6758c6f0dfe34249cc945f0b82268c67d53c9a792507aa84d2c707a61f4ca5cc5c113450e2e37f838b055a156438a94b50f521e243b98b2328f6318c66f8d03196e185ca5b95091356110c224895930b62f921c5c2ad296a1ea42ac878907ea2c8ca3d8c6319be340ca5b838b134a1cecb1154b5855a1ea42ac87a10ee21daca5a94b919d634249cc945f25d6170467d87370b6a12bc69354b9a96a0ab40c387a1198652e42b3550f88962fc2a5ac2ad030e159c3d485590f121dc4a5a950f2cde061c659550f8e2a1e2430b8487296e54244d689a50896242c90e880b0dca141429e94b9327e2f6aa5cc7712cdd52d63d4947b0e2a061c66f86172a12110c2258cb72a1e2f929e3c5c91b09159e2b3945496732feca828c08966b1e846614b33b34669e2594c7a1167234222b3c2ad0ab21e242b38b238e2a1ea4356933f137626e44db93a312b220f4ccd9498962f51ec6824567a96a0ab43d4947b278e15643b58567135626e49de880b083e1cbc5a499692971159eaaa82ad0f5251ec9e385590ace26dc41e94b72932668c58b844308962c8ccf08b28962f110caad8b33166a543c58b4b33b06248940c68b32aab725644938c6b16821584d4b4567aaaa0ab43d4947b0ed6202c3978b490b3e2d0c2b38b40aaab4f1c3b895552c9e5a2415685590e2a1ea43c486ad267e556c4dd89b908864e8c4ac999b2a115a26abf8cbcad0712a4299564faaaa0ab43d4947b0ab21c543c4964f2a12203c4dd89b927462564ccd86ad1a05593eaaa82ad0f5251ec2218d032ab74cfcaad89b8aaab0ab43d4947b0ab21c549e387892aaa110ca84880f334634143b88cbf2aff0634d0f942aaaab0ab43d4947b278e1dc4aaa89b910161cec91e838b996e0e2c5f255558ee60ab43d4947b0ab21c549e3878912b25554c2d957f2d2a202c20f89b7107a52dca4c99a31a0a593c65a98311965593e0c68416a9732cc44e494b9168555fe39d94bb97c648fc5f253c7855a1ea42ac87890ee6061ca5d94550e2a4ef49e397c11356269439b8959243a203c2218b13164a616c5a4555b92b2258c15685590ee6) (ReplayFast.packedGroup 6 0xab460487af0ebe1a546038bfb13562564961891d135a25bc9d1838b0ab20db43c48c7d18fe31cc57c8abd1486092c1fe93c698e71c543a8874f01ea613c1348671090a00ec59a8849122615242e48c730fa931fe2e6996d0fa931f61c582ad0ee218343098d8518fa48f46b34c7d871660c46c583fd1925092e1c587a30f421dac0268af9157a290c25795330e7e491c1fe95570496209ca234c738e2a1d443a780f5309e09a463f867098131a5460385590e2a2fec3c489ad274619c4242984f00760ab44d58959258625bc59a838b33361f3c3e89381278e17342b38c731812569c3a780f50a9231f44898abd109131febd088d92ab531f62a489132a0a2be44244c0987160ab49a08c0898e70ab44d5895917f61a54961838b1af22a6c6d44c09935a4e8c2ac871517f61e243388695055a26ac4ac87d10f9e17343eb999b0aea6a8c6048581278e1704603984f040a4b0c1c58c7318fa3234a828ca498fb1cd41c587a118fa35cc5fe82531052400263ec7350e5e0e2c3b8876b07fa13942a88afb15ee302c29985370b72614425480db34b531ce1c58d791b520ff46554c098ab22fecc2781f1055a159c1b6839f0482228c469955a8d2b1ba41c586950e622dfa34ac7890fae156415689ab12b22fec4d693a30e2a1eacccd86710f9e15d4d5185cd0b8250cc24292c312de25941c587710ed61a54349839f093231cc3a78c0898e70ab43d58bfb135a259434984990d2a26ac4ac87890f9e17042ac93a32866159cc27838b06da1dc43b5925301ea569c604c5b51af1301e2ac871517f61e244d693a30ce21214c2789ab12b225bc4b28b350fae0e2c156836d1aba2c5c6ab87ab0e624b94a1987cf0d921d443a7839f04c2173407a925297bf4d8c9d1899d0b9218449c0875f28012f660fc82a6977b1c54ac083f6966b2cd49b146e9871634bc156838b0af2301c5de8559055a2f7ca4586e907161e243b88c7f2926324ca8298bf194a2e745ec4c07977a1ba42ac8bdf0e2a0e2c15687890ee236149e3961f0c2626acce189592ce61ebc9428ca4977b0e2c6038cfc8dd3301c1c58cfd071634bc0a08771055a52e45fd838b0f121dac5de89ab12b21f541e9929f0dd2116c5f946e9977a26ac0a0838b0ed64a7c22886e919892ef62ac82ad17be522c1c5877118122ef2374c29117f605043b5929f08861dcc1e6823124661cd42ac82ad17be522c3b894b90e2a0e2c3c4894912b219cc3e782050ec233b45db8c09135a269445b925905f6100c193841f0dd130266048bde980f0e2c3d08d350ee21e842ac82ad0716301c5fd92c3132e20f463983f72926342a639cbbd1ac130263b894930716156478f9498980f2fec2ac936312ba2484243838b055a1e843c487710b8a1584a5594010c163642601c6ff0716342a5ffc55b1aea4b4a5fdc38b055a1e8c7614bf78f5a513a5fac0fb061267925efc38b17af1e8469a4bcd8e2a1ad439a8bbb0652665a58bc38b162e33b25dec3f72bda351a58bcb17303a2cfa58bcb17055a317c0eb8cb297771ad439a83292b4d2c5e1c58ced1182116459f4aff8b461aa424c88cc92af48fc67d46038f522bfa2ded3c926090fee95a932087171dc491e838a875711242258c5487170e2c15685590f120eac1fd85bd0c3a18846c289570e2a18341fb8b4107fa2d2435687372612110c3014957875651522dec3ab16850fee1d58b4307560ab42ac87a107f61cec592844b28f62d3a1fdc3ab164a0ab41c5861d1b0a18842b183ab0f521f642ac87a10f122d3c5898b410c1a0fdc35e9aa3135626945a48959243a1ab466643f78c1a52621d5c3fb07ee0ab42ac87890ee21dac1d594b9028216fc24c8b170ee2050473a8d0287570fec15683ab030e318a1fdc3f70b7a0eac15687a90ab21834a4c89ab12b2255c5dd87890fb2158cd51838b0c3a36140c38a9b317e0fec1ff8cc718bd0fee0c383fb18d12eee22d947c92af156432d8715055a158c3069499135a269498c921d24b2255c4d58959030e1ea43c4877115362f3ca5c96730f9e1ab460349578e7634da25fc487296e51aca5543f7897e0ab42de83ab030e0e2c3d4855907ee361430e861f0c26255c6408bbb1ac50fde25f82ad0b7a1564c5f83f719ba522c67b43f7b17e18a415685bd07560e2c3d4855906da1e242e2862107ee341457fd82f2ce50fde3ec87a9177a15841fb93bd135a26ac4d293a312de24744ac921d2aaa628c6a08aff2cb52ef62b085c535462f0c57f44bf855a16f41d5838b0f521f642ac836d0f122f342e286210c3e15846c284bf17fe1cccb398bc3132e265441e921d277a0fdc96644bf8e2a061c3d4873b05221124abc92cd084a12fc4db8bbd107a5644a5b8d40979b0ab42de83ab0ab22f342248be2979b33bca3d87330e762fda2dec38b0f42524431085bd19f52ce63d08cfa962f1ea458b45bd855a0e2ca48861d1b0a16f40a08ccb09321dc4a5c85590f421e2473a8b3908b603740f081ca96731ea49e88d270d5a59a22dec2ad0716524430e8d850756061c2ac87a106da1e242de8c7d317e2f5c39d8291089212fc65445bd8f42158c2ac860b18e6332465143ab8f4216f45e683ab19a2636460143ab979a16f41c582ad0f4218743108d8517be0eac5fd98d916722fd25fdcbfb0c160eac2de8bcd17be158c2ac87a118e6))) (q (ReplayFast.packedGroup 6 0x11443e3836127960604c328cc89acb1594ac64d638e361e2c357967b27f135863b5877119453576378976a9aaf1e2cce14d478e86139429d4d378e7a1ef4cb44cd1899a135c2994ccda6422eec4654cc982821144c3382a3054a627c9f08e74994b329430f86211b0532966b4861d1ac9328e02880550b7d324ea0880c8991b554c65f4abd832e632c3bc878515792176047885c99030154bcf4c7f8e52200a63ed2230dfa686a639c1bd2e451b9e8d8901d0b0246f217fc9b711c226e446389bb11624e8c38c828d069a10843cd820f24364ae415b837f0c8a0e0c33a84c104e24aa217cc2ff0dce0be22fac7390be93026212828d0892301e39d89b298071eccd4f49758e6e0a3438f897497ff06045fdc729086a0a64aae880297af183c9fc4bcd815e06925dec4e532e92eee26584b0973b1f8ccc6860096ff15843d999ee90271ec44094b6d84a260425abc56329052ce627880d90a752cce07d8344965302ec29148438cb61c5497a93bc8ebb210c204450d8ec61d5c3ae876524c5141e28686dd0a0d1b4633286630da12c5e38d860f32c12bfe59989a4936726cc57f875b2b552bfe966875513652a6e223969e950b1c3c3f645f5888a4ecc11d93ad05f50a8e1b382a3083917ce2fa85f30dca1d7c4094a758fee534c3a84a438aca18843d9922c92af027401948e9a94217d244bc7e3325d1e863b3875f089223a49a344e989d25d723b6c00900820e52374c5532d8d17362bc8c708acf002403d804100f261ca2acc7230da9120e59883fd83ae2c921ecc4e525750d569ed86a686a767b463442ad8f7a1cf44668eb50d45086639a870f0fd626b445b832913025394ad340098ab20ab400482190f5a17141a9835507ee26ac4ac967316950d5610c945486a71bfc10c8b4284971eb43e987cf07422bfa119d01b0b0646ba10cc6ff055a002412585590ed608645ab968b0d7a1ad4a4d856684330ab412587a10ed65a2cc0e838a8013290c10c83fd055a1e841c58233043200241fe82ad0ab21e243b886bd29160d4c0eb8cbd19662e745b643538ab20ab41fe82190d7a522c11980090f121dc46348c5f173a650a119c2190eda0ff415685590f421af41c5948b07b108663b6800907fa0ab42ac8219046652644d5895906a631ac3d790111536348a1a9c21904661e242ac82ad0e2a52644d693a30d761db4004836d0d6a1cd4a458bbb2b4e613c193832d040a0d4c1aa83d9aa0a2c5a1aacce5175e0a64216927486a700ecb3e99c30b9a29d2149c6b50d5a348a119c6e900120ff415685590f420db43c48d2d151231bc542870d0d6a1cd43d789571a121f6c2b18233318e1d44b31848312fe25ec1ec89490d9222d41a9867306aa0e7c1ce82fb24660a4cd0642338f4234b4174824b27ce525c40c87a10ab605bc15685590ede62bc9808cea84331db4125800905d20ff415685590f42225c59485e30c164fdc1198a8718de33ac39a87af04324f9ccce4b299652225e125800907fa0ab42ac87890ee2185c30686e932aa1ebcabf860d0c2e0ba41198a5d19be2f3410c8ba88dd31ba43b6c76d07fa1a54156476d967200241fe824b055a15643c487710ede33dca45876d19ba524c67783f7173a269467a93190e7a2ffa3b6cc6119ee2e9c3d78bcc8d7b1af463546958d2a32d2374d3f70495002600483fd04960ab467b8c6b17da608435ec1d7197d1a560eb8c608acf318c0eb8cb680130ff412582ad0f4200245f8838b304233ea1c5ccc303ae31ba004c0090ab20ab4a4583fd04961dc43b599550dd2075ca8b8cb7292632ca004c2ad0ab21e841b687890ac618341fb89ad13564e8c4b2896f0d2a00242b3838b1061159e35a891d12b231fc398967d2ba2012c639438b87fa0ab41c581d7179e318435e8c688717092c3a1876b071666a49888bda8717092c1fe876b0716545c65a86bd19790e2e3b8876b17d635dc5f140098f120db42ac870d055a1ad430683f7135a4e8c33987a107161a544d5891d0ac6256463f89a5263225bc5de8485007a522c3eb83fd00121b9490f88310eda18a43d787d106a6159c1088897117b23dc313476d8ede1db45e78c5f2bce2e52004d5a70e9e09a407a8333117a226c424800904212db6a498cb694eb012c9b646e997ae522c5f643fd8ab22dfc12586e908ba117c1568b6d1b0a1e243b883fd17c633dc91e8cef0c1a2eeca458ba72b2233721fecb4b0ab20ab4a45839b06da1e243b883fd14ea2f5c37f8d0319be1eac2a884e5179a52145d44bd797c2524c5f24a758d6a158c30683f7135a26ac9d1896f123a256463f8a7517d628143988c7294eb1ad41fb89ab12b218342b1891d18fe26b44b793a30e6a2e7453a8c7296ff092c374845f28a91aee24286bb0ce12db63148a4296af60741254abdb136208a521cb5704951f569a693bc8f47521c5b6441388264cca374d97f04951a56125854f8ed64bf210cc42f04324c74039806f0689151e3d6935c894310945db424b87162f5c2ac824b07ee300a125c6e907162dfc1568c090f5e1d7c34a8c070ab21c545fd8789135a4e8c3388485309e00ec4d5895925862474374838b0f461e843b58a430e5e31f463f8c81104e36149e387d50496159c5bd8abd095e54cc353827b0daa153c26d91f723d6151c2504c818dd20e2c55e950516f52af61c58b609487) (q (ReplayFast.packedGroup 6 0xc7c0e08149286a3a6c131804b00721dd40f491eb1e164dbc0ad852b108a130c78451eb8df61c0432491eaa86b1dd407080f501e23c24730852b03d219249b7536d866e3bfc9b680e101da03c40738dd11cc237d404d81b701bd4db674d8263066e3bfc60a8e9b009600e4331866526da327642284b319394db6381815702b6398478581b72e46118ca1583ea917750d4b77433782ca305474d833705de62d475643379d3622ec9578ead04c64db478480f5066e528633186650e9a50a63658f10a6db3c4c74d92af1d5a098c37d844302ca305402580390eea19949398f112d8a208c9b6884501c203c40738e611bea19349cfc1b503d14db60ab8e610c9a0faca50882aa55f0594c5a8c159d3622943ba86fb0cc619a41cd8c150772208c78992af1e22099c9b6823d03da3a0413f8229296220a29b6ceff05d20bdc1778df51d5a0a0c599531381e6074a957c6fb0e02198c3329273286a133c2994c9dad8a50d47884c15873621dc606ce31029e043409788d99e1e106e2c686650cce165c2ce8f0b32163c1a1f0c04b04ce2112173c04b00923a6c1dd8e3080430b9c17483e107360ea41d196691c623bfc00c8021181a118c989841a87c3041417383d304620f8475d967b1e221f34785816b2d1225cc46c8c0d1c623f3470b4c0d836e06d477f95ab1be923663ba8783255d0f86789939f1e223274118936d273e30547888e8103da5bc4082826507a6012c3ba878307920f344af96c50c9a3c24b4483e1181a2364154964f1095327633186651942560464e4c0d87c230341084c159d020f4c3c1876f02c6385c1ca95b106f630529cfc10505ce0ba41428344a6db0b9c174827d020a0d12469c04b1d025bc40f694288ffb0334af7886085cf0f4cb4b88d3075238c49cf82e71cc20f4cb4b88d307463bfc70b8e8106f61e0c3b7839502b25bac132804b0cc619945e58c2118460c346fa80e510964db446c82a907ca1ff43568f10a73f198c33284b32d8a4e7c78856c58966520c25d96a9a6ba3c1a173c3d32d2e234c1d18eff075238c470b8e8106f6056413281052cd2042c0b1895f2cf60b9ab4bc7830ede4a7c1c996f691a7385c0ac82651d0207b41bd823d1146234c1ef568986da5bdc740837b1c2d59ee75d8f110f9a59be785864b1e2559a61cd83a9074638c477f8163036e050ab2ec2cf067d596e0d08ee2ac9f03bc6e8963501d237d2b1ac7010de658c628d9592ac4749d415480b0aba30ad4ab2417f82fe4b82ad5c6650cd20ba417b825d1d35563e0ae958d81e26b8c19955818d5a1aac695557f809e014c19255698cca19a413b8258863b1c0c37d93d90f021e0c33286690cce49bc18f831d08ce035c0e081bf2ad155e61469abeaabb070409047fd8ffa623aaadc6650cd209ec12c55558196554e9bb950f91120742715ce2b1c7a1a4471954e5ae2e388aa69d3471a5d52863798516a9235244731549985624adaa48ce550d2239caa41c4c1098e3c2aa3ece812e3e3a6a56ec6650cd22b72a2acf070cda3a0a743ce870b02382aa27cdd1288f375c2c08dbc87cf0f9ca0f543385066212747cf411e2619b4747541f8b9a34ca20dc7030f06106aa08c1b924e14f5690d9a592c7d2f7e3cc8bde98a70a1c62953d1850a1b4293ac6630cd249d29e4cdd10a023c229dec4db0da14eb69c78d34a717020404281e8a55f4abc1e4535d8cca199c2d684b0a64f04144af52d39cee19b474d441bafae106a95dc7750f06199433483cb132256c2729d6cd1ca54abe4af83cc96531c043798b28a4a719a4333938a8ce31bcc3b787fa87cf19c41e98d2f0cc61994334935d24a60f9c36592af1a6652c41148e8d29622edc3328d290f56198c690878d0e621c349ae9663055e10f477b52539a5e19c492994b1255d4ad61a6842306fd498e1a68892a4a730acb68935d0cc634843328bb7041e1b2c74652338de61dbc0d088029d77198c33286ca8ce3198c33286cb0ce1257e0db81e88ffb198c33299928ce334bc9318d2f0ffa4ad41cd866524664c9c95d8ed91d1a3cbc9698ebb1e6e058413592bb0e1a1e642be8d29176e34cc33887ab0662083c2e5895524a6257c97252d3864e1994697932725763cdc6948d330e621eaccce5233905e18a495a87fd1a5e0e6c37d87010c96191c91992d30a6d48ce3329233264e4aec76c8e8d1e4a3aec13780f3176e083c998538b94de4cf29b4c4d32f894d763318665257634829a3cbf306522eda9a0c61b1a154c9e3318d20a5a748b419f52bb8d6a1aac6d652b98d5663123fec6690cc61ff411692b5a96234bc957c82924c7198c3328d211a521aaca7d522d8eea1e0c186830907911ff63c1876f072634bc379922d0ffa498a94fc6630cd20b2493ac27d0451498e3c186630ede34846998d350d6a4aba919ce732e1e3962761cec31a6548b621e8828a4470d343cd828d041e4f5c464837ea43f39846e88e4901d6055c9c551f7822e5c428f5c5ad0a6546c639f84af302146be1459a6e98a713643684c4d98a631243568c4ca03b03ac80dc15703a133266ba8cc8a0230414c6a500189ae4da278fca850d6a563c4d54eb59b0a344a6c8cbe506522ea26c5d0e723fa18d49074d838de25fe26bac07927aa114499382792faa0fca62dc79518b535a626a97b89acf1ea430e86050f1e4f1c97196969993) (ReplayFast.packedGroup 6 0x44446c433d8222066c730411182923b1c0ac811101e203ac0728ead1ba237d4b4b803f033e013c8fb8e111e1e38c420d87e882230524763815902220742173c6630cca097c1398f1109b21b3a089c2a9067d04460a48ec71b6e1964446888f117e0b9c740811306da0442089c1491d8e5a5c756826f02b200e433186692d8608b49538f1105523a6caef83331e0e0bc42958df48223052476386591b6e0b9c74096971d5a09bc44688d7111621ac0ac8039024e0f941ef8007021a044c08887af0f1e212471889890b965b1419bc9970f9d0b9e44688d7111622644358159007209ac1bd812707ca0f7c0038011022604443d7878f1092084410a88930e32255435d414982920cdc786857f1e1605b4b7941499e2618a40a48ead067a3984078815705ce0cdc01c866524e6191c7888271290659da19ec33d066e1c043c086f30ede06740cd85231e1a200c2fd8d45073319347894149867a052443586630cd20e646e8803f013a558c0cf8e811dc60df40cd8e6102ae049c085810d25c201447184399866e05244298913076e37d4047839901610ede48983b7066e314c788833d029221ac02791eb01463a041368add1cc2055cae381270552042c08692e11c6201e49d281bb2d8a050c5fa82e90736234c74d4add8f061dbc0b492772675244e1db8337067a052443587750f02018407580e3024e39846fa810b021a05a40d88e3112e60514324852b0b690ede19e836d2da23a041be8ee3076e03ac46cc19d1cc10ede1b696d11d020cdc6298f1104da3c3c1db933a91770c34ba143b785ce00e40a6816d02ca05a478594831c623984319841b33225ef21ccc2a928650cf645d83b71cc205244298e49067a37441cc8ead02d2043c19b886b0df61c04093806102b6053cb7c8f0b1c620aa426b864926ba14ec80880dd12e522ee0a488531c920cf46e8839911763ab21ccc0ed07325be245dc3b71cc20db40b4933a876f392419e8dd1066e052442996fb05520e64a198eac867b392408782e7066e052443583b71cc2055c093836d2da23a0445d833d04da314c78848bb866e01946298f112d8a12ec45d8f0710f6218c295957d1be90b9e02582e715ba3a6a1dbc3b71d5a2364b2d810f029221ac093836d06fa5b4474048d982d20cdc081803f029222640ad814f1e1638c426b928b15b23a6c13f8e8103423b8c1579702876f0cdc01f810f029221ac14183b7024e056c0a78f0b1c62135c56c43b78cd2198cab18e8106fa596a19ece49021e05244358e6102ae049c1b696d11d020df4771833d12d63ab219ece6102ae392401c80f11092218419e8df52e360bc417a8e9b1dfe0edc56e433d807239840ab80f11092223401f83370f021e0c3348667009e026c019812102ca3c3c0e986290c665bcc78543378292226401c87810f0619a43338f09066e236474d804b182a0cf47568263181a39840ab92751dfe4cf417482f11bea013c489921f007e03dc04d80332aba037a90fc913181a236474d833d1d5a098c0258337007237441cc921e92270cf475688d91d3600e40258149113230541318c0d1cc2055c784833724ea3bfc99e82f11bea0ba4a50884912265d0c041807f2b361534bca8f0aa67b3c24a508337284149d6131804b05de5284a104c9d8a0202da606c33d1d5a052444c88d91d36305442987010de630346e8819b24663c3428d933d0afe59bc6a24c0d815e0e649e480b68733198c33482a905625694740433d8292226446c8e9b182a214c6068df5067a374404783991cc202c41549275193a3a021cccc0d1bea0cf46e8808f0292226446c8e9b182a012c19b88530072055cb118e8104c2537a19ecc0d1bea0a0c0a4889911b23a6c60a804b066e00e433186692ac60404740826107320b3c0cf833d1c920ba404a81a11cc2055c424886101950e6633486632ac63a04606828311b23a6c0a4889910d61bec38187830ede3b8c1cb837d2e060aa49b6809d1c92043c0938157029e3984718901107320c929b6c7010de6146cc6b4c0d8292226446c8e9b182a21ac02791eb1d023034730815726da00fc04d92e1021650a4771943586fa049aa14c7010de60b3cb18536d91b23a6c0a48899182a47ac19b8c0d1cc2055c4298dd126da0aa4a8e93c9a7923c329b6ce8104c203ec141833d2abe0ba477f88d307360eb471892af82ca62d28f5c04f0506052442986630cd20104b6882292ac60db41548dd12b8e5be40a78e4923ee38c2606c1491132236474d8e81181a374464ecc9d1dc60ad4b814c9d9ba2052444c88d91d363054429819d1c923c349e49778981b0684b1a8c0d1dc5305678486630cd203d407480ef01e63ab46fa8dd11cc20684ab196351dc63a04606c2a92e05236619b8f0904f24be446c80f501d23ab41848df4866f12cc19b48d9981a2b741dd8e31021a053c173839b00722364a074c0d84f24be41748c0d10f6218c60a8ead061203346fa4c158cc619941389428829321dc0a48c0d95ba0eec1cd8c0c82930524718887711b2266245dce310cca199c259833718a63c4425d8f07096216344cc43378cc6199445d414982924abc75641498df61c0c193936d063e035460a8165066e3bfc38186fb064e4db418f81c1029250d474d8263009600e4331866523d639840ab8c9ca3d7059460a83371dfe1c0c37d832726da)))) (q (q (ReplayFast.packedGroup 6 0x13c01f92e102162fd42958c4b0f061dbc3ba8781173a0abc0e780610df61c0c41181c7083a0f9c09d88fd1c323a747418113113a21bc093973306fa3b244b58ee68227001c08997fc91fb013c01f809b25c2042c5dd82af0cd2198cab1805700c20194003848108de23f470692d31d522f4c43488fb0936164c6bf86471d412f4e15786690cc6558c73b804f007e026c970810b024e5ccc1be8e9512d63a6247ec00708de19943489745197a23f46298e7f0892111c5e94c53800e00f4331866503da19b441a81731b0d312e3c1876f0eea1e045ce8bbb055e015c003803d0e06198c3328ea51d16393c71d8f191e7a07b4237866d0d225d145b98d8711fa070441a841d02e6335a60ac4d927a12fd604d804f007e2fd49704c0daf1e04b25fac7810f0604a409043b78252018403280070a560edc78b812d08de5e3a5ddc0f11723383c00385831d6d076e07881da971f12dc4254b8d8976212a5c5c88b03a92b7633186691d22558c9d44a19a48a5c2a45dc0fb117527ae44481d293d30a1c99b433383b65fac199495f81e65c4a4abc6fb0e0214ca489c6631226560467149138cc619946a88d530d6a352a003c0070df61c0433197c50d06689246cc7810f0606d40d8812091a71dd43c081e9036a16fa45fc44707cd21960a787e882ff07a40be817e908722a443246cf8bce1674adb44f98df61c0429d441b82c6257a1f2c4250fe10f8643c9734876f3cd478b859d1c710a3e14783b70b26165c71943b79e2a167471b439982c65da219ec051022e0c7219ac08f2ece56fc05842f38e021bec29b42e7ad3205da16fc4cd26b9095e12b860b0c2e2d9a12bcb590c1a2d4a115c04f29f9052643a950e800f001c70b41118cca199c5dd4021a78e1742003c00702923b1c137826b1d5a5a5c740400782223c240a48ec702b2001c718810d0456374412b812710de008444e80f5182a3ab474d92bb2ad1095e0a48ec70cc619a41b6837b06f23a0477182d5045908ae0038e31021a01240888f0902923b1c0ac80391b6e198c33480ef0042049c1b6837b06f23a04b4b92a72d8608b47568e9b2b623c44b7782a929620ea43a692b719360cd465484f905e60bac4214021821a012478481491d8e056401c86650cce21a44378875109612ccb7784b71e0e12c42c6812f07360ea4aad8e9a800f044478481491d8e056401c80510456095c4378021000e37d4023884510a60b7c740837b2e66049c724810b05ce0c763348667007e255a16fc1111e12008401c822b02923b1c0ac80071bea011c422885304ae21bc02886690cce010416f836d024e042c08780331c920274173cdd127925eaa16fc1492d2e3ab40238ec702b200e43318669254e5b0c1168e9b1e220aa4b5f400782223c24010825710de08ac02881491d8e056401c86630cd20b7c75680071d0201048fb8e49021e049c1b68379254e5b0c1168ee31d363c4415482d507c2374442983b6800f095c43782df1d5a04447848021045601440a48ec702b200e41bd9733024e3924003801123ee211401f88991ba20ac410842df80a2052476381592d2e3a041bd9733024e392408591f7037601e4bf9922d028500860a48ec702b2038407a80e901de03cc7568df51ba23984010809b036a3a6c18480de84af0444784889d04ae03d40748c151d5a37d474d82af84ee0c2497c425780720444784822b02923b1c0ac884b00963a6c00381491d8e198c12b92a71d020dec50c42578f0619943b7836d072a58241cd926e845712cc26184b72d523c2a088c1491d8e05643c186650ede0b9c0888e49021e08ac1b68395024e5a5c4348ead26ee095c6fa9609073649bcbef8e9a84af03f40888e49021e0524763815904560db4093887111b61e0c3b783952d2e1db417387030cca58241cd926f1d365c1c1d48eff1c62070412b8e612cd2058caac802712be037c326942b280a0c7212bc1111c92043c0a48ec704560db43c1876f072a0564093886b11165a5c157422b8222392408781491d8e056419e812710d6222c1158e6104ae0abe75680f103a1095e0a49697022239240878ec702b20cf4093887111b621bc44e82e70cca58241f2839b1d7655a4788947d0d6a312a115c1491d8e056438086650cd2199c083822b00423a6cab482772576095c0b1839903d20504666422b84563a040888e49021e05247638159067a049c43788571d5a0abc6e882b1076d0abe756822b1d020444724810f02923b1c0ac833d024e21c446d886f113a0b9c16f841b055e596a20dc1491d8e05643318665171e2e44ab2841b1d363c44943839b2ab50b7e11587030de6068416f441b82923b1c0ac86ad07c908ae08381111c92043c0a48ec702b20cf4093887111b6198c334969704564a9c75680851d364a1c1d483a31c623bfc0db8f130c9a07a21dbc09101da02c219ec1111c92052476382e702b200e43ba87810f061dec33186690ede0dec1bc8e811dc60104b4b96c3279a08b495382d51d5a3c441548e9b1ba203b402596f910aa2124aef96c51e0e14ac9ef411182923b1c0888e61067a0de40ce8ee2867b052438087830de619a4333876f067a374420d8e81072a0edc7718ec1056a27ac4f48a6f1e1a148c5c6860b1715106e0888e61067a052438186630de619a4b4b841b045a0674171441b82921e0c3b78393076f) (q (ReplayFast.packedGroup 6 0x3843ba87830cca389c6f28e2b28220f441478c86863b05fc098833d257655a460a96c92d2e044418e83b7000e196471b43b7876e001c3318e870b024f1c71196df0cda35ba1dbcecf07523a8218ec0070cc61994743831d2aee0edc797431d800e16049e396df191505fe18e8131867a005407680e301de003407087750f0605fc7338df91d5e05ac1578131050650441e883f082631dd43c1876f0a721dec33284cd27ca163400a80ef02fe3c8c0768eaf01c637e41578e9f1c6a0cf476592bb075203bc0068e6702d6038c6fc806101c21dd40f481b9036204c478097371c9a21dc1f38115012256dc441861d1cf205d229cc17f12ad0ede3368c9882ff05fc00a80ed01c637bc29583b702d6135c19e87750f0216fc2ec417f802a038c070833d076e14e42958c151c02135c02a81111bfe379433792bb1be255a46f683a90b3616340b5806102fe379c04895b70bce37f22cdc0070cc601042cd8a348cdf16340b5806101c2001c37d866305064d9c0f480411bc648fc6f587e90cda0db456b8ac307d21874ce783e68a73001c33788070a720abc381cde30b0637f229ccc150a721c0a403c66f182a4aecab488090e0738046fb86911bd919be60a84d70cde1c0c403880982d6135c46995e4900f4aec00386630cca37947008ded1be20ea451d8c99147219b49b8827d1bd519be00386630cca0abc1218e01008219ba381c16b03d20a0c38088cb068919be571859b8cda37aa29cc16b03d20a0cb8494ca876f005407680e3001a37a472c852b001a305415794911ce6398c0278e2709ae038400384810eea1e0433186651ce216fc2ce8d6d155a394c9b39696867b005407680e301de003400384810e021bcc332833d0a720edc32481111c4e37a472c8e631cda39c460a82af0b3a140ca4885231a710ede077800d076d14e61db87750f021924bd68de8876f399c3258f26867b1dd43c085b9002a03b40718007067a0c7429c859b076e19662be8e388b37001c3328dfb1d663054157828f1e5655dc2818d388a73001c24084f98e021bcc29143b781da038c00680070cc619941db8de91cb2398c60a82af0b32524469c84871ad90ede003864d0afa3cea18ec01501de3c7418e8006867b0054077800702223c7418ec5811c35005600a800d1b860c743258dde863b511c0034015863a00546e98dbf001a370c07087750df61c043c0833d0b720edc29b800709021c043798ddf0a465ce21dbc055001a370c33486670372236406c80dd1b9e00cc03d92f91b8e5c241d68a2e867b376c3ba86fb0e021e0c3bd86650ede04449f28dd50a6e4c8404484cd03724be46eb8dcf1b8e5c242cb8631075a320a18ec0151ba600346e180e10eea1e0418e99c70b710c7600384810eea1e0c3bd86650ede4f94266944e802b36fc6de810d1bb61674003846f0265003603280eb01ca2eec00696ed1b7630541578ddd1b8e14ac6e98691002a36fc003852b1ba611bc6de8ddb0b3a015e29c8998802b03ac0068bbb2dda30546ee80e51b760abc6e3852b1ba61a4402b804f23ee005202bc0070cc619940208ae30cda371200ac0eb001a37045dd80e51b760abc6e396ed182a37742958dd30d22013c07080070eea1bec38187830cc61994a83929f1b8a19b400a8ae317a64b846e7841d197a2dcc09d8823117e326200ac00d01d62eec0728dbb055e371c6e281ed000e5bb460a8ddd1b7a043c2958dd308de015c01e808d002a2414ba2400d977603cc0708007090200344af942901360abc7758e9f063a19a433195631d0a001c24087010de6386cb8182a90a36031218ec0f3001a001c3348bbb0cc6558c742895f009e00fc04d92e102161204a148061113a21bc77594351c3502660f6806500c622a444f894104825c7c1eb86c4801b003404c84f88487014cab49367257504ce0308065181902660038bbb182a03940068e010cd2198cab18deb0cda038408884cb00aa001c6fe809926ba15f46fd4099807e073c3ba87810cc637942dc9367257637c4ab48ded07522cb40e2817d063900362958bbb001a067c003804f0f020cf401f809b25c2042c1578c150cd2198cab180610eea19942df80990266044c7038e211c16383470c866d0d2216746b64133876e38e2089c583000d026671e8e8d1e7a388c77b8f1b0b3a025e1be87e8801b2fd4027803f01364b840858bbb055e305433486632ac6015c030806500c60384003803d0eea1bec32c852b1896044c78d8e3d1d4e39447468db908de2f4c0f68e2310463c0c1f38807101204cc093886910de23ec4408833113a126c04c8097001a5c7c2cd862112e219bc0bc83ff112904ce71186690cc6558c746837d2d6e25ac77b41138cd22eec331956301362fd429580e102260abc00387750df61c0c3c186651c8238fc7128e4b2e8a07b45e986911206208c20e8e47197a22a41f384492c0d044e3348bbb0cc6558c60a809b009e00fc970810b17ea14ac62587830ede1dd43c08b9d055e018c070800709021bec381866511fa2f4c411841d02260f9c06f82e902664b4c33694552e8a39fc3488903197a22a42238242826714ac027803f01364b843ba87810cc62d94310861d16be2dac2da81330aa2400419c959297a7070418680de91fb001c33186651c5238ac33696d71b0d044e06e86691776198cab18c150136) (ReplayFast.packedGroup 6 0xd2cced4381946a285c52789ab12b2287c44f843514fe1e2c3d483810cde1f4a1c0c43513ee109c50f807b00f228d41f78a4f1356227c53f878b0f521f640218a2f118e0f5c1a58577070216047624a35949e26ac4ac89ad12de287c21a89f70e3a227c53f878b0f520104021807b00fa0db40048567146a1a2c35486d30fa21f3c1e985c10eda1e1452685c52cf2292a526c161006a061c4e08a3d0b961ccca3c8750946b28d40eb8a4c949f10d44fb871d14fe1e2c3f6841f12d610d44fb8a23a476285a50fca13134a487450f4a13886a27dc38e8a7f0f161fb420f97c70cb2284a50fc07b00f201dc03e801d113e29fcd3c8a7893ef27b453c8295113e10d453f878b007e010402187330e1e27dc17096fd064e107c54289ad12de1d4435486b50d1229b24fbc43514fe1cac3928a6d2916294a4f9c7330e1e5a5221aca87086a27cc529466d8e4e00fc0219238886b2a1c3818a6d14fe121c03d80790cda0fc403b8a2f03ae10d4154834713ee0f5c50b89f98ace29124fbc03f0082010c87e8f750562452221ac89f090e00fc02081d7086a1cccc6389ed064e0a5439482e0886b293c21a89f68cdf0f5c517466d8e0601e4021807d0cda19bc50f8eb50bc218444fc93c723b2121c53649f98082010c57389f91446121c107910c943f19bc03d807900ee01f400e8703155201e403d83f3154201040219117206a477c8d1848706f6287a550c03f00862ab42c18f8123b6140455091e4955b00fc02190270a063d52554c043155215f42bf90269553010c81a858123bd2a8632391d2942748ec3f6842514252a7e8f38f930a06484254bc62127dd2a5626f860f28a52886024940e8acf0d6c2b349f595e627d45108a3b841e56ba51cc29f2a8a0d8492382530f8a606c92b475f8ebe4ca251bc61d34f127ce01f80430e4e278e272852293bf196c9be49db8b8e1eb43e949d98e1e1fca4b5c6593085257e0cc9978913f227c54748d981ba5fc4c0d489f94fe227c52281d731da28ba300c7ab0d5e4e0221ac4350c01227e46c8a8f0866227c03d807908ae0a7c03b807d118249b41a3989291b34c7c54748d38e2a1c744f9489f8f820d84be3954508ae01e400c807b085e06041f983cb3042051229cc71d2af10c8606e874708b60c8418d870704a63332088c7992801007644f801d0282116c06e81cb03c2007444f80dd249e116c0a081cb0a72022c0208110917f1e545e041118f8e05042f085b90ee21e1493b83f3258d007629c808b113e044446988d9003a63b445f8a9f0c422a5cc71895f096122fe44f845b0a72022c00e80dd09ca22fa46cca9511b2257e36a95da91fb486c2109a5691b300742728ccc91a714e4045889f08b6234c46c4111913e116c29c808b003a044447e80dd09de22fe6668253117d23f6381845b31da03744af8abb15422adc305879511b2576c12986a9063623f4557495f8e0663b44af8b0715aa2364aed86a91606526c57e495f81ba1c0c22d862115a2185c3ca88d92bb6094c354831b159223f619399f691b300740208043199a1bdc36986888223227c22d853901160074c7688d90962044447e874701ba232cbf8832109ba0c9c4af862115822b1439b92b91591257e29a853d15422aa4556860b090e1c5c3cc96510d562aba47ec5390116227c46c801d0962638a088c01d09622bdc575811131c62b52088c7990e2e121c30584df01ba14d429e811115f9236622d88d384a6037445fd81b06360a541a3489f8a7227240454897946e4b0a404d3c7338510161a6879d0c2e1c6c20248078f8e00241ac88968fd3121c918440588466af4202477b8e1e4c22381c79f1ab519be21e86588cdb10fc300465980120d64d0e4601852a1ca4b7e4539b1da013c02a8539032a166c22d89e28b37014c02787070dfa0c9229cc055242e014c02780510e8e065427784e52fe24f6437b8325064e110c22d85390f8e16fc6b094892d5a276c4ef962513b114e64e7862113a90ede26498aa867b063c1b49864863b0c241a242afac320aaeae09732851f1d342629420848706940d382db018908ae0a895fe82ff1f0497e413186f6407a089d533197904463559650812f14f4327406585564bda031c7172d41004600380111c72160c703401180220034003806303360194704406380c60034704800700cb160c73640638f021e0c0908015002200fc03080e10e02198c334816b034248cc300806301d2039c032864909ae17642c68b912ac6305412181111c3e3bc404b8e888223001c24086651b02351459492e100aa044ca724063800e018c3814015800e005470e85831e5501963c087010c02001c24086f30a363c846a281e104ad005600380150afa387a031c03f0cd2199c11540158b02001a008c01501da04c40088eb3000e15f475b401182fe04c4b648111067a0054071800d01c2001c24086630cca305418e8011073655a41db8e271bd239a47398e552922398c1d685991cbe35b41868e532e864a7c0d1401182620054071800700220abc6fd85811bc5004618e817f182a04c4b648111067a0054071800d00c2019403180e1000e0a3c1db8e691caa5244731846f0b32127cbc8890300225ca21dbc16924e20edcc5a97091c050ede93882830eea50cc1a294b1335220b2147c31d02fe305409896c902220cf400a80e3001a))) (q (ReplayFast.packedGroup 6 0x9fc3c3867f0da9264601b80ef108d25ae04180810da5234e00b86cd24c9232e06e874708aa510244fc0170e8e1f0c25786a711962ce4127930b27c204f42df47f3897a13148e847d58f5a171cb3943af92b2233c3d783d7326e0ebc35498ea8eff1504a03861b2632252cd58476d8e260a2c19482b68dbb005c3bf935726491b5e1a583d713b91b265b88b2b088e2cda1e5c0092ccd0d060ce8163022e06bc0a183992d1e028cbe3923f0331036e15080db0159062e4739353127626c42fb86dd0fe501ee1e58991079901e600b80512729010e07480cc808316b42d9802f096100d61d2970a803b1e5430694173119005e1a08017003a280c52280350eda0d241ac8043088a28ba01ac035151e29fc03c807b07e201043b087ab008629cc221873d242901061e9801712d6107c53f818b00821e4c78f8a788087005c4b5841f0682291400e8a030522062c02087d5080501061a08a45002e010c02094bf14d901064f680410316109436b818b002e00245368a7f0f1629e43f687350652227c4d640418316005c02080430e1657dc46943418d92005a03ec79708466b3201fc329306d006e3cb9aa8802f00d454789c9002e2a1cc0e801b14f21d0c50b870f007e00745068a3f1382294201fca170f2e1f5c00e8041008601ec03e931108b2674c55e876b0f4e1ef45598acd0da62bc45068a3f0aca1a2c32e834b04762624573896125c9006e0c5801d140629e44fa801b064e1d0c194870f142e1e4401f804113da0b741a0841f0e4a1fb453689ab0d6a2564c9b96a3145d27d64e48a79142e607400b801d150e280c5228a2f13cf1c3c4e0c4453055257e21982dc803729e40c5895f142e007453f8a030e1e110c3cb801d003601ec39a982b148a114c12a8a2f07ae1ebcc3e966314e61aa4c80495f942e0074020804300f601f451297370ed61ef4369868b14f2280c5178a7f334e29b2381c79130f919b61bd9094868300fc02093ba8317005c5434077a2b23dcc15a90fa802f005c381801d00ee00fc020807b12d60d1416e807b00fa1b5400e8a0314da285c4f68a7f14f21ad41a04017887a005a00cc6f11035005e4f389f5086e27040c5801d00f201dc00c80170e7a607406f81e912be062c03b807d0cda13bc2ae853693eb2704381801d003601ec03e825513ce1b54c8045f5852217d24f3c41f0e0610fc53f8a6d052600745018a6d142e27b48d78a7893bb1e6ca8d41318262463c1be90128683007403b804100f60aa4194820f068243e24e0c035151d062e01a818b104a2a3a0c5c01d14061c0c53695d3142e007453193a50e0627b41078a7f008201ec03e8a790daa0ca435a90f8806b29fc3d489c1137625bc00e807700f60d1401a87030dae1cec0208a7914da1c3435a8751065227b40c598ef25ce285c522841f0ae9270636b873b261a680451789c9088611245228d7514ae237c4d38a5c913f25bc020804331ca1a2c38598568cb314048b24575869a4ab201ac035150d10ee1bd900c8317007403b807b08760d14c77413186ee04c201ac6d7031615d401a842f0cb100d644f8a790e662704194870f007e010c292853d0ea600d44be49c1913e15d44e089ec8aeb062c3ca89f487df108c4fb418b8f2a29e44ee818b0aea4f0c19483ef145515d60c589dd0f2a00744ff857513f5062e4ee889f0f2a0074021818b13fe27ec4f383510f6a111cd3e98471415062e517879514f21ccc01f804108960fbc0c58327083e0b744f649dd913e27044f68a790dae0ca451783ef913e29e43878733007e010c98683ef1375270600e8077007e010403d872b05320d14170489f8dae27742258a2f113e2844529489f913e0d844ee84430cb21db4a4b89c0942329e444f86d713ba185c1b0879508861ccc02080432a6e285c4e489ed03020ca4c1698672b4e29b437c8a6693bb294c508889f14f252dc4d2921d138a4b3c3d98ab31aea277244fc01d140629e444f8a13278228ac3ca944a94271124508ca5314f21ccc3ca8617293a28ba44fca11296e269492c889f14f21c3c32c841f148a27de22489f6942329e43878a49089227dcc15841f0cb228724fcc6150a8247f24fbc291180d26ce21289b2913f291444f8a1693eb007453f8a03148a1ea49e1844913da68044db88e12a4e285c21c86589383107c1e98a7f13da55cc4d589591392628c6ba8a56913f1124a9346d7803a280a364c00927611aee63b896c8cdf18343ca871b282e25b22bdd3290aef4b14d5445758f6a1b5a2b3c7330ea110d63ce87d90f6a0d2c449857b07050fbe4b798970ea50e06a769397246100d641e8a22803b0e0444f843514fe1e2c03c807700f601f401a801d14262c8c4d2921d34f20fbc35495db15dd0fbe44f843514fe01ec03c807700fa00d400e87a91426269490e880f088626ac4ac89ad27460e043c58b230cb627dc15487e70fb264e43e887cf07a615d42be937b0692616c3b689f4806b0e0421a89f70e3a227c53f878b0f520ba401a83ef1382159c5158425346a26b44d593a31162256435d8577147a1ccc35a99332ce61f44ad3816128f115de35d8959051a1ea43ec834d041e4f5c1ee86c90c8a640a2b3c3ef070227dc21a8a7f0ace284491d89ad2746486c35a8a3c87df227c53f818713f210d453f889f0f520e0432d87d913ee285c91d842707ae) (q (ReplayFast.packedGroup 6 0x20c4111891b0c02380a48dc6050ac6265c4cf92f3123620fc9f685f10b0a18fc5f084dd090214f458c42238c0a186c5f18b132eae607422c8223179d380e314882f0e8618145f58e030c3628745f18b13179e674c111c22317b5380e3148e0317da20c42e486050ac6381c5f09ab912da08dc5f44e078c5220bc3f088310b921814393928f1c0e175c9024e078cca4c0c2578aeb03fa6062701c6650f5e1eb45e78aeb17c5284607987d30f9e28449b546e18dca1b84d324dff87562f3c2238bda9bfb339c1948be09bf7014c0fb8d5a9027204c30e94769bf3204c30e9a0a9bef1874409880f102224eca9c4df586b20e426f8c03902ae03c441d428f84e20a3a3fec2630ff937b607199512b7137a639f98110956037422d832505420a746d78033027664ea49ac4492a9d204e30e89bd2a82204c69288110e76203c3d9893517de31b49238cf890271cdc4094de7b1621a0c5054a1db03a234c5a498ed0f820e6c39e88c1339e5a8c2218de90fce379c5a289cb16262cc44e38291169a2d2c3c587ad0e1e60ac1a18a1d150a2f5c50f9591167d287639a89ad135625bcc8489590e9e0cac19687d10f9e130c4c0c1612e550d0e598870f30562c6c3c586a90d6a1a8c5a3823113862c2c50e898106862a126f3c8c1290e1cf4ce78d371bce37b45a04def89be2f5c307968c9bdb46c42578afb0ad609441e185b7180e37ae323948e9bcf1994c768de69bd31cf4ce78d7b290d379e5758cf09af7390c5a248d391a635ec39e99cf0cca63b430d862915d62d026bdc8d3303a2d226b9c3d30725234e30e88d31a512c66393851a91a7234c30e861b1631302e922976697fb027c0624b198c520f9c1748cfd15d71f1439f9969236212bca99825104f62bac57d877d193613c4a47853b09b203f405285592bf12beea9991b104f6094425787c50e7e65a46bd85b51cea04fc0b38c07002e14ea575c14115d5234e30e861b15f61f1439f996911a62ff458c91b1095e05041288aeb9672326c2df48d38f8a1cfccb495db242e094c92384ab16c2116c19080dd30362bac29b829511a52bee6058d7315f636fc5bd442d885a0d6ca894de5865262b26f1c7db2b09141e01b803d0a0d377e39b88de91f31e5430688f928d66aa26edc27f07d11e4e38a879316c9375e01b803d0c16137c388946111f13756a18929306d2301a6e9c4432a4d141e2a085068ceb00ec01e879b0ce923e62b188f891930e0c46482ba8f274e5c01d803d0f2619d26e8c3a91f99373eb81837d113a21bc5174dc784c60ea41bc9608802f005c8004dc5802e5f5a6e1c01724a5370600b98129903005c6404413802e104a6bdc0171af536fe00b956e9b7b005cc0b4dbb802e4dca6dcc017355936de00b8e2c9b5f005cc954191802e06426c0c01727c535fe00b94a69aef005ccae4d75802e65626b7c017314135b600b99289acf005cc7c4d5b802e613256cc01715b1356600b927a9aa7005cbed4d51802e5aaa6a7c01726b5352e00b936694df005c5374d39802e499266bc01729e132a600b95509937005c9f04c99802e4f72641c01725d1314e00b9370931f005c4c74c4f802e4d5a625c0172665303600b92f0980f005c9854bf5802e4bb25e9c01725c12f0600b92189777005c9874b9d802e4a2a5c8c01725212e3e00b927e8067005c019408b802e022a32ccb8f0cb245cc27f91668cb3140c32c4b8f9ede3dac27e8f6896d73dec158910896cb1e4c9b04a6db26e29b44ca4b5f8fc2689a5abd25d2e712cb632d879b06962622595cdaf15092c8e00b84d726a9088604485152e8e088424b4b078c52359a512c04d14492c0e3ed8b5693f70eb44fd49f582d227d2115c115045501f61a6807c8a171b7c2854aff8e66599257ec79727891dfe303877e95ef1f94a5748fd851a23f2579c42124452bc63cb92b487cb1c741f247a18e761e82577c78f29e91ba627286e88b131e642c44aeb8e8e353a573c7172c512b8e38b8c4e95af1e2cb3e4a79884229e256ac7173181291630f8a44945f053c5174ad1821e5c32566c4b52f11036e27880da808313340204a3981f62f4a227c44f14712af622c8abc88ff15a423f4ac98012531a562c0092c4d2b0e0049646872300241c8439780120e5a1c9c00907251e9600487a4958306c4b474abb80124c6a55bc60b2ca52ace386985e8ae71eac2b94aaf8f2a69f2556c7db29fd2aa63d8993c95431f6c95f4a8faf8a4a32543c7c31aed256e3cd895a94ff1e348ca4a798f3656b2539c797302929b63c8964a94cf03c4c8e4a5d8f2254b23a4c7db0e91295e3c6963294a71f8cc1f4a518f5260e2382c7010e09293e6ac8006949b11ccae44a4b84ce5802524c61d2d252916309948c947f005c26d828526e128f6c11863532a128d6137971c945f0434093469b8d364f92515c0092e5d28960798b8e9447053c086859d09365b8250fcb4f143b2cc42128b0a942f20f4470834d2c421b7c20143d195fe4fe21e4c3d10792046cc2e401f803e0692509c4371549007e037801f087e03122ddc76b0ee216ea508c15f02ba1f4a506c63721ad282e2a894090a6a5bfcaf44a0392da59549b149ffa5624b14c3c43bf877e1e1a4fdc2ef04c657ba1cac009072927d6b6e81e8925b24b401049ed802e5dd224dc86312020324007849a93bb05641bd83de9393) (ReplayFast.packedGroup 6 0x3e5e880826d23493e5644c82149f07014c13b808a9eeb3dd4809826d1fe93dd613582731ff93dae8818379220d3d96167833f2c8211043a28277053e115c1924f5d81f2058c9cf4f5baece55f47ad4f59895660627aac0a3037e06627a7c08f30453c060798f009e9705640ab814f207d3d0e7a190068d671b0435c86b31b312d760278b5c9e8f014c0454f45a2ee13048b24f43a29a413c6e8911e9e7b5e748c24f2384fa0a0c1c74f1faf5e461278ccf1901d603cc7b54f199eba03bc8534f179f7e5dc47b94ef79dee3ea40718f5c9e2b191c4184f1381ca4e32788d177171a45ba74ed009200e3d3c7f28f971d0f1404ada400180023a1c7a58f952f3a3fba000cf0f0c52074c444888b111a4ddc4298f11000a000474e80cd1f32398c7cd4f1181963d0c7cd977b1f393c3e0ae81511fb53c3623081ca9e173c248c0863522e53c2631d862f22e93c1e081865481ef013c07b808a9e07570c8564f0181ca3f2a77fcb31088e2d4274cc4d11d313bde07580e51e8d3bc65a686b5168d07960f281e70115062e6368d3119d233046838bef12ee183c0c54eeb8c7645e26ffcdff283d3a660818e989dcf2ff40d24ee393c615726fecdfd17493b3e1948bee9d97281c19489f09d931d04cb44ec78c9606b2762c1e110613b0602a84c901153ade31792009d671f84b0d88172c253abe7ac8c9d20dd3ab6bc5827f072d27ee8178ff11fbe3ffc81280f513f53aa64d094d69d4b039c0768f44825f04340974ea1975a0ca45f44e9faaa6032274ecf9f011e3d5a74dca770d5e2a0a74cd7552f653a5633486f30f0654041ca4b8d809a2e32748cbab06522f9a746c117028d3a2e21e88309d133a1c7f690330c9a40aa743ce870c92192c8184e879fd6191c7f94e85863258ea741c1030ab93a06078822a987b179c5a14c37986e30f273fc4f72ef9220e4cc887710ca220c21181789cf360944338acc9cef0b2cc6b4e7184d609bc87b4e699cd239c41388263225139c6734911b04ce4552734c26504e609bc8914e67a256098c8ab43cf879e0312731c27332ed21f6184827704a90f7e0a783a5006a21f41ef4d81a9ce00ca593c79f0e42621ca064b1586c23602583c563160d0f6e593844b16290ec630e950b082505561ed83b102aa1f4a730c65d0d5e29b272fc6b527a91ff617887fc877f16a41df4a23896e288a72cce591cbe3e3c27e8f829cbf13fc28091e29cb3475c7c4850323f92dae838858320c101de03b8f6516d539563a196829c230a447084e518dc26812727c23b15ad0ece388896f121614141d9874e82d305a408389ec9c9b0a54725c6630e4a1c2236ec7830db926ce14689b298131c746044017809e005a162c2c51c9307e41134e4796822d443108b429c87009c09d80de97eb6094433849c8913012419180c9000220ea185c4bd0912152215ec1f70616014c26a8681219e0af45fa974c9c830434b654e3fac265a4271dc7d7346138de10793d7275e538271ac5c330f2187c92a4e338b8661e430f99309c6318844b64e2d83fe0962068d42701a202242ae4b71b0aa36ea5aec0fb01152d6e5ad8b5d16e133560288053078d325e4a5864298b34c0c0fe9a189887014c13d808a98830edcd128496946b057451a4557851a6b122aac5570aaa022a61cc6f70de2013c02a853a986f30e430e861f186d30e661f8621187130f66218c410c3630f25b4c7990f3a31225aecb5d16c52d86842908f0e9a424a34ec0dd0d392d6e5ad8b690c362d825adc61f0c3a2d6a602c1bb03452f7637c86f12afd2f465e88cd5192e11146024bd197a22f742258c5897a311242238bd09c570224af94e29862e14a4384443180120d6c21897ce9c4f078432848f58f2e108c47a4e258c36151c3a69ab0880f0a4422484069c431aac90d4e198b8229fa2c8c7ad12c62564a9286930b221f3a0c7c369031e105a499c93327e5385e1eb87af0fa5384639a92f69c1f121c9ff94e09c1b1ffc40087732a952dfe3ce834d16fd382e04394c89c1307240e681dd028d381e2bb987893bf0d344ef4de984a637a2623c7990f3a311a701c60d0c2e337a5efc7370e6653e21c4c389044d294e14b97c8942f0a54d7549fb93f65d224cfc10d2e19246e28a848e918b00dc076884a88271ea430e880a87ff108c50b4223844619ac1ff8bf3104a3b5c4cf8be487ff104c5f287330f521f6411186b50e1a1e3432d8aff0ac62f8c4628be109be62bc9b19a1102de2554221889325ee0d241ff8289083a2f6a462c7a90cd662c42a88de709021a0c53f85350b82662c0da85b688271ea4111923f17c6171453f9ab9090262c45f042238d6a2f9c209891b04462f94529882f118a2f7a529ca5317c660c45efcbdf17c1294e30d8be516262af4c0e8bdb03ae2f3a48dc41317ce20c448d93f725fa2f8c3bb861b247a2f9248dcbf30c3a187ca5d441397ce1ad4335841310621e8c5f985c928e9104e5f386b50f1a281c9e38bdf044651d45f08be517e61c9c272983126be1d0c52985ff32be2f8c2218289082605bc20f854717b652b4203422397ce1ad433593c71236380c5f982230f45380e30e94749633153c9f8499f8e8605fca4393f710422f3c5f58be317da1cc42b287ad0fb62fa435a878d0cb61e8c589845917b60d445e189890b262584349491b97da18a43c785c9105e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe2a109ce0303d70e2c698405ba0c2030c2eb87f309b6177404295310cd6451c4609061058e1f8416d873d0e12059c0a68d370d1e5e0416a82cf0c96191c3148433314e52f43b8877302420abc02d830b1951016e7fb82a9100a07142978c0703d620540e982131112016c03588fb18b612742378a3504d209ac8a44a35a1e628d487e4c5b98b609a4135914a98b7442c7fc8583221d205607980f1200d084e0e988891116223c47b88990426316c51288150092411a62dd113209240fc8884815944a5e8488542af89b617740b380852a621f848a3873d0e12629ca5e87710ee60484c5e866b029a230469b97810c96191c2e082af180e0c2ec7a9036855f34dc31482a9100a07142978c0703d6316c75982af1e062054744846f061613f473890b69d1342941349096855f41ec84d90b5055e3a22781c54301ea19b460c4eb39fd241e485982af2131316e0268049208120568628ff7109621144a28899204e084c84e85831fc51fce83080c320c20b6c16382d5059e175c412864b0c8e18a420f87e108724594cdf87a50fe620543de87c10e1241d489486591d66021c0b384ed09623f6462d4eb39fee17740ec80890966316c0a3802d04b2459c7f58eb32cee3f6c0ab900e9d670134025913498b73fdc7f947f3a2ca66fc7fb88250f4a50fc32586470c521f84b9b88191d661c248b58087029a05b432c8f030fe6233429781c5167e2d1c7788c5b1af51fce314880520ea3fac0e98889111e23dc276902509621fcc512889123a213f48f64f038c96191c402916f119a14bcca081c51e0545be83a9166a2d73fdc32586470c5217740ec945b09665b6c83a86591fe73c3c8b38feb03a622347f98848a2cf3f7c815858321994596323868908eb134cbbe848f08ea645a8aac08300fe17728a9ce691f3621228a3c4db0da644c604285dca0c3175c32581a49e0741847818faaa1df43bc893512982da6274bc55127abba551c2ee50f58ada4322840c1671d19401e803914d21ea0abc84050ef860e0c34c8090548d330b449db46598cb21a64877826d22a940ae81590d4a1d3199c3808feca1b31c94b5650d1850a2d7281bd40b08c50b5e16b82c303ee32a2817c4e530893e7e13b8e2c9e071d347814f87828a673c0a34f5781d63e1a743cf57206e3e7c743902e9ec31bdca6c4911a1d23d8486c90e512224342891c6f134850cde3c88989066d3d2e22c81ca9e1f3c3c7a5507d8586530a759c1671d653eae83e90d921ca3eacae190e8a23f23043a298ed3505446688c8bb2a2371c343c6962f2ce5088e1118be8a2332e5488bc1d717453b3e7678bb2a1e3109c5d250058e8a0c7a7fed0f1228e0dec8024f6b82623dac7fe4c2d986630b43048c2ea22b317c2a08c64a20f4e3caca42d985b25e9a882c6f732cd40a68148329176540a61948b95175e40a45d15103998234946368bef088a234283fd15320fe3edcae19150a20300e487fc15726693f6e0ab815d1fb540660b3981d1d19403e83a902e86ef0ddc807901906f6441286bd19f222a0dec8174ffb86f646726d1d9ad030258da336cfe50cda428a1bbd00f06f20ddc7fd4d9b9b4663346cd508d8f2e2a12807d0ff201e0df48c6504380524232488d0430a022442867c4db265d3fc6a0684db203d07ee3f088170cc61e1c0fd8ff508820b0c16b96ad1a6e32a27a8c039007a00dc7a84fe7af0a572c7f84f5f830205f4220821b00652d5e3238b569e333c647af4fd98d621fcc8f484b523a93d2e7a58fd902a63f9a83ad0752e0a3472865c0fb16ba0ce406f802b014e3fb625899169ed3301c29949118b3a244232cc6991fd9152642b89150cb202dc2a484bd1ed13c660788f189ebf3c6407a80ed1ebd3d3601c803b006e3d32785cf0b1d223a8483a9094a19300acc6f5095a12a47fc31791faa14f2c4c1948b0a9bfb181c6fe4f0b8a4a19647858ce0a12b18d431d920ca0bb135c77150558a6a13348094b7997c233ac62f8cb313ce30620c5ccf91a0e15940c54b779b222ddc1948ba517661dfc5d34b7797c62f843bf8bee96e72de45bb86af16e51fce25b87f28d631adc35f86b11b313e5e7cb826b04e64462826d04d232641741d49130a09b425482a83a3209942561d283ad224d423e1d2822aa1172d548458b6296f31ad45bc508d805a0662845c60f16dd41de303861516cd2f4e0908bd2a0eb1ad4b6a5063b1da6074b805061a96a435461e907aa09f03cc02481512f425e5a825cb4716162c6c5a7982d1625409684691ff204a47ea81fc6250c4e179c2ce908aa05742ac3a690e4a04f432c8649077204b179c3124f9980923e627d4c1ff00653c0e83a8fa91e0642aa80fc6d30d960a04cdb50138e8614dc29a84ed0961404607984c52ced400e07981d3111a223c4248a250fe53e6e0248f9a9fd703c407991769fbf3f7c7f5441180aa14d21b5c4111ab60dac22f8198866703c41994f0f82ae3c3a800c151349207427ffc82508823fd63f08817081a1e1a34cc27104d209bc34c91029fdf023c951955511160ca4b5e4f459fde3d127f6c6991fd93fce026804920c53fc633487868d33097c34c8e689fdf12f4262916a9fdb09ac13990f89fbf3f943a68ff09fb7400c3a6901288bb11741e34fa3831200ca609c69118253e768cb826d21f93e6e026804b20953e6602580471f45) (q (ReplayFast.packedGroup 6 0x3d9cbb88fb68397184c3028d0882fb45541af87430002072c0be81bf08ba633c2eb417d8002072c1af81bf030606040be854906ee06b42208f1500121d0c29a853720aa015423e8d5324f1072e1af81810a9260743a180011182208c41891470fe64554894876b0ef2191c1a381cb08ba067ca049561072608bc1b5847883971d0c2a488310c8e0ddcc0e835f2102072c06e88c1030606040b787e10b8206b4288841f03150d7e1af83fd8c8e175a1afc00120c21d0c33f959309ca14cc0f1800120c20ddc0d3841f0e8619fcac984e519a214cc06e80d9009e1524c0e85c1038e205c22c844100121fcc894835f0cee0e54a2f867b0d02146a1afcf0f00120db40e38459102e1d0c2728533067e13dcc0e87e10f0a0d741af8d4f09d609546db847309561c2c94b907507fa460c34290ae87fb3b3c9f38ea107fa59cc3c6943b0fd91a2674893e70c123642342cf431e123d14448467f86ee641c0e246778fc20e5449e93e48a9320942eb45118a4a57ec27284d3151e11cc29944eb838a013c06c81fb0f0e5fa438443778c96175a1b5c36b06ed11e660b8c0f03ae309a23ac7230d0e6534162851087170024220418b83160d4c1c58e031aad11be0e281a7034a1f840628bfd005600a401386771ab615c43c38fff1fea0d6409542d1969a0b443578b4885af402416b905088bb02740624405a6d20b821b5c44106d61d347b540ad89d602b21b5d1071ff90d0e9378e2d07290b8637987010a3502ae20a818f1b01000605580c300010b4623a8b4c83f71e0c3c08bd28263353c1c940018bae192c5ab87f30616455405580010e860b4409884db228e54c46dd86d10f7a23043928167034e0dac0fd96e735a25d0a0fdc7430a6e14d4aec97312582117498f81fa85a305b489481d920c614d2098c5d7104a192c5ab830b22aa000416887a50686205c87781310cca640417083192e86069a170c7430fc20b84ae681a682630b442eb882516ae02ac00085c120ea4154157906307fa084c1028131071e3064610948b18510d0e16885d7104a192c00085c111825cdc9af90750ef21e9c15783930426069c098816f08090b463a185d7104a192c5ab87f3061602ac00087e10cc61c941688443102e069c237945d32025ee4344821b05b237ec60395d7030a0d0cc76812a86872d341a1847596822d3ca4d8b4286872d345a78343162511be2eb864b000202ac8aa8743034e0b445ab905520c65d0c0df931f02550dae04e87e10cfe0b6410d82252b9a320c1b54405983230a46638c1c86d70dac3c343fd8f5a1ebc3d58c868667205472542d18fc2208c3b582d10cad0b8629b90550dee57646039901292a4a9a16bd1511ba2448215fc2bf1daa3382168d9bf102a56f215fc6110c2e3452157cd3119d22cd468e4213a236347c679889719c502ae0008ec70bad016e183834480030004332914700021994003866320ea388c2c18f368003016c0cf85d700021cacc70400180b600048a387bd1182103c055912731da07eecd4812b96620ff45a640ab8bae016c000914711821fcca9884db081e4554392873d0f7a0c2c32387e1015643d4095910505c20a540528536825719fc83e821b14de1c12055c8251182103c055873d02fa060c0df812b220a14da095d4bf0fc219fc83e847d03f502ae460873d0f7a5df424786a70062575c87a40018002449c0559901060e2302055c5d700b610cc3f9843925660004164912731da420416887e1057e1d143848815025643d4cab864b1e1e191c31482a920ea642c7ec8911224e14d41848f9b015504ae325912701ba3c32055c0ab01e63d5a055cf4d2cee074c7ba8f971116214c0558eaf20cd02ae0e9888b10d6222443a810d025628bc2c183d51f3900062eb843300b645543238001015643d4109873d32022304bcc853684271d0c6688fec8157016c80c805b030605f400082af0866175c3f986470fc21d0c83e846f015611d446040ab8c8e192c78c8743339e44a413487f30c520aa46688537322e3d549408e690156413486b9331233d02ae7348f191e1e074c4458853111221d444785491d5e27ec086904f0256465c1d291c6800310e418591550dee1c1c00096db19ad000602d85d7087210cc32586471e320abc7a8910504265cfc185816f0fc209a405588cd32022304297844305ae042c00083331d0d00063258f0f0c8e0004174963b07363c6431481d30666222474e88750e9a04ac7ee40018c96191c78c8001066718a454c8b31167e10146bd40ab8bae191c3258f19055e016c21c84331ea24414109973f0fe60aa42778f1904d23c3c05587070dee3d4431487e10332047401697850ed65cdc23c926f08c639a417490050a623e6c0e99003111e0ccc7884479b1da4a0a134cfdf2056160c86690a50e9a431a109c6fd0fe60c2c3258647339e420489482130f7a6404cd4963a842718a4787882503061bf4ce7821303a622340be847d0e0e1bdc3f0926f04d21e947f38817039614c47ec915284d31bf4ce7926f0c52074c446818301561bdc0b78825083e1a147af876b08f266a413491528427084c815481589a6629a3f9c089226111bece788250c8e1f8423787250f4a41d43de88c12622573423acf550a6d11be1708689142e640483a430b80ea01c42ee42af8bae191c23a426996f2062c34a86bf112e) (ReplayFast.packedGroup 6 0xcee19d833901150e468c0900b0b0645a21aec1070342417212ed63b04ba0d741c845df99c61aac672440f80724aa2199c0552b3212ac7d443178e1a1c4c5d642d196622c2c58d93d5168d0b3607e943c80331ffc400876b0031090e26d96ad0d9508e68c2867721cd062eaf58ea8800300040b39807190504865f2860f17e100060908001102a000497e8777247a1dac0c582d10202048411c9487059a19549838243013a067c22e8e772a6a5814725424385a200040908239059a090c32a42cd8bbe0b32168c121000220540c5823902420c5c26b800125fa1ddc91e87750ed61d0cbad8a9f290e1f84121819f08ba1ffc19992d105a25c04714932b0e4a43d4b5d43338ed60004a4390d9228e392a168d2fd0ed61ffc3bb923d0e86521c3f0853b2fe2576486782d11c95090e00092fd0eea1d0cbad818b02422a7c11c87e10666026c1218e288667000497e87790242069c2ef862909ae1f043b587432eb6062c54f8239290e4984062824328620b5423191470d0e0ba45b98b66862f000497e8777247a521c32a90552bea564c2a48a63061504860908239031603fcce3816b03b2282a090c18b000205ac0d0812125fa05fc3bc8dfd07d5048611c818b01fe671c324800102420b36a4383332eb504860b581d90472062c0d0800125fa1de43bb80ff03360484ce38649290e4154ac9975b081e0c6418b874327b214cc8a384ed180e2d8433f8a53021e125423e913920ea47148d58dc720e508e616682390002205210dc21b0d1929be32a86891b163a42166c2cd0336062a278c0e901ea3efa166c00109e2521c6dd81cc847338b4000818b0fc22a7c11c809b2b264bf4bad87430bae1dd40df86550486069c2948a6e847300040c58e2d153e521c0e2845d0306298c2eb9147059a021c97e82390ed6436483a865924212a7e783925c89e306e4bad418b953e13c4000948703165d64a678cd70a4a4b44a0444f189e22a7e000818b102b50742eb44f1aeb2062c6c08524881f1d0cbac905501f2037c01584f1321d0cce82a830d067e5774aa390ca85a30ccc32b418b902a062c000948725fa5d6c3bb8443247a451c0d681a5081e43d4c7d82d1087e574ca269075153e19ea725cb7304ae4842714ce290149177e26b85de9907000440a86550bad205600094872eb2451c40a912721de500a40ac16b0bba134c0009487228e5d643fec5490cfe1ac6641847d0b061d348f3425b81da03bc8bc418b9c5a06b400094872bd661ac3f9825b228e449cbc58e2d0bae18a432a9807029a059c0d2975b037e285c11c8f51031651347cc8e690ffa074cb3b88890d6241cc7eb914523560ea4191418b8002521caf58e2d034a61ac0c1818102de107c2e0818a84732054bbe82389c5b07842eb4dfd872650e41cb4dbbaeb206e482a4d8189a60784af24d7b8e1e4b6c5424a17942e3bda66bc6492bd1334626f801c8cef19dc8384c8782ae057480a4c83a06247f42c191d698b7135c292467ba0ea19ea5e9c0e501d63d2223dc47b0ae11ff68588fad17a641143fe90a097a742e482283a921412d9e7eb909321da4de483944e78a4a1c9ca26852109ce124a05ec0bd03f62d5a5acc1fd04a928d65898b31169e29cc58d466d8cda28d25abc72b14df0b1c3844a35a07a428c84f8dd11fc9285e0788ea4927b24f40d349fb8e560b8a4f7d07320a61d34834493d834a030c220491181ce1ff2411c2cb32ad1e96132912c8e0b2eac2138c1e8dab5dc47c746d19ee63e4c3a68f888d0b18ecb3b467f8cfe40322efce0b0bbd19fe81d874d206119ee60c8ce319664f545d2467782a23e3c7f78fd28cb3380c675860b1a1115666a28549a3fa46143a6921088fb4614237d00d0b0645b21fed7711f7d0e2e26b855c870f0afc8fe43779f123fbc7e5436ba2223fec8164343811e3a7a185d08b20ee2d643048b52855f3a446fe8d9084272cfc2a08b4482fb49f48584029870e51b2000c3fd22aa1524014817d0e8600043f0883106161fcc3258347042643d415780a3287a63b48948343102e0c6418b837719320e2c1b5437789ca5024668990b2f621564947436b855e028ca1e90f50fc232642208d4f072a0dac6ad8d6d043a1cb21b5c7431eaa1c1408f8cd106d50d0ec7690f50e8623049af990b033214cc016870704b2624a157c7430fc223fc29b93cf20aa1bdc38087bd19320e2cc6e4213800245540be80290fe60d1c2a488310c9618a4b9f87430fc21704b5191291e1e0ddca1e951708ae4c7c14f9893223e1dac3d387bd0686451c12c819f0062144478c8f4d321663ec34582690cb241d47ec82af2cee27bc1094377800245540be80290a9220c4325905511821ef4a8b840f287a4f3c64c436b8fc21e1c93c90e8805300a4323847c814f184c3028b66805345540be87430052059c7c394d731da390cc8340298052175c0be87430fc2029cc67851120c604aa053c0010bae192cc88800122aa175c3258676805300048aa85d70fe60c2c325817d0e861f84991802909b6451c36883770daa1ef405398cf2e021442053d9110e8611ba014c029279e19da014d3230e865a8c1b580df102e00ac01480a704aa3344bd885328cef1d0c3f085370dee1c04773447d8a9220c21b5c8230eea1f84991836b342d0dde99187430fc22304d0b905512d60dae37c80a486bf))) (q (ReplayFast.packedGroup 6 0x1b34aa396e9059e579c6f097711c0919fe38792db13b11526399873116f5015e25b805688eb12dc5fa43d9812a28f21dfd3751c810b5e31a81d28427301cc8f417d89ca645a05ec30b1b162d52014c21302ce0b5c05e802929a2603c2a4817d19060e1e3178eb485af084c162c1672de5084e1df82d7058a02f40148213070d0efe16b82c5017a51341df80bd0cfe5134cdf86b10a910b5e01494d1017a0f6423a82c500521634c0799c502da21940cf9243014e0b5a432c7232ba911d6a2699c487b30b1401480bd07b2152423a819f2486029a23ac0bd13de05f478c867f0b1a37f21ecc17d0a92513475a863b1de2480a162c0292c5a0b141c5d75107150b161ec80bd0052163491f80a721ce40e48c282c501e2371a1ecc4d7017a00a421b944d0e4e0efcba894d1247e54cc1ec819f2192124c77143d9834a5ad45b992112076160c8f343bf8d9654c413d9302858b40e44cc9070817b20bcbab82c51d1620c421f84370052110c332866301790b1691f802929a239a44178e8b058a206416188310fee00a41df87e1087e5d443df843731ba06945fe809f08ea136cc07808500e20f643694475887e5d44014843731ba06945fe847510c90efe3df87e102ce0efa432c865267111d6a2294db08e90b1601484d71d1620bc3f087bf0bc25d44042816b1c165d5c3a184e508860b0c4188437087e1fdcc6e8e290e1206946a382c52d6a12bcadd868b01790efeb0983bf02852a1e07281d294eb1e2cad34a3d81e628f2537c73316550f263c283c889d7055c2754a6795f62a1a529c0ef19390976a6a825c831750140c5405b84ee016a4eec7131bc9246e13589dc825f053c09744ed89da395242ec4d11235202613097fa871309fc1c4476782c64c9a23fc4ed08fd1b4639a990884971d9c1254689885e35fa336c79f14e9087e112821e8ab31e345e1450f8f1e2022147c0f5051d13ae075885c88df1cc46b144058fc635b21c8c7c31b710dae3838d58814f029c5b7860d16c50b4629a82690a6e01546a940bd96e60b42014c0bd005205b4c0785e1286e022426b84d306da5e2c33f839b02823f345b540bd805220c421e943680530dac0d0846f017a00a42c6839105af439c81c90910a920b5c643810f301e07440b3888934a641c21c8c0bd080a00a4237839106d648946dd80dd14de42c47758eb488df0e4405e840506d600a491284d72d6a3a0c9fb80dd08dd0e461b581a1072111be061846f241e38b48c2446f8d1211ba202c36b034202f4a26836b072207e439387fb0ed61dc420284e50a36134c341969a880b135c295969a872300a436881c4817b20c405e87f50fee1f7c1b581a1005220bc3df99a9072207e420284e5322e5a2c3a18b570b5a169c2754391905e2014014836b034202f43fa81c5026e16b4c0785e1119a134c7f890751f56425475a42d781e203cc8b941f9887e564a05ec36b0342135cd55836b005248940e280dd0136135c296804f1d06143cb5a87f50fee1f7c20f80bd03f65cec21b82a703f2294c3469303105e3ad4831839105ae3b3c814822285af454480490f706f60b5a1c8c3910c0a36421c8c3910c5e19b2254c5350b5a07121b5c029244a0dac5338511095203740d2816b0bc2603c26985490ab2298c157847c8953299c0148535034a1334bf2436b9cd212a4533816b03725b8c29a434386d60d0a533c4a9142f05acb794865b1661a0c2b485be8ffb5224bbe85be895300a40d24343a05a219483240b789a65ee2014c19f030602dc01481bb01a612a4a2683430ff912a605b80d3036200a40df81bb0b1a285c6a2838b21ce469c83891cf1e3212a250bc0b7036200a40df80dd037606042c699df142e3ad481781cb21ce40e48388a671bf9285e220836d1ce21a24716920e8ffb2d84ce287fc8dab1e2c54243779a8a08e205bc183033e5d4405b816b0bc201d40448dbc816f1b4401480b7289a6714ba8837706861522368c1370b5a5f742f04377805202dc787944d338a5d4436883770687513426b855d27e21c9c3b587711dc61a0c2df40b7833a00a405b42399f1e40e47e98c0b20e102de50b8239037a16b405b8d4521ce3f4c7c78c87068502de50b84f709ca360478b86d5032a321c34482a9016d08e650b8b6709ee351411c4b679b021b545b3862f1a93352468a4c0b9816266205bc1d11cee222c42980b71e920bd47bf4e7783a25634444826f26ee3de4adc8fc0874b458c82983a522ad39c68298865201900a601481bf1cd35d5c41744a9874a4002014c19d005109a629a82f3276900a673482c3005214d426684a9095e067c28898fb105e20c480f8ff108c210fc78582689cd300a4547d3910a690b0e3fa88308053135c2f09751105e20c40428e0b0fea1fdc6a384a90b4e56ec014819f1dc500a63a187e1151e5f14bd48b5f058600a2725c0032d9538b674894d30c3a36426fec9991b8f21d4444901a8a235754af486f50a211b468ab90b102ba285c7b98fbf231242c4317885c86ef285c93e86d106ee1d3428097711fad36ee53180c31a8936067d697711ec5335e31d931299074804af1918896cf3f54bb88f908dab1b547e94b61a89a134c27399be953f645433946ab8d5647e47c684ff23bd294e18a9294902b4b3c96c85668d571aac7c084fd1f091aae280850323a519de7f096f91ea5) (q (ReplayFast.packedGroup 6 0xaea64bc07300e20fcc66a4769a5c6325a28dc4490a361da2381c70317c9064669b981d0e861f84277870905360a5c5e08f5903213b9e30d8ea89c2f1e4470b457b8f521e2c2bd4ee3a53a26e276acd911a093b2622889a6953f1c3454f45f98aca17e2763cce734f233a2757ceaf17c13aded3c8d0734ee69e467c4eb3a0fe4532381cea9183a34146318d070e06340a757cced0896317a6fec6af1bf90ae605782b88e73197439c8de29d53307463183d71a0d39263d98e489d4b05bc6f74ea18aaa3da2288c7c5330a566425585109d3f1e2cd544e498f6a392274ec6a913b93a3e3998e6e8d2b1a5467c4e8b98c6075c6834e8984462fb2743c32917c5088e1118bee85731c4c194828b057139de35a911a86bb19741ae44f58b8a6ae210ec6fd0e0e116c10e987108b6614427a4e71a892651a10ec45b043a13d2406c29108922032737c7b30c425062734c05b050a64026cfcd9b1b3d39560c88bc09ca3075c62f4c41b16e3102726c78b0f9d39263d48c8a9bd31f146f448d98f561a4e39886af32b61a4c118849911b137a67648de89c83111c6314e3b855a319a10ec21d30a10cde1a683369c6b1d0412786a6875f0d2c1d74dfdb47a62544ee4591b28e0e7c2c84de5b12a1d3a487c0e9121e55f26ddc6b5243513d627a84f30b3600ca6dcc443134d101e2249a73080d362e3cb8e3a9b130a7c9444d878f760d449bd4d819d22344205ec449017a266a4ecd3531362276262dccb91a2e11245f3463998b618ac31c4d7f84ca09bc8924d7b97a6038c7d64293a0ea346c1498d2a9adb09fc1134d6396162d3c2138b1a9ab3393414a9602973b2e74bd84d5381365c041268032815b0a8405646398c7246026a5c533300614d26a1c35907253506a2699d09a7f2c6c5a7842316611b9e2c984b90ba108ce11986e699471ad455d4c9d8f2a6a1a10dc725043508ce119857d0afe405a41dc497092a0224b9244898b0640ca001c323091220ec43080032af5166690390710b3247ba643c0f3045518e68be86392159320eb588e493035316e8c0917b0c6642aa0e8c15103a130563a38e4c8107020c9144c0d8012591222ec10308b9302e2e485c317f12f66384809f17b1091614e824497eb1be418f45f98e6649442fc4b638cb61f741a698c3246128365068b629787187c9a04bbd832e30325bdcbad090e2e925bcc72916ad277e3ee89de96d7170c2e48cf896cf15043088e3496572cac5b34b57905e2002547ca8f16ad1006200937a96cf46f485f863d23712d8e5b38b630c6618d48f94b67a1ba438c31890d4941b2d9c5064b2b965618e431d91b696c747e431e9204941b2d8c50690de96cf18ac317862d21a52d8e31c863b23e92d5e87392070c66483a547ca8f16ad2d8660e842717512d5e875863924112cae85e863721752a3e315862f21c128f668a8cb90846307a168c7bf00121d0c16849ef8d7a34aa363c6c718c9263e6958c6b07ae30924bad41f196e318c0c38d0684d35924134493d8c0a18446a14935800e120406184f890331874302881890cb116c1e348198ac639423c1c103079d1dd68f892130d22450a122c245063d1ac62698c5a8cff001c26084b51e3519de3e399f28bbf346c2438ce68b4f18143088d408a374d4cbe64411809e1042288c251006512a62b19392881b137c4ba43e7888e31aa1cad63f17510dde99f8ce486bb1f643d89443267d0d0e69f84871b0d0c36971894a858b158c52487b518d50b0e65f844917d902f691a8934805302f401482c5017a1c0437982c3000e120428d9a330cc619944168f27068653ea161c029017a0b0c162d4b110c90b0e014810909ae02f43ba87810586328c6a595f1000e120494f87830de63b8c1ae819f2cba0e54c10893c8587107c01480bd253e20bc26b95f1247e305429e80070902198c332876f064e4fdc9f883e70e663d0474797151b3635ec33f878b0c12362211cce6f0ff502f605e8029087e219208ed7ab2b7e56e205ec0bd2eae20b40148239147a0b143588eb4817b08e41628029017a20b440c811d27420c34ba0411d858a08e405e882d0f7e1f8440c82c3005228f41bb88ff0a6e09a47b2840d023a069205ec029147a107c2c693f716561d1c18688ff0a6e14d45de84dd0b5a35143588fd320e2439c05e8b6316de567c388801c86ef002441688190fc20b421a1d7150a82177a11cc029047203744f74239858a14d42d68239151e06740e642398472067c0c182c50a6a16b42c6851110620dda11cc2c50952068401482c50952041429a80551b7a09f47a685ad099a05ac7c18f9904be263c91285ab0b4e1634288977d1a8a0d0c11c82c3105a20647fa88050fc266ecc0e82d108820aa45bc85410a7e150c33b86270d5519de4a1894510f2212442b86771332056482b4b2b867e10cc2344a3d82d625ca4f7d5472bba1782432c6cd2ea24d0c2f046b19b161ac475b90da8d6318b431d90ea863b1c3c96e89d8858b00a426b95f109ca0b1418e85e08a930c0c1878708863b1b34d659546858b00a426b95f1247e0b143589757021214f4432852b063a107c2a4431d8f864c0cb57831c90cb48fcbab84e50052107c43285498a920c9c053867f169d2196257873f0a750b1601484d70d620b1443280dd2a8e1782432da1303991ac601484d72be213dc41896f3010a) (ReplayFast.packedGroup 6 0x2304bab84b09a7b1544bbe4c0d81d2126a5fec78b2d0d2f0665b8425175112862508cc495ab33b456a8d2096db0024b7a4b6386a634925afc18132dd093e1a88aae842715ac1278212967b390465b4b2f9d1632da381c7031d1666d465b4b2997b62f3c0eb8bee95f311245f24af796fa33da54aca9519692bd606e816f08860722052c4af291e4dbc29a86f700fe0292572c73f291e59e42578b6d0ad6301a56ec96d127626f46424ac38e665ed2089c6a90d5e044a527ca4f19652a769679a0117d9293e7288ce8944367f44bd4003800666ba2d5c0030b550b1e00182c68323000c0c849c98006612a4d9c00318190b6600182d88a93000c2a4478380061e0a4abc0032ec924d60018e288d33000c34c492d800658521e7c003079d244e0018e3e857b000c15e480d80062ff2403c0031ba91e1e0018af68f03000c4e4476f80062d7a3adc003100d1d5600193008e13000cbf147018006678a37dc0032bcd027e001809e8de7000cbdb4531800614c2371c0032e750e36001838c8dc3000cb0946b38006585a344c0031585029600180a48cff000c384467780061e1a338c23b2265172e35486b5055a32ea1cfc9590e1e1e5439898d115ae355cca386af2a4a098c02585cb0e9e0e7c07a89808cd34b146424667b49e2b5a17ec32905f919963aa9aa88cc72f942258c6289e700ac01884f31781064e20a81928c67355c2c986328c7339c431945918f166aa44d589590fae1cc4357859115ad18ce3d585fb8e6269ea2fcc65d0d5e0cda2d3c04b15ae2be228dce87174d13f659e8447165d13e65a685c5168113060408e68897b18842fc43f18c3e4fd21e4c73b10190d0e39d851a866b170431c4333809e354a170c79b16c5084e208821285bf20946974259815e35ea125c0e3066908b60a0867684531ddc1e441fb8c9258b20fcc75b0495057e004868882ab1ebc0aa404582be24b201eda050dc61b8200ac26f2b1d00463bc8332801b1c744d940078f32383a001c2df1b8600547c2800d000e1204379876f00060b8400888030ce220bc7b385a71d69000e001801502d60034b7940119b86199c7c2400d8006001c0088f85001a0052008c003000e1204170864d0c923cca006c64b0c923c9c69e4003800e120433186650cd207e4006807300a60154b5980031cda52447398adb15ca394c11494b115ea185449a8a9c8007003433186651eee0034b5980511c7a013c700815100a63a9c79b80550cfe0044038804500e6001cbb98ddd15ba000c1cd83a907e23b62006c03d000e12045948935097a0b8426b84f9001a07e4379876f045a53742f086a902da059c74a81fb1b8a067c40195971c2908b600394dd277a160c711403d801a07e401e83431d6900f600684bd03f2001c24086630cd2175ca6e93bd1ce600f479284d70bc248fc0b68d4529623a5411696b72da500f631d8eb4801b39b400684bd03f2175cba894dd0b1a3ad401e808b09ae3dfa01ec007277a3cdc260803d0cca19a40a6816d02ce387c7698e39021a09cc510839b0752096475144bd9c3a12f21a1c611000e198c332860509fa370c1a144fd9b8624f225ec1f91d6a39b479586331e690b7e37d80550e02013c29d41f9897a19c40fc8647002907e625e86290bf607e416f800709020b8448984fd0b06386a16fc6650cc61b2c37d87011ce614cc16f895683f3001c24082e10cca198c3b786cb0de6200c7908f37122613fc0fc8dd88bf7001c33286630d963e042fd857d1e5d17ee003848105c2244c2be8d9e897b293c00a84bd000e120437996390c8e1c043c085fb0d6534f648994fa949f005425e86471e75255e00384812dde3c9471e84fd329d0d0e1a186ad1a791ace52794fa897b1c043c085fb097a199e003848105c2196225ec0150c5219943338e6d1e42003475d8f3712ae642c16f858d1c7205440e98151000e12f400686630cca223c72589150d6615326cfc4fd1e39293e33186651b3e293c30b860d1a793e1633286630d963cdc331866505253e060038f2b0b02387a799c0071e663cea29cc4250a713c9e27e8f269c2b001c2c18e149e6715f47994e1d9c3a001a179d563035907e60fc82f29d973b2c53d4e1d8afa160c70e4f7f9e6a3c8431a8e6c87130b541c44bd980ea01bc2ae42d985b22f627bbca7115061ab453b4e67a78e2d326bfcd7f1ccd3dd68538b4a9ed72c6c5a683d71649322e2e18c8a9b0b34aca9f8d849ed309ec5ac4f6780520002783c7c70799064e055819300650b6e16d8f069ecb1ea4b2b87d29ebf099c5c64f598e4e63827abcd2b0af232aa7aacf17283d3d4e28a977c9e1734c461483d718dd332e7a68f0b199539e68bc91711f7e45b473c90848f4b09cc3d24c4fabf61484627841c9e23344c7888c1e9e2f1ea43da8c6c85b70bbc78b42c7858e0b6c3844f519d9e34aa7a6c76b0ee216e234bcbdf260a1ec434b4f45979e3ddc5f74b3598de317c59a8c668b5716ac9da4e4b8092222444688751c9621227a1c63121513c663e38f189e83603402d820295d719945754f1b85324b9c10195dd2a8e3e0a78cc1412ad64b1a78bc2f51f653c26a588f089e2b0a5c64d4f1187ae3192787ccc107ae3152785d4dd19013c2614c872922463d843844f07a23a3ee2781c16d0bb13bde26597e08b1f163ccbd4eeb90625d6a66ac20f0e32)))) (q (q (ReplayFast.packedGroup 6 0x95e071803727565eba0ccc6631a1505e60bc819922fe056c806419982f206640f082e683ab046c2fe8b428333122c8584179a30a07548298629077e45fc0b38341216205e4842865501463efc0728a871112222c9bb886b033206f48b182571d1a0334bb380c905ee3dcc0059125033e0eec80691592e1a455a12bc1d520a605e48428199037a458c1a090b103020efc8bf91890c52461432a80a31f7e2a1c44488f726ee03942c68141019a0eac313419983aa414c1df917f02f242148c48341216218a48c2865501463efc543888911ee4ddc47d888f01ca045c0b3953b2c1a16348b8849b2ece2b3431184bb1ee645b42f1918b033e145412b85131001028e08b81bb0a520b34051975f2e464d940cc85513392095a0bcc3412162075482991850c5205bc1ec91890bce1f9c7df836b0382458cca080dd058e074c444888111ee05e457c8624858f42c40758f7303aa414c0e0916302de3af4ca085510a5214b420a9359058e45641fc8cb686d70efc8bf81d520a6059c1ec8629068242c48c487e71f7e005c12f91850bce05bc75e852932821544295852d13a2274c5a9917106d6462c25d967701d610547b982c7034d1f9e07295e087b319541a0c1e1077e45fc173c64903aa414c17385ad07b242141a0853487b30efc8bf864922f246240ea905305ce16b48b884b70ba616340b391852f46250c50588f32f4a0f62173c3bf22fe4624324917903aa414c8c28051073242142f3900d021e0b9cb48802d1ab62d0a173c1b51f7e13c404a82e7019119e626c8c428a0715fc8c2446d8b82194a1ecc46d07b1105607580e51ee6564c7df43d9891e45b20ecc15707b107560ea900d230a140c842841522f246240ec91710b3a1866bd188f1133107668c28503210a045420a91790afe45fc8c485e704b63dcc0b5847d0c525df427b81d90b1a266443b893f0c32220c0d091588a0719e48b68415201a46142bf917f09a6140c0d8819b15821d1cbdc84e50a3a282a281c67922da1054281858d2f75140e80691851f7e10548bc899910ee214cbd785028cf340342c191848a07066c7b944158c921ee21dfc6792309075685891890caa10547df85030c5207541df900c8a071674281441582a2461420a888926ee1f9cbb38f728fcf46140a88415111221d4806899908fa16747a9917084b7096c04885012b6602ca3dcd18522fe19e62bf900c8a0714ac8b8448b82ae403221dc287171d10563178a8686d713dc142828722ae0a0487d827b224a10548b685031ee60dac21d8899171510eeac982a903da5864806441589ee022421d84150cd6125a21dc285050e455c75e828121f60204044889d10de125c33c900d06f65ccc517908520a6629cbbe848f014606ec87a8d4b0dc60a7c06f4415850a0a1c8ab828121f609ec89281ed04be10ec10a436b8c5e4622187c7550dfa10cc1b58415290a4c741878433053225e413e810906890dae1b5818586d20614a18436b818610cc14c95a906d625e498e827d0e561f943dc922b0a92122a3dcc0c308660a64ad48979263a09f439587e50df60614245c36b068a0414b5381a309163e8a22fc28b06521b421e4c3c908be20a40f086550ca61f9c2e0845f18560f2461487950aa2309c3dc8c1888bf30941e48c290f2a1f5c50a8c2708be4d244608c1d1846158c3069aa9135a26ac4b7839e88bf116422f84788fcf661c60e47b996fa306c30685630f521f5c38d94b71bde2ff44d586a9123a2564a9985870fa6308c0878273261254941ce96088c071cd43578de5347916fe412926887931f9c1e488252b063b5c6ee8019290e61ac6108c1d1796107c7208c23181e196c3cc87db0ac6305c3dc93b306a2497a1e4d987183a30ac3f381e1184a0f243b587710f3e309c61086b515fe306c70c8e410fea11e432986552972050430185bf088614ac9c84407ad621a921e4cc272966309460e8c2b0fce286c2038c211c321ad47208aff182e11e460d8dbf0791101e61394b318561c845528a13182e11e41e498bf08b637a464180dd0e8e622491797f106490f2620f8c2517121c4c5e5833f080e0f2419498ba9c33392c6108c2b0f52394460e8b1b03c22adc60c98b13316120470c4e518f52657c60c9ab90b8a6912725c8250031390621b842f185138fe39f93030cfe4bec5ac4231846208ec9818daa9c7b185c97f4ad595aa342a71cc617282535269d792308397072c6a44e298b3a164c8354a19875a2864ba545e989b6022c14385e89c473ed41d48fa48dc31b849c14e1f82e22a62459d3f70002194a265c4cb11991fb638e87ed11660ada70ec05127a5386e30584df0e920a249f54993a8a2264a70ad431244e48aa707c4210ae93806b4584590ef210dcc3f4465839207140a084649bbb2094af54b7f99ba2dfc3108dd99bb22cfa5bfcce719ba33a42e287b31d8e51d44dc8ce312b2284c5529529303e4b0c659841f18321aa45bf80bd2596110c5f08c83167d3766cc38cde9bab51d467146438b8618143214511b30a01542884c8399065ac413e9a0e9b8b1e2c3d499f89b871ea465189c48ed318743b44c87aace4e02494c73b1ec917e63d585f88ddf196c35a86ee8c8724ec41f89292d82190c31f8c8726590f1e1e3831b1bfd1fb638e87ec9b3f1ecc46f86210aca4b5a6bdc7c52b3119b6102866c9aa7) (q (ReplayFast.packedGroup 6 0x53c08692a315320b9c44440cf80a23e947d380231e9201547e48fa11fa6053c1634023804a3f0c0768fc100aa3f240298fb500a23e94038802300e601740cf838903423e847d38fb11f5a3f4c01c814f04c2033c2c18fc71d323f2c780812e819f10e416783e9002e0e6c740402580a63ed40288fa5004a01d40a98fa102ee07b406784251b9e3ec44f88225018629c42488e3914a9033e0678fad02a63e840288fa502ee0db4517887111da066c037807308520aa4523942b1b120a7c7658016844f4f9c00b41ed82ee574c54541779f42014c7da80511f4a008c03981771b9e3ec41138a631516054c7d080531f6a01447d281771b9e3ec40398023044e030c52a86171fa505de7d080ed1f82008c1548d6d1f620df450d41539e9203b47e080551f92014c7da80511f4a01c40118fa102a63ec415281772fee3f5c3488ddb0d4a29da0bbc02500ea124c7d080511f4a0db4517886f00a63ed40a98fb101da3f041c2814f019e3eb420f80551f9201cc02e95130d023f5c13384bb118a639c00b4153856a373a067c41f039e06b40a980cf1f6201cc011822701863e84152802500ea123a067c0511f4a054402a8fc900a63ed40388073007609840bb8fc703da3e846e780cf055221bc74c8a251f9507b60298fb500a23e947a482b51b9e3e820bbc1771f41054e0298fb500a23e9403880731f42054c5e980f11e02005c12d8fb11b9e0aa40f6425b80e201cc16581ed9d320a920a9c36d00a23e947d08a2f10de21ac01c8151039e107c02a8fc900a63ed4011805d1ebe3f5c0a98fb103da2114131801704b60a960bb8fc684b71a0417941ed80aa3f2403984b509723f1c7e786813051054e1b680511f4a3e84517886f113a00e40a880551f92014c7da807100e6017413081ed2ba20854512884b1e9219ac7e584b52fda3f1a097c4b70d0903b602980511f4a388c15280ed04b63e82076c02300e60db42538fb1044e03b416a8fc306f23e82076c07306da008c2538fb1044e0a9402980511c463ed41328fa502a601547e4805d1e9200dc7d0812f06f221ec7e182c9002e03b44628b8d096a3f5cbfb8fc6858f0b1c7ea42a580a23e9402a8fc90b3a3f5212dcca7025d05e637d834482ef160c7e940cf86fa28ba00bd00d0616461415290b102d6005c0bc962b019e0a94858801702f20d048bc82a52162033c00b817924e2140415290b101f20ff2067d15702ee456415290b102d6033c829801702f240341bc899f1f9a3744437839b074a449442b825b22f20dac7b9838781fe671a1b5c0af14a65ebc03b8e851f7d096e15290b1002e05e4b15417786d60a94858816b002e05e40d0962b1ee605dc0ce9179210a181412d436b854a42c40b5801702f20dacb15917886d7005c0bc89d7054a42c40b580cf20a60dac8ab838722b20eac07f900d06f23f346e88b1d073644941c785e9072649bc13a92ab0ef2320435043aba2b214f400b81791ee614045aa95fb25be27ec5b78b0d084e109458e8ac9166d0e1e29e82a52162005c0bc8177033a06848428f7304b614042f18b550d62139c053436b854a42c40b5801702f25d3c93843419ee603fc93840cdaf7e0332190d6112af90c6e2c980448617140c8bf42e786da21d41f4839b2e15005e00b90b1054b46240bc8387230902261518dfe802f4624067905301120efc8bf816b05ce42141528fbf009e03e400b8c81011645e48b884d30b3a45b4ba988f312865e8c8c242a5877e45fc067905301120a942ce917100aa13346e042a5818e0b9c1df917f054a135c26984cd1cf10a960448dc105ce033c829908500aa45c4152887b13324032152c86312025d9cc128acd1ee645e4152916c85cf40340d88fbf05ce45e427883bf22fe05ac0679053011205e40a7810d144645c402a84cd19025cf47b9976710c221e4096858d24b90b9e0d9916303623efc1df917f02d6033c8298089020e135c6408f47011645c4892831b0b3a0bdc1d68a09117227f2163c0910d9d0226042808902f217843dc42a582f25ad212bc0e3143105de0679053021a4032067d00d02c605e47ae805d1f7e033c0db841b271658ac07f957522f23dcc8ab815902ee42149c29185078635fc12b975122fd05de0b181791eba033c0db841b2c5645e47df80ff1ee605dc42a8f1e82ef40340678179036e4e2caba915702b2106c0b1962b22f203847ae805d007221b473197333292462c87d836d08fa1a04b9340cf82f23d747df900d02c6458c15282c7035e42148c4810f012a05dc8ac83f902ea2214443886d10c62b448ab80952afa033c03082f7329244941b6976e858f05e47ae8fbf02c607a4b1580ff05cd05de8428095021e06847b9918501c6179c0bb888710c63d6a152c16302f20a941cc81af03d2067491f82c6859b0b748918f611ab10b1e8c281790396513496f95d3010653444fa8eb527d224f2152c0c700a205e416682c706c2105c151841d0df21c1c152830b02762eec01997f108e606844a891850a463512185c6f902c601440bc962b03422544627918518960c2a166d163210a058c0bc83f922b20b34b1581a105cf45e479e8f72859b458c0288179028246244f282cd19e2345c310994119fd0b361668cfd0c36650468542cd8c3a187c2248cef17c613cc19042c782f22cc465c81412312279465a861f1989) (ReplayFast.packedGroup 6 0x8cc4128c65008208cc412821f015260743a18c6d179e317c60791150f221cd4388998718c61f6c26f86070efe3184bab99d30886315414886ef18ce1e7c1d988e5123e58fc5ca85c90ac60df42c29a190902086a119c21f303a4fdc000834118da3184cc38378843f06440548041303a574ca9488251d6a08066368c5f3362319a0dfc6351e8502a610f8191000202a4020981d322616fc75a81bf067e380411941bf853652cc21f80c325a21dac6a39737037206fc0d44191b03a31aa054c0410e861ba446082cf0f7a60741009819290e209410f8727015206441858eb5052e318430d8c62852f0a5c75a85d7093245f46368c6118c6562c3c786050b3e248c4a789951c490a5e75a85d7191e32246c298a88153607402088c108b2521c412821f04021d0c39387e109ca19fc19f82a701525a946358eb50bae08ce5948c6116d6318c5ca861b065245f2100c041290e230422c87bd043e1d0c39387e109ca19fcc0e8031005a07f414b82010d4608cc3cf8677322611ea119d787104a175cc8999210ae249e43fa8c55181e2e542108232843f1d0c02087270fc2139433f981d18b2087a1bec7dd18d2318c2b185f8843f01049fb88251d6a01049fb882504ba1d0cce987bf30621394c0e87e118d631546368b2918d2318c3ee865d0f561abc9e386010ac60cdc4ce8997181e25bcc82800913ba0d245ca821f0ced0de61f585c723423b9c9044345b1ee52fa185d3c71916344a020c0d300820c06c0e89ee85a35644673424389ca090a167c4c106890a6e061902e84bb013c02a84111a8e2f62121c72b0cfd087e395867f05363c520e6c28d084a276420140d3839a3ad418581e101a601440278d3714ee2a2c54184111e1a1c3c29e8603140d034e020981d03d660740f088b30616073416780410e861f84387821f04ba00042ea86470ba666ecbab9a2909da2ca44e083c900120b440e080d901a6353c04585ab0ede097ca0493512912380cc408243052641bc87291fb209e478212ec21f0e1e60740f0830b059e0104cc5830104ba0de421c83c913822ca212ec25d06f32ca4222835103ae59ac5d9430183c26074230986d269205bc5278cc7165d09760eb8ce91a4a1c3c5f7829113ce309c12e9841296e356c4d687391a0d087e387981d03c222cc167830b06a201043a187bd118266a4221837d06f22fbc67482911382309c3ca83012cd652dcd5f8bb3135a269420f821f12161b4492c832712ee0b74aec816f015e0e14328853d32822c5c68343859bd600021bed5050002662a1bcc30b03ae0b3a185c1cd059e1f74020981d0e861f846378c65145a31b4518870f0f160c2c3df99bb2eae68a45e7844318c660ac60783010ac66aa44d689ab12de0e7c6349505260654cc10c86a91ed22e546b38b3486176074636870f18ca1f743a1800118c21eb40f0998b18be0c2c23088c106d708d4634430bb03a31b43878bcf0e6a0dac63488c1088660ac60780090616522c3548e3a86d731b4357830a8683607463281e111650736167981d0c523bac4188461290e4fdc1a08c6f179e31b40e68c68868318a441893f70002521c7758461303a0d045f88d3119f6349c11d86af0b8e44ecd3f920a868318a441893f71dd611841678041303a184ca438b63068233e47278be286831c3c1a88001290e16445f789c10476309c173834105261b2c88187a30b2e482a1a0c9c3297e1aa4d3f92d12206450c2ce913685cf3d4416ac33f002d0b3e020981d059e18a4418948727ee330c62a8cc105aa32f42c88cb485ab01043098cc2859f0b54167804119820b9c65e87bd33522f6c39a981d18aa1ebc65c80090b960c2e3c5870f03c20c04d5489ad135625bc4ac8e5a86031834179d987165d0b9e020981d18aa1ebc65c870f0fae1d0c1738bdb08c208d2173cdfd04762e8c56b95910c2e32ca16ac04119850b3e0208cc300820b3c65e94871062607402088c1088631541e48cc10f2e0ebc4d5908d271e0a94ac88cb717ae32ca167c041303a0b3cd148cb718aa330460b87d70ac63982167d81d18aa00043988cc10d5e305c3879937133a25bc3a7853d1c4e32e211ac69312c625fc06e823531a20a2466742358cba1cc4357869312c2258c1f6897f09ba0fea0e6c6af0e6a1c3c3c5861315ae6aa453a8d5700960bbc11a89ab065a171c2e7807d12b228cc4c09946838f0d4422282910e6a6a343579a3d047605bc46889670252210418081cc80830b3c22c82d51dd611644608743303a5024cc580410302071a16ac4591d8a5d6a167c2cf05aa078475a42d588b2368a167c4590c523baa164cc1b18c20f5c67c42c79c565e2a15ac79d33010a96cc38d3e84b7430c0cd8f7c84b328ac33b42259852096451e8609182e1e542b182252a3e290c52489b518361ec460780ed18450896614879504b228f43048c17184a6aa44d589a5123a4c6412d93f71836186c2e1942f2d82369411280f31c3d096e4188259879234fa112c6090c7e492c4a641ed8ac6137ca3241a18c3a24e44dd875f0be105de531882516a1054e13782730ea1036e04f80da825f1b842d794d681db491c57540bb8f8e4d2c12992170e82616415084ad072236bc09f953c815b02ec05640cf8e363342012c1172981008e0128fc301da3f040288fa500e201cc0118f49019e06747d08fad04b2))) (q (ReplayFast.packedGroup 6 0x271455a4269959e2714565421f8476194a0bcd353137e06fc0bc8abf260a2b1c10f8c851595087e029861f26062a8a0bcd353137e014c60181790c3a2a9c981930515b505e69a989bf11ce24ec2f94151b116110c0df841100de014c027805100e601d4530821f04ba1f7c1348297227a41b47e890e302a224448c0855d02f20d1a14bc1bf0c3a29a2134c1bf0f6a061c1a8840b0dda23a430e8d1284bb110c134825d030e2c02134ca691bee18743ac425d88862b7c52088130c3a116c3d08a0e843f18a410f80cd837e013c028802321ce41c4072815103a622249bb80cd064508ee0ee8c390ff5087e0df841100aa014432385b714b207f63d9898c837f2a4c0df8411009e014412e864d03fa3c344e640d181a227320fec1bf03fa104412e80510c9a34dc02789cd0e86673c10f41fd84ba06fc208804f00a219347a589cc837f2a4c039826903fa06fc69b805500a6014403a8a0714ee29ec518823b27ee1b4c74d8a59000244d4714914083fb115c0fe426982fe091e5238a3103ae2a0a119d12f0752464210fc1c502de291c53b8a7b140e28c474d9a8a83bb01c403a81dc83db1c5c0f6421b95be2ae42e38b0083ff01540288598837f1f0422981be83fb166c5ee870083bf078432a41dd9ac217720e3c61314d106fe1b093ca832b69e43d48c868323137c1d840d1809e01440f08c3a818b03440628e7502ce603ca9940c5aa66603c2b587712a664c0c3e1873f32d2031406a85332a0635a437b8c0703ee1a34c8d40d58efa1dc4a9993030e7e646c70584e50e4614ec33f83151c7d0346062953309b64c0c13d87c30e7e65a4a0485d52a6215545b8808b0a6614d46b486f701aa299cb1d87710d190316a99930304f61f0c39f99692aae2bec076856b0baa3a82054d533260609ec70e81390aaa2b9204fc33f29a6005a040ce01008100a60208029303a38044f74029815260743a180813376674c0148ecf16520ca488b408382060312014c08300820204cdd833f27ee209404f87430fc200a4ac9819101a22ce4bf887830a690346ac984a5095e3a0c6c1880d12d65df4ba88b2701a10646ac981df101a360c77b8d5c81a30a4c0c840298106010404093f7104a0974cdd833f0f7e5d5c04f80d10f0a00a40ef81b9036e16e4a6e8dbc81a3020c020808133760cfcbab844327ee20943a199d33452027cc0e87e101a200a40ee81df037206dc66581952e723bdc2db41959b0614d4134851731125df40e381bf03fa45ca014c2332ea200a464c40d180824fdc41299bb2eae6074d0c9303095e54cc942963b048e63a4cdc94592a62136411981b90a69020e020808103fe4fda040c7430102065447f8d83008203444608461067e521c4128001013e60744028517010606cc10d8b77043e0a5c8b9862b22e90a5e31886372301086e1f5833f1b023c4475941958102010406888c1290e209400081b90107283475a408180820344a438825013e065407e821b0fc2010404f80d1290e20940ca80810106041cc0e87bd1c161e7c49681c502062304230833f000208cc767851b0b8e060c1578ed50efe3e2a119c33522f645f431790a884370344020948703ff209475a40818082607404f80d1290e20940ca8103020e020446084610f7a00043a187e10d462334b1d8b5904aa149c94c81ff0fee2db475a833f330e086c19a81c6832b1574afc84ca81a3027c020981d0e86065423080dd1bba08cc9a280d0846703742309a612ffe404a10fc3eb22f645f48a78ea90c0e186c66e421b9d9e146c1578ed50b8e62420fec62b1ee23ef4bb99168838f0fac8bd914f1f763db475486072ee106fe2a0867a832b010400085bf1c02661c04f80a9303a3ad452785410e220654594860306a5065619f80011ea206546008bf91816561a0cacf510a821c4439a875312fa4bcc38194070d2906468bb81bf230d027e0208727013e1dac40187fb102e1efc3de819509ca60740e380dd199a0644017819f1c11071e020981d1c022ca20cac0a90082065404f87bd03fa071c2228e01174637f465e41fd8ed6205c9f841c7b03a02a40208743032a027c17487270fc2139433f87bd1cd61efc000876b2e5a07f47008cb9038e343a0fec2e9067e07f48af915b0c5645720fec2e90a360ca42e38671175d027ecd4874326226074594821b0e260104cd4833f2e6e110c3a19311015206543d787270fc2139433f981d0e6a6b3c19499873242087c16c809f054e07f423c83d70f225984b3186a90d464b2c68c421f87d60ca439a8713051213dcafd853d0ea625f44bd88b505fa031cbb8835f1b963dc46e48f6f1d5217941f6421b8e864c440ca9117015106565d98041043e66a47a8973708861d0c98881950e4e1f84272867f05121c4c6928cc117de1b44472963f0435087e0ca87bd1a49086ec908c26832b2ecc0209921184e3804cc380a91a0e3304210821b08c2065210dd75b2eae20940008cf91a26186c5b58605240906565f78f510be90646020872709ca66ec06e819525a2148a054c0a903220104cd487bd0f4e1dac230981d0e86661c70094b30436317462b8b930fb6087a10dc1910082086c05499bb33521ef43d38461303a1d0c63687dd330e087c5cc8b9b173e171c3bf8565172e17e4c908b86843f1c4c1b5421b815201046ee8eb4815360746358041303a) (q (ReplayFast.packedGroup 6 0xa4c9428ef08373607c1be8eb50602075c0dc84f70e22150449982010ae6234a0dcc7dd303e0df418081a901fa06e46718c1919ba196c35a9a7483530c0421f837d1d6a4f1c30285e318fe1e24c0f87df0e8a528c26e81a90bae0eac8de8f290c36260c3d683ad095224dc6108375160506a614a981f087e0df418082433376030c0d495a8875b1f54a16898287571bec66e429b8df603f2121ccb319be06e69e385630fba306452785f901da33920d4d043035503f621f87290fbe030c55598050ed61d0caea829b2e6e090c2a986832fe203f4ba181b903510e1622183ae86fb2094531430d86fa3304186880505f90c361be8c27069a0c3421f8c7f0f121dc4c0f872906022d346838d1d0ac60e142218449088e088c63683a506ba22821d2c621038e33e21c2c65b0ac61f641c2862119f256446748e1b137622549828f1715f634921c2c5630e662b744088ce9136e614c0b7952a86fb0c34180837d070a32dc597834d074a607c68043a58fb2196cd4e86b533822be467781c716850e4619399ca870b30741bec301087e0df41c2838f87922c6a1c2c7a90e66201475a882f278e609c30e92df24ce37521bec37d060210fc1c2861d1d6a2cc40f09591303e0e266598ab719750e163d483010e664bacc9a8cb3155632ea1bec78f0f520c0439987d9087e0d3440c8eb518fe607c3b8837d25d664d4ac88ce286fb1e3c3d487d9069a206475a8563100a0df40958b471c8e2bec32d95911692224cd618b3e86fb18843c787a90fb20d3440c8eb5030e07841a685632b220df46338cf315f652e42fc8d1886fb158c55b8559149e52e466e4301887e2d2c1808d2b270e298c63f981f05be1dc43d495ed06fa0e140b783c91a36341465f856313be24dcac898c919cd0e1621f830135ba2d2a1becbff16950c061808d1080df01bc19d4379a7362d421b5c3590012255c1de839286bf672470a4341967e2d1c5738b4286771f1c4d94335861a342a191d98717c90c5639d844908263302185cb7f19d90c065a5830b335a0c02187c629194a363430d8d78861b1bfca59430b8c520bf621f8b7881fb03f449a42d98c0e137c2a083b2859f109414687ec855f0504c9d42a78c3e151cab3933e815312bc06280a90b6d031625780c4852f059c0fe42698e76365212ec421017902eeb8e90110ea5007e00f80ba84b7007c1874193803e064a0b4c01f02d1095e00f8e54848f007c5de423d803e0cea098c01f026102ae00f80aa83cb007c0f2423b803e155210fc01f100d086e00f89e883ff007c36e41fd803e2c8a0f9c01f113d07a600f8a3e83bb007c4f641c7803e36fa0e2c01f1b79070e00f8db6837f007c6d741b3803e20da0bcc01f1629057e00f815e82c3007c6bb4115803e35d2068c01f0809033600f8d5a8117007c6a84075803e34e2039c01f266d01c600f8ca880df007c64d4055803e314a029c01f180d00ce00f803280a3007c045404f8f161c3c3f589ab12b226b44b789650cba1cc43578ad71aae1eacc689947009e054c3a7816109ba60244b888a305d607cc11e404f8e621abc2fd967f0e9d008e186863e803f104403a801f14b201bc029804f082201d40378023003e18a4066805500a216dc32481c5244a27544f0860d2122439c789907080df191c70e40539872015402887fb03ba16ea00fc0750822154406680d100a6007c0d3405380ea10440d98179187206fc402807100de014c027805100e6078432696d914c6675c3b5877307e60d1c1e6846715060f1cd1b40d181a206fc5458b7d14c1020e04181a481a30334ca04075819a04540df807514621ed453480d114360d2c3ec879d103265045304075939a070c53b811501a229a4066804f00a2071420881c3037e01bc03a8c970aba13a4402805500a601cc03a882f0da6298430e8774822b045454541c380aa014c39f9810822b03340df88051056013c011807300e2070c1f9805500a601444e68a831436071c3d4878b03d228c447a83d7210e4164895919b012a0eb408a958902ea385c1f0888483d3286c039807107e6014c0288c9710ca110c2288a0714e6291a0e1c1bf03d207f40e181ff139a2a0c0e3845b0f521e2c5039a01136e20f4d548a7a83ff06fc0f4835900a6014456f8b0103fe1d6c7838ad307a62c1a0ffc411037e20144158b0115be01c4bb08ab907e206fa0e1c1fd037e20140f4882b06b2104403893cb0f4e1f1cbb091cb0386086a0fec1e906b2110c54593cb0f4e1f1c0e1c0cd037e104429e804f00a229a44e68a8314b2071c0e1878b0b8e187c0e794810c8107a61238055019a50ac02797f081a31044c908bd8819b03340688a690c22181452a8a6132262732068c0d115160334208861703d103460b781bf0822015402881790b6e296453d80d114c212f426f81e98aa229520d9cc390a2d05e6323823a82a33c2c3068ea8819b1044038806f00aa014406681cf02a205e40d981fb03d216dc32681ff139d05e602a804f00a2096c81191cd20be47247e2808f01c604340a7859d2b3a03220a8c0cd033606fc029804f00a227340f0818314d2298430e913d20da3f447c69035011e095a066c9cd0302291c0c1816f3116110c0df815102f2033412e8a60819b18a40bc81bf100a20a40664179a6a626fc0df841100aa01440bc821f0c8e16dc13481fd1562) (ReplayFast.packedGroup 6 0x18144c14063811a020c3cd865b0fb6137c2b18dd7090e182c5738a0326c604444aa895d26322484c6485890122048c03185c50b2616544278893069a0d3c582883880c7020c0468ae71406182c3cd84df00c603bc2a0936312aa4c64c6480b12df222f442840b195ce4d8c4aa9319319205bc05780b1083e06aa058c60b0ac6020c9b1895d1242044404680b112aa1f6c2c481750f36196c4ad87cb112505d6107876106e6295a058c5631406182c088879b09be018c2a084c326c6257449082d90ba222f44954093818a59e2046cced0ac6020c3cd865b0fb6137c3058ae714064d8c088806312aa2574261863126322484c64858905b202440918093011a24bc44380210b2a498c0ba409381064d8c4ae892115ce182c2b1879b05b225244d58a030222137c03186310a7a130c2e080ef006e024c05894ed03de2c249ce41ef85be193a058d36315ce255498c98c90c16158c3cd8a030222137c0318631098603bc058409381064d8c57389552632632430585631406044426f879b00c618c426180ef012602c6b7c885b122e1532049c7db0cb6158c26f84870e2e2b9c50180830f36182c031936312aa257408884c30c62248498c98c901221624091808d110e083412f866b055208bc04992f70e5e31048864093b1920a340ba408d81de24542a640838cd630d45148a2709be121c3058b690ac6090c314808315ce4d8c088806301de25544ae85c1098614f498c89213192162416c8091329221bc48a8857109602c412f82a9041608bc2a682a904be0cbc32898e721f259348794083986a090c14d86290ac619ac5b487170c16121c26f8a271452196c3ed8093123e24e42c4858505b2632408785c1098e05bcca4886910de21cc44e893103de1414484894929c209b462899250ba21b9c2c78471164207c441981e10422023432882a9010507be61a8243012624e4c64891f0b1219ac5b482d9329221bc48a886b090e158c3058585098e18a45138a2903de211435c854c83df30d42a18c5081271c5c305848709be4e8c48594e10a0a550c13680ef048a024c28595c503dd0b662b1860b090e16240ad858485371c5c305848709be289c514896d14064e64c938939126e09b4263890b123a1414aa1858901de056c422889903de09163a48c5083df07bc28582108487090c61a85630cd6182c2f19399022230dc35495331899090e9e38c26847b158c146834d14f2102447288e7274624ec91885830bed085ec28824d274e0c7a100c73309be182c16c81a083cb13943c341b98c3a2d120d4c05b00510356357966d093255b431c844307a63c62052c73d0fc21f0c25780c501da299c9b780d501490626306961c830b1e3c3da87d910320e7458341778a8215ca07ec5650c420d7205fc6af0cba1f6414589dd0e2625fc4be897b2a4a0fb490e85eb101502e63a4891f0b1101ee3cc93fd0b09016e394851701fa096c02d99ad06fa3ad405c87bd0e7a607cbe8845700f64b9c9538355320102e602d837d087e3ad407e99ad04b6543418087df303e5f4422b807b1e1202bc0c4407babba551caf889730bc2283202dc0fd04b6061421f872902ee079405f80b918fe607cbe88bfb0ed61dcc0c0846b00f660f478d95dd2a8e016c99d8033092e06e203dc20101fa05dc21f8c7f0ee611ac5fd818103ca02fca1e825b2fa2110c3c487710ed60c0417e981f14c602e403d8185040a20ec0d482170c8e14d210bd0750b6a2dfc38899bd0e666b9454f897b243a27149828d9883534a9c3b9876b03525c640198f2d010a06e623f81b883531dcc01882170351080607e8177087e31fc3b9846b17f606043b597d1303e1ca40f280b9017e0a640c287df04024b9c9538d7b00e24f6caab4201aa8e3d04960805b26765abc1e68d6f028907960bb80fd053210fc39487df1e120b94aee954704fa014408281ac83132dcc1a0417780f60c0439980fd05fa5f44221843f339205dc72492cd137225644dd896f2746096c5bf8711303e6b2cc5b818500a61d1c63f87890ee61dac5fd8299031202fc0cd8f4125ce0814953831f0a5e1a9c83a86731cb634720c4c3010e665f4422199c91c924b344dd896f0e2210fcb2c950d0fbe3c2419387530a7a391c355417781fa0614d6580530e8e10fc63f877317f65f44ce4965905321ca43ef8b810a62129429381771e120ce411e81e50baa19420bbc0bf03363d0432882450baa320203dd41f303e03f412d8299030a10fc39485db339a67241b0835f031205dc1008205307a0b94aee954718fe02fc24b933b0ed63d0403d803308fe0512100c0fd0bb60d7c0b7981f04b6543456a41a98ed606a404396db094a06e60a283cc8353014425881390baa3d320bbc17701fa0a640c287290fbe502c038417781fa176c1af8189303e0a640c287290fbe01c4aab93db0a2103f618680fd066a05dc07e830d1a6505de07e830d060210fc0d481b9303e348455b81e102ed06e618087111d6a1504499857311a617320d4c0fd061a33b40618f5905f903f6180837d1d6a607c0dc8cbb19820804cd88cb3035203f20dcc1b9040310fc63f87711b26080421f8c7f0ee248f43ef829b19bd08061be843f18fe1dc4c0f8eb5060266c4a1241b9887e31fc3c48771303e0df475a83010fbe06e4100829b19d1080668e86050a82137ca33806319f2))))) (q (q (q (ReplayFast.packedGroup 6 0x18477a87cd04e6131c362894711ba0f8a030c3bb1d7e0f141e0839b1b6a198432d806104160f141e08db50ee204e410380ef1d56018413d83bb1d7e019c776839b00b2013425c813f1dd203d40f88ee108ee573c73d803b1c260dec34f413f80ce3bb425c804d00b2136456c8e5d01e207c477098e908ee573c27b85151cf652646e6413981de3aac030827b00ce3bb402c865f0cba16342d88ee5009a12e424f88fb1c2600e46f898091cba3ba426c8ad881df07f409f8141027201d4774820d0b6215a477281f501d203bc6f983331b99083603083bb1d7e0f141e0839b1b6a198432d820a83fb01841dd8ebf078a0f041cd8db50cc2196c0fe820b8cee28ac73d8e1306f6085444c88d5123507f61e283c11b6a1dc408d81fd03ea081e77284cf0d3507f61e28db503fa3ba407980e91cba37cc0da891283fb038413d84d915b219e472e813501d603946e68df306125c020fac0671dda12e4026806107763afc02c8db50cc2196c0f88ee1057a39ec01d8e13108a0dec7ca406187763afc6da806104d609bc08d8e7b1d560af477081f180ce3bb42be8eee80cf059c03381f11d2e0eec75f806104e616a4bbf8ef483e3019c6da826504c2099c0f88ebf1cf63bd43e385a9076a136c3c041f184ca099c75f97811de906fe07982d680cf0e6c330865d00ce3a5c12088ab120a197c0df858d0b5a128c77241bf9c26059c77785832f063b82033ce1300ce39740df814d09a657943258ef8837f0eec75f83c50782384c1cd8db50b5219dc0df814d829a3b820dfc4d3037e3bd433e945683df09dc02a41bf8072059c02f80691206038446d8051123609d473d40698b5a3b94026805900be12ecbcd40678776350c75f8e1302ce0e6c034815b1dc2134c0df901b1112223447d88d7123639ec02f8066837f059c2ee415b9c2605362c18eee80d303cc0788ee91d5609dc0fe4067b5c23bd2030cdb504ca09cc1358e971dea39ec1e083c504b1017e32f865d0b1a16b477284bb093d016602c8e5d02ae384a02cc06700b201a4012c1af004901660f78e451c26053c717815b1dda043c033806100be01646da86610cbe0534004812f036a37cc04a883510be55f20a6c3eb00cf019c776815b1c25019e03380699c5e053c70940678736018403386610cba01a40d781b7036a391476f8df3012a07c474b824110865d2a034c39b00be016403386610cbe19740a68df300d2042c08b8e451c2602540ac88351d7e22941dd82411d2d01a61cd806900ce198432f865d2d2258342c68ee5093e240c454824103e9053603480670cbe197407c814d2d2258342c68ee5093e240c45481bf03eb3a5c0f8c3bb03df3afc0ac8e12829b01a4033814d0cc2197c32e802f027e390c1748e1302b23afc1dd83bd1d2e08fc4558905093a3b94266843b173906fe330865d047e0904174839b01be009c9c141758eda26144ee4173935a26ec3329328824b1feca2687291759048e3a08253242e0abc19284ad01ae06fa08ecdb9259902d639181e481671ad41078a9e811b1d0c3aa407b80b62eda031c0b3011a01ec0318cc51052096c04f40b3811a30ac697870d00b619ac7448d3329a662645db408d811a02ccce4941e816701ec662408d80f6023466240b1aa8a5f1c0b7841f003902363a387e500c61bec615866b16d20234059839b089e02c469a86b50fb6183447c85a71476013c5e240b1979236cc0f780b08167158c32d87db01662f246d98caf041e109c306834b277e28ecb4286a903de54cc6be40b38ac6196c3ed86b514da2e8465880b18c1a28ea046c5630cb61f6c5e38db11a561834a768a3b0d5a26ac6d48a5d089e32aa03dcc2b1a5e0d3405a85630cd62da432d87db00f62edc699941f08420a346dd8e5f12aa110c92c889308121eb45a8816f328a33f203dc34d016a0fd42b1866b16d2018c27b865b0fb601ec9d680b11b2e2efc570860d011a02cc44940b1976e181405888af116225244d68dbb282a36ca058c08d24b258fc2b1865b069a1f6c449828d041e1c3466a803f0c8a02c442c88ef089a0e9c57e8d34811b0a34107870d069a255445688c3277e19d490d864507062c2435b86b9024a048a03dc07b016a2edc47e86b51a6501ee0318d170c0a1c341a680b50ac619ac5b484f702ea49645db8a8d1522534c1078421051a0ca419783312c7e10245a8844302e603746418faf023a032c464808d10c2049403d8485109105d64aa88ad0e4e2edc210828d2462335424080af13c505c6416809e816b016c69a8c2b1a5e1c541a684230cd62da430687f1134a196c4d58b030f4e26c403181f124b218342118793069a1c54061805b055213dc32d87db15222fcc1489a391c2205c40b99591106202d40ba820703ea56bc4268d290d52262a05ac851016a3e3a0f8c06316a2030c02d81f12b22345a0f8c2a90c5220b437d80dd1bc2092c70240b38e1a1fc44d588c7135a22c49d1834d041e0a3451d8afd0a7236ec32283830d6e1ae405941efab0236b20bac4e109c620ca091c28d08420d3410787190ac61e6c4248855024602c415d88af115a231c4ef925906fe58fc3e480b3874e103a058c0b10165048e1468421069a083c38c879b14f223240b980b28163108404884e30479023610787190f36232415d85811a91018e031866b1d85018e0318cec8107) (q (ReplayFast.packedGroup 6 0x335c44488fb0cbe197425b849c806f384c0338eed1dde00dc722803b1dd2001471786191de500ee0b5815b1dc2134cbc9403782b63b840028e2f006e3bcc2ce803a806f0014717815b1dc2384c774803700773b94341977d0e46066caea40378cbe197402b40318cc2197c649402f9d7e04e473d40278cbe197424e40059c26053401d8ee9008a001472e86351de500160218e450062001470980371d5636d40b19559298200bc0168027008e3bd403080731d7e04c444e97f710de01a2023c0050062011a022c031000a00ec77480371d56197432d804502c65564a60804b12a622740398ef504e213143a686c280e7009c016802f1c2636d40308ebf026209bc09c97f71cf5012e0028031008a5304013802d005e55640b180431c8a384c6da886f00963bd40308ebf02625fdc034d7331cf501862b58ae907960e343e1978c809700140188045008f55647098039006e3aac01d8ee901ea09c40348020808b00dc75580591cba011444781da808b001401d8ee90062197c480808729ae16342d697771dc9010e01880051c265c8c010c04b1dd9001601b8eab00763ba407a803100b200140108025037606f472e8df31dbe2cac17a9951008500867798e4500763ba40028eed098618c40108ee5008a06d46f98e7f121d011672280211dca00ec77480051dda18c401b80311cba194402281c11be60764709404588e6132476f80ab34c2354c5e8402180763ba40028eed0c62130c01b8eab01ea016432f98010b2623ec190892b1be600840da8650800b011472280051c25011601d8ee9006e3aac018865f022e31cc84081bb0b663b7c2c68df31dca0bd4bbb88670085001601c80451cba134c0b380371d5600ec77480f500b2011c0028095012237cc6e680f704be4cd425b8060808f043c0228e5d007200ec77480590cc2197c77981bf111220cc0268060808b00ec77480371d5600c4330865f0cba00940db81b51c8a3b7c6f9847505ea011c04a8ee5008616cc42f810b00be20d201dc0371d5600c426880671dda01cc72e8ad9004a097c7228075036e06d476f8df305ea039c04a80cb10c2226c45380451d2e09e413a8ebf007639ea03ac025270600bc42e81aa80e701cc779862f1ddd01ce70980751dca013401b8eab01e2019c77681670062016401c81d3111223ec03c81471d1a01cc0178e4510ba02446e640798cbe19742c684a280eb019c77681670b5a293202fc0391c250116330865d047e0bbc1788edf038237ca01dc1391c2500de01b803b1d7e00c40228e1300ce3bb414b908104be09f472280df1cf5011601b803b1d7e1344043810902ce0a5c03a8f8304be09f477a8e9700be39ea01dc28300f100de04c80370076163472e8ee91dda18f426180f30ca20112043ceed00cf384c025c57f1ddd00ee04c8e5d1dd200dc776863d01e60164330865f1c2600e40258df3008e019c08581171c8a025401d4067809637cc0238e130072026472e8ee9006e3bb431e84c301e603ec75f8059271201646da97f510923bd413582651cf60af474b404b81d237340188e130132397477480371dda18f426180f301f63afc04d8a391dbe012c0a3814b010e019c772865108e6354c0c980dd17a1012e01c8031005a21f474b804b04ca43fa074c03101323ba401b80af01d237cc6029317034503a672e8e131dda18f427540738cc2197c0a3810b007720cc4f540378132397407d8ebf1dd2059c26980371dea0a1486880731be604046e685dd0cbe16342d68ee51e9e219cbbb403782ce03cc01880590cc2197c13984c5007639ec13e805116ba04046f98dcd008e00dcafe808f00d220cc0858146807709cc018803b00d242047228e1301bf0aac09c409981f63afc018865d0cb6037c77684d303d201540f78ef50f4a09f474b8e7b00be535c0db81b51c263b7c6f9837b05ee545202fc03b0cba196c02f80690132240a06fc10502c603ec75f8ee900b2198432e84c3027e3e0c0288e9704be0a1413e804b1dea39ec077803b12d2251c4a0806d11462644074823f1b9a37cc174809b036a037a09fc65f09aa132477a8ee501de25a447d98011de503ee01892ae80cf3bb4774863d01e6073c7798651063501860f18ee4806301640338eed00c23a5c018816507723b7c0f88ee1027e097c13382631dea3aac0398075020a03ec0808ee91cba37cc6e6863d05ee37b209fce13007207c4770803102ca018474b804b00ce3bb41cd80590cc2197c32e8241115622a4482813f04fe07d475580791dd2130c42380e11d821274772407989a2042403c41f5806204fc13f839b0cc219740308e970482228c4448e13007207c4770804b00ce3bb402c98091dd2134456c80791cba040c80e8dcc827f0e6c330865d00c23a5c12088a5113207c4770803102ca019c776865b1cf62024154813f0986131c7748ef500ea0a1c7558e990562373209fc39b0cc219740308e970482229444c865b1cf6202401883b5072e22ac4a388a91c2600e40f88ee102ca012c02c884701c2086c77a86c306626654755403180ce3bb470980310b023b82018cebf00c23a5c132839b0cc2197412088a51132384c09c8e7b1a86019c77688ab128e03bc77a84d50d025fdc01884928273198432d837b042903be32e865b0f9a09cc26386c480c30eec75f80671dda0e6c02c865d0cb6) (ReplayFast.packedGroup 6 0x27408f848d0d66070cbdd829d2e0101d65a685c5168e1c545fe8ef1169501ce48c891d243a26aca3f406f96a22d3c5a5857730ed01b63788bf480d70a5417186f5059901a6029878680cf341c6518d0080bf017cd04406196862d3c3378b3e80bf15fc6d0405d969e185c59f4059904e002a02bc4af018a16da02ac78b137226dc4ac883d27f62842028c32b065a212a025c33f044d011ea9d81a2808b1104acb800a8087152419f403b997e0f9c69740398fba361a01bc51b19ed00d630581ec8063116c091402f8e12036a016c1e116bd00ae3c78c46804f54cc981827b095e03142db83c30e7e14ec18c82550f864dbc03f9720804b1f7419b40218d1e1a5a00ac7db1031004e58f8b3b16222bcc5ba400fb0a201ba005c0210016416c810814f1df6001400a8629001e4304013801303a62224445887510d62664b858a2f0b1a15843ce834b07aa5a148c888c32f020dfc13691c48027005400790c1004e18a4005905b2042053c01c804903a659dc444801310ea46ec4cc91c3238216742c191b51a7a46ca009c015001e430401386290016416c810814f096e13148da91c503a6222443a89992e161634009400f801e078400a400f802a47048e18649237605ac005905b204204340a7858303ce46cc269805104be0094844802b236a12dc367859d001e04cc935402ba386470401290890bce5df4b528b42804b134c00a91c10c9246ec0cd8f7b2f3a3f0c5608747016e5024272851c802b408400a84d300490056bf2802b2376002c82d9021029e4304079802d2112470466b888910ea26642c68014805b4304810802b237603cc005905b021a053c016858d1b8e04b2016d0c1005646ec079800b20b63c0c115800b20b6430481091bb01e6464484791ad07360ea48978b0f06da00bc9dc402b8056285c0d3402b8056066c7bd802d0bae1634005905b204204340a791c1006213dc096887710a65eac7e181b13062029a018d1c1247e3512015c5d70b1a4084860838b00563dec28a80248057002c82d9021021a053c015812c805b4b7c1c540159e064644005905b2042043454c81d12772005444488752e160e6c1d4963b225d00ae43a88892039004e1cd800b20b65e0494d82328017004c86091c30062002c75a4025a366160c8e0400b8026195401291bf02ce002cc03402781e6009c8dd4025802617043298eb48017004c86091c300623ad400580130ca9002e00986530b1a16b42e991b5004a004c860902102ae059c8e080270c52074c05181ad1112222c4478fc3020623ec9bb886b093603240288acd0976002c8d991c5024e08840ee93b8804f03c407580e522b23dec7e18551006900960d38013802600868df90210afe4702009c01303c247048e18021073242242f381d52d21008600981e12386004c3148649237616342d691b5004247040cd9089244a30f2010d1c130f63dea009c02b004e004c09e81fa8027009c26b8ad9005a0094844802b0b5e16b42c68163028606d40db91ad20423f0c04a810709ae46d4010801705ea039c065801310c212ec43691c502d20a048c89733221100868da828303d23c8c7c180212d5e46448e2912f27720e8c609401380723f0c04a825f009a03241908861002621240ac9191050e0a0c13c91c505b6292c8974027805a0094844802b0b5a46d42c691c3237612dc01381b51f8630344a297a32381009e01585ad236a46ec25b802d004a01342c681631dfa4e0c09781190012408401c80370ece005c07a803b23662b3448289f52322009c0ac806c8077134c2f04037a38646ec8d699df082e1b2431691c0805b4704015814123862d1431681fb237500ae0b18399005605140da81ab01fe38ac0e2402b873242240b191c31dfa046c81080370076535c1b5802b01f2390c0c5923d16b500ae7bd8fc32ece3dec7e180e300ba00b4430885f0056214c8c896f92b420aa46b6807680770e6484480371ef640840b181b5027601747e180e32afa218401582c7232100de08d83992112058c8e18387036a06dc09d818f1f8646b48e085fd0bce2cf4ae19761237500ae01c83d302b2009c42484b30bb1009e8c8826f04e600ac8ac8027238900ae8c8826b0056442201ad5931dfa0b0416986e2806318bc8e04015a322057477e836d277200548d6803510ea22240e892a301c203cc07880e51ef646ec8ac8fc3059602741888305079d0056174815d002a44bc1d482652bde22340e880f101ca456445d8fc2802b0ba4b58830705520052017c1f72d6258ec95282a905d2005600a80168057464477e826504de09cc8979159238a6b8456282bc804f07a4cf3402184fa0152002ce130042009c77280051c5e384c32f865d1de61674251890510fe2662013c0271b9a00147178e13021a017c01780490a5637cc071808f0061009e70980051c5e009c482887f133200bc0ad8ee11ea63b940028e2f0b3a3bca013c15b1dc200bc7a98ee510ba00ac01b8ef50976009a01bc02f02b63b84bd982a90206384c0028e2f014239ec01b889d10de28bc1bd8ebf02da077201bce130cc2196c40496191d2e2e4475f402f9dd200dc72e815b1dc23bbc31d80671dda384c0028e2f021a03cc02c8cd71112222c447887511322454b65858d00763b94239977d09ee2244cb8806b1dea573cbc0802e80773ba401b8e5d00b2))) (q (ReplayFast.packedGroup 6 0x38f4002816f13564dec1a494a480cb2d440018b3f09be158c0038b4f0e361e543eb841f152e38f45a089ab12b2007c21780b116362c943da9549169254cc3548b4d1ed61f4200fc007169e2d440018b3f0e3638f44d589ad0f2a2a5c5a080cf09be158c3eb8b31003e2d24923812a803f197439b87b1080225c2003c003167e016c585871f000e1c8400f8b452b06284ca948b51169a2cc40958b1b16961e3c3d4828d069a1cccd26939b01a22d0c2b184df25d62aa472392471691007e003805b00062cfc3148611003e2d445a68e6700ca2d0ca868b31154a075c5a58b250a823d9c8f9934522f663b48534065969a007c5a88629000e1e7c3908003167e016c585871f0fbe2d2c2a0877f0ae62d045a487bf2eae5a0404980a5260638d42b5831300e1007e0018b3f0c222d2c00f8e33004a2d0a013c7a90c22158c11b9a5c800f000c59f8007168a2d1c5a599b11699009691f8b40800f000c59f8b47090e016c585871f004a2d4476b88251686574c305856309be2c6c3f4820f12ba001c48685c1012e1412012cb47004a2d043d98003167e2d3427c9ab9169500963ec8b470cb6000c59f805b16161c7c5a68b4b0e66649435a98db12aa48fc5a1834109be019200fc62900062cfc10081b9120e2d1a001c00333f6007a001c0251686158c0018b450c0a007c27b89cb138e2d34733878f004e2d440dc949f0f521da401192e3169e24644ca858514224e0424086a9281a3bc2013cb4d16961394bab8027011a6084ca5844316922c2c5899acf164900965a1856300062d14302801f1682170c30d8b4b169a175c3c787ad004a1d0c03c881d164a67645a792b10a1e492c5568b49124a265c0fc4079811a20c439381e5067e429c8bd4025969a2d045a28b51105e0fc200fcb4b1662000c5a2802516a21ccc00f8b410f66187c4ff9879169e26e4393892724b612645ab841f0f6615843ee805b0a2e2c2c58d967104ba1e741a68b251626643490b8b48803f00945a8800316622d1403c8b1b0f3a0d34c188b430ac606e44da835d003e2c945a48b4f00b62c2c2108343248e2c4a03cc07916861d6c095407996a22d140dc801f32422d3a00fc6050e662cc43ca870f02e65f0cc1989b512de110c9cd87b1164a007c5a4402580060094d198003004a2cc439385171636399cc188b430ac61f742729757169a009c2fc8b48804b01e402d8079168a2d040008b310e4e170c2b087dd0a2e2c6c1a68b4d0f5a075c2fc8559164a2d245a387c10e7a54bc35498ed004a0cfc8538eb080f32d145a085c31662272c5a787950c261c3c95889ad135626944d788b112de24744639319107e369403c8b0b143e0a3403f8b430c365b049a789832492152c58786e50a8a44040a9820915e101fe3a184e52d4a67740b78443130d01e65a787950c264ac44d5891d192a120427289af107e1cac06198470a3e2d0c29e861b2491000e03c8b51169a01fc59281d700062cc203fc55102fa63f4272906331e1000e03c8b5100fe2d3c5a5855102fa1d0c3f08795010e13e4000998b00064c8c14f819b0de61492001d98b011a2c2cca58b2516962d34c7e87430fc22c4c19f90a700062b046fe917d002e1be4b529a1721062d245a18443102e179c10c40878aa205f4c7e84e5094a6084060407980fe2d3c3ca87d700f22d0c2b1860d14862d040438723011e54140f28b49162619743d88b4b35521dec4d58443089625649bd8b2506921f1c3338b4c811f2d3c306879514862d042b18b31169e1e543eb89c72a0a2d2432e87b116961c3cd548d8b135a26ac4b7839f1699021e03f8b4f00f22d0c306879514862d045a3871507ee26b4a82896509ca15445a49309010e4e6c3a389930d5a2d32043c07f169e01e45a1860d168e1c543ca8a43168254145a4930908861cdc2a884e507ee26b44b28087011e525c20f8b4b16e60c744c98747214d023e043835b00fe2d3c03c8b430c1a2d1c38a879514862d04a828b492612110ca54808f161601fc5a78b4700f22d0c30687950aa22d2c45f8b7d0e6626b45a08ab32a062dca047c07f100a20a4005408780fe2d3c5a3865b00f22d0c3068b1b010e096c5858d6329da0e0410789ab134a231c21a8b4b164a5f1c82540878fca2d3c5a3860d083e2d944d689a512ca487404387550df61cbc39f8b1316962d245b9930513520bbc18e40878aa22d3c5a3841f16ca26ac46389a51636196c5858381041e120421a8525164a2d2c0cf9545209501fe6f38b4d0f1e51344128b5100f201fc5a18563169a51344128b510fb22d2c552841f0e4e284c02d851716622c2c58d834d051a1c4ca828b4906ba549455488e30bda102203fcb4d0e4e01e45a18b4109f201fc3cf8b4b0e662bfc6cf86a90d5e12643438b491426016c28b8407025501fe27c8079100a391c5a68b4728ea2d2a03cc07900ef01dc6f34079900a2d2cc188b410f662d3427c882900ee2d1c53f84812d4a1544a0e819b0a4901dec18807680eb26ac4dc947e80df2d342c685c500de175cd20406f969a17142b08b51169e35945a187b30b1a01d40378077167e4fe444b89ad135626943548965123a249c4ac921d15de63fc3e98b4b090209cc31992cf16921cfc91e87710eee1a2c32b94230d461264b5885a306da0f7a03bc4ef0fc61c8cb5294932c72282c2a885210ada) (q (ReplayFast.packedGroup 6 0x33c91f8d0b000634cc21e9529324207846908ab719d9033e04c8d33001e33f43d6952932420c2c27a8d208193114495040c186b21ea44e289bb194625bc6798bad0f8e277422f8292801f000c06495291a36196cc908ce70a2e1c2c37c86f1087a016c06080991a5e34ac3d4802f0fbe078406a845b019e61c467b954d001d035602d8bb117da0b0c91084df330e3412067cd1b06b234ac3d48de908b6348c1499871157661446ef80cd1a09032602d8bb1018232fc04c8d2f1a561ea40178c25069a10843c892ad17da030c6828003038e33dc07e8de91a45030ecc38002818300bc058c5db000500be001802f013b10dc0c09adc805f000c3ef809901821c84552841f01861af402d91190e2602c401789b912b2507c0c3809d022664dca948c16813b1f7c04c80c10e422a9420f80c30d7a016c88c8713016200bc4dc8959283e061c65a85170792027470b402fa83e061cd3c89c5088637fc77f941f0fb23d543a38235197a00bc0f989750c4232d2058c0c1016254a460740b1819202640608aa5083e030c35e805b18aa4464a0f9a4d1cfa37fc2218713283e1f647aa80b10d2a69dc17940c981320304552841f01861af402d8c552232507cd268e7d03c237fc221834d051a26dc470941a8187507c6608c6d1a561cccb3880ca81830264a0f80c1198231b468e8d2b088e2a6c32d8733137626dc47080c30192032e02d8bb28193157cd11855709ba17bc0b796b881870264a0f80c1198234ac6368a9b1372347432d83510fb23d543cc937a8183000c04c86bd15da1c34a0f87d91eaa016c88c80c1018662fc34a84f5149d030e4f780991eaa507c06081f3317e02c41a98a4f088616f2060c9ef0132507c7448dff34d902c60f98747046a0d4a055c829013220c200ec4df0c1a1e5400e87f102de26b44858bcd0a11029e14582911745028e0f095d3283a194c32a944d19d2170429e8d1d005600d2050c037002d02762e28cc0813706040014099904a0104001409782ae0524b85402f8e7e13bc4e498e3005e12ac12b40958f1e1ea400a8b07069235ca01ec7910f521f6430e8563082600f477140918ac20d7201ec7630eca00f2047c5591cee0d241028396811b22c49d1865b051a1084918921b27ae33543a584fb3445021e3a3802e80ff60ec12d406f815201ba03ec07f17e648fc5f2807d17da2fbc74489970f52000c3c78a13165202a45f586af28e6035203ece89154a2fbc03f8bf300fa54145f5990514262f6c1a6843d179501fe41293f680fb4bcc5f08003100a63240b785630fb601f46648431179e0f243da8b2d14262fa203ec16f03c2016cc88846480f32fcc0328bcf0f6a2a72038cbe30c420c8c001406fa60612bc0629a190a6a16dcb07865080cb01949828beb00de18a430f80ed17c501be0018be700ca01bc5f18621064501be98280a917d50196aa08bee80bb2f0c677861d19f900c67568392804b00c41579217053a0a841b28d6e803f158c30e860525c6265448c878f278e075c5839381002a161c139834d06ae5822003c7b11491000e00f8b47169a001c5a78003167e522c5a5401f804a0194598801f16861f8c0038b4f0f2a000c02e8b4d03ae2c943ad8b4109f201bc3e098ed2a422d2c19f90a7000245ea032c025003e04545a140258006001c02e8b4f0f2a019400f8b4300de0092032c01f16860194c768b25169a075c598818d2645019600f8b431636001c001805d16960194d28844332a628d2032c003000e01745a78b3f0f2a4fe44d58b4d0fae2d0400084f90ac201863d68f292539007e0018b3f000e2d3ca5b801f0e8601945898061003e1f840018079163610b41a298bd0d120a24231807080f3000c59f89a5263225b44d5856316962d3403c8b49143a23041c28b2480f3000c0038b4f0f2a1f5c02e89cb138e5524027406580ca007a030c01f1616018414580651625018600f8003167e001c5a780610886019458994b700e3000c59f8007169e1c6c4d6873911822d22032c007169e000c59f8b4d18ee000c59f84df000e2d3cc46816f31da4c8c2414061803e000c59f84df000e2d3c0308065296e269498c988d02de4c8a032c01f1616000c59f8007169e2c4c0328d63001252dc589801f00062cfc0038b4f0e3626b44d2896f0e724c645a4896d143a0ab474e8b4a80cb000c59f8007169e1c6c71e89ad0e722d243de873d08be2d2a030cb0b0bc6000c59f8007169e1c6c3ca805d1662287c1f2853900c226b41a88b2531da287439c8b12803f000c59f84df000e2d3c38d87d700ba2d4400f8b130e7601945988379052201c45858a1f282a143497a40718006001c02e8b4f00ca2cc400f8b13167e1c6c1bc807d16362d4439d8e6f16821e541a28b4b0ef6024c5a44065803e158c0038b4f0f2a000c59f80651d4a3852032c01f00ca2c4c0038d6300122d440038b4f0f2a000c02e8b3f00de331c1e88b4102de2c940bc942a80cb2c4c5a88003167e001c5a7871b0f2a2a5c0678e3d168205bc4d68e1512de2c2c1458739169254cc5a586a9214e159a00fcb51000e2d3c3ca800300ba0194038801f143e34fcd4089c316960c9c35499f680e301945a88003167e137c0038b4f0e3602c459287b500e201e4c46816f2c1654443a38d630e4a087a03cc003167e001c63b8b4e80e3158c3ca87d7019e) (ReplayFast.packedGroup 6 0x1814768402b800a030c685836d105e5134046401997460ca45ed40158f521e4458393c7002a18141b9803d0dca12a2009d9731a090016002802b02fe0064695800500261bc4ceb86bc80270014021801900b6004c4f7843733b211747064013800a00acae9801925de560c009801700b63b5c017804713dd00be1f5898f1dba00fc01b85651a561eb4ab883eb005e31ac4c7834b1db63de44498bb11a36230c15986d680270c9c00c802b2b060014ae9805b067e37744d0898f0026011e015845700f9010e01580051632006401580052b06574c02d8ed7008e010c0578bb1184a346c682820f15c5010e0158005008e560c72c83b7008623341499203242214047c940478032339a021c4d52fdd006602380050c9e00649f88d4100bd0066002802b0032011c2df805b0fbe1dac3fc881b103e1bf43a280430159011e01580050002153c11c402b800a00ac32a81e1000500d68d490870bce469a015c02b013a000a015c05b00ce01c4023808d006a32fc01a802b0f1214f403380470e6632ec6608c1701662e8a01ac0850e66011c18b8035051a00ac3c4806700e21f6c002856300060f241a681e10aa2029c05184df0c161ea4d6c4085806a34ac0338071008e1ea42b18d1b184a0b842a885de806b019c03885e3008e2ecc88c8085176100ae05c86490b82011c033802b000a1fec394870b0ffe4fc429e80710fb6158c21b808d014e137c30580351e72308468e8125333232ec3d48733069a3a4a053cce319d2306467380a7174902e6023800527e26744002805f80be682424491dc815b3dd400b408d80c6348203ec005249901de3998a210e9d01c6001809d000a574c1e4807103c2016c0238005196e0d346808ba9051a1084682941d19be023471b88e51b22100c57a840880e300145324067800a574a023c005289900fe19f8ed5002d00be3c687911889003e06b80ac800b00bc0078067008e01dc03e8aa500b60c5c01f80b1010a000c3d4802b079207840538d0119760d3421080051606238c4dc8070814f1ea439986b51b7625249d1897f134502165d68b8917522e8cd3599352d9e2e0c0428002807f01f4552800f00ce011c02d8077005e2ecc68e803f0162330201fcd07184e2a0453e873308420bfc46f800319f201c447281c7116200fc5f7407d80fa032c21b807700fa107c0238067005e016c3c787a917122ea45d1834d0ac615d40018b83010a0d746f48bae810b18840e38ba680fb107c00780770e66011c033802f0e2601f400183c90f3a029c3d48437196e02e40428bdb0c420ca465a80a9022632f4b31817506e202fa05cc0b90c42071c65a40b98f521ccc97598bf1965029e21b8cc0810b01dc0079a79137601f4154873300ce10dc60b8bdb326a029c1948085197501f600180b926a626fc471895911ca25bc033800f0e2601dc3998047005e0f240f0879d00fa341c3d489c515f2396c35486af2bb6340a03ec06707920d343ce80b926a626fc47188e5051a003c03b8733005e158c46f80c1038e0324b67807c819322c4154841f17de3d4401f80851a3903063ec8cf92d9e54945f18de919e902e6033828d001e1c4c20f80770e66011c017862900060f240f08071069a58fc05c89bb137211244b7892712b203040648be317de088c5028a010f6618841ee8bf715fe17140428b0309761b0414780bb298a3992064c41f051a019c00183c9069a1024b1f81e115e903064dc834d0fb233bc57c82b51bd2340a038c28d079207841a6963f0172102422184491d6e05bc0e480dd00e101de0238067001e00bc04c8d3318561e3c68587db0ac6018c69087210f3e2a9420f805b176e284c662834d051a000c03b8cfd0f5a17142fc8d291bd20cfca698bf30e6a0214472891f133a22542048d0d0bce3ae203bc02f00ce011c04c8d0b00c63484552807719da016c699878f083e284c6628c2b069a2edc00181e10ac61f6c05c88e32a4a541469440b9851a0d34b1f84090886658a042c713083e22c44b7866d056d01de04c807b09ee026403380471a16018c6908aa5083e1e7c3908d33185600bc1548a13198a0d3414692d502de000c0f09911013233141a6828d25aa000c0b7860b00ee33f4a3188e30392110cb1f4077a49e1192023d23f008e0264185991300ed011e91f856d09ee011cc7d8495091e2a942688651033a6502023c4f7019a543402d800f005e0264cc3923d008e0cfc1bc8469045237ec12899b905261b2c7449161238e0ca45bd4047a47a1ddc2779987005e0d8c02d806701a21d1c1269851053a1fdc390969d042e08bc1e69593010a5f2c0234067819e000c02d800f005e035406d9529324207840338d07017234746748de9074a0a4c50140678a2e1c2c37c86f12a5210f439980c90f521e3c0338de930e20a4c6fa83d32cc60c9c34e40678f52145c3859529087a0d6411180c1196e019cb6740c1aa52088c28b870b324210f406084490711036e06d800281ab000c06a80db8a2e060ccb540d5805e000c22d8443019e0d6402d800f01721ea44e280d517521c4c21e952900cd035628b870b018327143d483590a2e10f4a9499210de2328c1118ce31d1e030205cc05b067e003c0678733005e000c064836d0c5233045d98d071ea20a3438995293242078468e8ce90cb602e43058aa102f642aa067c099001e)))) (q (q (ReplayFast.packedGroup 6 0x26dc2118d6b269a48da01bc0df015a00fc19f80171b0200dc072957081df039c07781611a0d03be0778c270086039c219804d064e4c7467480f5003626b43cb80f117de1cd43878433064e3ce46f182eb05da44fc7e9970112be395c95340f58c1e369c68340f188664af49ac99ad18da110ca0f9a870c1e091c68340ef81ce03b604d855a81d70aa407340e98e0a012a073c04d05cd023e040800280df0134047402f805e01ba072c79729d502b605682d481c702a407640e1a0e203849348eb481c305049038a8f035e06dccef920f244a507c30e85c91a0d0016002815080b3001402c40df800a05c2069c00501a5036e00282a481af001411240d5800a08c2068c0051e15033e00281ca819700149bf40c9800a0482060c0050cb102fe0028d9a8173001461640b3800a3532058c0051a8902b600293e6815700146b840a7800a20b2052c0051a3d028e0028bb481430014675409d800a2a2204cc00518dd02560028bf0812700146af4091800a363a043c0051a4d02160028daa81070014656407d800a36ca03dc005198501c60028d3480cf00146964063800a30a2030c0051865017e0028d5480b70014396405786d200ca026c0050155012e0028d14808b00146844043800a34c2020c11517c9000623c834d084615843ce80430f5a01140008040808b1b7c3758d8a80831f5c3ae84090db2497a000c00102de6502000c00100861eb423c834d08461f5c2b0879d00821b6436d937b13561fbc30680708083000402187ad08f20d3421185612c42362c4d286eb24b2100c0388b7d283d000602181d70b8a1eb40208eb508f215842c680990002001423c858d0f3a15840208eb500861eb42e281d7008a108c1a687d70db24dec4c489ab132e1fbc0a898a2808b02641a6842300021b6c2218821103e1bf47664001a90e362c32e8f310002327a021c0411d6a11e42b080430132521c02587bb008a362c32e8b6280971584650865d0f6e362c022c70f1a55010e23c8045008632bc5be8c90808b11e41a684230ac21e740228caf0f6667bccc384fc808b11e4021c8f5283d010623c84230ac21e742c686290b86184cad185d7135601040218f290071010e2c680430f4e392465787e1008a110cb9b40458846568c4d5891d0f3a184c64a8481134a496498c85c3069a100c4cd966b0dda2f545ca80831922611c63d84bf18ce13bc60a40438846568c4d586130b860d343eb85610f3a3ca49bd404188f2184c21195a3135615843eb858d0c52175c2e18060807b015c06293032a6604dc328827b047500be0499303095e084a015c0990a3100a600284a11a69009e0028044804700140f5401f800a33ea00ac005057d004e002804080130014416804a800b000c0d480051d6a0054009800900b6010c5d98b89087a025200ac00900b6030c5d4401380f600260049921005200240028eb500261c9c00f8015005664840028d9d0099007e3c793c70c0a158c3d4861d25c6008c48c853d005e120499c4013801264840134009800a3ad400f803d0012009c21e80c3000a1f7c6778cdf1a0e2cbc308871f278e0cec2af805f1a02004c088405f8fbe0cec2b585690186341c66f872124ce06cc02f8d0502ee340c39e99cf000a1f7c04380a480bf00144174009807a007c0028eb5004e10f400480c319de341cd0a80c319be0fd43df806700c666c468040278186010c60e401f803e02c4013401f80be01f404280050086305c61387a9003d021603e802b010901f602f802b007a01f467e843d012a33e203ec02700be00ac03e81c7000501f621e805b000a20bc03e8095013d023e19f80a08053010c61340278052017c04780270056507a013c027012210f404a8d2a8123158cd2e893b137a1874483931518cd009e10080271a55023e021805f011e00a4613861d1bf200149e381852732009c608408f810a010c23c8e010005018e390815e8053010c60c80051d6a10f4031805b19da00a40014063812a33a2026c063189100f60028eb5009a030c0218c1d0c3618142c6803c809b01342b2861b0fb600242c68b6b0c0a023ca038091126e4c64390946312966b4c695408fb24210f46738ce90f5a54a40478ce28123186c9cc8d1d0efe346a026d9210186337c68280c316ce00ac6854049809a01242d24085808630aa03ec005067e3d44417801680e32cf468540679a0a543465f401180221a82021c0150006661c68380051a26181402d804300520014023c82f241d010e30e80291a6500f600285d716d6481200ac015005706a400140158056030c002803d00be00540218cb6802b00ac02f800500860d34015805f002a011c06180030f2237a4681806700ba024467740678006011c0e3801480cb1f6490e94cd1125017e0028eb4802b00f402d802b0f52001400a8bab1972383c5f34015802a011c01e802b0f52030c032805f196e0c545ed4065b402019202fc015005600f40618af9146e0b0a00ac03d00b600ac06189b711c2019c00a861d196e2f94224805e80cf00145d58cb918b658fa00ac03d0056030c033801515f232da00ac02b000a0052033c02b136e238401e805b0186001400a805f872a32da023c03d0056030c00286c7008625d201ec02b0186000c3c8836d000a10dc2ed8eb508324f1c01e80438c3a005201ecbe503323aa4494402fa78e) (q (ReplayFast.packedGroup 6 0x25bcd73890b0e22150403b808f00b20a64283806700a261bc015804502de0642028c7330f524b344dc8959119e1afc3c883f5055210ac475808f08d6025404e8099069205540284067acb2000a00ec08f00fa02440498d130e66137c30387110a82514c0d08cf9121625bc8cc964335ce02bc354832701de395c891801d00d602fc18c94ee80c3018c1c78c27011e096c21980651b4e02e474f89a5243a2714615405384b6014c3c5879100c1014e14c805300bf61bc00140538002096c66f80530e66096c03386a90d5e1834059805f0e4a01b4a9b84431eca1714a998cdc80db1dcc3bc836128d1019e52880658886015e9ac800280a7023c12d8cec807b0034013401daa460b74d23806c803302b400c802730d2000a00cc003015a26840388733038e37a400f80ab010e006440589b912b2659402140198c420114af681830bfe15bc10e400d800600e4006803d003a00a4026801880530134228801b067e1c3c221809f002e0ca45ca969f136e20f4014923f03123642014c33f002e027c28d811516fa364200cc33f0032005a00ec03d001a00e4221800308aa116c00e8cc518aa32e43098c9c803b013400181e1330e007429e8654803b00340018039007a014c001845503c262fc659870f003a1ccc54a8cb6803b00a400e8cd280a71154387844300a662fc0f98cb3197a1cc4a5b89ad134a25bc90e874f260a044c66d40538a7a010602681de807b0034001805308aa01ea006c039007a000c006800908b60fd4011403d801a00e40388041001a000c2219987008a1ccc02b80a1081a021c0f0803d1cde007a02bd8bf00a7013405640418146003601c8443000601040298733001a019402b8b9480cb014c221845b0f2a019474886131c0e03f428d875b1c59019622d80530e1e110c073804d138a37144db841f107a65f4b0e860d007d014e221934708b62edcd578c70808300e40208bb7000600e40208443009a005c04f8303060e116c02981cd06a231c2029c7952cd6183416783491a16081410180cc80831ccc221800d0e1e0fd401c800300822eac0f08065172a116c0338b8300e668ec4db883d2c3a52dc306805280e71ecc3d88ba7007a2eba033c733001a1c3c4fb8b8280cb000c02bd69f136e20f41a887b50e6600341fa8795155e52dcd5a8053974a644c5e040418e1e110c314882f002e0cfc22d8b952d3e26dc41e961e8073034c001402b809a0422002c7b30c421e5c4f9400181a201047b5800503062af4015847901b63c44ad189a524b23c3c00082c9337631f46e98f44800b001406887951d5201047b5808100721fbc4d2925908f2014c78782c90f7e66ec7a28dd32e6d014e068847900023c3a020c053283e03443ca8107000a3aa47aa983300063ad40f0803d00ae0104221877b000d015e0028107079207847548563283e03443ca8f55007a010402b8c6d00ca0d341b8836f1e1e1fbc9ac802d135a2e545e788b10eda001a032c0d10f2a1f5ca9289ab3552001a02bc34b07ae23d45578cc1089600b45f74053b30e3daa020cc2318d20f5c692403981a2035c2118f0e8037006ccc7801b0072269c5f24039811e2fcc00380951796060400d922b170648ec4d2921d00f226ac3cb82a334ee2f8c6648bcf34322facd4d80388037023c0038443012a01e44db883d00822f2c846923b0036107c5c1825b048e03245f04041812a1c3cb0e860d008100ee2728551141663c4b8085370e7e4b44c5c403981d62e1201bc36700ad0096958809880231de400840218e664c144dd896f116e0bec36f82f9018e0ba4b3a80208027186c321400b80ea1f5c032937b134a03da003c003006e3414009803b00ce1e540038d2f29d633da003c563007618a400980370016019c3ca8d2f136a29ac0038c6b2496348c4db802504d22fb201bda2919ee00dc0098d2e806f00ec2e185610016019c30986290f2a201430f8a450f6601cc053948100ea492449380f30b423cfc01c80968017002c20f8003197e00dc1238d04806f019c0858d2f197e000c01d87950ac653ac5248cf70f6a3324635400b821604340b780670076184c3148795014e1fbc00589a5191a32fc0298003007618a4053810f00ce00ec3148795086600fc01b82c480a700ec314954500a629ac7ab4053aa8a48740018f5730ca0d9c19e84552a8a1f9499f8d230e824b2446581f300a609dc34c86cd31ce051cd74410d80ce00ec3098629021a000c08580a7197e065c848410f8866037a086c0670076184c3ca8d0500060434033803b0c261e543f789a52632546430e8013061e33247ab410d8fde269498c95190c3a004c66c40379992652cbea80a7006d00ee68880670f2a000c085803b1a5e661c682860d15ee019c66481c7015232fc1618d2317be00349848bb10e360b4201dd98703c2019c3ca8d050c1a34bc63587b500760604016810d17da33dc225803d1a462abc98483490e3a50c45d8410d96fa019a01dcc6b1a5e1ed46828067197e00ec127410b8026000a084d5451c2a02b2083d41f01a23aa45be82c8820b000c0c180448197032c03d41038f521f642b094f731460e844c44101aefa1f1c2db84d30ff902e605c860f0c2a30fa07fcc2f256230c207ec669256103ee0f0803c81f31e3435682a680e7184c3ca80730b0d03de3ab94e281e335ccc5140e587fe) (ReplayFast.packedGroup 6 0x232c06e845504ee639c0e440158006005c00980d3002a331200bc00b0006005c00cc5510081005e2f180cf002e000c0698d1707ea004c387818916fa2694678921d153631940e380e318b64c1468740178006034c0098017003234cca0f850f11a5006600980d30055005e009800301a6005630e802a801700e400580130e1e185cb0e89ad1216005c00c89a52632632458b8015015e05bc00181e10349006600b80130e1e002c30b961d134a48744d6896f002a030c68587330ea60c9c00c8cef0f66000c96781e1088600740169a0f3496698459e8249026a08ea00ec44315f236449ac8cb68033004c387800b0c2e58744d6801701860064681846f1a0d00664b780130e1e030c68599ab35c9005e06180191a161ccc52d8a5f001614fc29e80130e1e185cb0e89ab12b224744d6896f002a18a43ca801d005e1cfc67787b30ac2000c0f086510b8202dc25f94ab0b0e340427f804d1a0e1fcc8aa87d3258605640a986a90e9a02ec00b8f6310460d1a00ec0c3003214f4009800b0c2e005468180130006078432885c11aae341a00cc00b0032004c35d88f909be14f438786172c3a26b44b78965134a0054061804d1a66507c00f8d2901521cfc3e28e47003a07846f4874d0ca2005caa3945a803f15e454880130e1e1f5ccad97d3009e6344175874717e5006600580130e1e185cb0e89a5263263240b785630a7a48744d58959123a00543ca8a430006078432885c10b0a120400c81e1005e11fc0118443039261b406c801e8047004c4e2877b1a49007e0f084431e0a64b404480328033013429e81e10ca217040098cf90fe61ea44e28e4d08861d340e4986d1666005a00aceb500261c3c00586172c3a26bc41f80c3105e15044fc8e0b0032000cb7980148033017435d924919dd004e00180d300e2010c00c804b0046007c009861f0d520652011c0430032012c03887a9004626e44ac93810c021aa4a998086804728dc02281052449006602180710e66013402389c5004a110c00f8003004600644ce80c512ca021c46c80ad0036032a023c071137225640238023003d011e02199a10025008e021878f0f52013400c85c1018a01443e74019a4d2000a009c0710e66008c009800b004a26dc9798e310031009646f80188047010c57f801981860112009c04300e2013435a86af014a021c39180131d6a006400d80ad0e8207fcb1e80028033013401195910031004e02186af010e1ad405285c50ac216343c787a90fb20134314861f30f2175c4dc89b7137a3cc4493895926f620f408180130692009402280192bb6022cd17809500c6036c05e807a805718a44178613241d002631485e30c12002200ac00b0a8218a407091fd025216dc77b8a8e8017001c01c8ced000e030c0508733002a002c22197b519bd002e0058003002a060405087950e1e1ccc91594e900565f04b4a87b50f6633746648c7a802b002c0018181002a2014029882f008e110c91582a300b6012419e806880a7002c0298002805300a4cc74053803601340168049867e012200ac0030016005422180a10e664d64cc7802b0f2a2a144d2921d00a6332466e87b316fa047466f40538016015401680150886002c9ac8053001600540c0844326b20154c3287790ee60284cc7802b0f2a2a144d6896f05461c3c193980b0ace1aa4c52946f1f3e232a02ac015100a3aba029c805105e002c00b92c930910126c248016802b0054023c00301421e54005804719be3b24123841f356a317a023c0a10f2a002c30e86210c1a3374d43877b199231d407d8c78802b02843ca800b158629bc20f8da719bd002e001800b00a6011c66e81410202030c00a8cb30142337c0608be119d21cec2248c0914e651ec5d2838f297e338a023c0c301422df466f40158006376402980a1038e2df466e400b9966011c001844900a602846748ce117c21e2c005801507a6012466e861f13b6265490e8de906ed0126659804708922f8400181c700a500560508cb308922f84001805306b208b466e861f1bd2339439b80f919c6660c5dc99a51749002e65980470006112402980a1183233845f08015069a002c0e38cdc80171e543d985610c3e002a023c047014232cc02a80e5184e55044db883d01fd011e02a804919ba014c402875b0162011a02aceb50092337430e80033452337a024c0490c42187c0618d3a80931ecc050880f137226f448e8927107e1e542b080491d6a170c4ff8613249249042c5805519d1014e62f8cb3030e33a2015cc1921e20282004c08f105e006c004803f01be0b9c30e857a804357a4c79401d80e233f467688971a65006e07680070136023c00d943106c2507a00dc01b0f2a096c00e80650866008414c805e804333a407a9a8718d900760338065003a006c4e289b7107a52da00ec01b0f2a096c219801d138a26dc41e9aa91b4e014a00ec43308864d64b2f83da80370a6402f802b02c2096c00e80910126020c02b86a900b218840018cf926b2596400d80d52a66110c0778021010901663da816101221ccc9754057803a020c01587b504b6024c388800326b2596422180ef10290076000802b00c21e44399801d00064d640f08443009a11b47b240518d5e021a00ec01d0057023c038401d84b6028475a805704b6058405887330866096c0308161003a1ea422192cd1376))) (q (ReplayFast.packedGroup 4 0x3404710921b1a061aa43a08010801b0034cc74009800a000400a800330d2002200ac01b000b030c01c80050002002c0098d0b002a20bcac88ba9181254240014015807200046858733000a004c3878d0712ea00541b6842307de58840138dc517ca26b40018443052a25944b79989002d00560008d070016004c00a89ad1d3e1b54067959117810056000803912ea30741ac8d0b1a0e1ea4009878b000a25944b78015175200fcd1a8003007a26ac4ac99ff002f236468140158002341c00580130e1e022c21c8d0132e6370c2b3839115f10026026803e800b00040618cb68003002c0048017000232e400c80028003001400a804d00060604664800107d600d200ac01300360054c6c8002802b023c0148002800b023c2f1800b0026139400a801d04b600142a8801f174e306c91d89a5243a3adc723932100dd007e5be8012800b004c0048cf101d2001460f401d80260054004801d16fa33c200ec42f06b6002c27280132b221544010801f00760a7ccf4942b033600c43284015811e004c3878cfd002a0d6c21781891356256400e401f811e4c840144015811e002c0048d172b222edc2a88013185648ec4d688b1002900760788d32802b023c0058013011a30ac39180b5084e575415c8bf28013002c0098003002a01fc0c080092592) (q (ReplayFast.packedGroup 1 0x14cfd8005002a000c0068181011e000400580130e1e342c5d487330012318c3da8b61183a1e5c91d9471135a06649d1800f2c7a0cf43b9803729e6) (ReplayFast.packedGroup 0 0x70016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41104 : (runProg 6 (evenMask 217) (s41104,get4 s41104 0) p41104).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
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
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [1] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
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
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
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
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5983 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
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
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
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
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6405 := (m.poolC false [18, 27] [48] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h42 h64 h74 h78 h96 h103 h110 h111 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u39 := (R u103 Z1977 103)
  have u106 := (R u42 Z2136 42)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s41104 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3208 u110 110),(R (R Z7106 u64 64) u74 74),(R u1 Z4 1)⟩,⟨(R u65 Z854 65),(R (R Z4201 u32 32) u96 96),(R (R Z7841 u64 64) u111 111),(R u65 Z854 65)⟩,⟨Z1464,(R Z5289 u124 124),Z1464,Z1464⟩,⟨(R Z2346 u110 110),Z6094,(R Z2346 u110 110),(R Z2346 u110 110)⟩⟩,⟨⟨(R u68 Z169 68),Z3441,Z7337,(R u68 Z169 68)⟩,⟨(R u68 Z1012 68),(R (R (R Z4459 u32 32) u96 96) u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1712,Z5473,Z1712,Z1712⟩,⟨Z2602,Z6370,Z2602,Z2602⟩⟩,⟨⟨(R u68 Z372 68),Z3647,(R Z7518 u110 110),(R u68 Z372 68)⟩,⟨Z1155,(R Z4724 u124 124),Z1155,Z1155⟩,⟨Z1939,(R (R Z5626 u32 32) u96 96),Z1939,Z1939⟩,⟨(R u117 Z2747 117),Z6578,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u78 Z628 78),Z3829,(R (R Z7682 u110 110) u111 111),(R u78 Z628 78)⟩,⟨Z1311,(R (R Z5054 u15 15) u124 124),Z1311,Z1311⟩,⟨(R u42 Z2151 42),Z5818,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u121 Z2942 121),(R Z6860 u111 111),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z3261 u111 111),(R (R Z7136 u64 64) u74 74),(R u65 Z25 65)⟩,⟨Z903,Z4294,Z903,Z903⟩,⟨Z1505,(R (R Z5346 u32 32) u96 96),Z1505,Z1505⟩,⟨Z2413,(R (R Z6158 u74 74) u111 111),Z2413,Z2413⟩⟩,⟨⟨(R u65 Z208 65),Z3496,(R Z7422 u64 64),(R u65 Z208 65)⟩,⟨(R u117 Z1065 117),Z4590,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z1790 u39 39),(R Z5500 u124 124),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2660,Z6430,Z2660,Z2660⟩⟩,⟨⟨(R Z436 u74 74),Z3713,(R Z7574 u110 110),(R Z436 u74 74)⟩,⟨Z1179,(R Z4951 u15 15),Z1179,Z1179⟩,⟨(R Z1974 u110 110),(R (R Z5642 u32 32) u96 96),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u117 Z2784 117),(R Z6658 u110 110),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u78 Z692 78),Z3866,(R Z7726 u64 64),(R u78 Z692 78)⟩,⟨Z1344,Z5101,Z1344,Z1344⟩,⟨Z2212,(R Z5859 u120 120),Z2212,Z2212⟩,⟨(R u121 Z2979 121),(R (R Z6900 u64 64) u74 74),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3339,Z7195,(R u68 (R u65 Z64 65) 68)⟩,⟨Z941,Z4364,Z941,Z941⟩,⟨(R Z1548 u96 96),Z5396,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2476,Z6242,Z2476,Z2476⟩⟩,⟨⟨(R u78 Z269 78),Z3550,(R Z7452 u64 64),(R u78 Z269 78)⟩,⟨Z1105,Z4626,Z1105,Z1105⟩,⟨(R u4 Z1834 4),(R (R (R Z5518 u32 32) u96 96) u124 124),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2684,Z6494,Z2684,Z2684⟩⟩,⟨⟨Z538,Z3750,(R Z7630 u111 111),Z538⟩,⟨(R Z1231 u120 120),(R (R (R Z4982 u15 15) u32 32) u96 96),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2044,(R Z5683 u120 120),Z2044,Z2044⟩,⟨(R u117 Z2845 117),(R Z6710 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z748,Z3915,(R (R Z7765 u64 64) u110 110),Z748⟩,⟨Z1381,(R Z5179 u120 120),Z1381,Z1381⟩,⟨Z2242,Z5966,Z2242,Z2242⟩,⟨(R u121 Z3038 121),(R Z6991 u64 64),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3385,(R Z7271 u64 64),(R u4 Z152 4)⟩,⟨(R u4 Z973 4),(R (R Z4440 u32 32) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1599,(R (R Z5434 u32 32) u96 96),Z1599,Z1599⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6318,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨Z334,Z3591,(R Z7482 u64 64),Z334⟩,⟨Z1125,Z4671,Z1125,Z1125⟩,⟨(R u53 Z1888 53),(R (R Z5591 u32 32) u96 96),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2726 53),Z6537,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z566 4),Z3786,Z7658,(R u4 Z566 4)⟩,⟨(R u121 Z1274 121),(R Z5028 u15 15),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 (R u42 Z2086 42) 57),Z5707,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u57 Z2922 57),Z6791,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u78 Z788 78),(R Z4116 u15 15),(R Z7813 u110 110),(R u78 Z788 78)⟩,⟨Z1418,(R (R Z5235 u32 32) u96 96),Z1418,Z1418⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z6028 u64 64),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7064 u74 74) u110 110),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3231,(R (R Z7114 u74 74) u110 110),(R u1 Z10 1)⟩,⟨Z875,Z4220,(R (R Z7847 u64 64) u111 111),Z875⟩,⟨Z1472,Z5305,Z1472,Z1472⟩,⟨Z2351,(R Z6110 u74 74),Z2351,Z2351⟩⟩,⟨⟨(R u68 Z173 68),Z3469,(R Z7361 u64 64),(R u68 Z173 68)⟩,⟨Z1023,(R (R Z4463 u32 32) u96 96),Z1023,Z1023⟩,⟨Z1735,(R Z5477 u120 120),Z1735,Z1735⟩,⟨Z2609,(R Z6386 u110 110),Z2609,Z2609⟩⟩,⟨⟨(R u68 Z379 68),Z3674,(R Z7530 u64 64),(R u68 Z379 68)⟩,⟨Z1161,Z4731,Z1161,Z1161⟩,⟨Z1948,(R (R Z5630 u32 32) u96 96),Z1948,Z1948⟩,⟨(R u117 Z2752 117),Z6606,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u78 Z633 78),Z3835,(R (R Z7686 u64 64) u111 111),(R u78 Z633 78)⟩,⟨Z1325,(R (R Z5075 u32 32) u96 96),Z1325,Z1325⟩,⟨(R u42 Z2161 42),(R Z5825 u124 124),(R u42 Z2161 42),(R u42 Z2161 42)⟩,⟨Z2946,(R Z6873 u64 64),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R Z7151 u64 64) u74 74),(R u65 Z29 65)⟩,⟨Z913,Z4311,Z913,Z913⟩,⟨(R (R Z1521 u14 14) u32 32),(R (R Z5350 u32 32) u96 96),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2454,Z6178,Z2454,Z2454⟩⟩,⟨⟨(R u65 Z218 65),Z3505,Z7429,(R u65 Z218 65)⟩,⟨Z1076,Z4598,Z1076,Z1076⟩,⟨(R u103 Z1802 103),(R Z5504 u120 120),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2666,(R Z6446 u64 64),Z2666,Z2666⟩⟩,⟨⟨Z493,Z3722,Z7586,Z493⟩,⟨Z1186,(R Z4958 u15 15),Z1186,Z1186⟩,⟨(R u103 Z2007 103),(R (R Z5646 u32 32) u96 96),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u117 Z2788 117),(R Z6673 u110 110),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z3875,(R (R Z7731 u64 64) u111 111),(R (R u78 Z702 78) u110 110)⟩,⟨Z1349,(R (R Z5119 u32 32) u96 96),Z1349,Z1349⟩,⟨Z2219,(R Z5865 u120 120),Z2219,Z2219⟩,⟨(R u57 Z3000 57),Z6934,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3353,Z7209,(R u4 (R u1 Z90 1) 4)⟩,⟨Z948,Z4374,Z948,Z948⟩,⟨Z1568,Z5407,Z1568,Z1568⟩,⟨Z2498,Z6262,Z2498,Z2498⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z3568,(R Z7464 u110 110),(R (R Z303 u15 15) u39 39)⟩,⟨Z1113,(R Z4634 u120 120),Z1113,Z1113⟩,⟨(R u68 Z1848 68),Z5530,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2696,Z6506,Z2696,Z2696⟩⟩,⟨⟨Z544,Z3757,Z7635,Z544⟩,⟨Z1235,(R (R (R Z4986 u15 15) u32 32) u96 96),Z1235,Z1235⟩,⟨(R Z2052 u39 39),Z5691,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2865,(R Z6730 u64 64),Z2865,Z2865⟩⟩,⟨⟨(R Z755 u111 111),(R (R (R Z4070 u15 15) u32 32) u96 96),(R Z7778 u110 110),(R Z755 u111 111)⟩,⟨Z1389,(R Z5191 u124 124),Z1389,Z1389⟩,⟨(R u42 Z2254 42),Z5981,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨Z3061,(R Z7021 u64 64),Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3412,(R Z7282 u64 64),(R u4 Z156 4)⟩,⟨(R u4 Z982 4),(R (R Z4444 u32 32) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1603 u96 96),(R (R Z5438 u32 32) u96 96),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6330,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u4 Z341 4),Z3596,(R Z7486 u111 111),(R u4 Z341 4)⟩,⟨Z1129,(R Z4683 u124 124),Z1129,Z1129⟩,⟨(R u117 Z1905 117),(R (R (R Z5595 u32 32) u96 96) u124 124),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2731 53),Z6545,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z589 68),Z3793,(R Z7664 u111 111),(R u68 Z589 68)⟩,⟨(R u121 Z1280 121),(R Z5035 u15 15),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2123 121),(R Z5798 u120 120),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2929 57),Z6821,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z809 u96 96),Z4126,Z7821,(R Z809 u96 96)⟩,⟨(R Z1441 u96 96),(R (R Z5241 u32 32) u96 96),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2304,Z6042,Z2304,Z2304⟩,⟨Z3178,(R Z7075 u74 74),Z3178,Z3178⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3235 u64 64),(R (R Z7124 u74 74) u110 110),(R u1 Z15 1)⟩,⟨Z885,Z4254,(R (R Z7851 u64 64) u110 110),Z885⟩,⟨Z1485,Z5321,Z1485,Z1485⟩,⟨(R u42 Z2359 42),(R Z6126 u74 74),(R u42 Z2359 42),(R u42 Z2359 42)⟩⟩,⟨⟨(R u1 Z180 1),Z3475,(R (R Z7394 u64 64) u110 110),(R u1 Z180 1)⟩,⟨(R u53 Z1038 53),(R (R Z4467 u32 32) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1761,(R Z5485 u124 124),Z1761,Z1761⟩,⟨Z2623,Z6402,Z2623,Z2623⟩⟩,⟨⟨(R u1 Z395 1),Z3690,(R Z7553 u110 110),(R u1 Z395 1)⟩,⟨Z1165,(R (R Z4917 u15 15) u120 120),Z1165,Z1165⟩,⟨Z1957,(R (R (R Z5634 u32 32) u96 96) u120 120),Z1957,Z1957⟩,⟨(R u53 Z2756 53),Z6622,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z638,Z3841,(R Z7696 u64 64),Z638⟩,⟨Z1336,Z5083,Z1336,Z1336⟩,⟨Z2191,Z5837,Z2191,Z2191⟩,⟨(R u57 Z2950 57),(R (R Z6882 u64 64) u111 111),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z3316 u96 96) u120 120) u124 124),(R (R Z7162 u64 64) u74 74),(R u65 Z33 65)⟩,⟨Z917,(R (R Z4320 u32 32) u96 96),Z917,Z917⟩,⟨Z1533,(R Z5359 u120 120),Z1533,Z1533⟩,⟨Z2459,Z6202,Z2459,Z2459⟩⟩,⟨⟨(R Z249 u14 14),Z3531,(R Z7433 u64 64),(R Z249 u14 14)⟩,⟨Z1088,(R Z4608 u120 120),Z1088,Z1088⟩,⟨Z1815,Z5508,Z1815,Z1815⟩,⟨Z2672,Z6473,Z2672,Z2672⟩⟩,⟨⟨(R Z518 u15 15),Z3732,Z7599,(R Z518 u15 15)⟩,⟨Z1198,(R (R (R Z4966 u15 15) u32 32) u96 96),Z1198,Z1198⟩,⟨(R u103 Z2022 103),(R (R (R Z5650 u32 32) u96 96) u124 124),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u53 Z2807 53),(R Z6685 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z733,Z3879,(R Z7744 u110 110),Z733⟩,⟨Z1364,(R (R (R Z5123 u32 32) u96 96) u120 120),Z1364,Z1364⟩,⟨Z2230,(R Z5871 u120 120),Z2230,Z2230⟩,⟨(R u57 Z3010 57),(R Z6958 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3372,(R Z7234 u110 110),(R u68 (R u65 Z116 65) 68)⟩,⟨Z958,(R Z4410 u124 124),Z958,Z958⟩,⟨Z1591,(R Z5414 u120 120),Z1591,Z1591⟩,⟨(R (R Z2502 u110 110) u111 111),Z6286,(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩⟩,⟨⟨Z315,Z3579,Z7472,Z315⟩,⟨Z1117,Z4642,Z1117,Z1117⟩,⟨(R u68 Z1857 68),Z5564,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z2716 u124 124),(R Z6517 u110 110),(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u4 Z551 4),Z3762,(R Z7639 u110 110),(R u4 Z551 4)⟩,⟨(R u57 Z1248 57),(R (R (R Z4990 u15 15) u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u103 Z2058 103),(R Z5698 u120 120),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R Z2881 u64 64),(R Z6740 u74 74),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R Z4089 u15 15),Z7801,(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨Z1393,Z5215,Z1393,Z1393⟩,⟨Z2267,Z5998,Z2267,Z2267⟩,⟨(R Z3074 u64 64),(R (R Z7031 u110 110) u111 111),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3418,(R (R Z7289 u64 64) u110 110),(R u68 Z161 68)⟩,⟨(R u4 Z989 4),(R (R Z4448 u32 32) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1680,(R (R Z5442 u32 32) u96 96),Z1680,Z1680⟩,⟨Z2581,(R Z6338 u111 111),Z2581,Z2581⟩⟩,⟨⟨(R u4 Z351 4),Z3613,Z7502,(R u4 Z351 4)⟩,⟨Z1135,(R Z4698 u124 124),Z1135,Z1135⟩,⟨(R u117 (R u103 Z1913 103) 117),(R (R Z5618 u32 32) u96 96),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u117 Z2737 117),(R Z6554 u110 110),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z618,Z3800,(R Z7672 u64 64),Z618⟩,⟨Z1290,(R Z5041 u15 15),Z1290,Z1290⟩,⟨(R Z2131 u106 106),Z5809,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2933 121),(R Z6826 u111 111),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z4140 u32 32) u96 96),(R (R Z7831 u64 64) u111 111),(R u1 Z819 1)⟩,⟨(R (R Z1445 u96 96) u124 124),(R (R Z5245 u32 32) u96 96),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2316,Z6058,Z2316,Z2316⟩,⟨Z3183,(R Z7080 u74 74),Z3183,Z3183⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3246,(R Z7131 u74 74),(R u65 Z21 65)⟩,⟨Z895,(R (R Z4263 u32 32) u96 96),Z895,Z895⟩,⟨Z1497,(R (R Z5340 u32 32) u96 96),Z1497,Z1497⟩,⟨(R Z2372 u14 14),(R Z6142 u74 74),(R Z2372 u14 14),(R Z2372 u14 14)⟩⟩,⟨⟨(R u1 Z193 1),Z3489,Z7404,(R u1 Z193 1)⟩,⟨(R u117 Z1058 117),Z4490,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1765,Z5494,Z1765,Z1765⟩,⟨Z2646,Z6410,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z427 65),Z3707,(R Z7562 u110 110),(R u65 Z427 65)⟩,⟨Z1172,(R Z4936 u15 15),Z1172,Z1172⟩,⟨Z1969,(R (R Z5638 u32 32) u96 96),Z1969,Z1969⟩,⟨(R u53 Z2760 53),(R Z6642 u111 111),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z651,Z3860,(R Z7711 u64 64),Z651⟩,⟨(R Z1340 u74 74),Z5093,(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨Z2198,(R Z5854 u124 124),Z2198,Z2198⟩,⟨(R u57 (R u42 Z2954 42) 57),(R Z6890 u74 74),(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3323,(R (R (R Z7169 u64 64) u74 74) u110 110),(R u4 (R u1 Z37 1) 4)⟩,⟨Z930,Z4350,Z930,Z930⟩,⟨(R u78 Z1543 78),Z5383,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2467,(R Z6218 u110 110),Z2467,Z2467⟩⟩,⟨⟨(R u78 Z262 78),Z3543,(R Z7443 u64 64),(R u78 Z262 78)⟩,⟨Z1100,Z4616,Z1100,Z1100⟩,⟨(R u4 Z1827 4),(R (R Z5514 u32 32) u96 96),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2679,(R Z6481 u111 111),Z2679,Z2679⟩⟩,⟨⟨Z529,Z3738,(R Z7622 u64 64),Z529⟩,⟨Z1209,(R Z4973 u15 15),Z1209,Z1209⟩,⟨(R (R u103 Z2028 103) u111 111),Z5675,(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨(R u53 Z2819 53),(R (R Z6697 u64 64) u110 110),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z739,Z3883,(R Z7755 u110 110),Z739⟩,⟨Z1373,(R Z5134 u120 120),Z1373,Z1373⟩,⟨(R Z2238 u111 111),Z5947,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u57 Z3014 57),Z6972,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3378,(R Z7247 u64 64),(R u4 Z145 4)⟩,⟨Z967,(R (R Z4436 u32 32) u96 96),Z967,Z967⟩,⟨Z1595,Z5424,Z1595,Z1595⟩,⟨Z2507,Z6302,Z2507,Z2507⟩⟩,⟨⟨(R u103 Z322 103),Z3585,Z7477,(R u103 Z322 103)⟩,⟨Z1121,Z4652,Z1121,Z1121⟩,⟨(R u68 Z1863 68),(R Z5583 u120 120),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2722 53),Z6526,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z560 4),Z3778,(R Z7651 u64 64),(R u4 Z560 4)⟩,⟨(R u121 Z1265 121),(R Z5000 u15 15),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2067,(R (R Z5702 u120 120) u124 124),Z2067,Z2067⟩,⟨(R u57 Z2917 57),Z6762,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z4100 u15 15),(R Z7808 u110 110),(R (R Z783 u15 15) u32 32)⟩,⟨Z1403,Z5221,Z1403,Z1403⟩,⟨(R Z2290 u106 106),(R Z6014 u110 110),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7038 u74 74),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3425,Z7300,(R u68 Z165 68)⟩,⟨(R u68 Z1004 68),(R (R (R Z4454 u32 32) u96 96) u120 120),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u65 Z1698 65),Z5449,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2598,Z6358,Z2598,Z2598⟩⟩,⟨⟨(R u68 Z365 68),Z3635,Z7510,(R u68 Z365 68)⟩,⟨Z1150,Z4707,Z1150,Z1150⟩,⟨Z1928,(R (R (R Z5622 u32 32) u96 96) u124 124),Z1928,Z1928⟩,⟨(R u117 Z2741 117),(R Z6565 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z3823,(R Z7677 u64 64),(R (R Z622 u14 14) u15 15)⟩,⟨Z1300,(R (R Z5048 u15 15) u124 124),Z1300,Z1300⟩,⟨(R u42 Z2141 42),(R Z5813 u120 120),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u121 Z2938 121),(R Z6838 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4178 u124 124),(R (R Z7837 u110 110) u111 111),(R u65 Z843 65)⟩,⟨Z1450,(R Z5282 u124 124),Z1450,Z1450⟩,⟨Z2321,Z6078,Z2321,Z2321⟩,⟨Z3202,(R Z7088 u74 74),Z3202,Z3202⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3209 u110 110),(R Z7107 u74 74),(R u1 Z5 1)⟩,⟨Z859,(R (R Z4202 u32 32) u96 96),(R Z7842 u64 64),Z859⟩,⟨Z1469,Z5290,Z1469,Z1469⟩,⟨(R Z2347 u111 111),(R Z6098 u64 64),(R Z2347 u111 111),(R Z2347 u111 111)⟩⟩,⟨⟨(R u68 Z170 68),Z3443,Z7338,(R u68 Z170 68)⟩,⟨(R u68 Z1013 68),(R (R (R Z4460 u32 32) u96 96) u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u42 Z1720 42),Z5474,(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨Z2606,Z6374,Z2606,Z2606⟩⟩,⟨⟨(R u68 Z373 68),Z3649,Z7520,(R u68 Z373 68)⟩,⟨Z1157,(R Z4726 u124 124),Z1157,Z1157⟩,⟨Z1942,(R (R Z5627 u32 32) u96 96),Z1942,Z1942⟩,⟨(R u117 Z2748 117),Z6594,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u78 Z629 78),Z3830,(R Z7683 u110 110),(R u78 Z629 78)⟩,⟨Z1313,(R (R Z5060 u32 32) u96 96),Z1313,Z1313⟩,⟨(R u42 Z2154 42),(R Z5819 u120 120),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u121 Z2943 121),(R Z6862 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3263 u111 111),(R (R Z7141 u74 74) u110 110),(R u65 Z26 65)⟩,⟨Z905,(R Z4302 u124 124),Z905,Z905⟩,⟨Z1507,(R (R Z5347 u32 32) u96 96),Z1507,Z1507⟩,⟨(R (R Z2423 u15 15) u39 39),(R Z6162 u74 74),(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩⟩,⟨⟨(R u65 Z212 65),Z3498,Z7423,(R u65 Z212 65)⟩,⟨(R u117 Z1067 117),Z4592,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1791 u39 39),Z5501,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2661,(R Z6434 u110 110),Z2661,Z2661⟩⟩,⟨⟨(R u42 Z450 42),Z3716,Z7576,(R u42 Z450 42)⟩,⟨Z1180,(R Z4952 u15 15),Z1180,Z1180⟩,⟨(R Z1975 u110 110),(R (R (R Z5643 u32 32) u96 96) u120 120),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 Z2785 117),(R Z6662 u111 111),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u78 (R Z699 u74 74) 78),Z3868,(R (R Z7727 u110 110) u111 111),(R u78 (R Z699 u74 74) 78)⟩,⟨Z1346,(R (R Z5102 u32 32) u96 96),Z1346,Z1346⟩,⟨Z2213,(R Z5860 u124 124),Z2213,Z2213⟩,⟨(R u121 Z2981 121),Z6904,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3341,Z7200,(R u68 (R u65 Z65 65) 68)⟩,⟨Z942,Z4367,Z942,Z942⟩,⟨Z1553,Z5402,Z1553,Z1553⟩,⟨(R Z2477 u64 64),Z6245,(R Z2477 u64 64),(R Z2477 u64 64)⟩⟩,⟨⟨(R u78 Z274 78),Z3563,(R Z7457 u110 110),(R u78 Z274 78)⟩,⟨Z1107,Z4628,Z1107,Z1107⟩,⟨(R u4 Z1836 4),(R (R Z5519 u32 32) u96 96),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2689,Z6497,Z2689,Z2689⟩⟩,⟨⟨Z540,Z3753,(R (R Z7631 u64 64) u111 111),Z540⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R (R Z4983 u15 15) u32 32) u96 96),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2046,(R Z5684 u124 124),Z2046,Z2046⟩,⟨(R u117 (R u103 Z2846 103) 117),(R Z6713 u74 74),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨Z752,Z3939,(R (R Z7767 u64 64) u111 111),Z752⟩,⟨Z1384,Z5182,Z1384,Z1384⟩,⟨(R u42 Z2243 42),Z5970,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u121 Z3039 121),(R Z7000 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3386,Z7276,(R u4 Z153 4)⟩,⟨(R u4 Z976 4),(R (R Z4441 u32 32) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1600 u96 96),(R (R Z5435 u32 32) u96 96),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6322,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u4 Z335 4),Z3593,(R (R Z7483 u110 110) u111 111),(R u4 Z335 4)⟩,⟨Z1126,Z4674,Z1126,Z1126⟩,⟨(R u53 Z1891 53),(R (R Z5592 u32 32) u96 96),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2727 53),Z6538,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u68 Z577 68),Z3787,(R Z7659 u64 64),(R u68 Z577 68)⟩,⟨(R u121 Z1276 121),(R Z5029 u15 15),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 (R u42 Z2089 42) 57),Z5791,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u57 Z2926 57),(R Z6792 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z793,(R Z4118 u15 15),(R (R Z7814 u64 64) u110 110),Z793⟩,⟨(R Z1419 u32 32),(R (R Z5238 u32 32) u96 96),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2295,(R Z6030 u74 74),Z2295,Z2295⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7068 u74 74),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3232 u64 64),(R (R Z7115 u74 74) u111 111),(R u1 Z12 1)⟩,⟨Z877,Z4222,(R Z7848 u64 64),Z877⟩,⟨Z1473,Z5306,Z1473,Z1473⟩,⟨(R u42 Z2353 42),(R Z6114 u74 74),(R u42 Z2353 42),(R u42 Z2353 42)⟩⟩,⟨⟨(R u68 Z174 68),Z3470,Z7377,(R u68 Z174 68)⟩,⟨(R u53 Z1027 53),(R (R Z4464 u32 32) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1744,(R Z5478 u124 124),Z1744,Z1744⟩,⟨Z2610,(R Z6390 u111 111),Z2610,Z2610⟩⟩,⟨⟨Z387,Z3675,Z7539,Z387⟩,⟨Z1162,(R (R (R Z4908 u15 15) u32 32) u96 96),Z1162,Z1162⟩,⟨Z1949,(R (R Z5631 u32 32) u96 96),Z1949,Z1949⟩,⟨Z2753,Z6610,Z2753,Z2753⟩⟩,⟨⟨(R u78 Z634 78),Z3837,(R Z7687 u64 64),(R u78 Z634 78)⟩,⟨Z1327,Z5076,Z1327,Z1327⟩,⟨(R u42 Z2162 42),Z5831,(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨(R u57 Z2947 57),(R Z6874 u110 110),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z3313 u96 96) u124 124),(R Z7158 u74 74),(R u65 Z30 65)⟩,⟨Z914,Z4314,Z914,Z914⟩,⟨(R (R Z1524 u14 14) u32 32),(R (R Z5351 u32 32) u96 96),(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨Z2455,Z6182,Z2455,Z2455⟩⟩,⟨⟨(R u65 Z219 65),Z3506,(R Z7430 u110 110),(R u65 Z219 65)⟩,⟨Z1079,Z4599,Z1079,Z1079⟩,⟨(R u103 Z1803 103),(R Z5505 u120 120),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2667,Z6453,Z2667,Z2667⟩⟩,⟨⟨(R Z514 u15 15),Z3725,(R Z7587 u64 64),(R Z514 u15 15)⟩,⟨Z1189,(R Z4959 u15 15),Z1189,Z1189⟩,⟨(R u103 Z2010 103),(R (R (R (R Z5647 u32 32) u96 96) u120 120) u124 124),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u117 Z2789 117),(R Z6674 u110 110),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R (R u78 (R Z703 u74 74) 78) u110 110),Z3876,(R Z7732 u64 64),(R (R u78 (R Z703 u74 74) 78) u110 110)⟩,⟨Z1352,(R (R Z5120 u32 32) u96 96),Z1352,Z1352⟩,⟨Z2223,(R Z5866 u124 124),Z2223,Z2223⟩,⟨(R u57 Z3001 57),Z6944,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3355,Z7220,(R u4 (R u1 Z91 1) 4)⟩,⟨Z952,Z4386,Z952,Z952⟩,⟨Z1571,(R Z5408 u120 120),Z1571,Z1571⟩,⟨Z2499,Z6266,Z2499,Z2499⟩⟩,⟨⟨(R Z304 u39 39),Z3572,(R Z7465 u111 111),(R Z304 u39 39)⟩,⟨Z1114,(R Z4636 u120 120),Z1114,Z1114⟩,⟨(R u68 Z1851 68),Z5553,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R (R Z2713 u120 120) u124 124),Z6510,(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩⟩,⟨⟨Z545,Z3758,Z7636,Z545⟩,⟨(R u57 Z1239 57),(R (R (R (R Z4987 u15 15) u32 32) u96 96) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2053 u39 39),Z5693,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2866,(R Z6733 u74 74),Z2866,Z2866⟩⟩,⟨⟨(R Z756 u111 111),(R (R (R Z4071 u15 15) u32 32) u96 96),(R Z7790 u64 64),(R Z756 u111 111)⟩,⟨Z1390,(R (R Z5195 u32 32) u96 96),Z1390,Z1390⟩,⟨(R u42 Z2256 42),Z5983,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨Z3062,(R Z7026 u64 64),Z3062,Z3062⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3413,Z7285,(R u4 Z157 4)⟩,⟨(R u4 Z984 4),(R (R Z4445 u32 32) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1604 u96 96),(R (R (R Z5439 u32 32) u96 96) u120 120),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2560,(R Z6333 u110 110),Z2560,Z2560⟩⟩,⟨⟨(R u4 Z345 4),Z3602,(R (R Z7487 u64 64) u111 111),(R u4 Z345 4)⟩,⟨Z1130,Z4690,Z1130,Z1130⟩,⟨(R u117 Z1907 117),(R (R Z5596 u32 32) u96 96),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2732 53),Z6546,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z590 68),Z3795,Z7665,(R u68 Z590 68)⟩,⟨Z1282,(R Z5036 u15 15),Z1282,Z1282⟩,⟨(R u121 Z2125 121),(R Z5799 u124 124),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2930 121),Z6823,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z811,Z4128,(R Z7826 u64 64),Z811⟩,⟨(R (R Z1442 u96 96) u124 124),(R (R Z5242 u32 32) u96 96),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨Z2306,Z6046,Z2306,Z2306⟩,⟨(R Z3179 u64 64),(R Z7076 u74 74),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3237,(R Z7126 u74 74),(R u1 Z17 1)⟩,⟨Z887,Z4258,(R (R Z7852 u64 64) u111 111),Z887⟩,⟨Z1487,Z5322,Z1487,Z1487⟩,⟨(R u42 Z2360 42),(R Z6129 u74 74),(R u42 Z2360 42),(R u42 Z2360 42)⟩⟩,⟨⟨(R u1 Z181 1),Z3477,(R Z7397 u64 64),(R u1 Z181 1)⟩,⟨(R u53 Z1039 53),(R (R Z4468 u32 32) u96 96),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R Z1762 u106 106),Z5487,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2634,Z6405,Z2634,Z2634⟩⟩,⟨⟨(R u1 Z396 1),Z3691,(R Z7554 u111 111),(R u1 Z396 1)⟩,⟨Z1166,(R (R (R Z4924 u15 15) u32 32) u96 96),Z1166,Z1166⟩,⟨Z1962,(R (R (R Z5635 u32 32) u96 96) u124 124),Z1962,Z1962⟩,⟨(R u53 Z2757 53),(R Z6626 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z639,Z3854,Z7699,Z639⟩,⟨(R Z1337 u74 74),Z5088,(R Z1337 u74 74),(R Z1337 u74 74)⟩,⟨Z2194,(R Z5844 u124 124),Z2194,Z2194⟩,⟨(R u57 Z2951 57),(R Z6883 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3317,(R (R Z7166 u64 64) u74 74),(R u65 Z34 65)⟩,⟨Z922,Z4333,Z922,Z922⟩,⟨(R u78 Z1534 78),Z5361,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2461,Z6206,Z2461,Z2461⟩⟩,⟨⟨(R Z250 u14 14),Z3534,Z7437,(R Z250 u14 14)⟩,⟨Z1090,(R Z4610 u124 124),Z1090,Z1090⟩,⟨Z1818,(R (R Z5509 u32 32) u96 96),Z1818,Z1818⟩,⟨Z2673,Z6474,Z2673,Z2673⟩⟩,⟨⟨Z523,Z3733,Z7600,Z523⟩,⟨(R Z1203 u32 32),(R Z4967 u15 15),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R (R u103 Z2024 103) u111 111),(R (R (R Z5651 u32 32) u96 96) u124 124),(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨(R u53 Z2808 53),(R Z6686 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z734,Z3880,(R Z7747 u64 64),Z734⟩,⟨Z1367,(R (R (R Z5124 u32 32) u96 96) u124 124),Z1367,Z1367⟩,⟨Z2235,(R Z5872 u124 124),Z2235,Z2235⟩,⟨(R u57 Z3011 57),Z6961,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3373,(R Z7237 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨Z961,(R (R Z4422 u32 32) u96 96),Z961,Z961⟩,⟨Z1592,(R Z5416 u124 124),Z1592,Z1592⟩,⟨(R (R Z2503 u110 110) u111 111),Z6294,(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩⟩,⟨⟨(R u103 Z316 103),Z3581,Z7474,(R u103 Z316 103)⟩,⟨Z1118,Z4644,Z1118,Z1118⟩,⟨(R u68 Z1859 68),Z5565,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R (R Z2717 u120 120) u124 124),(R Z6518 u110 110),(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩⟩,⟨⟨(R u4 Z554 4),Z3763,(R Z7640 u111 111),(R u4 Z554 4)⟩,⟨(R u57 Z1250 57),(R Z4994 u15 15),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u103 Z2060 103),(R Z5699 u124 124),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R Z2883 u64 64),(R (R Z6744 u74 74) u110 110),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R Z4091 u15 15),(R Z7805 u111 111),(R (R Z780 u14 14) u15 15)⟩,⟨Z1394,Z5217,Z1394,Z1394⟩,⟨Z2273,Z6002,Z2273,Z2273⟩,⟨(R Z3075 u64 64),(R (R Z7033 u64 64) u110 110),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3420,(R Z7292 u64 64),(R u68 Z162 68)⟩,⟨(R u4 Z990 4),(R (R Z4450 u32 32) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u65 Z1689 65),Z5445,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2582,Z6342,Z2582,Z2582⟩⟩,⟨⟨(R u4 Z352 4),Z3620,Z7504,(R u4 Z352 4)⟩,⟨Z1136,Z4702,Z1136,Z1136⟩,⟨(R u117 Z1914 117),(R (R Z5619 u32 32) u96 96),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2738 117),(R Z6557 u111 111),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z619,Z3801,(R Z7674 u110 110),Z619⟩,⟨Z1291,(R Z5042 u15 15),Z1291,Z1291⟩,⟨(R u42 Z2137 42),Z5810,(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R u121 Z2934 121),(R Z6828 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u1 Z823 1),Z4166,(R Z7833 u110 110),(R u1 Z823 1)⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R Z5246 u32 32) u96 96),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2318,Z6061,Z2318,Z2318⟩,⟨(R Z3184 u64 64),(R (R Z7081 u64 64) u74 74),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3258 u111 111),(R Z7132 u74 74),(R u65 Z22 65)⟩,⟨Z897,(R (R Z4264 u32 32) u96 96),Z897,Z897⟩,⟨Z1498,(R (R Z5343 u32 32) u96 96),Z1498,Z1498⟩,⟨Z2402,(R Z6146 u74 74),Z2402,Z2402⟩⟩,⟨⟨(R u65 Z202 65),Z3491,Z7405,(R u65 Z202 65)⟩,⟨(R u117 Z1059 117),Z4492,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z1787 u39 39),(R Z5495 u120 120),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2649,Z6418,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z428 65),Z3708,Z7567,(R u65 Z428 65)⟩,⟨Z1176,(R (R (R Z4939 u15 15) u32 32) u96 96),Z1176,Z1176⟩,⟨(R Z1971 u110 110),(R (R (R Z5639 u32 32) u96 96) u120 120),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u53 Z2761 53),Z6646,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u78 Z680 78),Z3861,(R Z7717 u64 64),(R u78 Z680 78)⟩,⟨Z1341,Z5094,Z1341,Z1341⟩,⟨Z2200,Z5855,Z2200,Z2200⟩,⟨(R u57 Z2955 57),(R Z6895 u74 74),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3327,(R (R Z7172 u64 64) u74 74),(R u4 (R u1 Z38 1) 4)⟩,⟨Z935,Z4352,Z935,Z935⟩,⟨Z1544,(R Z5386 u120 120),Z1544,Z1544⟩,⟨Z2469,(R Z6222 u111 111),Z2469,Z2469⟩⟩,⟨⟨(R u78 Z263 78),Z3546,Z7447,(R u78 Z263 78)⟩,⟨Z1101,Z4618,Z1101,Z1101⟩,⟨(R u4 Z1828 4),(R (R Z5515 u32 32) u96 96),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2680,Z6486,Z2680,Z2680⟩⟩,⟨⟨Z531,Z3739,(R Z7626 u64 64),Z531⟩,⟨Z1211,(R (R Z4975 u15 15) u120 120),Z1211,Z1211⟩,⟨(R (R u103 Z2029 103) u111 111),Z5680,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R u53 Z2821 53),(R (R Z6698 u64 64) u110 110),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z742,Z3884,(R Z7758 u64 64),Z742⟩,⟨Z1375,Z5166,Z1375,Z1375⟩,⟨Z2239,Z5954,Z2239,Z2239⟩,⟨(R u57 Z3015 57),Z6977,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3380,(R Z7256 u64 64),(R u4 Z146 4)⟩,⟨Z968,(R (R Z4437 u32 32) u96 96),Z968,Z968⟩,⟨Z1596,Z5425,Z1596,Z1596⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6305,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u103 Z323 103),Z3586,(R Z7478 u64 64),(R u103 Z323 103)⟩,⟨Z1122,Z4656,Z1122,Z1122⟩,⟨(R u68 Z1864 68),(R Z5585 u124 124),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2723 53),(R Z6529 u64 64),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u4 Z561 4),Z3780,Z7655,(R u4 Z561 4)⟩,⟨(R u121 Z1268 121),(R Z5021 u15 15),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2071,(R Z5703 u120 120),Z2071,Z2071⟩,⟨(R u57 Z2918 57),Z6767,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z4108 u15 15) u120 120),(R Z7809 u111 111),(R (R Z784 u14 14) u32 32)⟩,⟨Z1404,(R (R Z5222 u32 32) u96 96),Z1404,Z1404⟩,⟨(R (R Z2291 u106 106) u124 124),(R Z6018 u111 111),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7042 u74 74),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3427,Z7301,(R u68 Z166 68)⟩,⟨(R u68 Z1006 68),(R (R (R Z4456 u32 32) u96 96) u120 120),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u65 Z1700 65),(R Z5451 u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2599,Z6361,Z2599,Z2599⟩⟩,⟨⟨(R u68 Z366 68),Z3642,(R Z7511 u64 64),(R u68 Z366 68)⟩,⟨Z1151,Z4708,Z1151,Z1151⟩,⟨Z1931,(R (R Z5623 u32 32) u96 96),Z1931,Z1931⟩,⟨(R u117 Z2742 117),(R Z6567 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z3826,(R Z7678 u110 110),(R (R Z623 u14 14) u15 15)⟩,⟨Z1302,(R Z5050 u15 15),Z1302,Z1302⟩,⟨(R u42 Z2145 42),(R Z5814 u124 124),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u121 Z2939 121),(R Z6847 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z845 65),Z4194,(R Z7838 u110 110),(R u65 Z845 65)⟩,⟨Z1453,Z5283,Z1453,Z1453⟩,⟨(R (R Z2342 u110 110) u111 111),Z6082,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨(R Z3205 u110 110),(R Z7089 u74 74),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3211,(R Z7108 u74 74),(R u1 Z8 1)⟩,⟨Z864,(R (R Z4203 u32 32) u96 96),(R (R Z7843 u110 110) u111 111),Z864⟩,⟨Z1470,Z5297,Z1470,Z1470⟩,⟨(R u42 Z2349 42),(R Z6100 u64 64),(R u42 Z2349 42),(R u42 Z2349 42)⟩⟩,⟨⟨(R u68 Z171 68),Z3445,(R Z7342 u64 64),(R u68 Z171 68)⟩,⟨(R u68 Z1015 68),(R (R Z4461 u32 32) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u42 Z1726 42),Z5475,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2607,Z6378,Z2607,Z2607⟩⟩,⟨⟨(R u68 Z377 68),Z3651,Z7525,(R u68 Z377 68)⟩,⟨Z1158,(R Z4727 u124 124),Z1158,Z1158⟩,⟨Z1945,(R (R (R Z5628 u32 32) u96 96) u120 120),Z1945,Z1945⟩,⟨(R u117 Z2749 117),(R Z6597 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u78 Z631 78),Z3832,(R (R Z7684 u64 64) u110 110),(R u78 Z631 78)⟩,⟨Z1316,(R Z5070 u124 124),Z1316,Z1316⟩,⟨(R u42 Z2157 42),Z5821,(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R u121 Z2944 121),(R Z6871 u111 111),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3293,(R Z7143 u74 74),(R u65 Z27 65)⟩,⟨Z908,(R Z4303 u124 124),Z908,Z908⟩,⟨Z1509,(R (R (R Z5348 u32 32) u96 96) u120 120),Z1509,Z1509⟩,⟨(R (R Z2425 u15 15) u39 39),Z6170,(R (R Z2425 u15 15) u39 39),(R (R Z2425 u15 15) u39 39)⟩⟩,⟨⟨(R u65 Z213 65),Z3500,Z7426,(R u65 Z213 65)⟩,⟨(R u117 Z1069 117),Z4595,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u103 Z1796 103),Z5502,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2663,(R Z6438 u111 111),Z2663,Z2663⟩⟩,⟨⟨(R u42 Z456 42),Z3718,(R Z7577 u64 64),(R u42 Z456 42)⟩,⟨Z1181,(R (R (R Z4953 u15 15) u32 32) u96 96),Z1181,Z1181⟩,⟨(R Z1976 u110 110),(R (R (R Z5644 u32 32) u96 96) u124 124),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u117 Z2786 117),Z6666,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R (R u78 (R Z700 u74 74) 78) u110 110),Z3873,(R Z7728 u110 110),(R (R u78 (R Z700 u74 74) 78) u110 110)⟩,⟨Z1347,(R (R Z5115 u32 32) u96 96),Z1347,Z1347⟩,⟨Z2215,(R (R Z5863 u120 120) u124 124),Z2215,Z2215⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z6916 u64 64),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨Z88,Z3351,(R Z7201 u64 64),Z88⟩,⟨Z944,(R (R Z4370 u32 32) u96 96),Z944,Z944⟩,⟨Z1564,(R Z5404 u120 120),Z1564,Z1564⟩,⟨(R Z2478 u64 64),Z6253,(R Z2478 u64 64),(R Z2478 u64 64)⟩⟩,⟨⟨Z277,Z3564,Z7461,Z277⟩,⟨Z1108,Z4630,Z1108,Z1108⟩,⟨(R u4 Z1837 4),(R (R Z5520 u32 32) u96 96),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2690,Z6501,Z2690,Z2690⟩⟩,⟨⟨Z541,Z3754,(R Z7632 u64 64),Z541⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R (R Z4984 u15 15) u32 32) u96 96),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2047,Z5685,Z2047,Z2047⟩,⟨(R u117 Z2847 117),Z6716,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z753 u111 111),(R Z3963 u124 124),(R Z7768 u64 64),(R Z753 u111 111)⟩,⟨Z1387,Z5186,Z1387,Z1387⟩,⟨(R u42 Z2245 42),Z5974,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u121 Z3040 121),(R Z7005 u110 110),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3388,(R Z7279 u110 110),(R u4 Z154 4)⟩,⟨(R u4 Z978 4),(R (R Z4442 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1601 u96 96),(R (R Z5436 u32 32) u96 96),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6325,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u4 Z339 4),Z3594,(R Z7484 u110 110),(R u4 Z339 4)⟩,⟨Z1127,Z4676,Z1127,Z1127⟩,⟨(R u117 (R u103 Z1900 103) 117),(R (R Z5593 u32 32) u96 96),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u53 Z2728 53),Z6541,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z580 68),Z3789,Z7661,(R u68 Z580 68)⟩,⟨(R u121 Z1277 121),(R Z5030 u15 15),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2095 57),(R Z5792 u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2927 57),(R Z6805 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 Z797 78),(R Z4120 u15 15),(R (R Z7816 u64 64) u111 111),(R u78 Z797 78)⟩,⟨(R Z1420 u32 32),(R (R Z5239 u32 32) u96 96),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2297,Z6034,Z2297,Z2297⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7070 u74 74),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3233 u64 64),(R (R Z7117 u64 64) u74 74),(R u1 Z13 1)⟩,⟨Z879,(R Z4242 u124 124),(R (R Z7849 u110 110) u111 111),Z879⟩,⟨Z1474,(R Z5310 u124 124),Z1474,Z1474⟩,⟨(R u42 Z2354 42),(R Z6118 u74 74),(R u42 Z2354 42),(R u42 Z2354 42)⟩⟩,⟨⟨Z175,Z3471,Z7386,Z175⟩,⟨(R u53 Z1032 53),(R (R Z4465 u32 32) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1750,Z5480,Z1750,Z1750⟩,⟨Z2611,Z6394,Z2611,Z2611⟩⟩,⟨⟨(R u1 Z389 1),Z3677,(R Z7542 u110 110),(R u1 Z389 1)⟩,⟨Z1163,(R Z4914 u15 15),Z1163,Z1163⟩,⟨Z1950,(R (R Z5632 u32 32) u96 96),Z1950,Z1950⟩,⟨(R u53 Z2754 53),(R Z6614 u110 110),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u78 Z635 78),Z3839,Z7691,(R u78 Z635 78)⟩,⟨Z1329,Z5080,Z1329,Z1329⟩,⟨Z2189,(R Z5834 u120 120),Z2189,Z2189⟩,⟨(R u57 Z2948 57),(R (R Z6878 u110 110) u111 111),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z3314 u96 96) u120 120),(R (R Z7159 u74 74) u110 110),(R u65 Z31 65)⟩,⟨Z915,(R (R Z4317 u32 32) u96 96),Z915,Z915⟩,⟨Z1531,Z5355,Z1531,Z1531⟩,⟨Z2456,Z6185,Z2456,Z2456⟩⟩,⟨⟨Z225,Z3527,(R Z7431 u111 111),Z225⟩,⟨Z1082,Z4602,Z1082,Z1082⟩,⟨Z1805,(R Z5506 u124 124),Z1805,Z1805⟩,⟨Z2668,Z6462,Z2668,Z2668⟩⟩,⟨⟨(R Z515 u15 15),Z3727,Z7595,(R Z515 u15 15)⟩,⟨Z1192,(R Z4960 u15 15),Z1192,Z1192⟩,⟨(R u103 Z2013 103),(R (R (R Z5648 u32 32) u96 96) u120 120),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R Z2805 u120 120),(R Z6678 u111 111),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R (R u78 (R Z704 u74 74) 78) u110 110),Z3877,(R Z7740 u64 64),(R (R u78 (R Z704 u74 74) 78) u110 110)⟩,⟨Z1358,(R (R Z5121 u32 32) u96 96),Z1358,Z1358⟩,⟨Z2224,(R Z5867 u124 124),Z2224,Z2224⟩,⟨(R u57 Z3002 57),(R Z6945 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3357,Z7221,(R u4 (R u1 Z92 1) 4)⟩,⟨Z954,Z4398,Z954,Z954⟩,⟨(R (R Z1578 u15 15) u32 32),Z5411,(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨Z2500,Z6270,Z2500,Z2500⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),Z3574,Z7466,(R (R Z306 u15 15) u39 39)⟩,⟨Z1115,(R Z4638 u124 124),Z1115,Z1115⟩,⟨(R u68 Z1853 68),Z5557,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R (R Z2714 u120 120) u124 124),Z6513,(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩⟩,⟨⟨Z546,Z3759,Z7637,Z546⟩,⟨(R u57 Z1242 57),(R (R (R (R Z4988 u15 15) u32 32) u96 96) u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2055 u39 39),Z5696,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2878,(R Z6734 u74 74),Z2878,Z2878⟩⟩,⟨⟨(R Z757 u111 111),(R (R (R Z4072 u15 15) u32 32) u96 96),(R (R Z7791 u110 110) u111 111),(R Z757 u111 111)⟩,⟨Z1391,Z5208,Z1391,Z1391⟩,⟨(R u42 Z2258 42),Z5989,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨Z3072,(R Z7027 u110 110),Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3415,(R (R Z7287 u110 110) u111 111),(R u4 Z158 4)⟩,⟨(R u4 Z986 4),(R (R Z4446 u32 32) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1659,(R (R (R Z5440 u32 32) u96 96) u124 124),Z1659,Z1659⟩,⟨Z2576,(R Z6334 u110 110),Z2576,Z2576⟩⟩,⟨⟨(R u4 Z346 4),Z3603,(R Z7488 u64 64),(R u4 Z346 4)⟩,⟨Z1132,Z4692,Z1132,Z1132⟩,⟨(R u117 (R u103 Z1909 103) 117),(R (R Z5597 u32 32) u96 96),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u53 Z2735 53),Z6549,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z592 68),Z3797,(R Z7666 u64 64),(R u68 Z592 68)⟩,⟨Z1288,(R (R Z5039 u15 15) u124 124),Z1288,Z1288⟩,⟨(R u121 Z2126 121),Z5802,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2931 121),Z6824,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4138 u32 32) u96 96),(R Z7828 u110 110),(R u1 Z814 1)⟩,⟨(R (R Z1443 u96 96) u124 124),(R (R (R Z5243 u32 32) u96 96) u120 120),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨Z2310,Z6050,Z2310,Z2310⟩,⟨(R Z3180 u64 64),(R Z7077 u74 74),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3242,(R (R Z7127 u64 64) u74 74),(R u1 Z18 1)⟩,⟨Z888,(R (R Z4261 u32 32) u96 96),Z888,Z888⟩,⟨Z1495,(R Z5324 u124 124),Z1495,Z1495⟩,⟨Z2362,(R Z6130 u74 74),Z2362,Z2362⟩⟩,⟨⟨(R u1 Z186 1),Z3486,Z7399,(R u1 Z186 1)⟩,⟨(R u117 Z1053 117),Z4478,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1763 u106 106),(R Z5491 u124 124),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2635,Z6406,Z2635,Z2635⟩⟩,⟨⟨(R u1 Z398 1),Z3692,Z7555,(R u1 Z398 1)⟩,⟨Z1167,(R Z4925 u15 15),Z1167,Z1167⟩,⟨Z1963,(R (R Z5636 u32 32) u96 96),Z1963,Z1963⟩,⟨(R u53 Z2758 53),Z6634,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z640,Z3858,(R Z7701 u110 110),Z640⟩,⟨(R Z1338 u74 74),(R (R Z5089 u32 32) u96 96),(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨Z2195,(R (R Z5847 u120 120) u124 124),Z2195,Z2195⟩,⟨(R u57 (R u42 Z2952 42) 57),(R Z6886 u74 74),(R u57 (R u42 Z2952 42) 57),(R u57 (R u42 Z2952 42) 57)⟩⟩⟩,⟨⟨⟨Z35,Z3319,(R (R (R Z7167 u74 74) u110 110) u111 111),Z35⟩,⟨Z924,Z4346,Z924,Z924⟩,⟨Z1535,Z5362,Z1535,Z1535⟩,⟨Z2463,Z6210,Z2463,Z2463⟩⟩,⟨⟨(R Z253 u14 14),Z3536,Z7438,(R Z253 u14 14)⟩,⟨Z1093,(R Z4612 u124 124),Z1093,Z1093⟩,⟨(R u4 Z1822 4),(R (R Z5512 u32 32) u96 96),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2677,(R Z6477 u110 110),Z2677,Z2677⟩⟩,⟨⟨Z525,Z3735,Z7616,Z525⟩,⟨Z1205,(R Z4971 u15 15),Z1205,Z1205⟩,⟨(R (R u103 Z2025 103) u111 111),(R (R Z5652 u32 32) u96 96),(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨(R u53 Z2810 53),(R (R Z6690 u110 110) u111 111),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z736,Z3881,(R Z7753 u64 64),Z736⟩,⟨Z1370,(R (R Z5125 u32 32) u96 96),Z1370,Z1370⟩,⟨(R Z2236 u111 111),Z5914,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u57 Z3012 57),(R Z6970 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3375,Z7242,(R u68 (R u65 Z118 65) 68)⟩,⟨Z964,(R (R Z4424 u32 32) u96 96),Z964,Z964⟩,⟨Z1593,(R (R Z5418 u32 32) u96 96),Z1593,Z1593⟩,⟨(R (R Z2504 u110 110) u111 111),Z6298,(R (R Z2504 u110 110) u111 111),(R (R Z2504 u110 110) u111 111)⟩⟩,⟨⟨(R u103 Z317 103),Z3582,(R Z7475 u110 110),(R u103 Z317 103)⟩,⟨Z1119,Z4646,Z1119,Z1119⟩,⟨(R u68 Z1860 68),Z5571,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R (R Z2718 u120 120) u124 124),(R Z6519 u110 110),(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩⟩,⟨⟨(R u4 Z555 4),Z3775,Z7641,(R u4 Z555 4)⟩,⟨(R u57 Z1251 57),(R Z4995 u15 15),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u103 Z2061 103),Z5700,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u57 Z2914 57),(R (R Z6745 u74 74) u111 111),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),(R Z4092 u15 15),Z7806,(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨Z1396,(R Z5219 u124 124),Z1396,Z1396⟩,⟨Z2275,Z6006,Z2275,Z2275⟩,⟨(R Z3078 u64 64),(R (R Z7035 u64 64) u111 111),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3422,Z7295,(R u68 Z163 68)⟩,⟨(R u68 Z999 68),(R (R Z4451 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u65 Z1692 65),Z5447,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2585,(R Z6345 u64 64),Z2585,Z2585⟩⟩,⟨⟨(R u4 Z353 4),Z3625,Z7506,(R u4 Z353 4)⟩,⟨Z1137,Z4704,Z1137,Z1137⟩,⟨(R u117 Z1917 117),(R (R Z5620 u32 32) u96 96),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2739 117),Z6561,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z3803,(R Z7675 u111 111),(R (R Z620 u14 14) u15 15)⟩,⟨Z1294,(R (R Z5043 u15 15) u120 120),Z1294,Z1294⟩,⟨(R u42 Z2138 42),(R (R Z5811 u120 120) u124 124),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u121 Z2936 121),Z6831,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z833,Z4170,(R Z7834 u111 111),Z833⟩,⟨Z1447,Z5256,Z1447,Z1447⟩,⟨Z2319,Z6070,Z2319,Z2319⟩,⟨Z3197,(R Z7084 u74 74),Z3197,Z3197⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3259,(R (R Z7133 u74 74) u110 110),(R u65 Z23 65)⟩,⟨Z899,Z4266,Z899,Z899⟩,⟨Z1499,(R (R Z5344 u32 32) u96 96),Z1499,Z1499⟩,⟨Z2404,(R Z6150 u74 74),Z2404,Z2404⟩⟩,⟨⟨(R u65 Z206 65),Z3493,(R Z7407 u110 110),(R u65 Z206 65)⟩,⟨(R u117 Z1062 117),Z4496,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1788 u39 39),(R Z5496 u124 124),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2658,Z6422,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z430 65),Z3710,Z7568,(R u65 Z430 65)⟩,⟨Z1177,(R Z4945 u15 15),Z1177,Z1177⟩,⟨(R Z1972 u110 110),(R (R (R Z5640 u32 32) u96 96) u124 124),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u53 Z2762 53),Z6654,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u78 Z681 78),Z3862,(R Z7719 u110 110),(R u78 Z681 78)⟩,⟨Z1342,Z5096,Z1342,Z1342⟩,⟨Z2207,Z5856,Z2207,Z2207⟩,⟨(R u57 (R u42 Z2956 42) 57),(R (R Z6897 u74 74) u110 110),(R u57 (R u42 Z2956 42) 57),(R u57 (R u42 Z2956 42) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3331,Z7190,(R u4 (R u1 Z39 1) 4)⟩,⟨Z938,(R Z4354 u120 120),Z938,Z938⟩,⟨(R u78 Z1545 78),Z5389,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2472,Z6226,Z2472,Z2472⟩⟩,⟨⟨Z264,Z3547,Z7448,Z264⟩,⟨Z1103,Z4619,Z1103,Z1103⟩,⟨(R u4 Z1831 4),(R (R Z5516 u32 32) u96 96),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2681,(R Z6492 u64 64),Z2681,Z2681⟩⟩,⟨⟨Z532,Z3741,(R (R Z7627 u110 110) u111 111),Z532⟩,⟨(R Z1229 u96 96),(R (R Z4976 u15 15) u124 124),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2030,Z5681,Z2030,Z2030⟩,⟨(R u117 Z2843 117),(R Z6702 u111 111),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z743,Z3885,(R Z7759 u110 110),Z743⟩,⟨Z1377,(R Z5168 u120 120),Z1377,Z1377⟩,⟨(R Z2240 u111 111),(R Z5958 u74 74),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u121 Z3036 121),(R Z6979 u111 111),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3382,Z7259,(R u4 Z147 4)⟩,⟨Z969,(R (R Z4438 u32 32) u96 96),Z969,Z969⟩,⟨Z1597,(R Z5428 u124 124),Z1597,Z1597⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6309,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u103 Z327 103),Z3587,(R Z7479 u110 110),(R u103 Z327 103)⟩,⟨Z1123,(R Z4663 u124 124),Z1123,Z1123⟩,⟨Z1871,(R (R Z5589 u32 32) u96 96),Z1871,Z1871⟩,⟨(R u53 Z2724 53),(R Z6531 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z563 4),Z3782,(R Z7656 u110 110),(R u4 Z563 4)⟩,⟨(R u121 Z1270 121),(R Z5022 u15 15),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2082 u120 120),(R Z5704 u120 120),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z2920 57),Z6781,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 Z785 78),(R (R Z4110 u15 15) u124 124),(R Z7811 u64 64),(R u78 Z785 78)⟩,⟨Z1410,Z5228,Z1410,Z1410⟩,⟨(R (R Z2292 u106 106) u124 124),Z6022,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7047 u74 74),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3428,Z7305,(R u68 Z167 68)⟩,⟨(R u68 Z1008 68),(R (R (R Z4457 u32 32) u96 96) u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u65 Z1703 65),Z5452,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2600,Z6362,Z2600,Z2600⟩⟩,⟨⟨(R u68 Z367 68),Z3644,Z7514,(R u68 Z367 68)⟩,⟨Z1153,(R Z4718 u120 120),Z1153,Z1153⟩,⟨Z1935,(R (R Z5624 u32 32) u96 96),Z1935,Z1935⟩,⟨(R u117 Z2744 117),(R Z6568 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u78 Z626 78),Z3827,(R Z7679 u111 111),(R u78 Z626 78)⟩,⟨Z1305,(R (R (R Z5051 u15 15) u120 120) u124 124),Z1305,Z1305⟩,⟨(R u42 Z2147 42),(R Z5815 u124 124),(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u121 Z2940 121),(R Z6852 u110 110),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z849 65),Z4196,(R (R Z7839 u64 64) u110 110),(R u65 Z849 65)⟩,⟨Z1455,Z5284,Z1455,Z1455⟩,⟨(R (R Z2344 u110 110) u111 111),(R Z6086 u110 110),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3206,(R Z7093 u74 74),Z3206,Z3206⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3230,(R Z7112 u74 74),(R u1 Z9 1)⟩,⟨Z873,(R (R Z4204 u32 32) u96 96),(R (R Z7845 u64 64) u110 110),Z873⟩,⟨Z1471,(R Z5303 u120 120),Z1471,Z1471⟩,⟨Z2350,(R Z6102 u74 74),Z2350,Z2350⟩⟩,⟨⟨(R u68 Z172 68),Z3446,(R Z7352 u64 64),(R u68 Z172 68)⟩,⟨(R u68 Z1016 68),(R (R Z4462 u32 32) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u42 Z1729 42),Z5476,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2608,Z6382,Z2608,Z2608⟩⟩,⟨⟨(R u68 Z378 68),Z3671,Z7529,(R u68 Z378 68)⟩,⟨Z1160,Z4730,Z1160,Z1160⟩,⟨Z1946,(R (R (R Z5629 u32 32) u96 96) u124 124),Z1946,Z1946⟩,⟨(R u117 Z2751 117),Z6602,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u78 Z632 78),Z3833,(R Z7685 u111 111),(R u78 Z632 78)⟩,⟨Z1319,Z5073,Z1319,Z1319⟩,⟨(R u42 Z2159 42),Z5823,(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R u121 Z2945 121),Z6872,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z3311 u120 120) u124 124),(R (R Z7149 u74 74) u111 111),(R u65 Z28 65)⟩,⟨Z911,Z4309,Z911,Z911⟩,⟨Z1518,(R (R (R Z5349 u32 32) u96 96) u124 124),Z1518,Z1518⟩,⟨(R (R Z2426 u15 15) u39 39),Z6174,(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩⟩,⟨⟨(R u65 Z214 65),Z3501,Z7428,(R u65 Z214 65)⟩,⟨Z1070,Z4596,Z1070,Z1070⟩,⟨Z1799,(R (R Z5503 u120 120) u124 124),Z1799,Z1799⟩,⟨Z2665,Z6442,Z2665,Z2665⟩⟩,⟨⟨(R Z461 u14 14),Z3719,Z7582,(R Z461 u14 14)⟩,⟨Z1182,(R Z4954 u15 15),Z1182,Z1182⟩,⟨(R u103 Z2004 103),(R (R Z5645 u32 32) u96 96),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u117 Z2787 117),(R Z6670 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R (R u78 (R Z701 u74 74) 78) u110 110),Z3874,(R (R Z7729 u64 64) u110 110),(R (R u78 (R Z701 u74 74) 78) u110 110)⟩,⟨Z1348,(R (R Z5118 u32 32) u96 96),Z1348,Z1348⟩,⟨Z2217,(R Z5864 u120 120),Z2217,Z2217⟩,⟨Z2999,(R Z6931 u64 64),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3352,Z7208,(R u4 (R u1 Z89 1) 4)⟩,⟨Z947,(R (R Z4372 u32 32) u96 96),Z947,Z947⟩,⟨Z1566,(R Z5405 u124 124),Z1566,Z1566⟩,⟨Z2497,Z6258,Z2497,Z2497⟩⟩,⟨⟨Z281,Z3566,Z7462,Z281⟩,⟨Z1110,Z4632,Z1110,Z1110⟩,⟨(R u4 Z1838 4),Z5526,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2695,Z6502,Z2695,Z2695⟩⟩,⟨⟨Z543,Z3756,Z7633,Z543⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R (R Z4985 u15 15) u32 32) u96 96),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2050,Z5686,Z2050,Z2050⟩,⟨(R u117 (R u103 Z2848 103) 117),Z6719,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R Z754 u111 111),(R (R (R Z4069 u15 15) u32 32) u96 96),Z7774,(R Z754 u111 111)⟩,⟨Z1388,(R Z5189 u120 120),Z1388,Z1388⟩,⟨Z2248,Z5978,Z2248,Z2248⟩,⟨(R u121 Z3041 121),(R Z7015 u64 64),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3390,Z7281,(R u4 Z155 4)⟩,⟨(R u4 Z980 4),(R (R Z4443 u32 32) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1602 u96 96),(R (R Z5437 u32 32) u96 96),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6326,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u4 Z340 4),Z3595,(R (R Z7485 u64 64) u110 110),(R u4 Z340 4)⟩,⟨Z1128,(R Z4682 u124 124),Z1128,Z1128⟩,⟨(R u117 Z1903 117),(R (R (R Z5594 u32 32) u96 96) u120 120),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2729 53),Z6542,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z581 68),Z3792,(R Z7663 u110 110),(R u68 Z581 68)⟩,⟨(R u121 Z1279 121),(R Z5034 u15 15),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2121 121),Z5795,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2928 57),Z6818,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z799 78),Z4122,(R Z7817 u64 64),(R u78 Z799 78)⟩,⟨Z1422,(R (R Z5240 u32 32) u96 96),Z1422,Z1422⟩,⟨Z2299,Z6038,Z2299,Z2299⟩,⟨Z3158,(R Z7071 u74 74),Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3234 u64 64),(R Z7122 u74 74),(R u1 Z14 1)⟩,⟨Z882,Z4248,(R (R (R Z7850 u64 64) u110 110) u111 111),Z882⟩,⟨Z1476,(R (R Z5314 u32 32) u96 96),Z1476,Z1476⟩,⟨Z2356,(R Z6122 u74 74),Z2356,Z2356⟩⟩,⟨⟨(R u1 Z176 1),Z3472,(R Z7387 u64 64),(R u1 Z176 1)⟩,⟨(R u53 Z1036 53),(R (R Z4466 u32 32) u96 96),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R Z1760 u106 106),(R Z5484 u120 120),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2613,(R Z6398 u64 64),Z2613,Z2613⟩⟩,⟨⟨(R u1 Z392 1),Z3689,(R Z7548 u110 110),(R u1 Z392 1)⟩,⟨Z1164,(R Z4915 u15 15),Z1164,Z1164⟩,⟨Z1954,(R (R Z5633 u32 32) u96 96),Z1954,Z1954⟩,⟨(R u53 Z2755 53),(R Z6618 u111 111),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z637,Z3840,Z7695,Z637⟩,⟨(R Z1335 u74 74),Z5082,(R Z1335 u74 74),(R Z1335 u74 74)⟩,⟨Z2190,(R Z5835 u124 124),Z2190,Z2190⟩,⟨(R u57 (R u42 Z2949 42) 57),(R (R Z6880 u64 64) u110 110),(R u57 (R u42 Z2949 42) 57),(R u57 (R u42 Z2949 42) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z3315 u96 96) u120 120) u124 124),(R Z7161 u74 74),(R u65 Z32 65)⟩,⟨Z916,(R (R Z4318 u32 32) u96 96),Z916,Z916⟩,⟨(R u78 Z1532 78),Z5356,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2458,Z6193,Z2458,Z2458⟩⟩,⟨⟨Z228,Z3530,Z7432,Z228⟩,⟨Z1087,(R Z4606 u120 120),Z1087,Z1087⟩,⟨(R u103 Z1808 103),(R Z5507 u124 124),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2671,Z6470,Z2671,Z2671⟩⟩,⟨⟨Z517,Z3729,(R Z7596 u64 64),Z517⟩,⟨Z1195,(R (R Z4963 u15 15) u124 124),Z1195,Z1195⟩,⟨(R u103 Z2016 103),(R (R (R Z5649 u32 32) u96 96) u120 120),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2806,Z6682,Z2806,Z2806⟩⟩,⟨⟨Z732,Z3878,Z7743,Z732⟩,⟨Z1363,(R (R Z5122 u32 32) u96 96),Z1363,Z1363⟩,⟨Z2225,(R (R Z5869 u120 120) u124 124),Z2225,Z2225⟩,⟨(R u57 Z3003 57),(R Z6955 u110 110),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3359,Z7232,(R u68 (R u65 Z115 65) 68)⟩,⟨Z956,(R Z4406 u120 120),Z956,Z956⟩,⟨Z1590,(R Z5413 u120 120),Z1590,Z1590⟩,⟨(R (R Z2501 u110 110) u111 111),(R Z6282 u111 111),(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩⟩,⟨⟨(R (R Z307 u15 15) u39 39),Z3575,Z7468,(R (R Z307 u15 15) u39 39)⟩,⟨Z1116,(R Z4640 u124 124),Z1116,Z1116⟩,⟨(R u68 Z1854 68),Z5560,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2715 u120 120),Z6514,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R u4 Z548 4),Z3760,Z7638,(R u4 Z548 4)⟩,⟨(R u57 Z1244 57),(R (R (R Z4989 u15 15) u32 32) u96 96),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u103 Z2057 103),Z5697,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R Z2880 u64 64),(R Z6736 u74 74),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z758,(R Z4088 u15 15),(R (R Z7793 u64 64) u110 110),Z758⟩,⟨Z1392,(R (R Z5209 u32 32) u96 96),Z1392,Z1392⟩,⟨Z2259,Z5994,Z2259,Z2259⟩,⟨(R Z3073 u64 64),(R Z7030 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3417,(R Z7288 u110 110),(R u68 Z160 68)⟩,⟨(R u4 Z987 4),(R (R Z4447 u32 32) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u1 Z1663 1),(R (R Z5441 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2580,(R Z6337 u111 111),Z2580,Z2580⟩⟩,⟨⟨(R u4 Z347 4),Z3611,Z7501,(R u4 Z347 4)⟩,⟨Z1134,(R Z4694 u120 120),Z1134,Z1134⟩,⟨(R u117 (R u103 Z1911 103) 117),(R (R Z5617 u32 32) u96 96),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u53 Z2736 53),(R Z6553 u110 110),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z599,Z3799,Z7667,Z599⟩,⟨Z1289,(R Z5040 u15 15),Z1289,Z1289⟩,⟨(R u121 Z2128 121),(R Z5804 u124 124),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2932 121),(R Z6825 u110 110),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4139 u32 32) u96 96),(R (R Z7829 u64 64) u110 110),(R u1 Z817 1)⟩,⟨(R Z1444 u124 124),(R (R (R Z5244 u32 32) u96 96) u124 124),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2313,Z6054,Z2313,Z2313⟩,⟨(R Z3181 u64 64),(R (R Z7078 u74 74) u110 110),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3244,(R Z7129 u74 74),(R u65 Z20 65)⟩,⟨Z891,(R (R Z4262 u32 32) u96 96),Z891,Z891⟩,⟨Z1496,(R (R Z5327 u32 32) u96 96),Z1496,Z1496⟩,⟨(R u42 Z2365 42),(R Z6138 u74 74),(R u42 Z2365 42),(R u42 Z2365 42)⟩⟩,⟨⟨(R u1 Z192 1),Z3488,Z7403,(R u1 Z192 1)⟩,⟨(R u117 Z1056 117),Z4482,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1764 u106 106),Z5493,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2639,Z6409,Z2639,Z2639⟩⟩,⟨⟨(R u65 Z424 65),Z3696,(R (R Z7561 u110 110) u111 111),(R u65 Z424 65)⟩,⟨Z1169,(R Z4929 u15 15),Z1169,Z1169⟩,⟨Z1966,(R (R Z5637 u32 32) u96 96),Z1966,Z1966⟩,⟨(R u53 Z2759 53),(R Z6638 u110 110),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z641,Z3859,Z7710,Z641⟩,⟨(R Z1339 u74 74),Z5090,(R Z1339 u74 74),(R Z1339 u74 74)⟩,⟨Z2196,Z5852,Z2196,Z2196⟩,⟨(R u57 Z2953 57),(R Z6889 u74 74),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3321,(R (R Z7168 u74 74) u110 110),(R u4 (R u1 Z36 1) 4)⟩,⟨Z928,Z4348,Z928,Z928⟩,⟨(R u78 Z1536 78),Z5382,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2465,Z6214,Z2465,Z2465⟩⟩,⟨⟨(R Z254 u14 14),Z3540,(R Z7440 u110 110),(R Z254 u14 14)⟩,⟨Z1098,Z4614,Z1098,Z1098⟩,⟨(R u4 Z1825 4),(R (R Z5513 u32 32) u96 96),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2678,(R Z6478 u110 110),Z2678,Z2678⟩⟩,⟨⟨Z526,Z3737,(R Z7617 u64 64),Z526⟩,⟨(R Z1207 u32 32),(R Z4972 u15 15),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R (R u103 Z2027 103) u111 111),Z5674,(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨(R u53 Z2817 53),(R Z6694 u110 110),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z737,Z3882,Z7754,Z737⟩,⟨Z1372,(R (R Z5126 u32 32) u96 96),Z1372,Z1372⟩,⟨(R Z2237 u111 111),Z5923,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u57 Z3013 57),Z6971,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3376,(R Z7244 u110 110),(R u4 Z144 4)⟩,⟨Z966,(R (R Z4434 u32 32) u96 96),Z966,Z966⟩,⟨Z1594,Z5423,Z1594,Z1594⟩,⟨(R Z2505 u111 111),Z6301,(R Z2505 u111 111),(R Z2505 u111 111)⟩⟩,⟨⟨Z321,Z3583,(R Z7476 u111 111),Z321⟩,⟨Z1120,Z4650,Z1120,Z1120⟩,⟨(R u68 Z1862 68),Z5572,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2721 53),(R Z6521 u111 111),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z557 4),Z3776,(R Z7642 u64 64),(R u4 Z557 4)⟩,⟨(R u57 Z1254 57),(R Z4996 u15 15),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u103 Z2065 103),Z5701,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u57 Z2916 57),(R Z6746 u74 74),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),(R Z4096 u15 15),(R Z7807 u64 64),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨Z1398,Z5220,Z1398,Z1398⟩,⟨(R (R Z2289 u106 106) u124 124),Z6010,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7036 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3424,Z7299,(R u68 Z164 68)⟩,⟨(R u68 Z1002 68),(R (R Z4452 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u65 Z1694 65),Z5448,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2597,Z6350,Z2597,Z2597⟩⟩,⟨⟨(R u68 Z361 68),Z3629,(R Z7508 u110 110),(R u68 Z361 68)⟩,⟨Z1146,Z4706,Z1146,Z1146⟩,⟨Z1924,(R (R (R Z5621 u32 32) u96 96) u120 120),Z1924,Z1924⟩,⟨(R u117 Z2740 117),Z6562,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z3806,Z7676,(R (R Z621 u14 14) u15 15)⟩,⟨Z1299,(R (R Z5044 u15 15) u124 124),Z1299,Z1299⟩,⟨(R u42 Z2140 42),(R Z5812 u120 120),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u121 Z2937 121),(R Z6835 u110 110),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4174 u120 120),(R Z7836 u64 64),(R u65 Z840 65)⟩,⟨Z1448,(R Z5281 u120 120),Z1448,Z1448⟩,⟨Z2320,Z6074,Z2320,Z2320⟩,⟨Z3199,(R Z7087 u74 74),Z3199,Z3199⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3260 u111 111),(R Z7135 u74 74),(R u65 Z24 65)⟩,⟨Z901,Z4290,Z901,Z901⟩,⟨Z1500,(R (R Z5345 u32 32) u96 96),Z1500,Z1500⟩,⟨Z2407,(R (R Z6154 u74 74) u110 110),Z2407,Z2407⟩⟩,⟨⟨(R u65 Z207 65),Z3495,Z7411,(R u65 Z207 65)⟩,⟨(R u117 Z1064 117),Z4510,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1789,(R Z5499 u120 120),Z1789,Z1789⟩,⟨Z2659,Z6426,Z2659,Z2659⟩⟩,⟨⟨(R u65 Z431 65),Z3712,Z7572,(R u65 Z431 65)⟩,⟨Z1178,(R (R Z4948 u15 15) u120 120),Z1178,Z1178⟩,⟨Z1973,(R (R Z5641 u32 32) u96 96),Z1973,Z1973⟩,⟨(R u53 Z2763 53),(R Z6657 u110 110),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u78 Z686 78),Z3863,Z7721,(R u78 Z686 78)⟩,⟨Z1343,Z5097,Z1343,Z1343⟩,⟨Z2210,(R Z5858 u120 120),Z2210,Z2210⟩,⟨(R u121 Z2977 121),(R Z6899 u74 74),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3337,Z7191,(R u68 (R u65 Z62 65) 68)⟩,⟨Z940,(R Z4358 u124 124),Z940,Z940⟩,⟨(R u78 Z1546 78),Z5390,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R Z2475 u64 64),Z6238,(R Z2475 u64 64),(R Z2475 u64 64)⟩⟩,⟨⟨(R u78 Z268 78),Z3548,(R Z7449 u110 110),(R u78 Z268 78)⟩,⟨Z1104,Z4624,Z1104,Z1104⟩,⟨(R u4 Z1833 4),(R (R (R Z5517 u32 32) u96 96) u120 120),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2683,Z6493,Z2683,Z2683⟩⟩,⟨⟨Z535,Z3743,(R (R Z7629 u64 64) u110 110),Z535⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R (R Z4979 u15 15) u32 32) u96 96),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2042,Z5682,Z2042,Z2042⟩,⟨(R u117 (R u103 Z2844 103) 117),(R (R Z6705 u64 64) u111 111),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨Z745,Z3886,(R Z7762 u64 64),Z745⟩,⟨Z1379,Z5177,Z1379,Z1379⟩,⟨(R Z2241 u111 111),Z5962,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u121 Z3037 121),(R Z6981 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3384,(R Z7261 u110 110),(R u4 Z149 4)⟩,⟨Z970,(R (R Z4439 u32 32) u96 96),Z970,Z970⟩,⟨Z1598,(R (R Z5431 u32 32) u96 96),Z1598,Z1598⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6314,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨Z328,Z3589,(R Z7480 u111 111),Z328⟩,⟨Z1124,Z4668,Z1124,Z1124⟩,⟨(R u53 Z1879 53),(R (R Z5590 u32 32) u96 96),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2725 53),Z6533,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z564 4),Z3784,(R Z7657 u111 111),(R u4 Z564 4)⟩,⟨(R u121 Z1271 121),(R Z5023 u15 15),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2083,(R Z5705 u124 124),Z2083,Z2083⟩,⟨(R u57 Z2921 57),Z6787,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u78 Z786 78),(R (R Z4112 u15 15) u124 124),(R (R Z7812 u110 110) u111 111),(R u78 Z786 78)⟩,⟨(R Z1415 u32 32),Z5233,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2293 u124 124),(R Z6026 u64 64),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7051 u74 74),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3430,Z7332,(R u68 Z168 68)⟩,⟨(R u68 Z1010 68),(R (R (R Z4458 u32 32) u96 96) u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1706,Z5453,Z1706,Z1706⟩,⟨Z2601,Z6366,Z2601,Z2601⟩⟩,⟨⟨(R u68 Z371 68),Z3645,Z7516,(R u68 Z371 68)⟩,⟨Z1154,(R Z4720 u120 120),Z1154,Z1154⟩,⟨Z1937,(R (R Z5625 u32 32) u96 96),Z1937,Z1937⟩,⟨(R u117 Z2745 117),Z6570,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u78 Z627 78),Z3828,(R Z7681 u64 64),(R u78 Z627 78)⟩,⟨Z1310,(R (R Z5053 u15 15) u120 120),Z1310,Z1310⟩,⟨(R u42 Z2149 42),Z5817,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u121 Z2941 121),(R Z6855 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z851 65),Z4198,(R Z7840 u111 111),(R u65 Z851 65)⟩,⟨Z1459,(R Z5288 u120 120),Z1459,Z1459⟩,⟨(R (R Z2345 u110 110) u111 111),(R Z6090 u111 111),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨(R Z3207 u110 110),(R Z7105 u74 74),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41104 ok41104)
