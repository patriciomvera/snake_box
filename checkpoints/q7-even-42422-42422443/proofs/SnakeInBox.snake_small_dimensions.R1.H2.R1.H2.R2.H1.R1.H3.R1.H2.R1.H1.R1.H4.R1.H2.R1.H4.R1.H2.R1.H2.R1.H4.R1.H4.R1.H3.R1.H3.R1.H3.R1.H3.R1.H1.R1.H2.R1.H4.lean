import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s30786 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3522863) (lf 8117315071340380995604) (lf 155653)) (node (lf 3825541159) (lf 117656804687958) (lf 3825541159) (lf 3825541159)) (node (lf 4899528773) (lf 9298167915131978907694) (lf 4899528773) (lf 4899528773)) (node (lf 57731139018789) (lf 1130500273559961622) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 7379454317793767374980) (lf 3424613) (lf 8117423161029972967450) (lf 7379454317793767374980)) (node (lf 105015240155303) (lf 1144016568389681180) (lf 105015240155303) (lf 105015240155303)) (node (lf 122609439662223) (lf 8265123232001670463546) (lf 122609439662223) (lf 122609439662223)) (node (lf 1941677) (lf 1130507971215212582) (lf 1941677) (lf 1941677))) (node (node (lf 12013707411) (lf 138547525812252) (lf 8117450199120411656248) (lf 12013707411)) (node (lf 93696104730989123407855654) (lf 119858445107246) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 66526426882133) (lf 119853479051348) (lf 66526426882133) (lf 66526426882133)) (node (lf 8523817079) (lf 1130525565549002822) (lf 8523817079) (lf 8523817079))) (node (node (lf 18143888236557) (lf 1135002772669693998) (lf 18143888236557) (lf 18143888236557)) (node (lf 69823216672815) (lf 14630551642) (lf 69823216672815) (lf 69823216672815)) (node (lf 139103322218715) (lf 1022405085738827788) (lf 139103322218715) (lf 139103322218715)) (node (lf 1148555360443678942) (lf 7969822179145682452492) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1335431) (lf 3391803) (lf 8117261029244364079126) (lf 1335431)) (node (lf 15637815465) (lf 1135030260326170720) (lf 15637815465) (lf 15637815465)) (node (lf 1663051) (lf 8043699250522946633782) (lf 1663051) (lf 1663051)) (node (lf 1908841) (lf 1022408385213284378) (lf 1908841) (lf 1908841))) (node (node (lf 1155085) (lf 3285391) (lf 7969786161343779700768) (lf 1155085)) (node (lf 1369121227708629008) (lf 123151745450012) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 1679505) (lf 1117004865827668044) (lf 1679505) (lf 1679505)) (node (lf 16040911023) (lf 1130511270421233712) (lf 16040911023) (lf 16040911023))) (node (node (lf 10256632912558071889926) (lf 14362386518) (lf 8560280146579838173246) (lf 10256632912558071889926)) (node (lf 1405154423445192728) (lf 136351656640566) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 1117015867454570696) (lf 8265123247394833252438) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 17114783927) (lf 8117206980551277395980) (lf 17114783927) (lf 17114783927))) (node (node (lf 51129237020685) (lf 1144014369836744758) (lf 51129237020685) (lf 51129237020685)) (node (lf 12819341473) (lf 139653412798566) (lf 12819341473) (lf 12819341473)) (node (lf 69825364451415) (lf 1022398488803180558) (lf 69825364451415) (lf 69825364451415)) (node (lf 3547567) (lf 7010429358823966933006) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1351813) (lf 3342663) (lf 8117396137233185439766) (lf 1351813)) (node (lf 1417261) (lf 1135043454599921784) (lf 1417261) (lf 1417261)) (node (lf 42336231399437) (lf 9371909859828724056118) (lf 42336231399437) (lf 42336231399437)) (node (lf 892971) (lf 1022413883174158368) (lf 892971) (lf 892971))) (node (node (lf 9961593105863934074886) (lf 3473789) (lf 8191345248612301635616) (lf 9961593105863934074886)) (node (lf 3959873587) (lf 1135026961187029020) (lf 3959873587) (lf 3959873587)) (node (lf 51132995510293) (lf 9372062994310682837068) (lf 51132995510293) (lf 51132995510293)) (node (lf 974899) (lf 1022439173552586808) (lf 974899) (lf 974899))) (node (node (lf 3825410069) (lf 16912539772) (lf 3825410069) (lf 3825410069)) (node (lf 34638710399003) (lf 117661435084876) (lf 34638710399003) (lf 34638710399003)) (node (lf 121510733439131) (lf 1008926170010091610) (lf 121510733439131) (lf 121510733439131)) (node (lf 136904835801273) (lf 7010438364923710062604) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 11208532131) (lf 112159112200268) (lf 11208532131) (lf 11208532131)) (node (lf 13624713411) (lf 1116987273641623596) (lf 13624713411) (lf 13624713411)) (node (lf 1144037465621479638) (lf 1130511268139532302) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3195157) (lf 7305658328797149446158) (lf 3195157) (lf 3195157)))) (node (node (node (lf 79791760605869320014184452) (lf 3178841) (lf 7969714100451206758426) (lf 79791760605869320014184452)) (node (lf 6936768500368374268044) (lf 16643981340) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 52232104534087) (lf 9372062982216054931510) (lf 52232104534087) (lf 52232104534087)) (node (lf 1958059) (lf 1022413883442593828) (lf 1958059) (lf 1958059))) (node (node (lf 11879456911) (lf 95666437472284) (lf 7969840207837843128358) (lf 11879456911)) (node (lf 12416491669) (lf 112161729380396) (lf 12416491669) (lf 12416491669)) (node (lf 122610110881991) (lf 9298140911126400680014) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056371) (lf 1022438074443595838) (lf 2056371) (lf 2056371))) (node (node (lf 1269787) (lf 1135001673023848492) (lf 1269787) (lf 1269787)) (node (lf 33539064438813) (lf 14362001492) (lf 33539064438813) (lf 33539064438813)) (node (lf 68725718605909) (lf 9372081019704308629600) (lf 68725718605909) (lf 68725718605909)) (node (lf 2072701) (lf 6936696424625011425292) (lf 2072701) (lf 2072701))) (node (node (lf 88859811120682653817520134) (lf 117656804573268) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1630279) (lf 9372080991117006307372) (lf 1630279) (lf 1630279)) (node (lf 15101321437) (lf 1022418280415428628) (lf 15101321437) (lf 15101321437)) (node (lf 3211553) (lf 6936669407425293664276) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 155659) (lf 3260721) (lf 7969822183543728963604) (lf 155659)) (node (lf 7046766629) (lf 1135024762902249558) (lf 7046766629) (lf 7046766629)) (node (lf 7047028805) (lf 9298194936729743179822) (lf 7047028805) (lf 7047028805)) (node (lf 1892455) (lf 1022424877619511318) (lf 1892455) (lf 1892455))) (node (node (lf 1812062219) (lf 3408231) (lf 8560262112390119358490) (lf 1812062219)) (node (lf 105015105904783) (lf 1008918473160097820) (lf 105015105904783) (lf 105015105904783)) (node (lf 13893214409) (lf 9298167921729048674362) (lf 13893214409) (lf 13893214409)) (node (lf 8523735143) (lf 1022435873809694758) (lf 8523735143) (lf 8523735143))) (node (node (lf 14161207443) (lf 11543830572) (lf 8191345261806441168952) (lf 14161207443)) (node (lf 105015777091735) (lf 136351119769646) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526963769429) (lf 1035951066443415636) (lf 66526963769429) (lf 66526963769429)) (node (lf 8523800679) (lf 1022439175700070488) (lf 8523800679) (lf 8523800679))) (node (node (lf 33537051025429) (lf 918834388467810358) (lf 33537051025429) (lf 33537051025429)) (node (lf 12819325103) (lf 139652607492186) (lf 12819325103) (lf 12819325103)) (node (lf 138553499295962) (lf 1022413881831981068) (lf 138553499295962) (lf 138553499295962)) (node (lf 9408965512754617893054) (lf 8117414146134136815628) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1597579) (lf 3522875) (lf 7010483406417541988374) (lf 1597579)) (node (lf 3959791659) (lf 126452897726564) (lf 3959791659) (lf 3959791659)) (node (lf 6107553867) (lf 9371864823832450269238) (lf 6107553867) (lf 6107553867)) (node (lf 13282196222757367775272) (lf 1130506870898262042) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 80999653353768227677749252) (lf 3424627) (lf 8117396142730743578656) (lf 80999653353768227677749252)) (node (lf 11879702701) (lf 138546787287068) (lf 11879702701) (lf 11879702701)) (node (lf 1728595) (lf 9150548943038434689100) (lf 1728595) (lf 1728595)) (node (lf 1958121) (lf 1022438073504071728) (lf 1958121) (lf 1958121))) (node (node (lf 118207768879251) (lf 15033475168) (lf 8191345279398627213400) (lf 118207768879251)) (node (lf 1515703) (lf 113262180548666) (lf 1515703) (lf 1515703)) (node (lf 9150593986187843141784) (lf 1008923970986836054) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 9372063017957162926262) (lf 6124985642184786214924) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1318945) (lf 963872583764852794) (lf 1318945) (lf 1318945)) (node (lf 12685090993) (lf 8264925065921484406828) (lf 12685090993) (lf 12685090993)) (node (lf 123710025195735) (lf 1022405085873045518) (lf 123710025195735) (lf 123710025195735)) (node (lf 3227913) (lf 7010438366023221690382) (lf 3227913) (lf 3227913)))) (node (node (node (lf 319495) (lf 3490125) (lf 7969849206241004863510) (lf 319495)) (node (lf 33538124849165) (lf 11543085084) (lf 33538124849165) (lf 33538124849165)) (node (lf 12249124504285601153036) (lf 1008906378800791606) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 811083) (lf 1130506871300915232) (lf 811083) (lf 811083))) (node (node (lf 7600842263877932630150) (lf 3383707) (lf 8117396144929766834212) (lf 7600842263877932630150)) (node (lf 1532083) (lf 136347495727132) (lf 1532083) (lf 1532083)) (node (lf 102762974726248130400518164) (lf 1117005965339295822) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 111830139851395718072385586) (lf 1022424880169648188) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5973155865) (lf 783720902088310828) (lf 5973155865) (lf 5973155865)) (node (lf 94905178115550791936065562) (lf 126457528238156) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 122610245001371) (lf 1035947767908565082) (lf 122610245001371) (lf 122610245001371)) (node (lf 9187586568371679461560) (lf 5903651734897633214476) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 8338730055520019054755) (lf 112159112331340) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1613893) (lf 9298122878036193493036) (lf 1613893) (lf 1613893)) (node (lf 1843297) (lf 1130522263255973902) (lf 1843297) (lf 1843297)) (node (lf 3162391) (lf 8117360104038119899150) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1384583) (lf 3359067) (lf 7010510430214329516058) (lf 1384583)) (node (lf 8707709974640019669132) (lf 94564711235612) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12322920488879339946054) (lf 9298077849736501100602) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 2056363) (lf 1022424878559035428) (lf 2056363) (lf 2056363))) (node (node (lf 1187981) (lf 102263507337244) (lf 8560145025396877279270) (lf 1187981)) (node (lf 846777896962130068) (lf 119858310889516) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 135804250415255) (lf 9371954909019137376334) (lf 135804250415255) (lf 135804250415255)) (node (lf 9224480056518695862450) (lf 1044959920871243838) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10404368996933625331722) (lf 819750798753185838) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 1548475) (lf 15435874388) (lf 1548475) (lf 1548475)) (node (lf 68725718605853) (lf 1144050653250650212) (lf 68725718605853) (lf 68725718605853)) (node (lf 1139548161054703804) (lf 8191075021639542636556) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 127005338443943) (lf 8926298196) (lf 127005338443943) (lf 127005338443943)) (node (lf 98530627489893313900199942) (lf 9371783754641110941742) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15101321377) (lf 1022425976996937748) (lf 15101321377) (lf 15101321377)) (node (lf 3195173) (lf 8191048004439824875540) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 548883) (lf 3473719) (lf 8117450179329202356244) (lf 548883)) (node (lf 11342766245) (lf 119855827943514) (lf 11342766245) (lf 11342766245)) (node (lf 14564270279) (lf 9372080992216517935150) (lf 14564270279) (lf 14564270279)) (node (lf 108203214782563297027211302) (lf 1022438071759241238) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 11476770955) (lf 3260777) (lf 6789140497428692369440) (lf 11476770955)) (node (lf 8781505959783715651750) (lf 1144026463994478620) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1695945) (lf 9372080998813587701818) (lf 1695945) (lf 1695945)) (node (lf 8523735087) (lf 1022439172344627238) (lf 8523735087) (lf 8523735087))) (node (node (lf 1220629) (lf 12214919222) (lf 8117450201319434911804) (lf 1220629)) (node (lf 105015642742935) (lf 112162400469046) (lf 105015642742935) (lf 105015642742935)) (node (lf 103972048137830297584074776) (lf 136347495727188) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 7986798647) (lf 1044959922884509788) (lf 7986798647) (lf 7986798647))) (node (node (lf 51131384569883) (lf 1008906381015384118) (lf 51131384569883) (lf 51131384569883)) (node (lf 17114325167) (lf 138553498501216) (lf 17114325167) (lf 17114325167)) (node (lf 1826911) (lf 1022421578413490188) (lf 1826911) (lf 1826911)) (node (lf 8389599329) (lf 8117450174931155845132) (lf 8389599329) (lf 8389599329)))) (node (node (node (lf 7158066364012550996100) (lf 3547567) (lf 8191093041535610290198) (lf 7158066364012550996100)) (node (lf 12550774955) (lf 139646903238756) (lf 12550774955) (lf 12550774955)) (node (lf 13758980235) (lf 9298086854736732602422) (lf 13758980235) (lf 13758980235)) (node (lf 15638257833) (lf 1022435873004388378) (lf 15638257833) (lf 15638257833))) (node (node (lf 774698310208405636) (lf 3424633) (lf 8117423164328507850784) (lf 774698310208405636)) (node (lf 11879702673) (lf 117654455762972) (lf 11879702673) (lf 11879702673)) (node (lf 14698602707) (lf 9298140910026889052236) (lf 14698602707) (lf 14698602707)) (node (lf 15906709681) (lf 1022420481854636088) (lf 15906709681) (lf 15906709681))) (node (node (lf 963870386017198214) (lf 1106020) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 16711622839) (lf 123157785346106) (lf 16711622839) (lf 16711622839)) (node (lf 104576584825608357357961290) (lf 1117010363385938006) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8121131097) (lf 7010429357724455305228) (lf 8121131097) (lf 8121131097))) (node (node (lf 1297089471455658008) (lf 102263507681338) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 855787295642878112) (lf 8264979109117012951084) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 140202833862871) (lf 1130494775464869902) (lf 140202833862871) (lf 140202833862871)) (node (lf 3195149) (lf 7010456380421731205134) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1368199) (lf 3424597) (lf 8191246163922941165590) (lf 1368199)) (node (lf 103915460059301) (lf 13690830876) (lf 103915460059301) (lf 103915460059301)) (node (lf 14832738507) (lf 1035927976699265078) (lf 14832738507) (lf 14832738507)) (node (lf 1958125) (lf 1022425977802244128) (lf 1958125) (lf 1958125))) (node (node (lf 1140973581) (lf 3506559) (lf 8191345250811324891172) (lf 1140973581)) (node (lf 12550824099) (lf 1135033558256893980) (lf 12550824099) (lf 12550824099)) (node (lf 48934106488855) (lf 8265105228598277226574) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007251) (lf 1130524465366270012) (lf 2007251) (lf 2007251))) (node (node (lf 14563877015) (lf 94566926155820) (lf 14563877015) (lf 14563877015)) (node (lf 103916399583387) (lf 13825114190) (lf 103916399583387) (lf 103916399583387)) (node (lf 9224362949183415074970) (lf 9371981937213971415130) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1024123) (lf 6936669403027247153164) (lf 1024123) (lf 1024123))) (node (node (lf 10773348921001831055364) (lf 1135019265209892940) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 97926090784102505085681668) (lf 9371927868729675431980) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6510338137) (lf 1130525561790906382) (lf 6510338137) (lf 6510338137)) (node (lf 3293463) (lf 6124994653782087483412) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1384581) (lf 3490139) (lf 8117360110635189665818) (lf 1384581)) (node (lf 34637904994343) (lf 963865983540641820) (lf 34637904994343) (lf 34637904994343)) (node (lf 14966972619) (lf 9298086856935755857978) (lf 14966972619) (lf 14966972619)) (node (lf 8389501029) (lf 1022439172210409508) (lf 8389501029) (lf 8389501029))) (node (node (lf 1204243) (lf 117656804573212) (lf 8117414165925346115632) (lf 1204243)) (node (lf 1098981675118133396) (lf 138550008840236) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 9076798002144061571270) (lf 9371981930616901648462) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121131093) (lf 1130524465903140932) (lf 8121131093) (lf 8121131093))) (node (node (lf 120409073868939) (lf 95666437783598) (lf 120409073868939) (lf 120409073868939)) (node (lf 16980091067) (lf 119861129461846) (lf 16980091067) (lf 16980091067)) (node (lf 68725987057741) (lf 9372081023002843512934) (lf 68725987057741) (lf 68725987057741)) (node (lf 2089087) (lf 7010510422517748121612) (lf 2089087) (lf 2089087))) (node (node (lf 6715398561535624495238) (lf 136348368306260) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 127008023044291) (lf 9298086850338686091310) (lf 127008023044291) (lf 127008023044291)) (node (lf 15101272225) (lf 1130525562193559572) (lf 15101272225) (lf 15101272225)) (node (lf 3227943) (lf 6936696429023057936404) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1335429) (lf 3227961) (lf 8560280123490093989908) (lf 1335429)) (node (lf 11879653541) (lf 123154228609120) (lf 11879653541) (lf 11879653541)) (node (lf 15638012101) (lf 837769592960401462) (lf 15638012101) (lf 15638012101)) (node (lf 9076870068535266394310) (lf 1044959918186889238) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 13624270987) (lf 3441003) (lf 7010510433512864399392) (lf 13624270987)) (node (lf 8781505959233624260750) (lf 1135020364117164060) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15101173961) (lf 981896874993287244) (lf 15101173961) (lf 15101173961)) (node (lf 1958095) (lf 1130504673351368752) (lf 1958095) (lf 1958095))) (node (node (lf 10182981046451145187332) (lf 13691314252) (lf 8560280145480326545468) (lf 10182981046451145187332)) (node (lf 9076626847213796245654) (lf 119858981978166) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 136903762043081) (lf 1144040757645852756) (lf 136903762043081) (lf 136903762043081)) (node (lf 16712130775) (lf 6124958620587021942796) (lf 16712130775) (lf 16712130775))) (node (node (lf 33537319477261) (lf 1035927978913873974) (lf 33537319477261) (lf 33537319477261)) (node (lf 140200551833775) (lf 16912449636) (lf 140200551833775) (lf 140200551833775)) (node (lf 53332690001999) (lf 1022438071088152588) (lf 53332690001999) (lf 53332690001999)) (node (lf 3195139) (lf 8191345237617185357836) (lf 3195139) (lf 3195139)))) (node (node (node (lf 303109) (lf 3162439) (lf 8191102048734865047574) (lf 303109)) (node (lf 11745452171) (lf 1135033558995271782) (lf 11745452171) (lf 11745452171)) (node (lf 14698504387) (lf 1144014369366638646) (lf 14698504387) (lf 14698504387)) (node (lf 16712016041) (lf 1044959918455324698) (lf 16712016041) (lf 16712016041))) (node (node (lf 1171471) (lf 3375485) (lf 8117459193125526880288) (lf 1171471)) (node (lf 11879686289) (lf 1144031961552699420) (lf 11879686289) (lf 11879686289)) (node (lf 14698569875) (lf 1144026463994675276) (lf 14698569875) (lf 14698569875)) (node (lf 958563) (lf 1130512370469748792) (lf 958563) (lf 958563))) (node (node (lf 2214797335) (lf 16644104312) (lf 2214797335) (lf 2214797335)) (node (lf 16711622809) (lf 138550948364346) (lf 16711622809) (lf 16711622809)) (node (lf 104576584825607806998102042) (lf 9298194958719975735382) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 66527500640313) (lf 8191020978444014092300) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 15100813465) (lf 1135009369605242938) (lf 15100813465) (lf 15100813465)) (node (lf 104465954111648) (lf 9150503889449974857772) (lf 104465954111648) (lf 104465954111648)) (node (lf 140202699612367) (lf 1130504671069667342) (lf 140202699612367) (lf 140202699612367)) (node (lf 3244303) (lf 6493974567954688507918) (lf 3244303) (lf 3244303)))) (node (node (node (lf 335889) (lf 3408215) (lf 6493974574551758274586) (lf 335889)) (node (lf 97318390243469) (lf 14630469660) (lf 97318390243469) (lf 97318390243469)) (node (lf 14832738445) (lf 9150620988537844842550) (lf 14832738445) (lf 14832738445)) (node (lf 1941675) (lf 1022439171941974048) (lf 1941675) (lf 1941675))) (node (node (lf 3288473613) (lf 3309953) (lf 6936804525309719674918) (lf 3288473613)) (node (lf 12685041813) (lf 1144052852273938460) (lf 12685041813) (lf 12685041813)) (node (lf 103367511432038939215151126) (lf 9298122896727891165262) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023635) (lf 1022425979815510078) (lf 2023635) (lf 2023635))) (node (node (lf 12416458905) (lf 94566926286892) (lf 12416458905) (lf 12416458905)) (node (lf 9224227824150619963546) (lf 13825245262) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332555817037) (lf 1135030259721994336) (lf 53332555817037) (lf 53332555817037)) (node (lf 2072827) (lf 8191048000041778364428) (lf 2072827) (lf 2072827))) (node (node (lf 1368103) (lf 113258623959118) (lf 1368103) (lf 1368103)) (node (lf 918844288368394372) (lf 9298194935630231552044) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 53332555800609) (lf 1022405086275698708) (lf 53332555800609) (lf 53332555800609)) (node (lf 3244315) (lf 5903651739295679725588) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1646737) (lf 3342687) (lf 7969840201240773361690) (lf 1646737)) (node (lf 34637770711055) (lf 1008906378532012060) (lf 34637770711055) (lf 34637770711055)) (node (lf 14966972559) (lf 1135009369000935482) (lf 14966972559) (lf 14966972559)) (node (lf 8389500973) (lf 1022418281623388198) (lf 8389500973) (lf 8389500973))) (node (node (lf 5570207763) (lf 126452763508764) (lf 7969840217733447778360) (lf 5570207763)) (node (lf 34638441930791) (lf 112161863598126) (lf 34638441930791) (lf 34638441930791)) (node (lf 9076798002144061472918) (lf 1008923970718318676) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980582645) (lf 1022435875957178438) (lf 16980582645) (lf 16980582645))) (node (node (lf 119859250946186) (lf 95666437914670) (lf 119859250946186) (lf 119859250946186)) (node (lf 1564735) (lf 136353804124246) (lf 1564735) (lf 1564735)) (node (lf 51132995575837) (lf 1130481581190922252) (lf 51132995575837) (lf 51132995575837)) (node (lf 115457101795695841518534718) (lf 8560036924712169029644) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 8486322024707295297670) (lf 981902375571374166) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8486466154191170060422) (lf 9298122879135705120814) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 843875) (lf 1022407285433204758) (lf 843875) (lf 843875)) (node (lf 3408175) (lf 8191075026037589147668) (lf 3408175) (lf 3408175)))))) (node (node (node (node (node (lf 286725) (lf 3178801) (lf 7969786154746709934100) (lf 286725)) (node (lf 7046766631) (lf 1035945571099918422) (lf 7046766631) (lf 7046766631)) (node (lf 5973286983) (lf 9371954891426951331886) (lf 5973286983) (lf 5973286983)) (node (lf 107598678076773038304280644) (lf 1022418280549646358) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1138699) (lf 3457381) (lf 8117450182627737239578) (lf 1138699)) (node (lf 97318524477583) (lf 112155823800348) (lf 97318524477583) (lf 97318524477583)) (node (lf 131405532684431) (lf 9298140900131284402234) (lf 131405532684431) (lf 131405532684431)) (node (lf 16980484301) (lf 1022424878693253158) (lf 16980484301) (lf 16980484301))) (node (node (lf 14161191059) (lf 139646903238684) (lf 7969885253729721565240) (lf 14161191059)) (node (lf 93696104730988573316399126) (lf 123156980039726) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53332287348809) (lf 1135026961187029076) (lf 53332287348809) (lf 53332287348809)) (node (lf 8121147495) (lf 1044959921408114758) (lf 8121147495) (lf 8121147495))) (node (node (lf 33537319477275) (lf 1144009971790233646) (lf 33537319477275) (lf 33537319477275)) (node (lf 1432179320012849198) (lf 126458467762266) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 139103322218701) (lf 1022407284762116108) (lf 139103322218701) (lf 139103322218701)) (node (lf 1148555360443678910) (lf 8117396131735627300876) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1597575) (lf 3440955) (lf 8191048005539336503318) (lf 1597575)) (node (lf 15637881001) (lf 1135030260460388448) (lf 15637881001) (lf 15637881001)) (node (lf 5302231115) (lf 8265060179407863906358) (lf 5302231115) (lf 5302231115)) (node (lf 66527500755045) (lf 1022413882771505178) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 24740957921293) (lf 3482023) (lf 8117360113933724549152) (lf 24740957921293)) (node (lf 97318524526761) (lf 6711574556) (lf 97318524526761) (lf 97318524526761)) (node (lf 1843401) (lf 1135019264605585484) (lf 1843401) (lf 1843401)) (node (lf 17114718415) (lf 1022425978875985968) (lf 17114718415) (lf 17114718415))) (node (node (lf 10256777027746147745798) (lf 14362402902) (lf 8117459212916736180292) (lf 10256777027746147745798)) (node (lf 11511308765289750265880) (lf 138550679928886) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1008925627905540248) (lf 9150566962934502342742) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 16577781975) (lf 5682263784414951669772) (lf 16577781975) (lf 16577781975))) (node (node (lf 51131384569877) (lf 1144014369970962486) (lf 51131384569877) (lf 51131384569877)) (node (lf 12819308721) (lf 138555109113976) (lf 12819308721) (lf 12819308721)) (node (lf 69825364451407) (lf 1130484879860072462) (lf 69825364451407) (lf 69825364451407)) (node (lf 3383707) (lf 7231790287708884205582) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1613957) (lf 3375437) (lf 7010609507207108591638) (lf 1613957)) (node (lf 33538393350181) (lf 1144050653720461432) (lf 33538393350181) (lf 33538393350181)) (node (lf 51132458639373) (lf 8265123229802647207990) (lf 51132458639373) (lf 51132458639373)) (node (lf 909411) (lf 1130500274231050272) (lf 909411) (lf 909411))) (node (node (lf 113811198697611) (lf 3506557) (lf 8560280130087163756576) (lf 113811198697611)) (node (lf 3959840803) (lf 1144034160575987740) (lf 3959840803) (lf 3959840803)) (node (lf 102762974726248130400632900) (lf 9372081008709192351820) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 811091) (lf 1130525564609478712) (lf 811091) (lf 811091))) (node (node (lf 5972893717) (lf 17046741118) (lf 5972893717) (lf 5972893717)) (node (lf 94905178124558541550665770) (lf 119860458373196) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 121510733373595) (lf 8486511200076538052698) (lf 121510733373595) (lf 121510733373595)) (node (lf 1121531563521933528) (lf 7969669056758351577100) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 11476967587) (lf 963882479503720524) (lf 11476967587) (lf 11476967587)) (node (lf 13624729795) (lf 1135001672419541036) (lf 13624729795) (lf 13624729795)) (node (lf 1144037465621479630) (lf 1022425976594284558) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3277077) (lf 8117315068041846112270) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1106053) (lf 3227993) (lf 8117288053041151606810) (lf 1106053)) (node (lf 8707709976289488486564) (lf 16912449564) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 43435743043599) (lf 9372080996614564446262) (lf 43435743043599) (lf 43435743043599)) (node (lf 1859787) (lf 1022418281489170468) (lf 1859787) (lf 1859787))) (node (node (lf 1187983) (lf 95666571690012) (lf 8117414160427787976742) (lf 1187983)) (node (lf 16443187365) (lf 113261241024556) (lf 16443187365) (lf 16443187365)) (node (lf 135804653084887) (lf 9371927887421373104206) (lf 135804653084887) (lf 135804653084887)) (node (lf 1859795) (lf 1130524465500487742) (lf 1859795) (lf 1859795))) (node (node (lf 32437539397643) (lf 1135001673158066220) (lf 32437539397643) (lf 32437539397643)) (node (lf 68723570860077) (lf 14630469716) (lf 68723570860077) (lf 68723570860077)) (node (lf 51133398294557) (lf 1117019159478976612) (lf 51133398294557) (lf 51133398294557)) (node (lf 8389369917) (lf 7010483400919983849484) (lf 8389369917) (lf 8389369917))) (node (node (lf 88859811120685952419553286) (lf 119855693643860) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 47834058006599) (lf 819750795330633774) (lf 47834058006599) (lf 47834058006599)) (node (lf 123710025212065) (lf 1022420479438716948) (lf 123710025212065) (lf 123710025212065)) (node (lf 3244321) (lf 7010456383720266088468) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 286731) (lf 3309873) (lf 8117396136133673811988) (lf 286731)) (node (lf 3825606697) (lf 1144031962157006934) (lf 3825606697) (lf 3825606697)) (node (lf 7047159881) (lf 9371981913024715604014) (lf 7047159881) (lf 7047159881)) (node (lf 57731273252903) (lf 1022425977131155478) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 5033287691) (lf 3424615) (lf 8191345245313766752282) (lf 5033287691)) (node (lf 105015105872015) (lf 112156897542172) (lf 105015105872015) (lf 105015105872015)) (node (lf 15101190349) (lf 9371954898024021098554) (lf 15101190349) (lf 15101190349)) (node (lf 7449927759) (lf 1130522264866586662) (lf 7449927759) (lf 7449927759))) (node (node (lf 12013756563) (lf 11678031918) (lf 8560280143281303289912) (lf 12013756563)) (node (lf 101717107859607) (lf 138550143057966) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526426865737) (lf 1117015860944044116) (lf 66526426865737) (lf 66526426865737)) (node (lf 8523800663) (lf 1044959922616074328) (lf 8523800663) (lf 8523800663))) (node (node (lf 51129237069845) (lf 100064484294710) (lf 51129237069845) (lf 51129237069845)) (node (lf 17114325179) (lf 15033204832) (lf 17114325179) (lf 17114325179)) (node (lf 1135030266232520908) (lf 1130500272888872972) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 8523849849) (lf 7969849200743446724620) (lf 8523849849) (lf 8523849849)))) (node (node (node (lf 1335443) (lf 3162431) (lf 7969714098252183502870) (lf 1335443)) (node (lf 3959808043) (lf 136348368306276) (lf 3959808043) (lf 3959808043)) (node (lf 13893214411) (lf 8043708257722201391158) (lf 13893214411) (lf 13893214411)) (node (lf 13282196222757233557544) (lf 1022421579353014298) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 81000833945388945089052676) (lf 3473779) (lf 7969840204539308245024) (lf 81000833945388945089052676)) (node (lf 11879702697) (lf 139646433132572) (lf 11879702697) (lf 11879702697)) (node (lf 5839167571) (lf 9298122895628379537484) (lf 5839167571) (lf 5839167571)) (node (lf 16040927409) (lf 1130524464560963632) (lf 16040927409) (lf 16040927409))) (node (node (lf 118209782161559) (lf 15033491552) (lf 8560280160873489334360) (lf 118209782161559)) (node (lf 16711622839) (lf 12482936890) (lf 16711622839) (lf 16711622839)) (node (lf 1117015867454455960) (lf 9298167937122211463254) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 2039929) (lf 6493920523659648335884) (lf 2039929) (lf 2039929))) (node (node (lf 53328528777233) (lf 981886982274367546) (lf 53328528777233) (lf 53328528777233)) (node (lf 12685090977) (lf 7527091331768779194412) (lf 12685090977) (lf 12685090977)) (node (lf 123710025195727) (lf 1130491476929937422) (lf 123710025195727) (lf 123710025195727)) (node (lf 3260681) (lf 8191029986742780477454) (lf 3260681) (lf 3260681)))) (node (node (node (lf 581639) (lf 3539277) (lf 8117423158830949711894) (lf 581639)) (node (lf 90673421238059478307651596) (lf 11677319196) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100344827939107644646129676) (lf 8486511180285328752694) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 811051) (lf 1022421579755667488) (lf 811051) (lf 811051))) (node (node (lf 927837190414786694) (lf 3408255) (lf 7010609514903689986084) (lf 927837190414786694)) (node (lf 1466531) (lf 138546787418140) (lf 1466531) (lf 1466531)) (node (lf 1761367) (lf 1135020364117213262) (lf 1761367) (lf 1761367)) (node (lf 2023669) (lf 972880880249536572) (lf 2023669) (lf 2023669))) (node (node (lf 10268893333) (lf 819749699107340332) (lf 10268893333) (lf 10268893333)) (node (lf 94905178124557991190806554) (lf 136353133035596) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9224371956933029675210) (lf 1135026961187111002) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1121531562716496056) (lf 6125012663782550487052) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1351717) (lf 1035940073541779532) (lf 1351717) (lf 1351717)) (node (lf 55530505150531) (lf 8265123224305089069100) (lf 55530505150531) (lf 55530505150531)) (node (lf 53332690051161) (lf 1022438071222370318) (lf 53332690051161) (lf 53332690051161)) (node (lf 3211543) (lf 8117414147233648443406) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1646727) (lf 3391835) (lf 7969741122048971030554) (lf 1646727)) (node (lf 8707709976289488437388) (lf 1035922479140667420) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12322920488879339945998) (lf 9371864826031473524794) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1663147) (lf 1022425978070679588) (lf 1663147) (lf 1663147))) (node (node (lf 11879587985) (lf 112159112134684) (lf 8191345251910836518950) (lf 11879587985)) (node (lf 1098981675520901284) (lf 123156845821996) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 122609976631447) (lf 1035941170838798414) (lf 122609976631447) (lf 122609976631447)) (node (lf 2007157) (lf 1022425980218163268) (lf 2007157) (lf 2007157))) (node (node (lf 10404369013426366930962) (lf 837765197128482862) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 12685107373) (lf 16643981396) (lf 12685107373) (lf 12685107373)) (node (lf 53332555767885) (lf 1144052852273938532) (lf 53332555767885) (lf 53332555767885)) (node (lf 1139548161054572732) (lf 8560009903114404757516) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 127005875314855) (lf 9060515924) (lf 127005875314855) (lf 127005875314855)) (node (lf 98531217785703672605851654) (lf 7896125293534955274286) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15101305049) (lf 1022435872601735188) (lf 15101305049) (lf 15101305049)) (node (lf 3309861) (lf 6125039689778361270292) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506487) (lf 8117459186528457113620) (lf 77978150488493595035746308)) (node (lf 11879653543) (lf 1135026961925505114) (lf 11879653543) (lf 11879653543)) (node (lf 15638012103) (lf 7527109351664846848054) (lf 15638012103) (lf 15638012103)) (node (lf 131407277777095) (lf 1130524462816133142) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 13624254603) (lf 3309929) (lf 8117306070738196004896) (lf 13624254603)) (node (lf 8781442908838841073806) (lf 113255335444508) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1843407) (lf 8265069198701746569292) (lf 1843407) (lf 1843407)) (node (lf 7449731119) (lf 1130525563401519142) (lf 7449731119) (lf 7449731119))) (node (node (lf 10182728842672787832836) (lf 12483338298) (lf 8117459208518689669180) (lf 10182728842672787832836)) (node (lf 7010591510958326464662) (lf 113261912113206) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709622509769) (lf 138546787418196) (lf 123709622509769) (lf 123709622509769)) (node (lf 7986667575) (lf 1044959923018727518) (lf 7986667575) (lf 7986667575))) (node (node (lf 18143888187405) (lf 1008906381149601846) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015911309487) (lf 139653010145376) (lf 105015911309487) (lf 105015911309487)) (node (lf 53332690034775) (lf 1022424876948422668) (lf 53332690034775) (lf 53332690034775)) (node (lf 211114689265784) (lf 8117459182130410602508) (lf 211114689265784) (lf 211114689265784)))) (node (node (node (lf 1089541) (lf 3195205) (lf 6936723451720333836310) (lf 1089541)) (node (lf 11611234443) (lf 139647037456484) (lf 11611234443) (lf 11611234443)) (node (lf 13893198019) (lf 9371873831031705026614) (lf 13893198019) (lf 13893198019)) (node (lf 136904835915977) (lf 1022438072027676698) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 918813498284261508) (lf 3449251) (lf 7969876233336327274528) (lf 918813498284261508)) (node (lf 11879686313) (lf 1035945568885194780) (lf 11879686313) (lf 11879686313)) (node (lf 14430134467) (lf 9371927886321861476428) (lf 14430134467) (lf 14430134467)) (node (lf 1941681) (lf 1022421581366280248) (lf 1941681) (lf 1941681))) (node (node (lf 963870385950048390) (lf 15436128358) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1515689) (lf 12483067962) (lf 1515689) (lf 1515689)) (node (lf 104576584825608357357961242) (lf 1135024762163855446) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8121032793) (lf 7231790286609372577804) (lf 8121032793) (lf 8121032793))) (node (node (lf 1297089471455658000) (lf 102263641899066) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 104466222612656) (lf 9150422824656682041388) (lf 104466222612656) (lf 104466222612656)) (node (lf 140202833862863) (lf 1022413881966198798) (lf 140202833862863) (lf 140202833862863)) (node (lf 3260685) (lf 7231817309306648477710) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1630343) (lf 3473749) (lf 8191345243114743496726) (lf 1630343)) (node (lf 95119232770189) (lf 13825064988) (lf 95119232770189) (lf 95119232770189)) (node (lf 13758980237) (lf 1116992771199893558) (lf 13758980237) (lf 13758980237)) (node (lf 1941731) (lf 1022435873407041568) (lf 1941731) (lf 1941731))) (node (node (lf 2214731791) (lf 3539327) (lf 8560280132286187012132) (lf 2214731791)) (node (lf 12550824083) (lf 1144040757645852700) (lf 12550824083) (lf 12550824083)) (node (lf 52232641470535) (lf 963883576666538062) (lf 52232641470535) (lf 52232641470535)) (node (lf 2007219) (lf 1130525564877914172) (lf 2007219) (lf 2007219))) (node (node (lf 10805780629) (lf 963864887183458348) (lf 10805780629) (lf 10805780629)) (node (lf 105015911211163) (lf 117661569302606) (lf 105015911211163) (lf 105015911211163)) (node (lf 9224371956382669815962) (lf 9372063002007264231514) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1040507) (lf 7010456379322219577356) (lf 1040507) (lf 1040507))) (node (node (lf 11611185315) (lf 1135019265344110668) (lf 11611185315) (lf 11611185315)) (node (lf 97926681115941660810297348) (lf 9298167914032467279916) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 53332690018337) (lf 1044959917650018318) (lf 53332690018337) (lf 53332690018337)) (node (lf 3326231) (lf 6789077440436839301140) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1646725) (lf 3539291) (lf 7010591495007622332442) (lf 1646725)) (node (lf 26941189316623) (lf 1008901980485435420) (lf 26941189316623) (lf 26941189316623)) (node (lf 13893197967) (lf 9371873833230728282170) (lf 13893197967) (lf 13893197967)) (node (lf 7315693645) (lf 1044959919126413348) (lf 7315693645) (lf 7315693645))) (node (node (lf 1543675923) (lf 123154228576284) (lf 8117423173124600873008) (lf 1543675923)) (node (lf 1098981675520786580) (lf 139649520484396) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 8191327264458147414166) (lf 9372062995410194464846) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8389566565) (lf 1022439174357893188) (lf 8389566565) (lf 8389566565))) (node (node (lf 102264984453258) (lf 95666572001326) (lf 102264984453258) (lf 102264984453258)) (node (lf 1548461) (lf 123159664394326) (lf 1548461) (lf 1548461)) (node (lf 53332555702301) (lf 9372081032898448162936) (lf 53332555702301) (lf 53332555702301)) (node (lf 8523800687) (lf 7231871351402665394188) (lf 8523800687) (lf 8523800687))) (node (node (lf 8486285992611741450374) (lf 136348502523988) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127008023109831) (lf 9371873826633658515502) (lf 127008023109831) (lf 127008023109831)) (node (lf 1013431976714764448) (lf 1044959918052671508) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3260711) (lf 7010483405318030360596) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1597573) (lf 3277113) (lf 6125012669280108625942) (lf 1597573)) (node (lf 12416524453) (lf 123154362826848) (lf 12416524453) (lf 12416524453)) (node (lf 1777865) (lf 8486340043499488362550) (lf 1777865) (lf 1777865)) (node (lf 9076870068535266394278) (lf 1022405086678351898) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 11476885643) (lf 3457387) (lf 7969741125347505913888) (lf 11476885643)) (node (lf 1450033) (lf 1144027563506122780) (lf 1450033) (lf 1450033)) (node (lf 1679561) (lf 1008918473160163404) (lf 1679561) (lf 1679561)) (node (lf 1958063) (lf 1022420481317765168) (lf 1958063) (lf 1958063))) (node (node (lf 10268876947) (lf 13825515598) (lf 8117450202418946539582) (lf 10268876947)) (node (lf 9076653869361651826838) (lf 123157516910646) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 136903762043033) (lf 1135043453861691476) (lf 136903762043033) (lf 136903762043033)) (node (lf 16712130743) (lf 6493893502061884063756) (lf 16712130743) (lf 16712130743))) (node (node (lf 51129505521677) (lf 1116992772072472630) (lf 51129505521677) (lf 51129505521677)) (node (lf 1144019321196298414) (lf 17046683748) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 69825498701911) (lf 1130524462145044492) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326211) (lf 8560280119092047478796) (lf 3326211) (lf 3326211)))) (node (node (node (lf 565253) (lf 3211591) (lf 8191147084731138834454) (lf 565253)) (node (lf 12550758563) (lf 1144040758115811430) (lf 12550758563) (lf 12550758563)) (node (lf 14698504331) (lf 8486466144289054965814) (lf 14698504331) (lf 14698504331)) (node (lf 1117020816129196200) (lf 1022407286104293408) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 43433863553039) (lf 3391869) (lf 8117540257918819696672) (lf 43433863553039)) (node (lf 1450153) (lf 1008926169741606940) (lf 1450153) (lf 1450153)) (node (lf 51132995625029) (lf 9298194953222417596492) (lf 51132995625029) (lf 51132995625029)) (node (lf 958547) (lf 1022435875017654328) (lf 958547) (lf 958547))) (node (node (lf 3825410071) (lf 16912449541) (lf 3825410071) (lf 3825410071)) (node (lf 16711622825) (lf 139650460008506) (lf 16711622825) (lf 16711622825)) (node (lf 122610379350227) (lf 9371981935014948159574) (lf 122610379350227) (lf 122610379350227)) (node (lf 113643491687329514818043960) (lf 8559955859918876213260) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 15100813457) (lf 1135009369739460666) (lf 15100813457) (lf 15100813457)) (node (lf 103366442483872) (lf 9371864818334892130348) (lf 103366442483872) (lf 103366442483872)) (node (lf 140202699579599) (lf 1022420479036063758) (lf 140202699579599) (lf 140202699579599)) (node (lf 3260687) (lf 7969714093854136991758) (lf 3260687) (lf 3260687)))) (node (node (node (lf 598033) (lf 3424599) (lf 6789122479731647971354) (lf 598033)) (node (lf 103915728511117) (lf 15033171996) (lf 103915728511117) (lf 103915728511117)) (node (lf 15906480269) (lf 9298194941127789690934) (lf 15906480269) (lf 15906480269)) (node (lf 1958115) (lf 1130525562998865952) (lf 1958115) (lf 1958115))) (node (node (lf 3288604689) (lf 100064484048903) (lf 7010591501604692099110) (lf 3288604689)) (node (lf 12685090981) (lf 95669054717996) (lf 12685090981) (lf 12685090981)) (node (lf 103367511432038389123694614) (lf 9371909873022863589454) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2023603) (lf 1022435875420307518) (lf 2023603) (lf 2023603))) (node (node (lf 14563942553) (lf 94564711235591) (lf 14563942553) (lf 14563942553)) (node (lf 9224218816401005428890) (lf 136353267253326) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 68725987057755) (lf 1144037459110953056) (lf 68725987057755) (lf 68725987057755)) (node (lf 2089211) (lf 6125039685380314759180) (lf 2089211) (lf 2089211))) (node (node (lf 56628540203047) (lf 1135020364855738446) (lf 56628540203047) (lf 56628540203047)) (node (lf 109964384813188) (lf 9371981911925203976236) (lf 109964384813188) (lf 109964384813188)) (node (lf 6510321697) (lf 1022407285298987028) (lf 6510321697) (lf 6510321697)) (node (lf 3375389) (lf 6125012668180596998164) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1384601) (lf 3514795) (lf 8117414153830718210074) (lf 1384601)) (node (lf 91277957943850287122169894) (lf 1116992771199516700) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16040714383) (lf 8265105217603160948794) (lf 16040714383) (lf 16040714383)) (node (lf 7315497005) (lf 1130504672680280102) (lf 7315497005) (lf 7315497005))) (node (node (lf 1812127763) (lf 126452897726492) (lf 8117414170323392626744) (lf 1812127763)) (node (lf 34638441930775) (lf 113261375242286) (lf 34638441930775) (lf 34638441930775)) (node (lf 9076798001593970114710) (lf 1117010363385823316) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2040053) (lf 1022438074980466758) (lf 2040053) (lf 2040053))) (node (node (lf 981886983751221386) (lf 95666572132398) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 34638576148527) (lf 138552827412566) (lf 34638576148527) (lf 34638576148527)) (node (lf 68725718556701) (lf 1022398488668962828) (lf 68725718556701) (lf 68725718556701)) (node (lf 140204310388959) (lf 7969786150348663422988) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1384489) (lf 1008923970718318597) (lf 1384489) (lf 1384489)) (node (lf 8486466157489772093574) (lf 9371909855430677545006) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1892579) (lf 1022408384944848918) (lf 1892579) (lf 1892579)) (node (lf 3440943) (lf 8560009907512451268628) (lf 3440943) (lf 3440943)))))) (node (node (node (node (node (lf 548869) (lf 3211569) (lf 8117360107336654782484) (lf 548869)) (node (lf 3288670245) (lf 1117010364392734806) (lf 3288670245) (lf 3288670245)) (node (lf 7047028807) (lf 1135002771931299886) (lf 7047028807) (lf 7047028807)) (node (lf 107598678076773038304280612) (lf 1022420479572934678) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1006739467) (lf 3506533) (lf 8117459189826991996954) (lf 1006739467)) (node (lf 105015240155279) (lf 963882476215304220) (lf 105015240155279) (lf 105015240155279)) (node (lf 131406606491791) (lf 1008908577824047162) (lf 131406606491791) (lf 131406606491791)) (node (lf 16980484269) (lf 1022425978204897318) (lf 16980484269) (lf 16980484269))) (node (node (lf 10403111059) (lf 139647037456412) (lf 8117540271112959230008) (lf 10403111059)) (node (lf 101717107957911) (lf 11677761582) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526963769431) (lf 1144034160575987796) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121147479) (lf 990910671921840216) (lf 8121147479) (lf 8121147479))) (node (node (lf 51129505521691) (lf 1144009971924451374) (lf 51129505521691) (lf 51129505521691)) (node (lf 1432213954964701238) (lf 136354072559706) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 1135030266232520908) (lf 1022408384273760268) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 1148555360443547838) (lf 7010609501709550452748) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 1204363) (lf 3473723) (lf 6125039690877872898070) (lf 1204363)) (node (lf 1400875) (lf 1144037459715145824) (lf 1400875) (lf 1400875)) (node (lf 5167996995) (lf 9150503894947532996662) (lf 5167996995) (lf 5167996995)) (node (lf 66527500738633) (lf 1022418280818081818) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 42333143965709) (lf 3359091) (lf 7010591498306157215776) (lf 42333143965709)) (node (lf 11879702701) (lf 126450682986524) (lf 11879702701) (lf 11879702701)) (node (lf 1843345) (lf 1144026463994544204) (lf 1843345) (lf 1843345)) (node (lf 17114718383) (lf 1130512369932877872) (lf 17114718383) (lf 17114718383))) (node (node (lf 84023517546404981246148614) (lf 14630821978) (lf 8117540277710028996676) (lf 84023517546404981246148614)) (node (lf 11511308765289750265880) (lf 139650191573046) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1117015867454570648) (lf 9298140915524447191126) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 16577781943) (lf 5903624713299868942348) (lf 16577781943) (lf 16577781943))) (node (node (lf 51131384569869) (lf 918836587491065914) (lf 51131384569869) (lf 51131384569869)) (node (lf 12819308705) (lf 139654620758136) (lf 12819308705) (lf 12819308705)) (node (lf 69825364418639) (lf 1022399588314824718) (lf 69825364418639) (lf 69825364418639)) (node (lf 3178761) (lf 8117234003248553295886) (lf 3178761) (lf 3178761)))) (node (node (node (lf 122887) (lf 3440973) (lf 7969840199041750106134) (lf 122887)) (node (lf 26941055082509) (lf 1144050653854679160) (lf 26941055082509) (lf 26941055082509)) (node (lf 12249124504285601153092) (lf 8486484158687564480566) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 909387) (lf 1022418281220735008) (lf 909387) (lf 909387))) (node (node (lf 783705509597364358) (lf 3539325) (lf 8560036937906308562980) (lf 783705509597364358)) (node (lf 3959840787) (lf 1135030259721961500) (lf 3959840787) (lf 3959840787)) (node (lf 102762974726248130400632852) (lf 981897974504915022) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 811059) (lf 1044959920468590648) (lf 811059) (lf 811059))) (node (node (lf 3825475609) (lf 17046683655) (lf 3825475609) (lf 3825475609)) (node (lf 94905178124558541550665754) (lf 123158993305676) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 122610245066955) (lf 9298167939321234718810) (lf 122610245066955) (lf 122610245066955)) (node (lf 1121531563521933496) (lf 8117243009348296425484) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 11476983971) (lf 981896877879017548) (lf 11476983971) (lf 11476983971)) (node (lf 14161600707) (lf 1144008871808499756) (lf 14161600707) (lf 14161600707)) (node (lf 1144037465621446862) (lf 1130512367651176462) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3293461) (lf 7305703364793423233038) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1187975) (lf 3277145) (lf 8191075029336124031002) (lf 1187975)) (node (lf 8707655931444491223180) (lf 17046683676) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 52232104534031) (lf 8265060181606887161914) (lf 52232104534031) (lf 52232104534031)) (node (lf 1859755) (lf 1022420480512458788) (lf 1859755) (lf 1859755))) (node (node (lf 10805715085) (lf 100064484048924) (lf 7969849215037097885734) (lf 10805715085)) (node (lf 16443187349) (lf 11543412780) (lf 16443187349) (lf 16443187349)) (node (lf 122610110881943) (lf 1008919572940324942) (lf 122610110881943) (lf 122610110881943)) (node (lf 1859763) (lf 1022439173955239998) (lf 1859763) (lf 1859763))) (node (node (lf 50031738724379) (lf 1144008872278605868) (lf 50031738724379) (lf 50031738724379)) (node (lf 68723570860061) (lf 15033172052) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725718605901) (lf 1135033558256894052) (lf 68725718605901) (lf 68725718605901)) (node (lf 114852565098911132447113276) (lf 7969714092754625363980) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 96218610196643) (lf 123154228576340) (lf 96218610196643) (lf 96218610196643)) (node (lf 56630687899719) (lf 8264961095818015064110) (lf 56630687899719) (lf 56630687899719)) (node (lf 15101321433) (lf 1022421578950361108) (lf 15101321433) (lf 15101321433)) (node (lf 3293473) (lf 7969687075554907602964) (lf 3293473) (lf 3293473))))) (node (node (node (node (lf 548875) (lf 3408183) (lf 8117414150532183326740) (lf 548875)) (node (lf 7046832169) (lf 1008926172358901850) (lf 7046832169) (lf 7046832169)) (node (lf 13490512069) (lf 9298276001523035996206) (lf 13490512069) (lf 13490512069)) (node (lf 108203214782563847118798918) (lf 1130512368188047382) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 9597722763) (lf 3457383) (lf 8560280126788628873242) (lf 9597722763)) (node (lf 131403384938639) (lf 1117004865827602460) (lf 131403384938639) (lf 131403384938639)) (node (lf 1695949) (lf 1135009369001066554) (lf 1695949) (lf 1695949)) (node (lf 7449927727) (lf 1022438072832983078) (lf 7449927727) (lf 7449927727))) (node (node (lf 14161240211) (lf 11678048302) (lf 8560289150480558047288) (lf 14161240211)) (node (lf 135802102669463) (lf 139649654702126) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526426865689) (lf 1135030259721961556) (lf 66526426865689) (lf 66526426865689)) (node (lf 8523800631) (lf 1022439175968505948) (lf 8523800631) (lf 8523800631))) (node (node (lf 33537051025421) (lf 963870384741597238) (lf 33537051025421) (lf 33537051025421)) (node (lf 12819292335) (lf 126458870415456) (lf 12819292335) (lf 12819292335)) (node (lf 138553297944780) (lf 1022418279878557708) (lf 138553297944780) (lf 138553297944780)) (node (lf 8523849825) (lf 8117423153333391573004) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 1597587) (lf 3309887) (lf 8117288050842128351254) (lf 1597587)) (node (lf 11745468587) (lf 138547391594596) (lf 11745468587) (lf 11745468587)) (node (lf 13758980291) (lf 8265069186607118663734) (lf 13758980291) (lf 13758980291)) (node (lf 16712016103) (lf 1022424877887946778) (lf 16712016103) (lf 16712016103))) (node (node (lf 81000834017453136398098436) (lf 3506547) (lf 8117414157129253093408) (lf 81000834017453136398098436)) (node (lf 11879702673) (lf 981902372551442460) (lf 11879702673) (lf 11879702673)) (node (lf 6107603027) (lf 9371909871923351961676) (lf 6107603027) (lf 6107603027)) (node (lf 1958065) (lf 1022439173015715888) (lf 1958065) (lf 1958065))) (node (node (lf 819738705199775878) (lf 819205) (lf 8560289168072744091736) (lf 819738705199775878)) (node (lf 12416639145) (lf 117660227125306) (lf 12416639145) (lf 12416639145)) (node (lf 1794139) (lf 9371954913417183887446) (lf 1794139) (lf 1794139)) (node (lf 8121147497) (lf 6789068428839538032652) (lf 8121147497) (lf 8121147497))) (node (node (lf 1297054836503805968) (lf 1008908580038639674) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 12685025441) (lf 8264961094718503436332) (lf 12685025441) (lf 12685025441)) (node (lf 140202833862875) (lf 1022407284896333838) (lf 140202833862875) (lf 140202833862875)) (node (lf 3293449) (lf 5903651735997144842254) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1171591) (lf 3457359) (lf 8560145016600784257046) (lf 1171591)) (node (lf 90673421238057828838834188) (lf 12214255644) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12249124504285601103884) (lf 9298167919530025418806) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 614443) (lf 1130507970812559392) (lf 614443) (lf 614443))) (node (node (lf 927837190347636870) (lf 3441023) (lf 8117423166527531106340) (lf 927837190347636870)) (node (lf 1466515) (lf 139646433263644) (lf 1466515) (lf 1466515)) (node (lf 52232775721031) (lf 1144027563506171982) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056437) (lf 1022435875286089788) (lf 2056437) (lf 2056437))) (node (node (lf 10805780631) (lf 837764097616855084) (lf 10805780631) (lf 10805780631)) (node (lf 105016045559963) (lf 138552156323916) (lf 105016045559963) (lf 105016045559963)) (node (lf 9224371956933029675162) (lf 1144034160576069722) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1121530463204868280) (lf 6493947545257412608012) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 55528357437477) (lf 1117004866700378188) (lf 55528357437477) (lf 55528357437477)) (node (lf 55531042054213) (lf 9150566939844758159404) (lf 55531042054213) (lf 55531042054213)) (node (lf 6510338141) (lf 1130524462279262222) (lf 6510338141) (lf 6510338141)) (node (lf 3227927) (lf 8117423154432903200782) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1187973) (lf 3440987) (lf 8117315074638915878938) (lf 1187973)) (node (lf 1433647) (lf 1116987273641295900) (lf 1433647) (lf 1433647)) (node (lf 100949364644899552838074382) (lf 8265069188806141919290) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9224444023323630321834) (lf 1022435873675477028) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1319057) (lf 8926167068) (lf 8117396151526836600880) (lf 1319057)) (node (lf 1098981675520901268) (lf 11543543852) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 122609976533143) (lf 1135020364117344334) (lf 122609976533143) (lf 122609976533143)) (node (lf 8389599349) (lf 1022435875822960708) (lf 8389599349) (lf 8389599349))) (node (node (lf 10404369013426366930954) (lf 918829990421299246) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 16980091067) (lf 16912449620) (lf 16980091067) (lf 16980091067)) (node (lf 68725987057749) (lf 9298276032309361573990) (lf 68725987057749) (lf 68725987057749)) (node (lf 1139548160517701820) (lf 8117306059743079727116) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 100617059360931) (lf 126452763508820) (lf 100617059360931) (lf 100617059360931)) (node (lf 98531217821732469624815622) (lf 9298077843139431333934) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 123709890961569) (lf 1022438071625023508) (lf 123709890961569) (lf 123709890961569)) (node (lf 3162407) (lf 6493974571253223391252) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1138821) (lf 3178809) (lf 8117540251321749930004) (lf 1138821)) (node (lf 12416524455) (lf 1144034161180262490) (lf 12416524455) (lf 12416524455)) (node (lf 1646789) (lf 7600896327959819272246) (lf 1646789) (lf 1646789)) (node (lf 128108608413863) (lf 1022439171270885398) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10403045515) (lf 3359083) (lf 8191093047033168429088) (lf 10403045515)) (node (lf 8781505959783715651726) (lf 963883575726948380) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 15101190289) (lf 9298086866831360507980) (lf 15101190289) (lf 15101190289)) (node (lf 1958119) (lf 1044959919260631078) (lf 1958119) (lf 1958119))) (node (node (lf 83418980732527781374738436) (lf 12483354682) (lf 8117540273311982485564) (lf 83418980732527781374738436)) (node (lf 9076653869361651925158) (lf 12214501430) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136904298930391) (lf 139646433263700) (lf 136904298930391) (lf 136904298930391)) (node (lf 17114800375) (lf 5460875833932270125068) (lf 17114800375) (lf 17114800375))) (node (node (lf 33537319477269) (lf 100064484425782) (lf 33537319477269) (lf 33537319477269)) (node (lf 140200551866551) (lf 15435874404) (lf 140200551866551) (lf 140200551866551)) (node (lf 53332690034767) (lf 1022425976460066828) (lf 53332690034767) (lf 53332690034767)) (node (lf 211114555015264) (lf 8117540246923703418892) (lf 211114555015264) (lf 211114555015264)))) (node (node (node (lf 106501) (lf 3260741) (lf 7010510428015306260502) (lf 106501)) (node (lf 11745452195) (lf 1117019160351539302) (lf 11745452195) (lf 11745452195)) (node (lf 14698537163) (lf 1008906378532257846) (lf 14698537163) (lf 14698537163)) (node (lf 136904835915945) (lf 1130524463084568602) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 918828891447050372) (lf 3187075) (lf 8117450185926272122912) (lf 918828891447050372)) (node (lf 11879686289) (lf 1117010363385823260) (lf 11879686289) (lf 11879686289)) (node (lf 14430134419) (lf 9298167931624653324364) (lf 14430134419) (lf 14430134419)) (node (lf 1908913) (lf 1022424879901212728) (lf 1908913) (lf 1908913))) (node (node (lf 1253401) (lf 15436144742) (lf 1253401) (lf 1253401)) (node (lf 1515673) (lf 126456320278586) (lf 1515673) (lf 1515673)) (node (lf 104576584825608357357895706) (lf 1144031961552814166) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8121032761) (lf 7969660049559096819724) (lf 8121032761) (lf 8121032761))) (node (node (lf 1297089471455625232) (lf 1035930177802911802) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 104466222612640) (lf 9371783753541599313964) (lf 104466222612640) (lf 104466222612640)) (node (lf 122610245099727) (lf 1130500273023090702) (lf 122610245099727) (lf 122610245099727)) (node (lf 3162383) (lf 7969687072256372719630) (lf 3162383) (lf 3162383)))) (node (node (node (lf 139271) (lf 3490133) (lf 8560289131788860375062) (lf 139271)) (node (lf 103915460059277) (lf 688156) (lf 103915460059277) (lf 103915460059277)) (node (lf 14832738501) (lf 1135007169977810998) (lf 14832738501) (lf 14832738501)) (node (lf 2056429) (lf 1022438072430329888) (lf 2056429) (lf 2056429))) (node (node (lf 3288473615) (lf 3178881) (lf 8117360117232259432486) (lf 3288473615)) (node (lf 12685090995) (lf 1135043453861691420) (lf 12685090995) (lf 12685090995)) (node (lf 52232641372183) (lf 8486466157483194499150) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056439) (lf 1044959920737026108) (lf 2056439) (lf 2056439))) (node (node (lf 12416393365) (lf 981879285692973100) (lf 12416393365) (lf 12416393365)) (node (lf 9224227824150620029098) (lf 119860592590926) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1810525) (lf 9372081016405773746266) (lf 1810525) (lf 1810525)) (node (lf 1007707) (lf 7969687071156861091852) (lf 1007707) (lf 1007707))) (node (node (lf 11611218085) (lf 963883579015348302) (lf 11611218085) (lf 11611218085)) (node (lf 97926681115943860034904068) (lf 9371954890327439704108) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 6510338081) (lf 1022399588717477908) (lf 6510338081) (lf 6510338081)) (node (lf 3162395) (lf 7010438369321756573716) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1253521) (lf 3277151) (lf 7969822186842263846938) (lf 1253521)) (node (lf 34637904994319) (lf 1116988373152940060) (lf 34637904994319) (lf 34637904994319)) (node (lf 14966972615) (lf 1008908577555513402) (lf 14966972615) (lf 14966972615)) (node (lf 7315693613) (lf 1022413883576811558) (lf 7315693613) (lf 7315693613))) (node (node (lf 1812111379) (lf 123154362794012) (lf 8191345257408394657840) (lf 1812111379)) (node (lf 1499191) (lf 100067235512366) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571222) (lf 9372081009808703979598) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8389566549) (lf 1130525565414785092) (lf 8389566549) (lf 8389566549))) (node (node (lf 119857170497674) (lf 1008901982968873006) (lf 119857170497674) (lf 119857170497674)) (node (lf 2072765) (lf 14362116182) (lf 2072765) (lf 2072765)) (node (lf 68725987057693) (lf 124807724097604) (lf 68725987057693) (lf 68725987057693)) (node (lf 8523735135) (lf 7969741114352389636108) (lf 8523735135) (lf 8523735135))) (node (node (lf 8486322021408760414342) (lf 138547525812308) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7896134315035445444742) (lf 1135002771931168814) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1859683) (lf 1022401787874983958) (lf 1859683) (lf 1859683)) (node (lf 3309863) (lf 7969714097152671875092) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1138823) (lf 3309881) (lf 7010456384819777716246) (lf 1138823)) (node (lf 15637749925) (lf 1035951068658057312) (lf 15637749925) (lf 15637749925)) (node (lf 1908937) (lf 9297996782744185028662) (lf 1908937) (lf 1908937)) (node (lf 8781695141208057757862) (lf 1130491477735243802) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 13624369291) (lf 3506539) (lf 8117315077937450762272) (lf 13624369291)) (node (lf 11215841098488869093392) (lf 117653516222492) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1843405) (lf 112156897607756) (lf 1843405) (lf 1843405)) (node (lf 17114718439) (lf 1130507971886301232) (lf 17114718439) (lf 17114718439))) (node (node (lf 83572884127876) (lf 13825531982) (lf 8117540274411494113342) (lf 83572884127876)) (node (lf 9076653868811560468630) (lf 12214632502) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136904298930377) (lf 1144050653250650196) (lf 136904298930377) (lf 136904298930377)) (node (lf 17114783975) (lf 7010402336126691033100) (lf 17114783975) (lf 17114783975))) (node (node (lf 51131384602653) (lf 1135007170581987382) (lf 51131384602653) (lf 51131384602653)) (node (lf 12819341497) (lf 136354877866086) (lf 12819341497) (lf 12819341497)) (node (lf 69825498701903) (lf 1022439170599796748) (lf 69825498701903) (lf 69825498701903)) (node (lf 3416479) (lf 5903624714399380570126) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1155205) (lf 3260743) (lf 6936804516513626652694) (lf 1155205)) (node (lf 12550758539) (lf 1144040758250029158) (lf 12550758539) (lf 12550758539)) (node (lf 1679437) (lf 9150548930943806783542) (lf 1679437) (lf 1679437)) (node (lf 893027) (lf 1022408385615937568) (lf 893027) (lf 893027))) (node (node (lf 9961448974183116652550) (lf 3416479) (lf 8191327234213792120864) (lf 9961448974183116652550)) (node (lf 1450129) (lf 119853479051292) (lf 1450129) (lf 1450129)) (node (lf 51133264076869) (lf 9371981929517390020684) (lf 51133264076869) (lf 51133264076869)) (node (lf 958515) (lf 1022438074040942648) (lf 958515) (lf 958515))) (node (node (lf 5972893719) (lf 16912523388) (lf 5972893719) (lf 5972893719)) (node (lf 16711622809) (lf 113263388508236) (lf 16711622809) (lf 16711622809)) (node (lf 122610379350219) (lf 9372062999808240975958) (lf 122610379350219) (lf 122610379350219)) (node (lf 136905775456473) (lf 6124994649384040972300) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 123156108083344) (lf 1144016568860000314) (lf 123156108083344) (lf 123156108083344)) (node (lf 4765294659) (lf 9298086849239174463532) (lf 4765294659) (lf 4765294659)) (node (lf 9371954918371161194702) (lf 1130507969604599822) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3293455) (lf 8117288046444081840142) (lf 3293455) (lf 3293455)))) (node (node (node (lf 335897) (lf 3473751) (lf 6936696432321592819738) (lf 335897)) (node (lf 103915460010125) (lf 819228) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854107422429315212) (lf 9371981917422762115126) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056431) (lf 1044959918857977888) (lf 2056431) (lf 2056431))) (node (node (lf 9731956877) (lf 1105948) (lf 8117396146029278461990) (lf 9731956877)) (node (lf 12685090965) (lf 100067101294636) (lf 12685090965) (lf 12685090965)) (node (lf 122610110882003) (lf 8265123242996786741326) (lf 122610110882003) (lf 122610110882003)) (node (lf 2056419) (lf 1130522266477199422) (lf 2056419) (lf 2056419))) (node (node (lf 14564139161) (lf 1035922481221517356) (lf 14564139161) (lf 14564139161)) (node (lf 9224227823600260169882) (lf 138552290541646) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332555816989) (lf 9298194964217533874272) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056411) (lf 6493974566855176880140) (lf 2056411) (lf 2056411))) (node (node (lf 88858040197222780681601030) (lf 1144027563976278094) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 112163408068740) (lf 9298276000423524368428) (lf 112163408068740) (lf 112163408068740)) (node (lf 6510288929) (lf 1022408384810631188) (lf 6510288929) (lf 6510288929)) (node (lf 3522845) (lf 6493947549655459119124) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1646745) (lf 3375461) (lf 8191201130125690634266) (lf 1646745)) (node (lf 91277957943849737030778894) (lf 1008908577555300380) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 113813078204559) (lf 9298122885732774887482) (lf 113813078204559) (lf 113813078204559)) (node (lf 2072813) (lf 1022420480646676518) (lf 2072813) (lf 2072813))) (node (node (lf 10134659219) (lf 136348368306204) (lf 8117423177522647384120) (lf 10134659219)) (node (lf 31339772698647) (lf 11677630510) (lf 31339772698647) (lf 31339772698647)) (node (lf 1777753) (lf 1135024762163740756) (lf 1777753) (lf 1777753)) (node (lf 2072821) (lf 1130524466037358662) (lf 2072821) (lf 2072821))) (node (node (lf 981886983751221386) (lf 1116988374025961518) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 69823216705591) (lf 139652339056726) (lf 69823216705591) (lf 69823216705591)) (node (lf 68725718491165) (lf 1022399588180606988) (lf 68725718491165) (lf 68725718491165)) (node (lf 140204310257855) (lf 8117360102938608271372) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 2751782949) (lf 1008923973335646294) (lf 2751782949) (lf 2751782949)) (node (lf 8486466157489704943750) (lf 9298140893534214635566) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1859779) (lf 1130494776001740822) (lf 1859779) (lf 1859779)) (node (lf 3457327) (lf 6789149498030877360148) (lf 3457327) (lf 3457327)))))) (node (node (node (node (node (lf 155655) (lf 3244337) (lf 7010591491709087449108) (lf 155655)) (node (lf 3825541157) (lf 1135024762768031830) (lf 3825541157) (lf 3825541157)) (node (lf 5973286981) (lf 1144009971320258606) (lf 5973286981) (lf 5973286981)) (node (lf 107598678076771388835266596) (lf 1022421579084578838) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1812045835) (lf 3359079) (lf 8117540254620284813338) (lf 1812045835)) (node (lf 96218744414351) (lf 981896874993221660) (lf 96218744414351) (lf 96218744414351)) (node (lf 8781650092016033906830) (lf 8486511182484352008250) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 15906480301) (lf 1130512369261789222) (lf 15906480301) (lf 15906480301))) (node (node (lf 12013723795) (lf 11543814188) (lf 8191327247407931654200) (lf 12013723795)) (node (lf 105015777091751) (lf 126455514972206) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526426882073) (lf 123152013983828) (lf 66526426882073) (lf 66526426882073)) (node (lf 8121147447) (lf 1022438076188426328) (lf 8121147447) (lf 8121147447))) (node (node (lf 15944730714125) (lf 837769595174993974) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819325111) (lf 138553095848026) (lf 12819325111) (lf 12819325111)) (node (lf 123160135155916) (lf 1130494775330652172) (lf 123160135155916) (lf 123160135155916)) (node (lf 1148555359906676926) (lf 7969840193544191967244) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 1335435) (lf 3506491) (lf 6789122477532624715798) (lf 1335435)) (node (lf 3154485291) (lf 126452763508836) (lf 3154485291) (lf 3154485291)) (node (lf 6107537483) (lf 9298077847537477845046) (lf 6107537483) (lf 6107537483)) (node (lf 66527500738601) (lf 1022420479841370138) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 42334217805837) (lf 3391859) (lf 7969822190140798730272) (lf 42334217805837)) (node (lf 97318524526737) (lf 136347495596060) (lf 97318524526737) (lf 97318524526737)) (node (lf 1008919579920498832) (lf 8486466156383682871372) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 16040714415) (lf 1022435874480783408) (lf 16040714415) (lf 16040714415))) (node (node (lf 10256777044238889312262) (lf 14630838362) (lf 8191345268403510935620) (lf 10256777044238889312262)) (node (lf 1405189058262794264) (lf 112162668904506) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 1117012018962432152) (lf 9371927891819419615318) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 16577650871) (lf 6051198665889813790732) (lf 16577650871) (lf 16577650871))) (node (node (lf 85837127663781805736280076) (lf 102263507550266) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12819243169) (lf 139654889193596) (lf 12819243169) (lf 12819243169)) (node (lf 12913153249393756520526) (lf 1130485979371716622) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3211529) (lf 5903633721598635327502) (lf 3211529) (lf 3211529)))) (node (node (node (lf 188423) (lf 3457357) (lf 8117414151631694954518) (lf 188423)) (node (lf 33538393350157) (lf 1144052852877934716) (lf 33538393350157) (lf 33538393350157)) (node (lf 12249052438445024641036) (lf 9371927874227233570870) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 909355) (lf 1022420480244023328) (lf 909355) (lf 909355))) (node (node (lf 927820697673220230) (lf 3359103) (lf 8117360116132747804708) (lf 927820697673220230)) (node (lf 1499315) (lf 1144037459110920220) (lf 1499315) (lf 1499315)) (node (lf 102762974726246480931749908) (lf 1008919572671791182) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 679987) (lf 855787289937690684) (lf 679987) (lf 679987))) (node (node (lf 5972959257) (lf 17046757502) (lf 5972959257) (lf 5972959257)) (node (lf 94905178124558541550600218) (lf 13691027532) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 122610245066907) (lf 9371954915616207143002) (lf 122610245066907) (lf 122610245066907)) (node (lf 1121531563521802424) (lf 8191029985643268849676) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 12013854883) (lf 1008918475777507404) (lf 12013854883) (lf 12013854883)) (node (lf 8338874188302428700867) (lf 8265105209906579554348) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1144036915530088654) (lf 1022435872199081998) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3326229) (lf 7969786151448175050766) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1253511) (lf 3342681) (lf 8117306067439661121562) (lf 1253511)) (node (lf 8707709976289488486540) (lf 1008900880973791260) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 52232104501263) (lf 9150503897146556252218) (lf 52232104501263) (lf 52232104501263)) (node (lf 2056395) (lf 1022421580024102948) (lf 2056395) (lf 2056395))) (node (node (lf 11879456909) (lf 100064618266652) (lf 8117423167627042734118) (lf 11879456909)) (node (lf 12684927125) (lf 117659287601196) (lf 12684927125) (lf 12684927125)) (node (lf 119311441649815) (lf 8486511193479468286030) (lf 119311441649815) (lf 119311441649815)) (node (lf 1728691) (lf 1130525565012131902) (lf 1728691) (lf 1728691))) (node (node (lf 10404224881745549475850) (lf 819750798618968110) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 68723570745373) (lf 819284) (lf 68723570745373) (lf 68723570745373)) (node (lf 51133398229021) (lf 1144040757645852772) (lf 51133398229021) (lf 51133398229021)) (node (lf 1139548161054703836) (lf 8117288045344570212364) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 100617059377319) (lf 123154362794068) (lf 100617059377319) (lf 100617059377319)) (node (lf 56630687948871) (lf 9297978763947629002798) (lf 56630687948871) (lf 56630687948871)) (node (lf 123710025179297) (lf 1022424877485293588) (lf 123710025179297) (lf 123710025179297)) (node (lf 3178789) (lf 8117261028144852451348) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 286739) (lf 3424567) (lf 8117423157731438084116) (lf 286739)) (node (lf 7046897705) (lf 119855693725786) (lf 7046897705) (lf 7046897705)) (node (lf 1646791) (lf 9372062977818008420398) (lf 1646791) (lf 1646791)) (node (lf 108203214782563847118798886) (lf 1022435872735952918) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 10403029131) (lf 3539303) (lf 6493992592248802672672) (lf 10403029131)) (node (lf 7010555477762724118670) (lf 1135019264605519900) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 15101190345) (lf 1144016568390025274) (lf 15101190345) (lf 15101190345)) (node (lf 8523735119) (lf 1130524463889874982) (lf 8523735119) (lf 8523735119))) (node (node (lf 7748434236364146507923) (lf 12214902838) (lf 8117423179721670639676) (lf 7748434236364146507923)) (node (lf 105015642841239) (lf 102266795671606) (lf 105015642841239) (lf 105015642841239)) (node (lf 103971162662587912732344344) (lf 1144037459110920276) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 7986798679) (lf 1130525567025397852) (lf 7986798679) (lf 7986798679))) (node (node (lf 51129237069837) (lf 981884783251111990) (lf 51129237069837) (lf 51129237069837)) (node (lf 17114325175) (lf 136354475212896) (lf 17114325175) (lf 17114325175)) (node (lf 138553499295948) (lf 1022420478901846028) (lf 138553499295948) (lf 138553499295948)) (node (lf 8523817057) (lf 8191210129628363997196) (lf 8523817057) (lf 8523817057)))) (node (node (node (lf 1597603) (lf 3350935) (lf 8191075027137100775446) (lf 1597603)) (node (lf 11611234467) (lf 138547525812324) (lf 11611234467) (lf 11611234467)) (node (lf 14698520779) (lf 9150512902146787754038) (lf 14698520779) (lf 14698520779)) (node (lf 15638257865) (lf 1022425977399590938) (lf 15638257865) (lf 15638257865))) (node (node (lf 112711552835723) (lf 3252619) (lf 8191201133424225517600) (lf 112711552835723)) (node (lf 1450159) (lf 1008923970718318620) (lf 1450159) (lf 1450159)) (node (lf 6107619411) (lf 8265123241897275113548) (lf 6107619411) (lf 6107619411)) (node (lf 1941737) (lf 1130525564072607792) (lf 1941737) (lf 1941737))) (node (node (lf 963853893275631750) (lf 1089636) (lf 8560289170271767347292) (lf 963853893275631750)) (node (lf 12416639129) (lf 119859250413626) (lf 12416639129) (lf 12416639129)) (node (lf 52233044189211) (lf 1035945568885309526) (lf 52233044189211) (lf 52233044189211)) (node (lf 8121131113) (lf 6936642381429482881036) (lf 8121131113) (lf 8121131113))) (node (node (lf 10625756950164750401552) (lf 1008908580172857402) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 12416589985) (lf 9297978762848117375020) (lf 12416589985) (lf 12416589985)) (node (lf 123710025162959) (lf 1022408384407977998) (lf 123710025162959) (lf 123710025162959)) (node (lf 3326217) (lf 6125012664882062114830) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1237127) (lf 3375445) (lf 8191237156723686408214) (lf 1237127)) (node (lf 97318390292645) (lf 12482723868) (lf 97318390292645) (lf 97318390292645)) (node (lf 13758980293) (lf 9371954895824997842998) (lf 13758980293) (lf 13758980293)) (node (lf 109412288176133264657432618) (lf 1022424878290599968) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1187857) (lf 3473791) (lf 8117450188125295378468) (lf 1187857)) (node (lf 12550856883) (lf 1117019159478976540) (lf 12550856883) (lf 12550856883)) (node (lf 52232775720983) (lf 8043744299713359953998) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007267) (lf 1022438074309378108) (lf 2007267) (lf 2007267))) (node (node (lf 12416393367) (lf 918828890909671468) (lf 12416393367) (lf 12416393367)) (node (lf 103916399648923) (lf 139651667968076) (lf 103916399648923) (lf 103916399648923)) (node (lf 9224371956933029609626) (lf 9298194960918998990938) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056315) (lf 6789095450437302304780) (lf 2056315) (lf 2056315))) (node (node (lf 10773096719422698307588) (lf 1117004866834595916) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 55531042086981) (lf 9298140892434703007788) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332690051105) (lf 1022439170734014478) (lf 53332690051105) (lf 53332690051105)) (node (lf 3277079) (lf 5903633724897170210836) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1253509) (lf 3473755) (lf 7969786158045244817434) (lf 1253509)) (node (lf 26941189349391) (lf 1144008871808172060) (lf 26941189349391) (lf 26941189349391)) (node (lf 13893198023) (lf 9150512904345811009594) (lf 13893198023) (lf 13893198023)) (node (lf 1941613) (lf 1022438072698765348) (lf 1941613) (lf 1941613))) (node (node (lf 1450129) (lf 117653515763717) (lf 7010609521500759752752) (lf 1450129)) (node (lf 1098979476094877844) (lf 136350985551916) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 135804653068439) (lf 9298194954321929224270) (lf 135804653068439) (lf 135804653068439)) (node (lf 8121131109) (lf 1022438074846249028) (lf 8121131109) (lf 8121131109))) (node (node (lf 120409073868947) (lf 927837189810274350) (lf 120409073868947) (lf 120409073868947)) (node (lf 12685107373) (lf 17046683732) (lf 12685107373) (lf 12685107373)) (node (lf 53332555767837) (lf 9372063008604333998182) (lf 53332555767837) (lf 53332555767837)) (node (lf 9335178535360133824700) (lf 6936723446222775697420) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 127005875364007) (lf 126452897726548) (lf 127005875364007) (lf 127005875364007)) (node (lf 127007486189767) (lf 9371864819434403758126) (lf 127007486189767) (lf 127007486189767)) (node (lf 15101304993) (lf 1022439171136667668) (lf 15101304993) (lf 15101304993)) (node (lf 3211559) (lf 6789122476433113088020) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1204357) (lf 3211577) (lf 8191345242015231868948) (lf 1204357)) (node (lf 15637749927) (lf 123152013983749) (lf 15637749927) (lf 15637749927)) (node (lf 14564270277) (lf 8264979114614571089974) (lf 14564270277) (lf 14564270277)) (node (lf 131407143297191) (lf 1130525562327777302) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 11476787339) (lf 3391851) (lf 6789149504627947126816) (lf 11476787339)) (node (lf 8781505959783715618958) (lf 981897974504865820) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1695889) (lf 963882476215369804) (lf 1695889) (lf 1695889)) (node (lf 2089199) (lf 1022418282294476848) (lf 2089199) (lf 2089199))) (node (node (lf 10182981044251920580612) (lf 13691297868) (lf 8191345264005464424508) (lf 10182981044251920580612)) (node (lf 9076653869361651925142) (lf 117659958689846) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709622509721) (lf 1135033558256894036) (lf 123709622509721) (lf 123709622509721)) (node (lf 16712130791) (lf 5903597691702104670220) (lf 16712130791) (lf 16712130791))) (node (node (lf 51129505521685) (lf 1035927978779656246) (lf 51129505521685) (lf 51129505521685)) (node (lf 140200551866543) (lf 16643981412) (lf 140200551866543) (lf 140200551866543)) (node (lf 69825498701915) (lf 1022435872064864268) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162371) (lf 8560262104693537964044) (lf 3162371) (lf 3162371)))) (node (node (node (lf 172037) (lf 3342661) (lf 8117315072439892623382) (lf 172037)) (node (lf 12550791339) (lf 1117019160485757030) (lf 12550791339) (lf 12550791339)) (node (lf 13893197963) (lf 1135007169977679926) (lf 13893197963) (lf 13893197963)) (node (lf 16712016073) (lf 1022439171539320858) (lf 16712016073) (lf 16712016073))) (node (node (lf 918828891648401540) (lf 3219847) (lf 7969885240535582031904) (lf 918828891648401540)) (node (lf 1450157) (lf 1135024762163740700) (lf 1450157) (lf 1450157)) (node (lf 14698569923) (lf 9371954907919625748556) (lf 14698569923) (lf 14698569923)) (node (lf 130857723297968) (lf 1022425979412856888) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 1677910037) (lf 16644087928) (lf 1677910037) (lf 1677910037)) (node (lf 2039993) (lf 136351925076026) (lf 2039993) (lf 2039993)) (node (lf 104576584816600607743361050) (lf 9150621006130030886998) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 8120901689) (lf 8117234002149041668108) (lf 8120901689) (lf 8120901689))) (node (node (lf 10625756950164750401552) (lf 1116994971095728186) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 104466222547104) (lf 8265060173910305767468) (lf 104466222547104) (lf 104466222547104)) (node (lf 140202699612375) (lf 1022418280012775438) (lf 140202699612375) (lf 140202699612375)) (node (lf 3211535) (lf 8117261024846317568014) (lf 3211535) (lf 3211535)))) (node (node (node (lf 204817) (lf 3359063) (lf 6125039693076896153626) (lf 204817)) (node (lf 103915728511141) (lf 14362001436) (lf 103915728511141) (lf 103915728511141)) (node (lf 13758931085) (lf 1144014369366769718) (lf 13758931085) (lf 13758931085)) (node (lf 1941707) (lf 1130524463487221792) (lf 1941707) (lf 1941707))) (node (node (lf 2214731789) (lf 3277185) (lf 8560081975002093977638) (lf 2214731789)) (node (lf 12416606373) (lf 1144050653250650140) (lf 12416606373) (lf 12416606373)) (node (lf 103367511432038939215151174) (lf 9150548944137946316878) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023651) (lf 1022424880303865918) (lf 2023651) (lf 2023651))) (node (node (lf 14563877013) (lf 1008900883457245228) (lf 14563877013) (lf 14563877013)) (node (lf 9224227824150620029082) (lf 123159127523406) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332555817045) (lf 1035951066443448416) (lf 53332555817045) (lf 53332555817045)) (node (lf 1007675) (lf 8117261023746805940236) (lf 1007675) (lf 1007675))) (node (node (lf 774711505958748292) (lf 1008919575289135182) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 918844288368394372) (lf 1144008871808630828) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 6510321753) (lf 1022401787740766228) (lf 6510321753) (lf 6510321753)) (node (lf 3195163) (lf 8117243013746342936596) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1384593) (lf 3318163) (lf 8117396139432208695322) (lf 1384593)) (node (lf 61026184060943) (lf 1144009971319816220) (lf 61026184060943) (lf 61026184060943)) (node (lf 13893165199) (lf 1116994970223018042) (lf 13893165199) (lf 13893165199)) (node (lf 8389501005) (lf 1130500274633703462) (lf 8389501005) (lf 8389501005))) (node (node (lf 3422724115) (lf 9060515868) (lf 7010609525898806263864) (lf 3422724115)) (node (lf 31339772796951) (lf 102266258800686) (lf 31339772796951) (lf 31339772796951)) (node (lf 9076770979996205891734) (lf 981902372551442516) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7852564565) (lf 1044959921273897028) (lf 7852564565) (lf 7852564565))) (node (node (lf 119859250946194) (lf 1008901983103090734) (lf 119859250946194) (lf 119859250946194)) (node (lf 16980091053) (lf 126458199326806) (lf 16980091053) (lf 16980091053)) (node (lf 68725718556749) (lf 1022395190134030348) (lf 68725718556749) (lf 68725718556749)) (node (lf 8523604031) (lf 8117315066942334484492) (lf 8523604031) (lf 8523604031))) (node (node (lf 8486322024707362447494) (lf 139646903238740) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 8486430125394151096454) (lf 9150548926545760272430) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 827491) (lf 1022405086409916438) (lf 827491) (lf 827491)) (node (lf 3457325) (lf 8117288049742616723476) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1204359) (lf 3359035) (lf 7969687076654419230742) (lf 1204359)) (node (lf 12416589993) (lf 1117015861816655968) (lf 12416589993) (lf 12416589993)) (node (lf 15638143177) (lf 9371783759039157452854) (lf 15638143177) (lf 15638143177)) (node (lf 9076870067985174806694) (lf 1022407285701640218) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7453250302387237781643) (lf 3539307) (lf 6789194540624220913696) (lf 7453250302387237781643)) (node (lf 1369121227842846736) (lf 119852807913500) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 15101173905) (lf 1035940071327039564) (lf 15101173905) (lf 15101173905)) (node (lf 16040911055) (lf 1022424879364341808) (lf 16040911055) (lf 16040911055))) (node (node (lf 1237015) (lf 1089620) (lf 8191345265104976052286) (lf 1237015)) (node (lf 1515577) (lf 126456051843126) (lf 1515577) (lf 1515577)) (node (lf 136904298930329) (lf 1144052852273938516) (lf 136904298930329) (lf 136904298930329)) (node (lf 17114783959) (lf 7305550241306580729868) (lf 17114783959) (lf 17114783959))) (node (node (lf 33537050976269) (lf 1135007170716205110) (lf 33537050976269) (lf 33537050976269)) (node (lf 12819341489) (lf 138553901154406) (lf 12819341489) (lf 12819341489)) (node (lf 52232909938767) (lf 1044959917515800588) (lf 52232909938767) (lf 52232909938767)) (node (lf 3514795) (lf 6124985643284297842702) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1220741) (lf 3293511) (lf 7969822184643240591382) (lf 1220741)) (node (lf 6862972516324592599178) (lf 1135043454465704056) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 51132458688581) (lf 9298122883533751631926) (lf 51132458688581) (lf 51132458688581)) (node (lf 893003) (lf 1130494776672829472) (lf 893003) (lf 893003))) (node (node (lf 9961593089371192508422) (lf 3441021) (lf 8560262115688654241824) (lf 9961593089371192508422)) (node (lf 1466419) (lf 1035947767908483100) (lf 1466419) (lf 1466419)) (node (lf 48933972254741) (lf 9298276018015710412876) (lf 48933972254741) (lf 48933972254741)) (node (lf 974947) (lf 1130524465097834552) (lf 974947) (lf 974947))) (node (node (lf 2214797333) (lf 16912449543) (lf 2214797333) (lf 2214797333)) (node (lf 1531963) (lf 13690896460) (lf 1531963) (lf 1531963)) (node (lf 122610379350171) (lf 9372081014206750490710) (lf 122610379350171) (lf 122610379350171)) (node (lf 136905641238745) (lf 6936651388628737638412) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 2617548835) (lf 1144016568994218042) (lf 2617548835) (lf 2617548835)) (node (lf 13356277955) (lf 9371873825534146887724) (lf 13356277955) (lf 13356277955)) (node (lf 1008928926708973774) (lf 1022424877082640398) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3178773) (lf 7305649321597894688782) (lf 3178773) (lf 3178773)))) (node (node (node (lf 598057) (lf 3490135) (lf 7010483408616565243930) (lf 598057)) (node (lf 130303739076749) (lf 15435874332) (lf 130303739076749) (lf 130303739076749)) (node (lf 1695823) (lf 9298276005921082507318) (lf 1695823) (lf 1695823)) (node (lf 1958091) (lf 1022408385884373028) (lf 1958091) (lf 1958091))) (node (node (lf 10805715087) (lf 94566925828124) (lf 7010609516003201613862) (lf 10805715087)) (node (lf 16443220153) (lf 102266124582956) (lf 16443220153) (lf 16443220153)) (node (lf 119311441748119) (lf 9150566958536455831630) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056403) (lf 990896378270679102) (lf 2056403) (lf 2056403))) (node (node (lf 7969822190145161576596) (lf 1116987274514333740) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1548349) (lf 139651802185806) (lf 1548349) (lf 1548349)) (node (lf 51133398294605) (lf 9371981940512506298464) (lf 51133398294605) (lf 51133398294605)) (node (lf 2056379) (lf 6789122472035066576908) (lf 2056379) (lf 2056379))) (node (node (lf 88859811084653856798556166) (lf 1144027564110495822) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 112163609419908) (lf 9372062976718496792620) (lf 112163609419908) (lf 112163609419908)) (node (lf 123710025212121) (lf 1022413882368851988) (lf 123710025212121) (lf 123710025212121)) (node (lf 3178785) (lf 6789095454835348815892) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1646761) (lf 3391845) (lf 7969849208440028119066) (lf 1646761)) (node (lf 97318524510375) (lf 1135009369000722460) (lf 97318524510375) (lf 97318524510375)) (node (lf 122609439694991) (lf 9371909862027747311674) (lf 122609439694991) (lf 122609439694991)) (node (lf 1941709) (lf 1022421580158320678) (lf 1941709) (lf 1941709))) (node (node (lf 10403094675) (lf 136348502523932) (lf 7969876246530466807864) (lf 10403094675)) (node (lf 34638307581975) (lf 117659421818926) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287348821) (lf 1008926169741606996) (lf 53332287348821) (lf 53332287348821)) (node (lf 2023543) (lf 1022439174492110918) (lf 2023543) (lf 2023543))) (node (node (lf 18143888236565) (lf 1116988374160179246) (lf 18143888236565) (lf 18143888236565)) (node (lf 69823216705583) (lf 123159932829786) (lf 69823216705583) (lf 69823216705583)) (node (lf 123709890977997) (lf 1022401787203895308) (lf 123709890977997) (lf 123709890977997)) (node (lf 140203773386943) (lf 7010591487311040937996) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 3288670247) (lf 117656670470230) (lf 3288670247) (lf 3288670247)) (node (lf 1646665) (lf 1008901980754280494) (lf 1646665) (lf 1646665)) (node (lf 1859747) (lf 1022413882503069718) (lf 1859747) (lf 1859747)) (node (lf 3506479) (lf 7010510426915794632724) (lf 3506479) (lf 3506479)))))))
set_option maxRecDepth 524288 in
private def p30786 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x179424985eb094a283c6248f0f0ac248e2507ca11141e0202624c5a10b46334a50bc4fd0eba1d3c3af851f0a3632146ab8a171a8234a468386890e12168425586f50ac21de40bc88c702ca467c4648bff909e13124bdc35f0eba1d3c37086d50ebe0e7c157897b0a3e146c0a88c851aae35045ff8d29062e341c384837f0956312437a85610582457a4bdc2bd12f6286e50c8a1b010125ee3ae8edd0ebe39344bd837f0a2a3a2c2b08dc90b4228044ff92249dbb284450792249d1727ac4f4922492f70abc4bd8979244939364d989b12449372677385df1dc528ce5cc9237044618dc3168741067a39343ae874f0cd219743af839d07520cc4519878d1b9245d491e8291141e26c45138a19132a25e41be822b03b648fa6e4c6690cba1d7c03284a501c6490414a8e9d1b7a07dc5ff82731d0128ce3ad86690cba28cc91884a501c6356c14a85dd03ee301c6e48edd04f23a2a726c33d246e18dc1118b990eb619a432e875f073a0eac1d483311c9a48cc647923118ae038c1bd8295180d48ce72683310eba1d7c3c687771cb6490424e84a50bc248cc72b8a0f0aca2722920cc8506fa312291fc7090d12127424989c913b219dc2138800a47b19743348291010248cc026897b1d3a3a041398dbca477208440652338eb60cf4918875f22ca48cc4d9837f12f50bce03082f310c948e66808d070aca127464e42b98572020291bc65d246b0ea435b52338cd219748c48081009a0a62918ca3114660202917c3a90e8948b60718080a45705740405229855e0ee2438c75d0ebe05da0bcc70b0b4212bc299887110f6209c46883470c8e1de20bbc179004a05da913c5a319b1489615e82bb0101488e1148363068d4886154921f8d360a5290ed2050aa219b425c84b7046608bc01851e38eb61a948f1521b905220c443952198eb61c7434e8782a3ef47dc3c1485b9166216a90bc0ef0101459e3ab81650ace459a90ac8311051484e1528290a4232044907c8a3111946e632791b9104946de3ab837d236d48361f98618a417456c45c5209a39a19b28dec5f92379481e07080c6a40b198c3718550a4070f9c30652018cfa1da28ffc57323af19ec8e45139814e0f3c22551378ebe0b3c1c3835c912b21ac44b889485a71d7c89b835b22720b4416991d68fab22d43ea51fd85e6018289bc75f0cd608ec11e9136a3f722bc40c481d90ee207226cc4af09b147e63af83970f0d13e63af869709f147de36d8354a3eb226c32751f38d2e1e028f8c68123cf10d48f351d38d360a4245dc75f0dce0b4416991d30aa51e763ce88baa3df08dc3364869919221a28f6c07900fa06f2899c3f3226547ae34b8786a3d31a648c547ab80c21eac1934525820a04ca290c52100fa149227cc38b0f0d13ce27c86d909e5479e34c866c886710dc21980308c2317e430851e58e3e1e028f1c3970f0547861cc8782a3bf17ec2ff81f2912b14c4361864e8f471e8c44a864ea3bb193c13d8897117a1fe28edc7650c9e22e446488948f3f1e7c43851d9917a21aa8ebc43b23a5475604e816f23a710e40185159a2b221aa8e8c02d02e9473e8e088cca39b17f42ff8030a3972304423c8a3108d472621180a70891471e256855f0a6120062fc864f112e1e743fc8889119609f430884670ef11e863d08800a38b19d432751c38ff64706459888aa37f08ac13d5143a286193a8dec3e70c21217644688a310b946a63bc91a904f546ee327886f2373228c44d5157a2ae1de28dbc2c1068546d611582c1069546ce0a8812ca36312ac26b51af81c6032a8d6c8692357232445c47fd91461ff28d4c7fd1146233a8d3c0cd0196009403a812ea34b01440f886a122ed468e19280610f57206c179c8a10f550ba617486d305e546860288213050207c2058c03d04b602c28cfc13f01ea044c0d8919d8f8222dc3f0416d896215320b5c16d001205aa8cdc0d70359040608181010dd146661648354a32f0b1c18b51338e4a44ca8cac6db0dce13c2271c4dd09c61ba28c9c03f02aa020230bc5fb0c2e19b28c8c1c103ad463e10e863aa31b014c1e1842b07e9462e3af82310cd9462602882150101425684a853f2125461e0b9817506a646162a4866ca30708b43439181885e19b28bfc053082602028bec25d22f700f40585179917a22223f4c8b70fd145ce0289172a2ef084402881c103e945d6028821522e707d400c8080a2e3014410981f6907322d441c516f8eb61c548b4516d893202028b5c7510d7614d41a288690d7a1e8c45c87648d771d4440f88270f461e7c45c88710a6614d435d863f0ec945a635283910f05459e1a486c70a6d459619d833d0101458e20e8080a2c31bd43a9870b0956457e8af876511721e8c40f88a50686192c364515f8c7a19043648343115222cc411514b8eba16ac8a5515d8d4e121a8a2c4b10eba45142a9843907ed456e464881e88d3134423451598f3a232a89ad1350aa5093633d824ca2af451c1a351558d06161a8a9c2c905e145463ae842f0aa1453e19b82eca29b1d7425885b5229710d42a551498eba12c42da84350aa5451e4658821917a2082126c0a70499451621a84b10aa5450e45e8896a2830b041a4513f8eaa12b42b08530a27b0efc20683daa277232446351398aa21b9c1ad51378aa244d625b84b9006144ce2fd86a103de187a898c7210f11) (ReplayFast.packedGroup 6 0x199e2de8667144a28744eb89af13260dfc3488709085208ac0ed88008ccf156c3c68a3d134626fc4ef868d03b61c4411584290c1e45e444a45bd930a1e344bb43e581e6048a1f1c75d0eb61cac04081350a36056c0a881570b7a0fec3338ec31d5e396c70b8df11e020f941dc83bb06f20f8a1f2c3e50f1a349c6a883e719c50f966a18cdd07ce34821f1c35f006e011c06d820b0cce1d743ad85bd0ebe235c46c83e3198e33446738c6d0ac245841f282c123450f8e01b842907c633e463d856122d605fc8cf43e3808e0f9c1f18c871a12468c2b082f722c123666748d2d07ce357a46bc75d0ab6162478746678eb6199c445c88b0b2616542cb8cda9117222c674859f1a59222e2d085a319a1199e3ae875b0cce351c3c9ccdd0b4a3482333c75d0eb60f64693859919c50f662cd859d199d022e508862d0c7218840d489ff13ea0cdc045427784ee0c461888cb50abe3432188c5570ab2328a13bcd45196215ac681408b8daa1b343a3865d0cd21b843a7875b0eba26ec1ec87b51b7a1b7c333808b071a0c4414981f5005e00ac3c983f70b8646cc13b431184da1b5436687470f6a1d743ad872b01c60a2c04081350a36056c0a885c106223b0c7578e171cb63a4c10580db05fa21ae14f83250fcb47ec40343118eba21aa045c6d50d9a1d1c32e86690dc21d3c3ad875d13760f643da83110116038c040851b02b6055c3f2886b9a7e12342c2886b0baa173472b486b8eba1d6c6b08d450b4234aa3f2c75d235e123423c83df0b0a396c6f88ef51e1e176c2608d0c86231ed427e8c1117fa300460485970d121c243bc88c71196232445e884f10d62fd42ab86f7095a130c29883cf08522fb42468bf081171b5436687471b7a197433486e10e9e1d6c3ae89bb07b20c443da808b11161f94040849711ae09cc2e18eae91af1d743ad85c31ba11f96024875d0eb61b8436a872b026a146c0ad815102ae0c643f28dab1b7236d46d38dd11b46036c10082fd0b7a11d401b8c5b187e37141f291a28fcb1d743ad82731d32390c7578e0101a616f423a82fd091a0f7c3f2488b8daa1b343a383110eb61b843af888b1a7e125c040815111ab0c641cd488b8f6a1d7428d808101d203b425083df0b0a23541398e431d563a844458d8a91ab36ac6bc8dcd1b82222e2ea844319691f960248e991c863a847528201028a00ec20091a286231ed43ae875b0dbe1b54333865d03ee0c440f9802f0f26170c1fb827784ee13ec69f47938f6a125c040851b0b820fe424342778eba1d6c36f86d50b860fdc27d8f0116f62e7c137c3e716b9022e36a86cd0e8e197433486e10e9e1d6c3ae89bb07b21ed43958e7b1cee36c4105827704de03540458d610f26235c46c88a110ee20243f282a111163a4c4c0808101d203b42508d871c7e330c0a280a72335222e3ad8d610eba35542ca85cd11aa33d2045c7b50bee1d743a7808b1a8a353c384860f111622cc46687790b3a173467088d598923a3a045c7b50eba1d3c395808b1aba165c7498981010203b425088d51c7d26063ae875b0a36056c2de8e3f091a23562ed85851d1d1ed628f8795894a0202045c0d5008a17dc384860f1112222c45e88b3112e23343bc85a30b2e1e5446a88d7116a22843da8809017e0a8404591c487b317dc027804d00a2284c5238a3905260c641ec86890e1226044cf8a2303b6165c69a860e9b7b1b543668747137619a432e8e9d0772056c0768081009a014414a8dbd1d0209cc4c049bb86f226ec745808102b60ee2745c37901da0ee24ddc3790eb61b8436a875f009e014452389bb063a0df44cf480f9166203a726c8b311521b22431c8af10c5372645a87b49a9b218c6a0c8af0fc534fe3ae875b1a82355467a859f1a7d35066a092271a4935062d085a519c134d68e7877894d3483c41249f58d6a284242ec70f09ae217430647b1916e1ec24edc2af22e1274e0ad80eb01010f66011849d0bca124c2f589d307b2276c4fa83cf0b46157c8934a3392ca0d8c4de4a118d9a1b54507c3370e8927fe36a86cd136718dc20d874283530cdc0d4497b81da02020d4c9b312f6284436686d50e8a18e431b8747035227fc5168a2f244927fe3ae875b057a3b74918878d1436145474585611da2177c76985a1140227fc04041a992f6284436686d50e8a18e431b8a33141e06a41dd4a33945a28bc53449b392f6284436686d50e8a18e431b8a330ebe26cc4d88e4d14d329a40404a338dc21b34176803f146628bc040922514d303b41dd4a3386c60d94534803f056e0eec07688f7010128464bd8a10942f1ad41dd4a11867a1b5436687450e8e1ad40ad83ba92f71d743ad86d50d9a2e6451987450e8e18e4316897b142e147c28d815b0d6a28443c68d411a52341c2d085611cb6395c2de8c49891a1612508c6d50d9a1d1c0ad851f0eba1d6c6a68d671ab6156c50883790771285e4bd8a331732283e36686d50e8a18dc31c87470eba1d6c50780ed094a128450b8d4d1ab6156c2c28e56942f1e345c54a0f8eba1d6c9188a0f0f1a286c28a85f10bca396c2498c4892f728cc5cc875b12f62e6a508c75f0eb6323c518835f0e9e1b8436a86cd0a3605440ab8d351a2a12ac38786f522be0b0462b837305de464418c497b83521b3436a87450c5a18dc31c874706be1d743c6897b07720de450b8b8b0a2a)) (q (ReplayFast.packedGroup 6 0x1d749024e1380a2477a706c04322791e5e3cb80129c03031404b8dfd813219b26f8c53f02ed0f161fc85fd078a1ba26e8c6e9021e374225ac665047a08ec37484b3896612d40184dd18cca198c04f91cc9b9b1a24307447381c611cc6dc4dc5845a038c074829322ee0992237c46f1b830f0c1fb4dbd8d9e1b5c3a14db98132031a6dac04d00a20a4a673c5fb03de339a6d8c7550eae320a6d5cb5d0b4a2dea6d3cb910b2e2e1a6d1c7190d3217ec316920c9b1717dc2fc8d648e9b44bc8688601224d1d2e3a586cb0e9933d67c6900f032642c24fac411082e0f1a453c51d114d207e40f8a8f1946158c65849d982fe064c7ab496582a2053c3a3495d92ba065c0cd8f3892bb405c0c98f9892a73d8c7f981a121610c760278051063922a67d68f17030e3e7244dc01d003e05d240fc81f111b15e42b38d02903f2aa42af8ac089a7404484181871f21018e020803f00c612ee1af843f866e0ba2031c07300e2018c00a806d00de10fc4cf862d13ea18848b789f9127a1d4437d83371326260415f86db0e8e134c33c889b0cf245bc4468229128612ec8db890e89771bcc2fb8751103e208c46488b310fa22e445486030eca1e3444b870d0d9212ec47689e50afa12744e048c78af627da446c07300e2018c00a806d00de27d448944d38ea225744a6895912ca252c2fc87090d121bcc1be8cf5118222fc45c88a31166232444688a9118e1834364877909a6255c28a8952913726c44ca8a27146208a41be8711236e17e434488251052228c418878d111a226c4698a190c1a193c3bc849308c227626a6c78d125133d66a6895893eb0abc34d823707120a54148917306620ee40de8493018d10fe49e803f00c600640208071011635e437d83371326260417482bf0db607c41af83730e8a350c31089f506f2350467a843f1b0e259c1be89829b0f0dfc1bd89a099eb252c4a4837b129927d63a889f50cf210fc1148343103e209446488a31172223467a897911c21bcc3b2857b12e133d667a8995144e26d62fc89b499eb1d442fb86f30eca225c4da88f90af627b24dac68d0e22361a44bccf511c910fe33c8751007a010c4d8896b130e26d42fb86f3044e076c34687110c1e221c44488c9117a21f445c8897087e180a4fac95d129625244a685f90d1a1c440ed822b13e910fe3b2864f0aaa108421f845d1349361e0ed860e9a9f0adc1354cf58afa353c67a4d798df60b244c94d4f893a26226a6c9510de619c43a8876512ae15dc24e894e9a8717ec6734d418e2a26ea3fbc8a30fed34fe214913e9a6b061c70d4d2787ce3bfa67cd0591fda061c7ae4cf591ca15d44c84ce9a0ae3d6c0c38fea99cf18b438b89ae99bb311c0ec8ccf853609ea623c62d17fb1a5435b4a25872a26ea511c4af0b4214ca426c8a3109928565098f61030e4172509c17f03263d424c9c03f0082264a508cde51b22064c72549818df62602506c75704560dec1a149ff8be206f24fcc03d00820aa4116826493eb183c534834293af1ff44124981807e010416389808ccf07f474a40ad80c2199c05649bf86620e1c18a49bb8d2e1e0a4d7c6950c35267e34d82af0d6d1b86198871b0e89022e045803f00821b843668993866e0bba441c8a31105255e4b2878d12ad260619882ee8c1b1a2430647a9915e1ea4030496f910222cc45f4969829e0202140c28103e5236643087c9916a1f2246bc22b2375229e28f8080912b483c4374819917a229c36447c1835e35043e643e3916e1f020d4c6c90eca46ac452408b8daa1b344ff81a91422022c1f18801866e1d1a3decd4d036d199e3d887a68cbb1f8c0db43e38d6a18b431c875d0e561d041f18065019e03a407684a501c6125c2508585112a20043de8eab1d7e373472b8d9b041601140a285d5010a19740da826d0cce1f8c0fb88af05ea206419248958eba1d6c2e148019e1e1ef646b874f8ab6225232ec29f017a202c43b87bc87c71d0435a862d0c721884334865d07c6147c2f284930a2a1ed48bf804f009a0144149874f1002380470b8da71c1a09cc233896e900301344008dc511b23742400c74f009e1b54370805106321974334804d052625a446c8ec310023aba46cc4d511b125a602786d50dc2014418c865d0cd201341498ea510023ae246cc75d0eb6275450585a313f11d3e028804d009e36c46fe8e871d26135423389d48ccf3aac6e682731d1d0f8e33885f70eba0f8c2c283df0e56199c04081350a36056c0a8896911ae3bc47098eab1d7e395c3a7804701b6236246bc75d11ae25de67f8577195d235e3ae875b0ae21e34659474f8daa1b8418c875d0eb63bc43a788d70f1a311a4b4c75b0dc21b544b4855b0f1a3bc47098eab1d7e395c01d80470416036c46c83190e9e30e41e691a292d322547788e131d563afc72b80db11ae011c46cc20b11b209b414f8807115e206419348d9807607dc0f982f5005e468c1fc84011df9235e37086d506321d3c61183cf186922562b2856119351d3e7478e1305fa3afa333c75b0dc21b54334865d0ebe013c026805106320a4c1cd86671256013c36a86e100a20c643ad855b0f1a3b8c7478ebf05f2268a333c75d0eb622521f1c75d0eb61d3c37086df0daa19a432e875f091a0f8c027804d00a2014c03383190526148c27d85910cce2256506878d1429200617e827312d1) (ReplayFast.packedGroup 6 0x496e38a8784a4b3023401852578e2e2002922c3892489495638c8800a4a71c5440052518cee1d92927c5010985493633b917e90031bec400524b829604b2908d211060149262fc87111c99491e16483569d731a4c75c5245846e4792921c1330a4a041c1ab524180fe01ec29551ad8c9646b28a7c6fb229d48fe3358266a47b0b041a252398d760d1291bc151026148ce21585bea44f08540fb522380ee01ec0de52218d961b4c3c1866106a948260b8816f06a648223f2c32105431f94150521d85920bb2906c34d02ed481e0a6812ca40b0e2c8fa52038956130a900c23106a947e616486e8a3ef025c06651f5846247928f9c09122f547ae0e98262a1a310bc86851e586d23a028f0c71d0d3a1e028efc389233d476e441860290af0f8426b484f879e19cc37b84ab0986214c427888310ae180c26b862107c218628e3c79f0a6547160718294a3771bcc338886f0f3e220c46186050eca072c1af82e8a2eb1bbc25785011eb5160e2c19174a36b1a7438e8411083e18628d9c21703e146be1e8883700c146b63cf86c89eb70f3c7ad51ab812a03128d4c4232021469e14a8297046a07d28d2c4af0a0244fc8d1c4d710b621b28cfc23706a9466e04a80cca3331e9c405829ea323188c778c6731de1443639b8733221944b689691069eb7157c7ad8898a2ff46b43b250898cf21d9283ad0750e6a42228bec12522f31f243cd51758d061d9a8b4c095018d459e38a8780a2c31c3c467916111990ab615682ab01014586907885b0c1a135c31084fd0e95457e1c891578d4a1e1a8a2c6030986215444251438e3e396a8a0c22b06ca1d949058346a27b038c06551358d463a2a896c735225944c62578565084e14c2868c57f0a95415e35185b30f0140463a8822b06ca476a7f5c20b23453eb625682b5885214c2159c2b5056602027adc4c31e1f21444364f01820a04b277ec7a710160a8277ac5a90962152a778c3cf0c053b9e33887649dc703ac0de4edd84560d2a769c7151d871a8c3c04ebf81c2032a75cc227112538068a188889133109c44c40ad806a02b26e6c75d243937163a991a89a9f1d448af4a25809a3802153c2a71b8921762fc885c8f6b128c3da4a23884e459a0bcc75702f1284e3ae913493b301048c849bf8e1e480a464c75b23ed22f60299144916f17e46e648b58eb62892459c75b23c122c60cb89d8915f065450943e5808e0f92306c5f90c1922b63408d4e8503014414048ab859e26fa452c7531445228e3ab92229143013c8d3489f86f646d244cc755238d0d1e3ab83468c0717dc3014113806e044a0e8c03903a1073e01c81ce87a300ec1e843d380760f4a054c035015102ae01a80aa824b011c0924123808e048a093c047024d04860238120822f00dc08b40bd808a02f205fc045017d030602280c083bf01240ef41e1809207820eec04903b9046601b811887ab00ec1ea41e38092078a08ac037022922463ab914087d7012c1f543ed80960fb21f4c04b07d1183e2fc860e90ff22f443f48879192226243dc8c9110d215e4648856906b228441a47f391421fca3d9c8a10f6520f645088909013228440447bb91421eea418c8a110791fc645787f08f9b22bc3e647dd90621f7242fc87b10bd215643d8854909321ec4244893914647d2440c8b311612146459885090f322cc440482f905e21e241bc82f106d219e4178866908320bc420487790ee224a416c8771059202e43b880a8feb21dc3fa47eb90ee1faa3ccc8b70f3120ce45b88328faf22dc3eb4797916a1e5a415c8b510551fb645a87ec8d9322b4364489d91561b2244cc8a50d91193e44f864e8f5f227432747ad9132193a030c7af00c11e9e3d680608f4b1e9c030479b8f4a0182009c79b00251e663cc80129d5f0dfc348875302ca08ac8ab4829905220c4469877886871d5c1a1434b8eae0d2a1a2c75706890d263ab83488ecb1d443b247798ea61de229ac7550a6914e63aa85388a631d5429845338eaa14ca29bc7550a6d18162fb86048c0f17dc3034dc180a63702237c05308dd36e60268db893eb17f44fa4eab809e46ca6a0c75b1a8126ee3ad89ba93271bec4c94ea5809a481a4d7c5fb135d022e3ac808a9d4308b49104e9d8eb647aa74cc75924013a4e3ad91f29d1f1a948fc4e8b8eb64792743c211234902c607380b08a4b013c292416d8eba05b2740c75f233139ee10891909cef023c8be4e5b8eb645a20f8c05103e107ce02881f283eb01440fa41f980a207e21fcc05307f10ff602983fc87ef014c1fb43f580a60fd21fdc05307f51e163ad87848f071d6c3c147878eb61e1a3c0c75b0f011e263ad87889c871d6c89841f780a207da0ebc04103ad153e3ae854e8a9b1d742a6435d8ebe0d722a9c75d0aa5152e3ae854a8aa31d742a8476b8eb21daa05ac03d016902ce01e80b2839317fc0e443c78bfa0f1a08ec03f0239032602680c8819b0134066461f8bf6187a097c04f025d04ce02781328263013c09840cb809a032a062c04d0189031e02680c6816f00f405b412d809e04b230ec5fb0c39186e2fd861a8c3317ec30c43d780860f5a1eec04307b90f6e02183da87bf010c1ef43558ebe0d521abc75f06ad0d663af835886b71d7c1ad476f8eb21dba3b6c7590ed91da63ac87688ecf1d643b34473809a11ca6d8c7511b6127e634089f89c7f))) (q (q (ReplayFast.packedGroup 6 0x39ce26881229b8308047394615882618546e053cf8bc606f29e6c15109ca04ba9e5c81d06414f263fa81e0821313ac084812ea78f041475553c5840e0bec19053c382ae04729e0c48107e94efe0fe81bf03a1001641891fd000a0fa29a0c0db26814ef633f845ca33b065c0d7919d0229458e0779162915f22bc79181831e5d4eee5328a4f06fe292a940c6850d9e4a029d0d3a10332060c6bf53b984c609a407380b2a76f134470c53b590fe22229d9cf0b0ba63c4a9d8c095239901860698060a75f3b540c18e38a75b013c02892c29dcb3b942e98edaa75737640a18e52a7530504089538d826e03cc0904e7385f20c82333d38d0cce39ca9d3c00f039d4e960a3813f1bd54e8e8fe87c302294e8671381811b1d4e7e75881991b194e76020803d04d14e6e33286e50d9e099c9a582eca73347f439c881b064d4e5e06b9395810e02a29c9c1570a554e460a580fd02394e3e22c80b2a71b08241018e5ea7174e2c0ca81831bad4e2e6f1817f1c4d21d61f18874a70f4e1c6c781931bc54e1e0ca9386a713007403280b2a70f06646bd535b88224d6a9c2ce4f02fe38b29c1c893104a0d229c0c4bf1bdd4dfe2f787669bcb379425f8ed6a6fb14bc7084c9f9942327c3118c9ca6f7048c46c850ea6f303448fe53779b9202f29bac02501654dce23b83f6a6e31804727536f8272048a9b6c0db1df94dae02580471c154da62ee8e5ca6cf1b5c37185fb0bfa13dc27a847507ed4d969b287330e6a3aea9b2cec50e6e3c2a9b1c64d0a6d451633983cf22894d8672784bf1ca54d7e23c92c4a6bb37642ee8dea90ef17f41ed47a790ee1e9a9adc5fb0bfa13841fc535991c2238c040535785fa37da9a5c03f26954d569aa8d99032637b29aac197033635ea731ce630c023ad29a6cf11030a4d329a0c7a926814d4e07484a693671b5c36789b2a6a316945ab47938ee2222c3c9534f9dfe3c242688e14884b0aa435b43cb8ce60f2c212844aa69b38e47888197033637cc6cf934b81fe023c8e653498d9e1d9a9a3c873242a0d12179c2f30a1d4d16328865905294d0e41a8864a6831f8c0da533f842a07d27b7c0e722f53cfe7b782ff1e7d4cf6168823b06a946ce30f91b30c314c9638a9324a67703b407783b6a673037c8d553378d661ab433648bb8dce22ea99ac66b047608f45095333a2ca020431c874a88df145438c84a5094645943a3874b0da218b423784f0a6631a5c992532f8cfa49e61b89278a49b44c42b2924ca65b0e2c90c532b894a179425191650e9526fe2fc89bea6530db437c8e98a64f0534097532587161e0a991c14f026122ee2a9843b11754c8625884f087e70fcc39184f0a63f151c169465d8f52197298ec36d24fd4c6e31686e0a63316a40b6531783e60c5298ac5a921a14c4e34b8e8aa623224c44e530f8b664782769c5b31da54c364248884a61716b43c0530986ea1daa983c2c70dd11a0e3419274a60b07040f853038db60baa980c5a909e14bfe164915305d6055408e52fb8e360cac8cb44df82ae148a187d2fb02a204bc75584df061e1cf297ec63900c6020297dc10702121cf297cc0ed13fd1cf639f873d0dd14bde08092eea5eb09e40ee526b8212041c37446a7811a03748bd80b3258a031421586a724d507b6015802701be053406281ed02594bce168823b06b54bc60898321103a1f1296dc401077a045496d83d0a5df054c08e52ed8c16077a975c7ed03ba4ba613680c4a5cf1abc354866c8f7b03d40bf811480bf017c02e80590f7a143a972c741083e18ea971c4190cfe0f5a970c8410fa5414608882ee9017012c0239050853b1e9c405829ca5bf048400781dca5bb104c1fd526b8d0e49aa96dc8370f8d4aee16392baa5b31c843c252d78cae19ac13143b186660ec218dc45308b619b2189c31b0db60c4a96ac14301e61344092410b82161ba2969c0f3022921d6089800901510c3607f811c860b0c3418286e88f771eec43a52d188ea13b41fa52cf811e02ca966c097018d4b2e17e81bf03c14a7e089929f02454b261df83d6a58f1ad41dc47d981f605a409187cd0fb14b1604680dd018d4b0e37286d706314b0604892bf81d202ca95ec21b03ad4aee38d831480c304e495b80fb0f721f340914011a3fa01843e78841024a00441f452b98582353a95bc089017d4ad677c8e890c163c2a315c7a710ee18aa417c82f0fa54ace3818d4ea56306fc0e752af84b2075a956c16522814aae0ad852300f206f2954c237226d4a9e07280b6a54b053409852a381be032a950c113253f0f8c3e5469f8d3e19b294ec08f02e94a6e04a8174a533037405b5297a2aa1da294ac6910ef1494637a9250a3c70e5c11b91e30db60d72949c36721114a462db8588a1131bd4844435986ae0d6436d86610f054a3e33992648f671ecc3e1528d884e112a942c71b25094a2e082812ea5131c841ca8782a50f19841ae52858df649a2941c68525030ddc3b44dc58d22371293fc2cf070e0d5293ec64d069549ee3608778a4030dac90052798dfa1da2459c7210d4a22ca93bc7031c9949d637e83750ed149ce3208764a4e30b1c19582eaa4df08b4133526d845a0a52935c22d0cd949a61988746a4cf12b42995265879e181a236c4290d2611b2931d1590a6910ce219866ca4c30d940b29238a4bf145492a525d8e461ba2298c6490a61) (ReplayFast.packedGroup 6 0x4cd445d835aa94f1b642a954a5973e2c8c0ed8b0aa947401483881871ef9527e256949ea94341dc85481811f05527e2138536a93b024405953b9a772023c13451d181ce02da1e0c3c107b9467e38b861a87270e4c8cf4cf5805247424a9ccf512a6065c0cd8f30a2db402c83b81871f050fc602983f10061441e074942ea20745b42a5503fa20e40fc26a9102996715e42b18cb2a937099c9f6828ea7af099c9f6926c9aa70bb49c891969a7b354c679859f1a79288e01480c685a30b44a3f835c90bf4cd445d835c89b71c4c2fc83e727ae1b2417f885f09b5193e213864f112648544378a22a933023c05a54978592525c07f9153257a0bb2a4bc2c925fe075c03d821b023a0bb2a4ac22b0582076c981c30104f61ff440851eb8d964c0a117c22f23d5524e34d82a90d021adc13186210396523aa48caa71942029c5e0548f8ce21bcc302548d887600c2a45c4b70872152aa44c5fb13de47328b6c6e30cd9127e24f916ca90f1a041188262a7071d5c9c154858e2a1e0a908c1db2422520e31189b499bb33746a15481845a1a04336441388260fd28f4c681086a47a298ac4b1262951fe013802b02e950463a9869104560dfc449882510de0d2c36385368f2b128c3ca53d78bf24f5a0dbc13f036d4bf631b92fc882f105c1ef4001808e0002904c75f241100162018004a687101c9a153cb840e4f2a8d7c401235d4e6e329939aa5e3050497851a58e0a469225ac75f09690f1602983c4a4071bd490147c181f61f029e2c13927894c7e1019410a33b173c8ce52e584464b92930c53b263d44b62b492609eb71bdc7ad510da21a44b2a3ec2c128f946ce34e91b2802304f4008411982820462011c415004525ee027897a88b7116422d43eb88120faa739c13d1ce550ce21c9432a5f3054c97c52ed84064bb29f4c47922794f660a593e8a7a317949e853978be24f62958c1fd25614dde0c09396a5770cac95d49bf8d1626fa968c40f25a14a4e2bd9292a55f086495748b78e1222da1f2c13707c91836384860c8503084c14048ab8e3622aa44fc757113d200e06a829f26ee200a45ac721116932660468c98a60b0844982465582a60c32045c65501153a1e0e08e869cf7010473d547d84520df41a151b38e3a46caa2dc2cd28b549be154926ea8f71c54749547984620daca3bc38b1191486e90d8348a8eb45643bc522b843e48aa172c15505c951ce07480b6a8e3106c29342e585ca4f7a008c4d101f60492002c04b09a20006008800500021f3c092428d84720a346fe546f81c611e48b4546d81ce50baa35c0e1235551a607681bca8cf03a422c92cea8cb056c0de546382b64be2a30c7410775517e0ab941b02390f5e328866104c5008e02180e908ae020401183d6953f509c55d8a9f0ada2b028b1c22122c5517604e809b0cd9516e1658030a8b311e4a2bc0e3094d10ae34c842b28ab19fc336545382de00c291dc677084e1594222497b829a25ea181c2c1060648ec1a15343a6860f42a28c71f137547e63af91f8a89f038451252038aee480aa26c4230889512e36886d90e8d51262fe85fb0dc61b5c2789447881e0fdaa1fcb7d16be167c5c442979b921f2405f800902410a3e14b8661051d50e6a1c943f16c950ae38d942aa88b0e3418b543fa87250fc2bd8b9088b71d7422d808f1c7e0242a21c62d0e9551061678387240150fea1c8a5aa87b0d8c53e519f859e467aa1cd4390ada15bc531543b81be45a2a1ccb6d0aea2952a1bc2af243d50d619491968207054c08e830d02061542a19c029005a12dc0b98550a8630394a17c08f22f5509ea1385570aba156c5544cff957633fca16c57b1a8950ae1988316993708cc04f4a8999362a842bb8a88993715f42bd8c9aa8531a5430c47d587ce188c42e416982d21f543df5427a84e2b142b08aa0a84f15a42b18d0ca5a704dc9695425829e0c240965423a3fa2194288410d8a5e2ab2085c10d0215504613c9410a843094c336541f837e0772a0ec31b0165506e00f801702ae106c040541988220202a0bc5ef037950562f481bca827103c23b83f4a71f03a49c754118c16078aa07c41102b613842f3852284d711dc063426184c21964135540d8f920492a05c12528134b841f654078a7e16229a1d3430a1d5016207847507e9500e07280b2881b03948bd43bf877e10341eb540191661a9490c933f052102ae04380aaa33b04fc8ce53ff97264ff65c893fb8f162e3a3e0c1390f82048a9fcc22301014fde40e87d0a7eb1c843c153f381a202fa9f8d26b025d4fbe20883f4a33b03cc8ce53ed811a037405953eb877a13541f453e981fa04ba4a3c947128602029f3c6a30f0d4f9607f93c2a7c7005c00f8080a7c3005400e8080a7ab4f5408e53df820204729eec2e305ae1ba243ac7b110e94f6e03a80790a554f6620d80ed094d4f5e40c88890c214f5637d8100a35f012c1de91aea7a7088c31d47bd827e1ef2048c091012619b289ac4e522694f4620d815109ca148a0dbc037036e1f843f183e30f52001c08a53a3806e4e8a1f5c3bd0c160faa89ac1512515326606e917a950f00f4072808092ef10041de83e907a220cc41d45bb8b7644d213bca8704ee25dc2b6857119312a1e3a78276903f207c9e893d30af615dc54353d3a7a22a7c2be8c98a7a315a42b08565150511f623e84830cd9)) (q (ReplayFast.packedGroup 6 0xb0438386f109563934411889f068606440c48bfea76b520c9da91909d8716e421a94a71d8552e634086b6a67b0d0c905d20b0ec948062fb931086e31bc4a5c41b383660da40d9933d06e24804aaec6db13754cf60d9837124420d6499e9496aa57087c8c9550b85920bc407f92fe86e306cc1b89272a9930cd419984a1010150b60ac81bca6c71e2c5c8525d883a4f4a743c6851d0d4926258925ca2630d84a3e4e87854a3a1a0d9d54b036534b60ed8823101e0c02625c621133d305e0158172836706cca9c8b1a8fab10a4a9541b38faa2cc416081b318961d5c3788e9d16fe4864a2884ad1722305c5b94531917e22e472688690a61305e2c885bf171a4924246886d22622d120d9d539182e4d8a0d8c1b100ae06ca625d539163634b462586f10eae0b0474e92190b2216e45c68b7316ae12ac26dc68b09b534b6a9c936318960df46b08d2d09560df41bd8c0305821c1c3ab86f1285a357ca5e88bf158e15ec1b28ee71ab550b63ab85fb285a22fc72685f71ab550b6563857b06ca4a4c3b28bd50cee460c65b4c4b9722542ca9c8c4b182f0df45c942a7854e4472099d26b02651f56a9c8c170faa49cc58d8b912a16296c2bd836529c22dca9b1cc4b1899321e3838c86a4e72e443c58b92990f076c4da873506013206410879d24e60d0a63dc89f14d226d2636c57b06ca53823eacc171902321c9b18c8b2a1631ec25585011d3a16442dc8c6d0d161f5464253638f163222640cc8924323202959c28f042e469a88ec41d094d3b7e115953e8c3b4c1430e4c4b8f16313a60bcdb1182e2cc4a1685891dbe54e43788c4b189a35145628707095a059472694b710464d8a625d42d2a721bc43c58c4b158e313c6a38365095a4ae2625d42d0de21cac90c8c4b16fe12b495c836528a2148488e8aae989754e43788c4314f2312c2568365256532063c58c8a982f54e43958c810b1250b460b82c119121e2c64594510a4231ec88ec5012239305e6268a79182e0d94a64910f11720dcc9498bacaab705949b1d3630695320664082c1188546463789190a4f3085c0fb437186e23a0432c9278aab319d43d755579c9a1e7c324c6490a6d55560a981bcaaa71bf474c5551a722553e73d8318a807023ca015535870e54d2aa6c0a7079e19d4423844caa7354e4aa5c67d24e955264658778aa8f51740b94bff8de212ac280888717fd499633992651de2072c31083d70d6d5516a9f887caa8719f43b65541a2b621f2a9ec2c706520c52a9ccb910f1654f4a9c553f8d26108c3d155398f1654e45c948a386c6228c84455398e4254e2a9ec38f1725538e21494e2aa771c843c187850d4616faa9cc9bb172554de157828ea23b1624a16911caa6b47d4167952d06d21b2c99e949706ad5236a45948d0a9554ce3408266a4db0a9413392c524d954c63448610aa5f16845b9552da8820b3c1b4832929a350d418a939129a13b2e37884ab0a021c147658e4caa570f9c8d2552981be031aa93c721071e26eaa49c22d2925549637e9282aa4719ac21c843b273a00c2a8ec65f2a39024e05a949901261542a90c5b7262520be41785a6aa3f1c7c37448a3a416228aa8ec4b10b6e154aa8dca89196a15e45625519808200fc17851dd847e19b23cbc6c706850b162fc868d03b64772161c2c505861e5c3f381ceaa2f076c30844b78eae208425b40c19b92030211ace3f046a1542a8ac725135d05e60b2856302f1544e10881f2a6a34d445b951838eba1a6c8c15159a2b20ad2a88cb9316fe168c5ab54818d365202a16d427285a2a7aa87c6d109f547be3ad86a523dd54360b8816f2399542e38f85b70f093b0e2dc8ec2aa1310ac2df55078b6e3a2aa78c3510cd912dea788818846b12dc25c82350cd9541620a83dea54303cc09b92a082fb51740be5503833e3d227d6c5571f59540634e8618a9ff138c29053d7895a4f5a7d6c5951f593d6e2568f5aa9a7108ca6954b9895652e2a7ec5770af62a4293bc5f924ed53ee04880b4a97f22e4434949f095a22fc42888c1108e52fa286c50b0a1a1972a5fd4bf2995126624c845ca9f3198c37454e185821bd4a7054f78816508aa7ad45b0dd153ce37a8751095652f2a78c64b0d8a0d0aa77c4350a9d538625594e0a9db167c69f54eb830e3d9aa74c3cf289937966f28edaa9cf101ca1154e58e2e18628d4c6770d2646a2a71c693112553863898d4ea993456c43484ad02ca5322a6fc05100a6187a132c66b04c953760ee87f38fe61f3a95cc7072571536e03f81f2a9b307040f952a1a5420482a5ec5f92979535e21a85ab0a9d08d611c8235006149c637d9270a9ab130c42a86c8a9a717e43458892a9a339ec17454cf89621ba2a66c5a92641532e2af928ca99314dc3268346a49f12ac92741ef83de0c52a63c165293d5316012811ca437486ca4f54c39046530629b86491c99526e0b28b88a7af52dca4f4e87845a526c9eb8e8704c552fe0c384c6a97b1c3c72651c384f6470c30754bb8d3a1c7430d54b98a021312a5bc75710da21cc72692150c960d2aa4fc55f293d390e020803d04c10e6635283991c8500b6014802d02e5126624c83daa96b014418c417d821605f28c0c67f230152ce39189ae8497029c33d824aa96308640eb54afa01a3e240c990aca95b067c0d090aca957055418654a984620b241b7835a9177) (ReplayFast.packedGroup 6 0x49dc5a44e878ca249d26b5c707095a2f442af87570582355631e8a5c998712b45dd86f10e0e0b043ab8cc30abe18f452e9159298e0de4436927724322e52661c26f17a20d84570826f2a4a2d325e8c26f14a12eee96686f1049a1c1c1608bd119862eea5e8c4ad04de093438382c10eae0d7c5e88d550abe18f456683612aa62f825ddcbbb14ca32ce256875702ca531c8d6921a977712b413786f1049a1c1c160875717762a441148cb302ca555a661c26f049a330c1b98d6a9aab2eec1b08a9097a30d7c137824d0482330c6b58bd11aa935ae137824d0e0e0b043ab82f5095a157c31e8acd22b20de41bd8c071d0e35aa661d525198555ae580837b2ae54ae6378870705821d5c298956b257155ce5a18b710aee538295cc6f1095a158495c54f3877612de19984b697072dc4a798b82aae31a5c72d8391055e267c38e92b3083a5162ab7c3912adb0abc1d9463d8de218f244ec41b094d18f62fb94a7079e19cc44e4531895a158429887650c7a18fc726886d227d4b361268b8889af1e4424e927284df1cac24e81b30a121e44ab695712ade1a0cab98521170e1a0c378870705821d5c5bd84ab2aea206442c92cd06f2486474e8b9f0b2216e413784d6a59b1d5c17a92cd113e2c2aabac5f717314b3633f86970eb60e448af82af133e486476d85b9256612849669180aae754845c3556f893a06cc3c8956eaae355b424e81b30f221424383872b05820cfc296855702ee55bc0b2915906f21a0c2c4908728a21482ab7c68314c555b624e81b30f2209343418ba6aad70de42c88e9caad30934532556786f65382325c86d10e6393490a864b0691555e44888232aae209a844c36321112ade6928563156d559610c83baaa0316b48af45838dfa160a42bc71d23c254042c888569edf024415b8f6eaabf1bf4984555b879e124ca26844d014e2efaa5bc075094d0fce2d484b1229a17ac1f9476d86ea1db29ebc75b0e3e1ba427d919502a249ac0964a0d858228329bdc5b126254a7e079929ea3b308ac1a14bd1aa4a2f42302c1cb0c0914e641091d90a711096340869b08494b062ce8b5c951719dc3388a8a88671a64219527d827a4dea29cd27d0a714afe21a85ab0aa5498e3ab86910456224a8acc1650eae1bc425694b68c9b53042d19158849b4b043c5878f049a06cc68646498d020adc335843b257e099a126c24d0c91181631086ef0ce6181225bc3350f290936249955b049a059424e824d25821e2c1be87070582207c25b834b0c9a4f5ca6085a324c54f5e64a8ccb0de24f5a25bc24d104e557c3cf84b68c934b043c58a62896f1b0c324424da5821e2c3c784b7067e0934681555fa5821e2c1be870710464854469955f1a065304665555fa5821e3c25b870705821d5c19f86f1049a12b4726555b8f164b043c784b7067e14b41268b6caa931a0413052c1896e554a130c2b725820982a38c22d04c54b069608262a42708b434d9212a3b70f843064645a42a234c413879f095e16843bc86450a7112de3c584b706ea2db244ec89d0e66476a5e4c735220112de25b878f036512de1ba8bc90de21e2c1be8707058251c41af8ac1092612b454c84b70d1e168caa4547186ea2f241af83730e0e1bc43c5947106fa48f4a3e8165179d51c616087571046209c3cf9471170d530634785a30ef151c625681650ac65302574c16515d12f263c583751791351e34785a50ef12f26383835f0de2351c1b98bc906fa124c46587071b561de43478b5c97930df41608821096e51f42558bc89a8f0dcc98a8a63169a351c57850cb8d22556a126c78b04993b2e32b865f0d6d3b1e9f6829292c71c8c350861a849b49cc1268ecb2aca0bd43b8896307363b1a765d27305ea1dc44b190cb2a713b1e1be875316f6298c585889f06c23b1a4b1c2af12c63b2c865c3350666432a765c3bb03720b043a9872b28e201fc2938b7b14c644c41b08ecaa8e306e4865c93d219543bea3885f2849b5354939955f049a43bcab2c2b715e143be17a87710736090498a837d23a2298c1b08f85014e2d32126d2730ee20bd4a9c8335066609345788e43219725043ca424da4e608a412082f50ee24c541be839b076e4a9c531913106c220948778f850fee091412690caaabf0abcaaf896392c606e4a8e8af092c70eec19a83332a3a258c4b08794849b4c540e5824d1699557e98a8a63169a351e6a38b98aab71a3c5f8551d845a390c340869b133e098c6da951caa730e6c1d9551d843a1e528d0c3bb23420ed2a6ac78b170d530e1da82af0735529e2fb83cf29a94d8e39184f4a4e754e40d98b1aa2ab5474a834ecb9d96208a6a3c5792262553441241b383664d8ca5392731a8e0dd437e927522aa1daa6a3d27303661bc41bc870726c6351c1c88db114b6557c9398b7f0de206cc1bc870724e64d8c6a38a5b2626164459882c1225a2e426a3cc8b158e351c3ab82c1095a0594a5bc563296e530caad556384564cf2939d273265e296cab1953903660e6c34b95072aca17dc5c5556583660de45818b310eae227c5b95563a6c606cc1c88b92aac319c499e5273a6c606cc93994a787162e4a939c1b324e60e4434b950714b6529c3a8955f83660de45988b0317162dcc2fb889ea94f06cc1bc8d591912300469585f70eae227a924c5fb24914d8eaa5936297ff05945bf489f8456)))) (q (q (q (ReplayFast.packedGroup 6 0x1bee37d91bb071a1a6c8289266a40b0d7c126837906fe2c2c59183292ad943c637e8b6ca1c71bf45b68d0b8f1609825e6c78f04c12a362e1911e87972ce49228b0a84c34884130878d079529b698694e887971bec1e546498aee4a4caa688c08797342c5d2426184c212741e542e3a1e23f2c13990e284c31bec5c782610df62daa130cef1244219c437d86eb240a214c43788c1151a486c89f87650c9209845dc8bcd14da4a3c0c4949e84c3342c34082b71c860f5c13081bb03720b8c0ea951d24ca52a4a9c86d30d96128c4bd94b50f2949960bb92cf0462099a324c6d124ca0f5c32485e90bde152a1ebc6fb0da21b3c36686cb0d020adc72183bb27ba0ccc19a83d70f2a128c35b94df0c752a361af8a8d0ec9486e910929327454816778920524364b7caa693a38df6298296fc6eb1de2220c78792658df62bba787c681056e0dcc9324ec7879e19c476394bf0eca06340cf949f1e1e4a3a90dc6fb1695481691086fb227f2a34553857d19410f2e37d8b8e858708c489f416391062fac423954d02c6061c1e582c29a17481437d8b8f0df62dac36589bb06f2342c34b95072a4e486c91086fb0ada2de459094e106ca2982685cd0b0df62e1290dc6cb26621bec59b513f8d0252a41b793b89a171bec5b58d0b08521bec9108ef10ce21d442fb86cb26623a4c72d8591227e21bc59b8b090456538a685c6fb16d6486c37d9221240a342c77886cb1d26164460c848d1695342e2ad85611a15481634b92211de21bec37586cb26163a4c82b859124094b3615b837329e548f669f856122fd481633887510bee2dac5ad8b851a7e1584214886f0f3e220c461876506be48f4577949316121a4c902523d8ea20d8c75c923ca2d715a41b2916aa5731c343bc528f895a0f3c2af84c6a4f71d4c347842311262094467927b068549b6340869b06e60e34936528d86e60eca6e2c1d91b8918f61b2837d0c79499e36986cb06520e34a68523d966e4914584520591263ae41158aef240a2cda46bc4290d26235a910c6fb0dfa2e8a8d4c57d23512a362bb857b1519486e37d8b5aa41715dc5c1896f0ec93bc637d8b971de22d9a8eac69b195546ee194838d23750d4e1a992092772074c8ea51bb8da61b2c0f751b98d6219b28d6c2d30bc622ea8c0c3872a593d6e3c892729de33d6c778878b17353d6e36586970f060e2c1c78f5a86af0da41ab51758d2e4c2a8acc38b06d24882828d2130d020aa40f386b7083a18ea55ec56115793de62bf91509eb72ccc0d48b1c9e0b1e3c9394ef18dfa2e62452c5a128ea229260fcc570352323a60dcc8d1eb631a260cc89910de211c21383cf0ce611123d3c7a70c51305620883f898270adca994891871e54ea439c41d27f121a62b485349097084c0e2827f03e11fc63f88c15183245d42468c128fe312ac2b0878b183e140437687051a7e10a443691a510a2216c44083e706e2306c08888570c421cec60c831f23751f363e687f125bd210e33e86f98df21d9a3eec25b28d91f6e7af81a11fdd02d605a9499047a0d6a320c62303b63de229ac4af0b3e0ad20d3c42702ca15cc3208843109621a43ee85350baa069a320c42702ca15cc3ed853510e64854448864104dd1f6e0b285730baa069c13787db0c82456c4484ec78ace4a326aacec704cd351e2cf924c997303cc9d14cad832652b2168c23b05a132ae3ae918099031c2c6a34c0b8eba49225f5c6f7251d2f46384953097071bdc7784a71863e4142406c2a528e109be2138559089106ce33f86b683531bc45c181b30f2249cc0d485ad181629c42bd83652a0209bc33b87651172456c5068e9d06f2538457f426f8de209bc5c181b30f2249cc0d48c0b14e215ec1b295010b5a47841608e9d06f23204a70880d1112329c6438bea94e306cc5e88577195606a45c1879124e616b460591e10e0e0b043ab8d55156629c49da8ab0995706a45c181b30f2254049394c0b835206cc44fc79126f649ca31ed20b247906a644f81b3049a09bca7e86f10e0e0b043ab81a9173618f45be41a9a9fa1d5c5488cb9195a0d942fb8671095606a244fc1b32ad20d94126826f29fa1e449398b830de2227c65586770eca230445c8883108e456c5068c07079e464460583f3289a2fca655c2c119722fbc338837b2ac5227e0d9956906ca093413794fd0f2249cc3788b4f0cee1d944608883108e2e6caad8ef10d02312a0d9cd2d17061a5ca83954b04de1cac19f8cab22b216b40d9858f0a4214242b794331e0a0f7489291ad237248641bc889f079e2e628dcc26f170634b4aa591590b5a163c74391ad8b5a0bd472d8391055e55c436c8657268a51bc2a84cabaa96298a44fd54b04de1d5c5f6889f19554566137954b1a5a47848af8e87969a35ae5cc8b9f276a2c2a6aac4ab1aa918f6255863c9a5b0934659d54b174d25764ae90c11ff206847b44bbb858234b45064b8384de1bc41608bbb0ec21e4440f9273196635ac9bd8e8706ca2d0c33b8765117e55ac5c1871d1cb53a1e6598a589ad74b34659cbbb04de1d8440f870705821d5c2568cb325720d946aa8a5099671c1c3788bbb04de0934160956906ca32cc5a74bbbaa962eec5c34cc3845646e45064bbb85821c1c6b586f1198632cc5dd826f169a09bc38386f1095a158c160915906f248640b287571d0e1e1c2c8926710da) (ReplayFast.packedGroup 6 0xf7c2bb81cb1706221442a924f10921e44939835313ea19c40b184b719b611146718ec71535111677a8421088912de13083df0f221eb21ebc163096e2d3a1a9c4b702c62d3c37582611de2072c1ef867124160d7c1a9879124e6058c26185ef07ad130e338920b09860d9426bc36314dd130e5c18879117e2ed49498a8086a7491425b8163169e1bac1308ef1079e15540e58b83110a2154927887d07be19c490583692a6a1e4493984c3096e1d440b185f70da6124c26b8c7506a5135e2d4853f19b62fec1ad82252a7d0d4e54d8bf3186627744ef8367276a22ec5df8cf106a647d2261c4b70dfa163225bc26109ae0f7a225c5f71d710f063398b830ad629b21b7c68124dd0b7e3ab8ede8587070c11f41cb9a160f7c0b182611de21bac0e582c30eea0b7c5b7435186d20e6a16fc3cf095a159439984c310a6211c91d42c38ce2188c65e8d190abe12b41e787330986214c4288883108e22fc5f58f0f06a2532a0e5cef107be098431181630586211477882610c46058c16181cb092633c20e5c3df1de2098431181631a160b0c65e8d190aee0f3c51e8a3b1aa219c431086eb08461cd439981cb05be3bd469d920310a621444418847117e2fac787844b06a31d941248bda85bf195c32f83c10d6e4404251833524490b0e4088dc50586058c5c442c38d2a0b0c16f85ab06a10b7e16183df1a161dd42bb8ef1079e1b2c34a86210c323834a6f89af02c6098436887350e660dbc0e5854b2202449432b866b05be08540ae91110f2a4e74519436f8926058c5af435187be342c3ba85771de20f3c36586210c3238340b182610b2216a425b8c7f19b606a40e58c410e6a0ca488042c387be342c3ba85770d2a058c1308ef10da21b2c16192bf0e5a1ccc1a8836f0aa2154c0e58591109e336a1b7c6cb0c42186470686d30cd60dbc1ad43518da21b4c2d485530cd60da41ad42c39a161dd436586950c421864706816f05860d4432b86d107be15dc77883cf02c6098439984930d9a072c5df864915351b362a585e52249072e130873307be17ac0e5436f87be342c3ba85771de20f3c13082df0e6a1ccc87f85eb22010d4668586cb0c420f7c3ba85771de20f3c34a86191c1a098436786cd06de0b7c1a8866d0a862f221b7cd0b02de0b0c3658621135e39ec1ef87750aee3bc41e786950c3238340b186cd06de185c8c0884b0d6d0dbea4c85431f22433c888824915e50b0e365869529be1b3c340918b06de0b0ca914dc582c62dba696c6b701de129a685c49d102121163c88d5e90230f7c0b182611eb61e4468744c9992234b463144b78a021c1442743df8dfa058c5d341cb9de2098431186210aaa0f3c339843d02c61bac2f794e9108a211c43c885111822fac26492030eca072c088881107be0d7c17480532166065448184b698eb15544facef10ce629b45c143df82c61b4470683c107ba0f7c4fa88118d9621fca148d3a8eeb204459f887b0eea098459381a9162121ee1c7921886a70d3434a83529023058c5a7477582c64cb45a742c383a60b0a37dd05116690fce2cd8c7c82c7058c3bb86fb18ea438c0b1859104c23bc437e86d110f61e2c3c7927321a20fcc5a68b5d0ce60f3c3ba8b83110a2124743944c8eeb1bac37e8ef10ea6438c130878b02c61dd42c88c750da21e3c93990d1169a0fcc5ae8d0b10a620441e78695128224f438086cb0c421cd439994b30c3207647068dc516460c0436384c31d0f15e45314dc5a9660ca40f590ff0a2e1e52685c4230ce617dc757888311260f2c787822915e121ee871816304c21bf43c5878f1b561eb624992728df731d4871816304c23bc437e86eb0da21bec3c5878f16f62e7c6d592730a0212ac311848d22962d342aa91448df71bec63a90e302c6164413086fd0da2342c591824d07961e3c136927321a23a1a37dc2610f161bec63a90e302c616443a982611de217dc37e86d116ba4b04347953524e62ce48688b4d1b8a19cc21188790f5a08941158229161649b457846fba1c6098478282610f16476c0b1859118ea1b44868914d0aaa45240b090e304c23bc437e8b9f169a3714a9a887b10fa2ce4363915b068a3b741af86fb1615476e3bb816298eb0984871816318ea165c93985a30dfa1e2c2498b5c98eb098437e94d490f73bc4130862321c6058c2c886eb0da21b2c8c8914510fa13f443d91db09e130d663a824d186946ee5b185a116c141461268c5a9ef315ac2b78a8e979b142493941639a16058c37e8bcd16713ae633a8eb8979b09846858163179a438c93987010ea63bc437e86eb079654d43488b2307021de4467849316ba4144757c8830bee19cc78784231d722bc26e2cb4d23222e7a49fcb29248a2bea1a9c68106a521fe36886cb2601058e130824d179a438c93987011de21bf436581631a162c8c585838d237654f45cf81d90c461a24307888910fe4644828462781fe05ca263c37304c5058e77882611b8a1c041bf86910ef2232c3c5822b10420d0c363834702c2233442888cf11062f3487192730dfa1bac368893b127e298c7578b871ef22d341e785791706131c31381629b8b342c37e8261049a2c8c8718bcd24e648141af86fb161608ac6e29051893a2d326e2c2610e021a443bc88cf1106438c77886fd0dd61b2c787919117d62e0c5788b9f0486188434a8dc50c35)) (q (ReplayFast.packedGroup 6 0x282c0d48f5a9aab0dec60fcb3503b62fa2011cc1f249e35bc76a80231aaa0ebc72e8edf07461b9433283550d9e194c3b482b7191629ba6b7d24f0cb6194c6b786b69eff1c44346837b292935be10f8c1f0046057437285fb0d9e0cdca8c82bd083648947bf92309aab194c927865b0d6d307e9279202941735bc63081db181d1c0e32d86650ca60a946aa40238d9e1b5c9278743063e42cc32d86650dca194c2fd85ff24061adc4cf829b05760e8c15b80ef06aa075c01187030946282c17840238bfe493c329865b0d6e0aec15b81d70dca480c33283a306aa0ebc36786d70e8642cc91d930117ae3d6c7c582492606307c19a802324764c043008f050bba3bb27c5cf8b1d994c0e6c085dd1b2d4c069b48f0a941742cc96c919300a6282a97fce511c7a182c72e52df8812102c77652d98bf617fc99f4d698bf617f41fc85b507ed347e68f8aab15b215b45634d1f9a3e343c2bd8d609a3f15d42b78d1e983f307c6b452c187ee3baa735ceeb0c0239aa937cd931b2e12fc6bd4f5b8bf63d6c68a526d8cca1b942ff86cf292e0d6a51ec9a3147a076c4c25267a6c23762932cf051cb9476e37b91da9d733ae47534d199a32076c61c4a0ba16617ec02789a3147a26149b381db14163a246fd84d11d090ac632d86650562038c149524f866e4882925ce890bba38f291dce6d0bba38ea91acc29194a33040d48c6a99230d945da4c8b991632441b38a8099170d8c1b08ad88e072e3c5ea8d5f1916300c6278703058208a434681db06f64c0a859d54b216548b69f0917aa453107c7c74d359a6a375e0c981811bad48861118d3e9f1f088442a4bd78bf63e3c5eb521b8bfe52c2902c223066234fa901c65b0ca648d2859c3292165476e338920aa37b360472082451c7534d669a8dd8a34b107c42a518b8426384a871c07900ee2152859d0e321661b5c372910123030e9c18a50b3a1c642cc37286cf23020e841755181a1c645669d686d70dca0c5c18a814d0cb6194c2fd86b7083a03b410b92fd0c75444636b86e5073e440418a50e3a1c642cc37286cf05de44441cf8f9127223b1a892cea91cde09146cc4e61840e082c73051018bf617fc88051118bf61b5c37285ff062a0ee4880c2bb055e07ca87fc38d245143c620e86b6a1c71b9436782eb216717fc8598219056e075a859d0b31f22087469f50b380824eb436790d1216603b40ad8bfb0dc1434636b86cf0e8d42ce2ff86cf0dc21ad43d690a586e60eea15cc5ff0082086415c81d689cf17ec2fe84e707f11e9e30587a6a0a3397c3008e829f23196c32986b69f1f2f7c3118bda9f1717747234f7f947a188c5224f5b9a32188c68e4f0f8dae1b942fd85ff062e0a049614f05a6e238ea778c70f0c1d3b7e1af8195275e4f946f94edd86e6075a763c6d70dca0c5c961838d1d5d3ae66ef84bf1d3d3abe10b8e1284af17fc12b94b09d0f39bc3008eee9c1b04149d84dc581be0a52685cd0b171d34fe20e88549a77196433086b69a1749cc6874cf188361e542954a9f883648b21ebc3d7284e2a7c2b78d0299c7424c85182451ecd336e9398b8e997b49cc4f24c7f889621ba63ac49d0b192fee31b86390101191621a864497e701ac033852290bb1a7438e94de8e63019c03585268e5f18b4a72446b9d4202e4235468b82ba148a26dc68b0e62136a345c68b07ce217439784da97d7013c02984fa979326d459a40b7816602dc3408090977f03f49254bbb80a65062536cb2107022c221abc2c906ad21ae105886a912b22543124a3b829e4a2a3f8c68d0fe128ce33c83670ec927d611b931c93bf0df4a7049dd8b621e12322c6a3090d14e62d084af0c8a14e41a588cb13af191c3bc49af9f1617447c748d790922042461c40f07f1227e1c892288c4b1c3c312487982c61d74331843b29e9216e3ae94f90aa5215e38487788c7f1c445dd444d8d861ae435f86c51a9d111e226863f088d21562fd863a909f0d8ca3e484586c619e41148827118615a40b287650d7a0d22408c5f70eae08a4aac441388521eba1e1c61f0c360f0c20947f186f628340ed89d704f51eb610e81d68eeb3dfc0c090a48dfb058c97f46cd859e058c194836905d5189634591bc8c331a5ca3b44d9811e00c225bc75d299d0d4e0b18041007e0bba17bc16305d60b941784261871e4b620e5c38f2869058e13083530c321e4493984b705ee0d4c0b182610d96072c8ba84c285ef0d4c13086fd035218943a881630d96415c36684ab0e0a140477885f70dd61dd4a7684290b3e21b48d2885b110239341f384d905ee1cec310885726622cd23bac1cb16511bf60b186cb2662058c36591751632058c3658e5b04c2189474985911de219c43a890570d9a0d4c2fb87f115ea2c4c46b8d3e8c4b1bf459181cb06a6098437e86248d9b1b3425b835302c609848ac872d965a06a458b46cd86a6058c130889f0c33058c25b835304c21bf436586188c4b06a459c4619a6622ce42d5c1a91645130e59781a916310f361e686250c0512dea93816286a70984878879106a511161b2857526790d4e1a98b6487bf1b1c29943d78aea2a7a1a9c1630d96415c5a881630d9645d45b181632a4e4dec3658e5b1de243c43388751039609842fb86eb08522cac57e8b61162a08ac3498705095e0b0498841cba2b2058e0b18b6f0dd6098477883d7079e) (ReplayFast.packedGroup 6 0x30547754e2586160bd4703d38d1c1137ee02482030f4935561d78e4e933337ec6aa831f03b21b5c37286cf15a61ad470387451332460477b85fb133631643058eeb081e4892703c31f0dca1b3c0a982ee9c0b1ad477b4e0387fe4b7c20284e71dd537ee17c83a71dad37d637286cf04ae0bb26f0c3ad1d9135566aa872b1f1e107c39b8eec933317ec0358053275a26647c78eeb0c163bda6aac7351ded317609f811298af0de45f44c41810a17ec2fe93f308be119ca238eea98730f147754c299de62fa63c48bdb8eee008a5ebc0d301b636ca14ac65b0ca6440414a8eaf0d6d0a5614a8653133e135e10b8d3e852b0abc36b865b0cca1b9432986cf14161d1426b838d062e0a541dc896501c645649bf81bc94170cc496c46ef8bf601cc5f4863a84cf37fc07e8dde81bb01340288298804717fc32d865317ae2b4c01183731bc1008e50585fb0bfe42cc0fc866504ce0de48f286ef00460be417d8dfb009e2f6c06e8e7c97b71bbc133837b1675008e5eb802315a70adc90d40238cb6194c35b85fb2166282c2ff81f9004639e4332826706f247943778d5517ae35443d6837315a63ac25ebc2670bf617fc8598a0b03f2008c37286ef0d9e0bbc5eb8e7905fe4e447014bd78d9e008c37282ef0bf617fc8598a0b03f21bbc13382fb05f24e446fd4a0b84ce0de401190b30cb6199437285fb0d9e0abc148917705de42cc32d826706f2199414884d70dde008c5ed8ec505f62f5a4d1c2ff1c05261636b86cf0e8a1d1c0ab8bfa8ddf42cc592426784ce26143778df506ea099c4c286ef1bea0d7c01186d70d9e1d1c3a290b30bf631744d089a318ae194c63186710de618e43da8c4f141630a462088890f3a30e42b68764941742cc36b86cf00461d1462b8c630de619c43108a0a988318844d1848d094230cc97e89bf0a3631026fac6d70d9e008c3a287472166268c32987690776056c625c65301da4bf2377c9850046196c37286530d9e1bbc35b8d3f043a0baa377c35f2166099c62b8c610dde17ec62e862306ea318c3388791189e12746148a0ba41630e24c2c267004642cc7c5839f130a312c630498580461b5c36787038d6a1d12133c0231416099c3818985073e312c1578c0e98973acc39a8ede930b42cc3818a7704ce282c01186d70d9e312c4c28983073e3acc73f874505fa18dc91289651c0d312e157870297af2efc70c4a778bf617fc10981f4947b28f472247038cca196c53b90b30ca61c0c14984d70d6d1c0e53b90b31896099c53b8df507120e8470286650cb629dc6da802321661b943678c9905de2efc5eb8a650e06099c1af8b3b17362bcc16086710de608a48de8185267938161b982669beb0dcc32d86530bfe37863d686b68e071c0c5d34c4b97b6312a5ebcdbb1c560a2c5eb4dbb807e17fc2fe809501fe00c268cd3ed091a4b12645d49b14c9312e32d86650522135c7744be98ca6018a5edc65318952ed61608a8184524cf253bca0b161929be5fd8f908e070dd413344d78bf617fc10b81f484cf099c01190b30dca1b3c26b8e05177e0bb226bc0231d6242cc37285fb0d9e0bf473e917705d5099e50580230dca1b3c1758a6f01bb1b3c32980dd04ce135c1b283610ed22f8226bc4d724da2fa226bc6cf0dca194c8ef8bb50ed2322a133c6e504ce2a048ef8a76891337ec70c860b1c15099e06e84d70d9e194c3b48ad881bb42cc2fd86cf00461b94175917705da0d4c32d86650ca617fc2fe928103aa0adc133939b06b62b4c1498703011a03740638031023612249f14bd79c4237d417e8e2495a730445f4836514ed29be85985fb22ee196c33285ff00d201344c281d7054a0a4a51ed3571c79282e2fd85ff216609b40fc80230cca1b943298a0b17ae28f473a83691cfa0eec1ad8a6f15a6099c07292cf17b6056c24e81bc97b7008c73c86e50cca0d6c36b86cf0e8e3a2439b8a4526964872569c0231cf21b5c36794311b0a091c0cf8ddd27ca1d1c744873717bd29be372866506b639f473a865314de34641334a6fa86229bc1238d84947b2f5c50581db06d217ec859826d147a008c33286e50ca61b3c3b483bb06b635c499c8ad317b63a6c1398dba97b7008c2fd836727362f6a5ebca0b04da008c85986650dca17ec76a8a3d03b62f5c1cf83a706b62b4c7ad8eb11c8a06549cf934b1bc13d6e2fd8ad30dca19941ad802321661b3c17e921d177e4d2c7028df7033235f276ac5fb0bfe42cc0fc8e7f073e3e2a60fc6e50d9e3d6a505ca0b0bf617fc859826d03f2307c73f826d21660e6a6b3d34b00ca50ba68cc6e50cca0d6c01186cf243a24149a54bd78cca4792505cbd705820cfc2fd85ff216609b40fc8a0b24760d7c8ec8825241e26d46a88d711a323b526a8c65324e934662fd8d6700461b5c367874704560b0419f826d2166198c37186f30ce24cf42aa8d190a9638fc89a839b1c0e0bf47594d19a16617ec6a885611a3148ee011833f216609b47c595389adf1bcc6b74f8b8d9e008c3728f5b856e486c1754edf9d663ba439b8f8f083e3b6a505c5fb21663b7c1368a0b0352346276fc5fb0bfe42cc13681f9067e3b561cd8e7e9adf19c42224bd78bf617fc859826d03f2008c36b865b0ca61b3c31087450d6e0adc5eb8d6f1cf239fc39a839f0ed239f41b18d729adf1b5c36780230c421d1413690b30bf6))) (q (q (ReplayFast.packedGroup 6 0x1c6f386d70dc61b94367805d0a5a216ca338d930b0e07846df4587809a36ea26cc4cb099a0f360518eea83c33bcc2fd85fd03c2512466883fd08ce3baa0f0cef308be31043dd85a6814717ec2fe88c280bb0db47768ef3000e379c36b86e30bfe4e442c481e11c12077427a92811b26011c74d813d00ba27ec5578d29178e219405191fd03f607340eb8e6886db001c6f386d70dc61b9436793e5062b216c15cc5890d06161a0f0c4590b0d074607d8e9b024506b609c817ba722382202ec50f179a1442003c00700ba4e140e88d931c9e065c402405d80ba17bc0bd805d000e198c3718eef0346062c7648e2d069a17a42a5817682f7017462b8ed680bb07446c980e502f63a7c02e8eb502821b5c32d86650dca078476b9223037a06b40a6815b1d060a4418a8e091dda09c417c8dc101e62f8c5f2881509fe50320f0c05d02221b9436783a105d907460038193033e393c76483a100ba001c0bd81871c5a064c72781d103c23a0c0d08eef033e3b2474f8eb50dae196c33286e51dae0a4418a827105f22f943c180230eee1e347798be706da37c20f0d223035b196c33285fb0bfe07d470981ad071a37120e8c00703423bbc0c981cf8bde393a0d6c6d70dca06f40a6944482f7001c0bd8d930326067c6f08e4e82f7017475a85fb0bfe039c0bd89991d060a0410981f51dae3c3c0a68c57037905ee0038e4f270a06543ee8ec8823317fc2fe803d09b1044e10982831c2503de03d81d6800f001c71680f500ba3ad40a081130f8a207408886e50d9e0bbc17680f90bf64bc417a91771d06370476b80f70742393a07bc0071c5a03d402e8eb502221b9436782ef0282044c1f187e11bea3a7c06d81ac800f017408886e50d9e0bbc02e86e502221b3c17680071c9e3ad433181191c1203dc950411981da053408281bd264e0da42f78ef502ed001e02e8eb50282001c06b80d31b2636fc01e804d28de38347798e091d364a7a07cc20f04160ae2003c05d1d6a050400381ac81ef17ec2ff82f522ee3a0c17e8e09020a04b403d8edc800f017475a8141022200dc6ba85f50bf61f843f183e323f603dc7348df51d3e082c0898327000e1cac39a87a91dee0ffc8c740f78fc647ec3f087e907c6050401b82070232044c1938321000e003c07c80f70e0e1bc43d481cf03a2221c33a887d079901e62ff83730f59017602e87b103c23a7c62e8e4f10ea036c054897b0ca61b3c47182231a7e1074377833d0ed20db43b393e127c60e740bd853f00f1238e0f08f908ddf196c33285fb044634fc20e86ef066245945058db511f6239c74181db11c502a607480e31b2636fc61480850151317607683a51dae50b462bc6d70cb617a462b8ef283c307846aa887592f6064c0cb8d93100b519c77741e192f601741f181e11b2600f404783af1c9e04fc08980f101e647340278e0883c301743d88c5d03c236fc04280a90482486c4028e6883c3317402e81e11cd20ebc727813f10ea2016124880498bb035c6aa4c39850a46aa286c50d284525ee61c8e4f00ba1ec4716897b1b26061c62e83af1d3d317606c8c29272930e6716897b1b2601743d8813f26ee380c6148dfb1d9125ee71680f500ba0f8c4bd8e4f270a31724bdc3af1d3e25ec61c8e0381ea01741f18189022525ee0ac80e9007a01743f48143026e3bb4704841b231225ec741821b1cd20eac7648243256137ee1d48e9e98730eac7644c298bfe090412292bd1cd12fa607a8c5c900b0ea476441e1809a087c02e87b10bfe01040eb92af05b609046c98ec9033e21d49ca81371c5a3834704405d8f96017471292d880bb017470480f303c21f2c20d840f1dda39cc77541e19d06017470481371c0a00dc02487cb100a1e9436b86e50dba17ec3678be91dda4d9c1e28eeb03c24b525f4ce8300ba382409b8e05006e01243e588050f4a05745f484cb1d363bcc2f2852297d303cc09b812503c30bfc76b83a303c23a7a402ce090bf617f41ff81dd09da3bdc2028eeb07f2132c1f244ed84461d0469f41dd87fe1b5c37286dd0bf61b3c776840326ce30e202ec1dd1dae01741d18e9e80bb077476b805d03c3036c0f0405d9d0607fc02e8805053d07861d28e4e80bb053c02e8e8304da078474f82731b7e04b4012830981c603120f0c1dd07463b5a0eec05d1d061994372837903ba09c474f81e100460e041bf83a906aa2c3a0f0c6d70cb61e0a0eece8303ba3a7c0ff865b0cca0de414888050dae1e0c01187771de64fa46df80d5053d07761bc86d70cb607743c1802283bb0de474187ef0cca1b942fd85fd0eee3bcc1d483551c0a1ad49688ef71dd6182c0f1837d1669017674186d70cb6381c1848ed700ba30a203ccef31dae1b5c32d8be880bb0c2476b82f50fde17ec03c805d027e050c7278eed281e4f34775802503ba4b9477b41dda63e182c6df81e301be4ba203cc3091dae0bd43f780370bfe01e470292051dee380c6fd81dd037e39a4020821b03ae0b6c8fa8ec903c236fc06a80d11d5d078602785fb0bfa38347168341166a182c775848109da0ff20eed2f503c207746df860b04da032c2408eea9d5f364c9578e9e9c0b07fc10182b99c0a3a7a03cc14f009e01e475781fd03fe39a415c8e9e9d5f033c03c80490bf61e947018ef706564f4a703c2f50f96381a74dc4cb0bf617f426784d51dda) (ReplayFast.packedGroup 6 0x234133938f1d51099e06d8bd710ce099c026803d011a47340788057000e1f842608ddf2696388c4d1845f08f211dc7568ea30b9e14bc26a882f0245268e43392c517ad1f8606d886717ae013452a836d832e06146ef934b1c45099e026803d011a47341338dff035a388c0bf89a306da1ef41f187e103610db66ff81ad0dca1b3c36b86e326be216c026803d011a47341338111000e0f242608eb91d5211642f5836d2531268e9af85d51d591ece71c8dd328de3c4a055c0d70f7a1ecc05540e181c230e2055c18101552666431830b26d525ee1c693e8860f196c33285fb0bfe08540f981f523120c1c07791c491df360c1708d8c91c72b445528561157d230e5518abd1595222e54e8aa507ce2a4a443ce3302fe37b243bcf07032e37aa43ac875030a060c76740fd809e03f243ace33033a389a433c0db01ae3622432c4d105e5218e02580491d09160e2c18efa9007051475d47e383f6384c33347d99a12188c68343178dae1b942fd85ff03e607d414583168fa73c2c9db8f028f8339e44d18eb28f772adc2bd856115591ea611191928f2705340de4085810a200a3a7c45f0b3a5442341c5e90ddd172e09b8cb886170c2c96c45839e0e1344708455f86c61d92286c7631c8d133610b829287b30f642668189030e363a266cd7b031a378a1ecc6d70cb60e843c143cd9e1a3bec26a8e1083bb222c1ec879283a34d3c0e884cd099e382a0e8cef909aa383a0e7c14d251506b602781050231001e003841510ed05ee6ec8e5503423602086c5e501f303b4a32405d977e13da003c0f900ba38b400393e51bcd017607c805d0bca05ec0d68dbf01f23bbc02e85c90bf617f477981cf1c9e061420d810d08be119c960410d81a64adc6e4810c839f03e42f8805c835b05ec3718663009a001c6f38dbb0aa238b407c8eef00ba1b5c32d86530d9e17943c087671de6008c29781ad1c124f645c385150f162e120d6c05d01f217c4727804d000e379c6dd8e2d0bca3bcc0bd8eef030a172407d8e9b26de1f24086c7df036103e60bd8eef000e379c07c802501fe38b40868185031e06447278d931d9203b43d4410d9dda05ec37180071bce4e4470481cf0cc603e407f85511c5a0094777805d0dae06b472785e91de613d408641cf899613441e641ad80ba17243e080cf01ae364c24e80b281f305ec37180071bce4e440ee8e091dda3bbc02e85c90cc64bbc08e8e4f00fa4d9c0518eeb09a203e4716855101f60614556927d0abe15845428583156d03e6776817b000e379c9c88e09023a01f49b380a31dd613440aa8eb501f24bbc72781dd027a011c777805d0b92161c3f18dbf153a23bc069850c82f701740e780071bce06b471693e50b0e36fc0bd805d0bc2519c7798d9318821ee443193910b9506b602e85e1000e379c9c88ef3035a05ec70481d10fa6219c2e5cef31c123a6c776805d0b9217ec0ee85110e561cdc3998eb524ba3bda0d6c5eb00b905ee00381ad1bcd021e36b86e3009e014c27b4061809a496202ec0071bce1d3c0038de702f62194776814700ba0184341853f1c5a1eec29685cb1ad23bac26887d90106021c9c78d928b9726cc2e5486580ba0184341853f1c5a1eec0038de702ae4e44704813910ca36fc402852d099616d43ec92c5010e364a432c0071bce1a0c9c88e0900ba055c030853f1c5a1eec29680890fb2132c402c41b0a451a0e77786831c9e176c3dd8a5a8d07001c3418de68f7701840038de70cc61b8c3dd8eef0aa21d3c3f1c0071bce06740cd8ec91b260dcc6b347bb8b96001c6f387bb27861f1636b88008f770174030853f1c5a001c6f38025271e364c0c0874e8f6f03940de47a986e645ea341c0610cc6040a2e5c7a91c9e172c5c780071bce177434147b188b2163a3d4c0070dde379a3a7c6ef1c9d0186329927500c11bbe0a994688b97001c6f385cb1dee1ccc341ceed0beb106c9c945cb8e5617ec2e58eed0e6e497475a45cb800e379c20f9392862b49cc5b240fd81fa4732030c31500c2155405494268b4f1e3c3c58ac486231d3c18844d9a98a45ea18ac5891ddd0ae622c947280c3018415c8eee835f0094977406180c206bc67f41e18ae615d465841af80c20f5a054c6532691018632985552691017633186e31de60174777854b015238b429780611b26063c2e68aba80c33bcc02e8eef015238b429786630dc6152c0038de7007e1b5c2fd85ff0bfa0184026808d193200c494080fd1c123a6c0d784fb081e4dca0d7cd21155a15d46924061815238b40038de70dae196c33186e31b7e06bc22f848701d2028c26593911c1213d40308157037a393a0d7c0071bce4e440548e2d1de60174777852f0cc61b8c2a586d70bf617f47048e9b16e202fe27a84fb08360fda054c6630dc601742a580071bce02a46c9889b269502a60038de70b0e36fc068805d1dde3bcc05f80ed01de393c74f85cf033631043db8dc90f621f7c05481af028a3ad205fc0071bce078420d86630ca60174050845d0b0e36fc06880851dde3bcc32d84a708be121c2738e09017e37243ef831525f2393a18ac5cf033604e40d741e180ba3bbc77980071bce1b5c3718eed09b2172c32a93911c9e13d40cd8aae80bb3bcc0038de700ba0c549f281e086db4a042c543158dca1b3c36b86e3062907862e88eec80bb3bcc1b68eed09b2)) (q (ReplayFast.packedGroup 6 0x1b5c37186e50d9e161c6bf80fb02ce117c0b58d9d09f6216ca0b80070792198c329845d1b324e5c2978d97097a33da0b5c153282904563418d9c801b016c00380d701a6099c0068d770d6a044c6cf8d85011a36541de860b022a35f40d88d7f01f605ac0d683ed25c24dba0d6c08d1b2a132c26a84d11b3a365c2f2841b09bd05ae00680d7022a35f402d80d31aee099c0898d850d6a367c0468d950c1605ac00383bd009a033c37286cf1af606b42688d97083648ac151cdf505dd06c6003808d1b2a0ef42c3946f1af6367426a81ada8120f9208ac0d7001a099c35a8d9f01a635dc0898d85011a3654305816b009a383408a416b800e17ec02081b1144d045600680d704ce034c6bb81131b0a1ad46cf808d1b2a182c02680070dae1b8c33286e50bf635fc08a803f029605ac6c7835b166a0d046c8828527b24fa42788a9f043206b20d8c6011b0505ae00680d704ce034c6bb81131b0a1ad46cf808d1b2a182c00382571b0618040b5411581ae003413380d31aee044c6c286b51b3e02346ca860b019e001c2fd811504ae06b66c18601172905ae2fd8b94822b35fc6bd817f0cca1b943678d8f06b605ac01281151b2250946fa82ea82d706c46c881158682293a006c5ff04ce4abc06980070dae1b3c35a800d1ba636b4300811502d6371c0d682a306161d246db8739172d0a8e6e38dc30dae1b8c6d284f709a22dd20d6c0d3001a05ac6e381151b86001c13386b51ba617fc9578dad0c021b5c2fd86cf1b5e182c0d687431ac506b635a87331ba506ae39c8d6282d7034c00681151b86001c13386b51ba617fc9578dad0c0200f406785fb083606ac6d2816b1b5e182c514922b1e1e36dc17e8c508357106c0d5800701a6003408a8dc3077a099c35a8dd30bfe4abc6d68601007a016c06786d70bf6013c0a88081042636bc3058ceb035a4f44749883f1b9e008c2d283ec835b1fac9df41ab807a00342ff8267255e034c6d681150356013c22f8dc30d6a374c06786e50d9e12440d68daf04260c2c0408db7029629c46d041ad800e18041f5883b0fd24efa0d5c45f01a6370c00382670d6a374c30086d70dc636940d6841b091e371c27b84d11a5206ac55841ad81a6369400383bd04ce1ad46e9860100b6033c2fd81ad1b8e4d9c26883e91a5e280441d860b106636bc1e98a77042612fc787808102aa36820d6c0d31b4a001c300826700b2033c2fd816b1b5e0fac305883f14521fd491592cb1b6d05ae0288a7724563c3a0b3c05700b6059a08ac00704ce1ad4069800d1ba617fc9578dad0c02033c02980a3081e047c23a811501a6099c00680070d6a374c2ff92af1b5a1804207811f08ea373c2738dc70ba6371c003816b097e4e446d0416b8926341a08ac03d0dae1b8c6d284f524563c3c6db8a771b5e0bf458e400d801a023623b811e801b194c133800d0fba1b3ca33876f000e01349a586e30cc651bc2a581ad02c200f404691cd01e2044c35a85ff255e034c02b86d70bf613ec0b5845f05460e0c08a8dd51bde376c6ee8de90c02182c26a8d2e87070f34708411580ae016c00384c1032e04543df87c3107220d41c18d011a2615941ea4383800e0f2473583eb20a10a8e70c87b31be64d3478184d5253d05ae133808d019e0324152946c8253001c1e48e6b0c164142006c08d04ce0034752411f8bf617f4a23400d811a099c35a85ff255e033c36b865b08f211dc08f800d03621e245ed8ee8801b17fc13392af011a117c23c8477019e003408980070dae196c33286e50bf6388470f8e2f07d606fc0d8860b107e1e241ae8e2b166a1fd4011837f25d900362ff8267255e1ad4046800d08be11e423b811f0dca1b3c36b86e310b6044c02c80cf000e0f2432d86650bf605ac0d8878906ba008c062826d025241443008e6b07d6399c305883f166a1fd41be81e2825311dc23c804d007a02348e686d70dc62e042d0859716ea2e2c278812909162a7c151929883630a14062416b800e17ec6fc8489271e18049be8d48823f099c08980070bf63a447388eff1e2618043058b94801b099c046804d007a47342ff92af01e24e3c433811300ae016c0678007001a032422f847908ee047c7488e85077a13540b3c7e10245047e37186e5023e043c078826700ae033c0b3936f0242074417e941b043e3b0426a8eb682cf099c02d87cf0f9220c43ef8167030a05ac77f85cf036105ae00383bd07d20fac26a86b51e25059e0038e3727d638ba006c5ff04ce4abc046804d007a473407886e30dca047c087938f10ce044c02c826d050a059c3e8800d0fea388470f882d283d059e07882670226013402b80cf26de048426580a302ce0bfc17e8ed91d6639cc10f8155153e3b6a0b3c0f11cfe3a1417d8e731cf23a2410f941a801b0614133828504da0234058804d007a473407881130bfe4abc02d8059000e1f443e587c90fea1f5c41987df070620b473f8e7d068206c40b581670ab2155c00683d0905b17fc957803d00b2033c17f82fd1cce3acc0df821f0d6a05540ef80811dd2103c3058ed8870720b43fa89a30706399ca0f8e7e934739f4a0f8e6487070d041c1486784ce044c02b8059019e39bc74681bf079a032413682851dc20bfc417d4dd02410f3608f805700b6001c22f847908ee0f3477d8123077a1f863e7883107d1099e06d8bd710ce) (ReplayFast.packedGroup 6 0x37943bb93811e11004e00680571c3603ec030800f019e1b8c3728013003e0094087917b0112016c20e87a9001a003c03080571c3603ec00986e30dca043c067802522f61d8402a8e4101aa36a40448e3b003e016c0468e3d037e090402c8a3d25d61f9c958405b801a001c1e4926500b5023620e821723260c5a044c025271e395412e850c80b7003400786e30cc600949c785511caa016c2bd85691a01016e72a8761118501563718663004a4e3c2a88e551c36001c1e485ff255e1ad405892651c8e06444614013801a386c007803d019e001c1e485ff00b636a406a80891c824abc35a8e3b24ca015400980530146103c0d6922b1e1e28f458e40558bfe4abc00383c90d6a499470d803d0cb617f40288a77231600c49548b3314ba0d940b28e471702096c22d94728027001c0068e51077a397402a8059007638f497f81bf00261e6442087ef07d602ec0ef4057801e003400383c90bf617fc02b811900b601440298da901aa390495786b524ca4bfc5144057801a003c2ff80ff00ae36a406a8e41255e045202bc007001a003ca338e5501fe376426086e301e2033c967843d00c2015c36b8663011a51bc7288e590a9613ec96d84d50ad233da08ac00728ce39546ec84c107921f7435a8e4724ca068c5514061801e033c030942f2502003400383c90dca1b3ca338e55025203fc6ec84c1022a344c55481a31c8e097493284ed05dd04a600685fb0232016c0288053147236a497f80d50d6a3902030c00f001a001c1e486530bfe1b3c030805b1b52035472092af0d6a49945cc928128e611643b340a588ea047a030c00d1c36003c06780070792198c37186650dca194c012810f22f64e3c9408e550aa2029408a806124ca1ad42634115800e394c0d684bd014633f42688e50814b0034012938f1caa033c8bd9281000e09740ea8e472836064472984bd155101865658d4b0aba14bc6ac85e51cb1016e01e85ff0bfa0182007c11501b2059c13381ad0146003c7518dff01b23a9c268800d1c82033caaa80d901a236cc06780070792377c75c8a9d030e0294711897708be45a2007c267035a028c08a80d1001a033c00383c90bf61ad4094800f05ea29dc1d78df71b52394c72e8e3d25fe394417f84d11c9634bc1428f0523560b8469a8ab2801f04a408a80d1001a003c08983af1b51003e09486b504ce06b4051800d00ae016c02c800702d60ebc7298e3d25fe39441de84d107da502c41f800f279105ae094800d075e37da094c6b504ce06b4051800d019e3c3c53b81ab02521b5c367874905463912094cf0f14ee1b5c35a86cf0e9206b4051816b26ca17ec6298c59187a04a43e942a38bf6394c72e92ff0e7231620b5cdf51e1e1b5c35a86cf0e9206b40519365187a05ac0e841ab9e1e29dc35a81ad014628f41e68ad30dae1b3c3a485fb0706383c70c8489054606aa1c1c6d70d9e1d241e28382879b3c3c53b83a70f810f1600383c905fa3a1474a905109a21ce469841ad8dae1b8c0d684f687073aec17e8e8886831b9436782ee84cf059c067946504cd0a8e00383c90c02414473182fd1bf1099e20d811501b2034400680cf000e0f242fd8da91c82013404686b5022638f497f8267245601049328a2684cf39746fb86d70bf61b3c7228f0f0e8a0bf439a8c5882cf045406c80d1001a001c1e486630ca617ec0b382670be2028c2f585e51bee36a47208e511caa396435a811309aa110c97f845d194d099e36b86e30be217946d4808d09f5059e36b86e302ce13dc27a85af023d059e08a80d901a2003400380a3093a0a8c1338df70bd217bc0e881671c210a8e00385fb1ca6371c75385e90bde1ad408981d11e0e4ad42218ca684cf172406c80d1001a015c02d80070bf6099c6d48e411ca21ad408983bd09a24bfc1f68ca71a5e20e41e788610a1d099e2e480070dae196c33186e30bd217bc0e887810a96008c0b38f0d1b96001c8dd8267097e161c6f64267800e099c8dd84bd1c65059e22184bd192d04560068d81022a36540b381b18be206c2133c4cf000e03ec93e8b75079e2d020d8c0a3035b103c9b34167822a365405181151b2a059c6ce935b001a36048f6936682cf04546ca800d1b02033c36b86e30b22059ca3284f482cf1b5c37286dd0bf61b3c8f683c4822b35f400386d70dc60f841de81151af603cc0d6859109aa13ec0d88267054635dc23381668547135400383bd019e45a422f816684cf13542c88007077a1b5c37186e50d9e216c0b38b730b2a2dc20d8c5911af600346c080070dae196c33186e3036217b43c0854b1b32008c26091ba8363135400383c924de2d820d6cd9d001a36040d68d77022a015c06785e928de11e46bf81b1087a51946be8d7b01e60f8400383c90dae1b8c93784f725b60f642e241b18bd247b4a2c41ad9b3a04546bd8007077a35f40068d8100b60f24331865301aa36242f486b51b3e06c40d6845d1b32099c3008d83075e37d2133c00709820f4c6838c9d106e15cc3e392d283631b943678159054506b60068d81019e4f3a08acd7d001a36040a98115099613542688d9d1b2e179c4024115801a360406781ad1aee03546c481150d6a367c6bb803f07c2001c36b865b0cc61b8c2fd859108ce13ec2438cd313aa3354300862311de335c18f8984835b00346c08153000e0ef41f08d7d019e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19fc4c089951312252c32488e487cb1bd42d1923c862f06ac3c5899a80871e2c3c6848907021bd43b0846700860b0421f83e5093a27342bb86770a1a0c5a21fc22b0dea1d84031866f0976476499e92150aee231421f44bb807e010425d404380e2045400c82f503e21d8401e8043136e26b46a18063093a26c459a8681134a0f3c0ed894d1ee6029c47444898dea1d8408a897d12ea018c24e866f0d0225b44a485770a1a35e44b54467807e01040b1836922a510fe3b080630cfe10fc94988ea887f19fc340894e87b3350c513431782c600fc01e8041062e09341cc9153115a25321ccc37306d2253218bc03d0082257c0b5c373115904561ec891f02d604541cc831708860d7c21f4317862e05ac48f83990912158437a850f0ce227e44a7850d248a2692221c5610dea19dc8bf88988733110c23383991302263a1ccc2f50a650456038806f00da01cc08a816b123e0c5c4fc83990a6615842d085650a5e243a2b2c9f9120d14be18b891f02d61bd4286852f08ce49144d6925f135114ce0b589f90732110c48f86f5062e27144c789550aee143492289aa87b305ac3b083d908cd14be0b5878d062d077e157838d03bd110e23381631302264c92283370db61b9c221874508ce05ac3b0806f00da005c00a807100e61a6c15780630c5a19648b9817305264afc063448988ce058c19b89930db6110c3a384fd24be0afc4c0891f02d61bd418b8753112e263424e870b09562654a5389888887119c4c084890082119c19b803f05d20dcc0b583170ee2255c48f816b0dea0c5c33c84430a1a1e342bd88f2891305ac3b08489062d143e0b5876108ce018c33f89c8888705ac3b0891f08ce058c4c99245066e110c36d88e92526018c46087450cfe220c3108b8313490f6633f806282d724f40b5932908cd05ae233816b07b226e20b5c46702d6143c4c0899c82d710fc233816b0a5e0f64516452f86be0c5ca3e88251106208c160870d123e119c3a985f70dee3934255850f140e1c64031867f13a22e0c3108163141d143e1ec846682d705ac23383d912c110fe233803f008210fa0b5c16b127914361be83631769139e160933c898f19ec89c4489933a1e344c843d9807e01041ec4483808e172a23ec7170c5a1d0a233c31707de1e2c49b4383870627a2221d24513610fbeaa5893c87db1cdc39a912a87d7168492643e9808e45f21f2c3e50f161e3c51043e5971e1e3451f43d986ea10fa1ebcff51eca061c83043c58bbe1e0218bc31722de0f121ead3470a650f4e7fb94eb20c50f16039807100de01b44a34317862e0f140d582a287a33cbc7f881811fc10f360a29008878b0c5c48f8937122622cc0d4890e870726540d489b0862f250c8f18943062e0e5c11b86a500de01b4038807324321e1c8b9838305310e66338867912b10e0e0368017002a4a6c2dc80c6862f1a9494442a3934227dc52181a913790a3633c8a8083631bdc8a2416787ee13ea08ac115010216441cc93e127c606c44a3828d02ce24842cd84931251059e48f8167229244cc8a689330aaa0a8c49e8d4d0916245c0b9867707260d7c3b288c11106260449b9191125d0a8e8a489f502e50a3648d891f054624f42d28921096216442ce89290b020a342a542a382ce167449485a512424c5448b875d0aee19dc15192a907260d3c1af87651182220c0b18981249224dc497919112650a8e2d289210b2205cc2588553051b198c133c72702c60b1c25b41df86620ee20dfc78b13e106c62c88399022a020449289470b2e168c4948493123506ae163832906a505ae1bb822d0d0a4e720b3c6f1130224da08ac591073204544a3411980a20134335865f0531045608a81190253248c2d2891c8233014c02785910e4e13ec258891d0b46249a08ac053009a16448ae8435124e165c249892a8193032433f8049207204640648e7b206204547a3880b081e1acc35792c92076415482782450c02256a08cc681019104560228fab27da19fc064c0451f56038c06440f181320332064c0451f56012481c880b1c2e385407880c909062892087c07f07de07ca064c0c90052009c04b80990c2e536c1fb40f1808a3eac02490391016385c70a8287051a11f406340bb806a01149bc40b182c64f7a02bc0130b4e1e3456a401399b62a82007c057001a004c6fb800f0162116495392810b1d02c60098e1100ae022632986cf0111015e00680131bee015c32986cf26fd01862a5881e80af00340098df70cc61b8c2f485ef093a152c40f8e108027003c33186e30ca61b3c009805700c206c42f4937f0bde17c42a581d101621ad424e93ed103e0162058c0070d9e1b8c36b874709ee4d9467d8d31079e127465440898ece50e2030c00f00c251cc22c8c9901120164067917b0cb6116c046c6530d9e1d9c02d4089801e0184067917b004a015c00985ff255e4bbc1a0406180260dcc02b80cf0dca1b3caaa82ec80b70f5ca138cfe80af015c0098159001e00f406786650ca6016c03082e1023a0b74131801f004a087c24f80b280c31b5c009800f00ae016c2f486e30be206c40e884f7007a17a42f881590cca194c1d783ab074a098c02a821b13c21e5202dc0cf2859015e007947308b202a4007947308b232640098057075e50e402ccea901aa372a02bc00f093a51ca02ac6d70cb61e0401180070792) (ReplayFast.packedGroup 6 0x7846a24015802a0c1a41cc01514dd03f600a80fc906f005454f4835802a33c2419c01517f520c600a8878905b00545dd480f802a217a405c0152359201600a92cc8867005421947f7802a22ea3fac01529911fc600a948c846b005411a43f1802a0fc224fc015093d1fbe00a94888f2b00543ca47eb802a516a3f3c01524551f8600a93348faf00548b147cb802a4cca237c01508dd1f1e00a934c8f87005499547c1802a4982259c01509650ab600a82ac8f7f005490444b5802a12d23dac0151ba10ace00a82b28f67005445347a9802a274a3ccc0150f691e2600a8dcc8ecf005491242d3802a0b4a3aac015142500c600a803081030054040474f827a2192327c6910c9d1cbe0ed872e8e931bcc773473b8eb6547a397c625239e3202383c0150836485a378c13b02411a160b2916a8a631d44298459582c6165221fc43f260906ae0ad81aa8a1b19e428645398e1614e2341d2731869193e38588a48c8b155c60c444181361102320c3a92221157e33c855e83c315740f0463f8ee21d3a1e1c65f0785185e2b68f788c071bdc94743d981ea0f62135c0e304d510de0bf8be8807b10dc01e41fd83fa507a2f6c71f13b9072e39081ca8bcf16e432245d382c648722e7c16323f10bae0b182ea85e3058c17842ed82c60bb2064c04701910aae1c682ab03ce0a3a2e5c2b706d6521a2cac2c71aa5161ea2e91868ae7058ca8545658eba440a002c13d0009143e01d91ae8443005420f822113a5141e105934089130964a364315862a2e3a242c0152a1a38fa233c4c101e604dc96d4441802a08eca29443fa2ee18b42128e7a87df121423f866c87b306249d442ef82c60bba182c4e5246d053e0a78bcd171e13fc5bc414f96ca2d842828b6a8213053c0848305025a04c4277926a873319fc18b8d430bf6022c623849b1096463499b43838c622ff21a9c01522c90a8e23980cb018e129c04b869b28a9092e22f874f2a2216545c441cd802a21ca0d5d1ed0a5105ae0a08320824716945b84115828a17540da40c3806e00d479240b182ae02c2039c20105fa0c949fb812680e309d413990e680df3f247e182711f9901b609e813b2209010e5c98b1b06fa2cc2020c163059a0bc201fc13d024500f611c80c3013d00ce11b829080370054077916324561d1200cc015009e25a200bc2fb2719005602184670356005c00a89bd0582268200ac017057e0d4c0b1951907520e740388115003206ac0f8801500da119c01e804100e6486431d801b058225ac4db8399166a188c0ed8641218a091486b401b83560fbc44b806d002a06ac4cd8017057e0d4c0b19519073a48644cb8623022a259c3468467130e08ac1b9894b11ca236c03980710c760c7c1d583a906be1b041f786f30ce217dc01e80330eca404446088bf11061fdc440869728a206cc301948f0e7626344c48407088207343c8850704964d047b540178356243c00d806f03560fbc03686f30ce2010c08a80171306361c115933d06ca240a00bc01b00de0fbc03686f30ce2045400b836304524cf41bd890a802f006c03783ef00da1bcc3388115007a010400b87651172456c506816b1291005e037801707de0d7c1b288df02c6546436d803d008212241d187830ca21984134401b87de1d8c00a83ef003615943c8856d13e1006e0d583ef003612744c4857d11c9006e0378017063e00540218115007e290c4be801b06f618fc51a403f80de06ac00a8467008606a421f803f00360a8a01fc06f03521c1c00b831f00da0dec90889ec802f06ac00a83ef00da1bcc33884670086045401f804105d20d7c00b89bd12d6261c4db83830eca23049079483166a006c3c889ac8707119c47483ef0af6269a00bc3530db6010401f82e906e60d7c0d5801507de01b4379867108ce010c2878017267a0a8c44b838313e223b43c8856913ca45d44f14383802a0fbc2bd81a911f9005e1a986db022a010c1bc80171376260a00bc1ab06f20d4c36d89bb1b0d00560378043022a00fc0208337002e0ba4470898306e6143c00a401780e2045400c898103e2058c19b89930db61d146a18041007e0cdc174835f00de2604310801711f22394031c9b514d2283200bc041007e0cdc174835f13260afc037822b13020fbc03686f30ce2010c00a8d87118e4cf200ad54b00c619fc32b8041007e0cdc174835f13261b9c15f806f07de01b4379867108ce005c00a8d4128f60de42c88173267a44b42aa857d0aa22712037c467122501b623389b1007a01040b5858707de0e0c4ac81ab06c6265450682c106f62094411920f101e01b42b98a2a80db06ac4ca804300e201bc036807324620fbc3c88c871432006c513438392b20f640d5838280374c3c00d438388ce0e0a1ecc0431462194438a878306f20fbc1b1858702c60cdc4c98745057e18848ec8825241e01c408a8019130207c42c38995136a0f622c3c11512f115ceaa5806289130dcc721401b822a006400d807310f612248d94383870628aa2b2ccbd143d14ce0c9817f1e9914be11587f08a1f04541158229129112ee3aa864e891347842d883f48087010c1f741bf82c6454a021c1bf0cee010c3b0878b13e227a44c0806308ce1bcc4c58681134e23b44a8857d0a1910fe08a8970862f1a5439741bf808606fc021876100c619fc4e0404380860c5c3b080630d02)) (q (ReplayFast.packedGroup 6 0x3cda4abd4af032e066c7974955834632b47b349519ec232b47f8494f8eb6042caa3494d832e066c79d494b8326065c790494983423d724a1c1a11ed524f61149382926f1a948d34933a07a43dc17f90d884bf097ca1042658cae0992497c04b009201147e04929806e00ec01a8f32924b00dc01c80351e4d245e48b8207041e434a490c2fb05fe437248fc2fb05fe425a48dc20504164242121c24315d9245e86482092215243e023890e922701441098080921f01147d348f3841e23ca1e6c8c3079903464878fb901a23d72363c71b0d8d243e06b80d31e35242e20f8528920f22043bc48978276225a481c2391bfa0a4a47ec1c722ee0bc247cc0d501b23c5a3a7c0470e9d23ce205939891df09c413a8f9e881b0ebc17592af04b2009c206434b86660d2a476c75b0eba1702475cf65031a4182474c8e521da081486448e5840e082c86347e98cda15240be47c9850604de10981f08243081c17d93c5102a205c3e487e9274e048200bc13705f6005c190d3f70641238653080a715dd22be1e88199115d237e0c4818d1e490f4650a83d0801309cc0044073827601ca46dcfbf1f8a091478f48d9895e468c29a47998b664f9a364c6c9094612943cc835305760ee2468c1630bf61c9498348c782b203b40e64837809a20da08bc13b01e6045a461c143028e05247f748bb81be4f042408a22915b056c29148a789562162452c02b004a08fa29cc1650a7121662bc81b090330f9c40c8859236122667f1905f03263d4a0e3c1c703e9225e0a081451f9d22166458b3a910706140bf901691031c34384870b187521ee0c381811fe521e62e085bf0d465212432ca5b17fe2cc22c9c59310ca2e4a439c8731f323ce40c58f5890e721cc84581a11fd121ce0c3818f202d21b602882170101141e0a285068c7f172431f4867892a123c0404865aa5e2dfa430c5a10b462a5242bc12316a9180e19b91eb05d202c44004601879e21bc436884710a2532c0cf8602849309243008aec8edb0d843b6459390ae2e242c98b7c90af166c2cb8b7081bb196432880dc90630df4586482f86fe0dec59248278b3a49ea409c2051df91e5e412879690234d442ce859b16a502f60b280bc8fff00a4017823e8c7f18fc2cb8b548f9b100477e47cb894220ca3dcc41b01011dce347877919021b043868c3a83bb0774a1f426f814e19ec137476d845219ec25d444797060f3c0538447110918ae30084090c550a2614484730cd911be25885a908de154a3a6d3910e2f4aec73d85588dd70b2c0eb46cd8be206ec0dc84a30f951b2625284a306a64b1c3a546c782c60cac3a24647841619721a3c22b06fe0d1a321c4391061184617b816300f6086c9ef82ec8ab30b1c19582ee8a23075c199956486071a34a8b41ed86061354308410f843a088c17740cb829a07b4040810f019511ae00582eb059607c2129c0e904a60244a0e4413806a03648fe43d5808e00442019178860304f428888d9007d02f61808597238d002e16382ea801307fc3e687b9017a0024005882e877f0dfc94a434b87660d1610c82ea86031e3442b83d50d8e0d143b687710b2e0c0458586951a8618b418b85c90a5a339c157899f087e06cc1df834b268a0e246348c8d0ab21d3423a85c28697103c23b9456868b0c0436383d510ae165c46886c10d221de4386870b068a316c59a88ab288239ec36643458b2e1dc418b862d1a860d141a58c7d19b230fc67e9441070e12342ab8e7b224243341df8d330c02446a1a5c5c90a5a368c6188c7119960e1c2ab8a8c868b350c3a98867085209b460e9305186e172c7d68c5518fe2eba180c6c707aa165c46886c10ffe1d4c1a283010d2208ac3bc86bf0e1a1c2c62d8c3f19ba368c337841318610c061a586950d8e18b41a283d511a2165c18087790e1a2f9c62a82af186e06cc3228c2686031a3c32186c70696350c0ec862d0e2e0d141ea88130ea61dcc235886117ce12bc16083010d920c7c375874488d71dcc3638d4303d21a3c32383450d2a10fc316831707aa215c2cb82af03660efc2358c3118aa309c23a85590e9911ae18b840f1a86076434a871729be204c41382c1060246dc18f835f28860eec0ad80ed01010d2e1a283d50b2e2344360882718b61c343bc864706962b421a2c6c707aa165c46886c1068a10a4347886510ce30241c68d171aca3eb4408886f17b22134235486782c64c6a432c8d1068a530435f868f08521b1c3ff875304561db466e866f0f5d0d161a286c707aa165c46886c10ffe33bc34a862d1a86339c0ec8bf1219646fc14d81b319da32543228cca868b0f54468859710ca0d1434887790e162dea1a2c6c707aa165c1a28ce7091a2fb4602864517e90d1636383d50b2e23443608c0906620abc1c6848d076632ec1af8559068a2b42432c6c707aa165c46886c11b462e7a3b6c3d50b2e23443608b9e8d8f1e3c1ea878d17450d2e160816506950f5633e88570ed90d160b288d1104e0d1436383d490c32fc46d18bf890af1724296858910ae554a42fc6912571215e2e4852d06ea1622360c68910ad0f561ea83470d82275a318c21129b107ae0f586312a2910b621683c690931c5499844479092111a420c08f02e520fe38a91749077472c3b243118ce20c443a4472f87021cba303c71929990c464b7803900761bcc30343078622) (ReplayFast.packedGroup 6 0x9bc38c808b01620d7c0108373017a01c438c8163066e1d14316954b0b1e34346518bc318f22aa468b8d131b1608a433a85970d1212ec4138d03229a332a05ec0210a321c641b98163066e1d14316862104de146c1af80bd0f1a2a2425b834f092e1bd43a981b1176e324c33c850d07ca308c1338cae83631bd433b91db0eca2bb46728d57118208a4a6940bd8e32058c19b87450c42022c058954b09fa02f45628cb517a632246ac82291392165c3cb8858817b1c640b183370e8a1884aa5858f011602c427e8617044a06c42cb83c1229a02f42238cb0817b12b405e43c18e32058c19b87450c5a1884aa583c1057d165eaa5837906fa1c5c59143c19b160f045768ced045216f21e0c3c10b2d0afeaa58b4c8363185c5478acb057e06c48a684ad1581111e5e784471a9516f633d88268b2f111c5de44b78c7218844198a1b23b6271a1a7cc6523b6321215fca8f15960f0454c422598d2165c646914d078231c2010c02116ca0d3c3c6826e80e31e345b24021891a09bc28d87190a320d7c1a786f502c60cdc1b987450c72186c2bd80210d36128441b883310da0a3c149891506f20e34112878d057e01c2010c34f0c3615ec38c8163066e1d141b9808b0162146c28c8020857f0afc16084b7175a30b44188c4280e30a34482933c804318e433f808b09421aa441b883310da48b49f08021047e19b4655845102fa528c4d083d30b7a0e84038461b8e32058c19b8745069e09bc28d861b0f9520be16095608c371e3447a434f8e32552c0b183370e8a128428d8941106509be1b4954b1a3e1c6404580b10a360d7c6598163066e0dcc3a288a313a6163c1a78bc51a1e329468a87491182211c13791ff1a0a4534666434f8e32058c19b87450c5a18e4310837301160d7c4ce89d50c3627341a781c7071a1c5a1a7c6af0d3653ec4819469069e0f4a30dc82f04ce1c5c64583790c35275663591db191d274e28d871902c60cdc3a286390a3212844a3482f8dea20bc5798b2505820a3230dc6f50c364504482c67115d9228e5558905114620cc2508a9093a3009c60b49cd97de476c603499d996e476c6ad48a38c42476c56645979906165c60d8c82906319e41f2461b8ada228a0b3c61b02cd0d3e438810b02ea05cc1a784b68b3b2c4c2ce8b248c7f12c48a844c794c22994527824d1499092e12595110c7e2d7a1e6c579098d04fe09f83cc8b470dec41841238b46048a0b5c20702d50396072899c8c0f145430349c98af255324e2c41b003508d63ae8234869b0d341dc4255830a06046cc40918122095239ec2d90e79270610e81c8937b404c84281871f2526e6365950e936f2e3c3418d0a932b3c5c0d08f9c93170bec17c903692f309cc7b8491ba9ae36e42a7425584aa45ea47cc995169a15e45b6456391f2158c2bd85691989068e85790c103463fe2430c91b211e081c84f45a592f2218454b85a5155925e655c8ac30b3e2a6a328cd3d0ca2168c2d08cd68ca3337c2d28d228523194432c8290833b25e44c59065033a422a4c5c183032243024bcd0af20fa061488b496f936e25bc4bc8ff703063f9a4bcc97903223f624b7c9b7131606544b749b7936e3fc44bc900c936f262c856817f20f526c60a281392081220e4d8888320ca062c7fc48839106065c7f449b1a116405c0bf90c0935b26b40c1819d1c6926b676881851c5126ae4208950935351b44a849a7827e402a458c7c71cb90f4e1e988b1134e3d240d08fd8934f063c0c58f24934b0d944d1c36115e126867d28f21030e3eda4ced37525dd266e07f929c932f2b845888af916922c9c5a683630a5d253619b83ba92871024283456391f2332c2b18ce091f32a4c54c8561152d1e1e4a690c312863fea144c28914491e163c287870db64a1a068c8f901a126562be857b167d25ae4b5818102fe3cb24c9c77b0dd1043608683b8932314fc906498f876a1f741dc498daa362d924c5c1a312f2062c82e498994c2295452681a9149d24de90c88b3126d1eee3dd8a9c930f07140f84687885e48ca12ac68704aa19b2299c53319f1261620f87448a631bd429847b58d9e1b9437187b486db39041b68ea8916322c41e9818503363c8a47cc0db11f1260e0c3818b03123e224b6c33705d522364b6857d111a25b2142c2851d7d257e4b0895f2159260603580670a5125f6294815d077125c652c8a5514a2110c531425b84b64742457d54b0b1d0f4e45783d292b318d4040406f92b201bc4b890f292f3065c0ce81851fc125de7cd818d2231259ea458cf4801304ec004496192c2259c7c4818120f506960c881a51e9125860c1819d12c125b65a685691685071e8bb81c705dd25364a6901903263e6a4a4c94912ee066c0cb8f2a8a6725b429981811e55252e4a58fa492ef3df40c9900492eb194c331845c8dd70bb437582e892e309e486a43078a7e162a0f0c1e1060e15f42b48cae92df062483148df8fd60bb2004c2fd00110b2e16582ee915f22c47f381811e6d0f4645783d111be540c7ec496d8a663f724b5cf4f03263f7a4b4cd351b02375c6bd817f1afd259e0cd81851ea125860cc8f5692bf3d9c0c6906292b7395472381911c352566038806e9293428c4a48fec8f5705143d542698ca6199413449578cae48fa4aac07722d125464ab895112aa3c940d28ff692af255c0cc8195033a))) (q (q (ReplayFast.packedGroup 6 0x19ec17e8a78852f445c0d18a5a83a7074ca9a829683a708c44cd8c12836b074c2e5419d8136010c05e819d036a016a1c3cb910ad22dfa0dac17102de522c21780311a3e1bf40e981b5061a01f403a83db22f64ef20dac2c9229e4ff20cec0bd1319034e1188c128183067452d409b817a4ffc19b92852986253204ac8111725010eaa180bd0f82010c04a809b104e030464c895f0b8229f45578ac7158a17440098aa113be218453c40c1904e42b488a814720f63f2c06981b50fbe372495b845f0b89026e16985c0812b010c41c85c080871f0405e809b008617142408095070e1494060438787260e1ca3583b6812b21c404a864f104e2abc3cb9114852f0a5c922850506ce2f2c5e38bd5175a10ec5d44297958e2abc55d8a79248a10ec539404381361f0405e8043018228ec2928387076903062e2809b0f8202f45c88a5b16e62bac1b39115208e134423a91128087171422f864f052e010c4139115215a3f2c887814701a606d41cd87df04da0302413c82711ca0d9c1b28bb091cb2f4c1b08c888c9f04149ec89ab14b50a5e17a85c508be239414b45059a8a34ac6b08c4d180210ee1c0864e8137026c2e2843b0a0a170221dc0bd087620c45c748e59722296c1b28b30813717042e2832901350a5e88a90ad028e0a5a04dd441058e0bb407f817301361cf214bd0ad208e3f2c069829703692356601878b1801228e7b0818f20b920e641c85c490c31b6436892688f8302f43e085c4904f2b14a1e8a668f8312344c64509891a1712282c2310e7a171205ec0bd0b9913fe282850909fe2ad2282c505154d02f605e85c08a0b141454e425f84be1cfe074873f28e5036e06d90a11f76429c815800921351cfe8f9831a88b7116c8bd41a38346065480b4627949629941c08a4c812b1a9c04a862712a11cb607492ce8e53058c9834297852e1f7a30ecf811e860bf47ba44b9a1f2438417e904481b712e406d80d31f8d12e685080d51f750bde5b0872d16f109960a488f2817b0bdc2e680bd05a61f042e2946f09721a6441884750c2252641328951295654d42e78573142e1874394426584ca1712308c237071250da132d5431062099225cc681056e47a42e2873e817b02f417bc48d104d02f62e680bd0b8908d640086db229d02f6430875d086a1a64248849729de20e44188551286602dc23c84b905ee0abc11a803d1146196401883bb017a464c4b784c685ef1b6437384970922184417b8081066a0ed41769551073521862e688610b89105620a840f078d228e1c6832d076921864188497259e1a643ae8861295603fc1dd86b32a8d2186aa1895104c9216633c890490731a6421a86810f1120c6248849706a615c650b874a865f15b42b88b3e865b0cbc1968080904f17142e6473f8eba152c32f873f25ad13f627e8ba28f9b177478347cb858e0cac938871b2a9d17462a8854d086a17122e6c5cd0ba11e5e88984d1208d1a0e114927a80db26c4036902c8c57128424d80808bab01f4a5b45d18d0617442ea90ba84130824315473f84a6255a30bc617155215c4541461b81fe551a2e6c5cd0c3515ae5a6856b16d91cf63ae91f08d0744a42ee90c08cf743040cc819d285e3e6230dc5d70bb642f22decba516762c940d48b6e8b2f14cc430820b12d5161657e8af503522bda27ecb39049a2c8a272c95d285e220a264ce570302366a25bc953097609e425b44bb92963ef225bcf772002064c84e4447a01e42040c38f8c85470a8c7fc8f69030e419221dc68317250ac6158843b04e209d478c443b92f23c72158c2b1030e10ec13882751f5d10ee7d8827320d10ac64778fff04e63e82151c2a31fd2060479c42a3832605fc7ac426584ca1e443c78ad884cb2b543c68ad6844b038c15141e5880a102489141b18d364acc35b410d8d32121a067c0cf214603647b340cf81b6035c7be40bd83ca0a4a039c7910991008600f801d02ea25a446e401baa9601cc49585190042198c371851b0e3206c405e8225229a152c24284e50ece196c329801b1a5a1d0497e82951d8e0434158839a817b016c0d885190042146c38c801b000e00ec2fd85fd0d9e0f043b382950e8a3af441c8ea91d1a312c05e807911ca033c9a980491caa0fdc7378d99028a3bec12287cc8363163c01085190a361c6400dc6cf0036196c32986b709424bf2039c3690e32008436783c10e8a18e414a865b0cc61994372851b0a3201cc112802304ca20dc149946907720e6c9d683191072139425081b080e700841e082950e56132c21d947b09ca162402d8e8d1d7a01cc708443b8e32008436783c10e8a18e414a865b0cca1b9428d85190046162402d878d04ca369c7869469106e13941dc829311a90f063a09202869f0bbc03c8744844b16dca3d4021844a008428d851912561d9a1a1c78d128d09be8ec834304522b6a112c2250e3226ec1cf8020844b552c010851b0a320894132c7670f1a2502112c0210a36146415e82bb128d06c6258858f0a9505f621d938f04c902f624b883280431c6428c835f2a9600843ad85bb017a1a5c74989bb2a0e16441d080b1241a16149a983d312e102f6010875b2a96146c38c85190d2e3a4c4dd93310cfe06cca8384dd07421cfc31c873d094205f441993e106e616248bd83d311b900861b48020810b09d404240718af64a4c3a48aec8043) (ReplayFast.packedGroup 6 0x284e3af831b04621cfa505c6970e7d18fe2e1863f0b8927d63af91070e5a08c418d43ef87de0bec17c8f3d2036060481243ef93ea0bf47b89099030241a20a7d291029d03c633683ef01e1281e17c89fb96422c6c3c88b2293f33a6449649f78b82479c2e249f5a0523d040c0901c923f247c81349f18f1a2c8a3bac77520e511c634c84710cd9271e39b89c693db31242e149d5a70e3604723819f1bb1027604e854902e905ee9aa817a932b10ac2e1494b8d5a1acc2c3492da7fe24b43c789d489772e3c4c687390fbd10ce25d894b132908ce013801d004a08cc21949e982ca2cda4f2c9b70b7a1e3427e49e396162c343c58b08926718ac396429d81a224944a488270fbe12ec2ee804504ea42547fb8ce3216a08140a18407053904be0a6812e8cfb32ac2c7450392d642ea061c0d112d214cc1a3866d041604fc1eb8737171e177406188a9008a140c1398839042e261a281d1990a062fda1bbd223074224dc4e8921903f21a5c1bb94391265159620084071df10dde33e8377015215924efc06728d127769ed946493af148402149d58f222e9a49dc57509f9070607487b11c7e0702496cba30f1a2e92451c8a301b50c46496831112751a7e2fd875d086a1a7a420c0ff108125e64bc8b3693a703acaaa4887910e429a430c86111d723ac0cc81831ea9273624689c98b7e51442e148e1874e0e7c1e841a791c22d2c5908b37034e2e124e3c73520ea3e5c0c090be9357114433649a78d2e1a642e148e191c22d2a4ced00320de061c7bd418582ee2e3c4328737030a421a4c5c1ad029e394c71881811b2d25f60c287370bae2e3a0c2c1851eaa066c8304185830a063c7b2497982ca2e12059c497091a02ca098c05b090104be09781310056041c98b4961a8721624499c06f02e115760b885bd07020dfc5874387870e15742ba8b86921f35743c58d5e91ab243c46a8b8e841b1ccc10648c392c224cc82182fd21bd0f5e46183d692e3318c6308791189d07c686690f3048a3e3206ac0d503e1243e4b8890f181925c63c787911821243e3c68c0e81ab0e0c0fc403fa146243c81690bb216a3ef483180fb007e101c06a917892d706047ca496192660bec17c9032807300ec01c90ce92bf019c25949219242262c8204959a02e067c7cc4085841602124abc957028a269a4abd0a902823fda4a5c19b032e3c52004c00920ed241687d9077031a3e0a479d02d1e8a060481048bd896213cc27a8723117923be7e98ffd05fe401a147c28f24263262451d06f03023dea44cc75f29e106d633181b49073226467441a19f1220e483d4009a0423edc838800920d9062e8b681a1031e062c79641a19e9e06847ef41a592be25840d288a291cb3ef484e902d2152002485148d98e7253da1f8c3f103f1230e4618f3503023f92461c19302fe3d5244cc8991e5206047ed4899832605fc7a5413f827e230c44c48d7a0d606047ba4861a156218483c467b8cf631ca44cd0a7028205147fa420d841a53da44ac51b0a320202319c63312b1221e30e818120fe41ac17f901e90f74e84723486183023e1a16bc2d706b5068e0d191169073061c8064831830e4052413c5d70bb63d940d08ff48fbf405485d81931f291f6e3b383b28f831f043ed819b030a3d323edd07103023df23e0d0592146063c7ae476fa9421dbc0cd81851e9d1dbe3b7905a8f2f1e5c80590a903263e0a3cbc7db032e066c796476f831e3d7a151c2a307251db6246947284f30f9c13c474d9e7e3e1237ec6b50e951bc6213876d06c214da368ccdf035230aa362cbb9049a2eaa361c165084e159ca0885378d7214da08ac7df02291afe16382ee85471ddc15146358bd64f944a9462582c618920f4c1e90c6a467a312c3530e8d16561b982b3129911b637a86ed18ed09e6312827908d914de36186bf0d8a165429b43cd91ae0f3233dccf3199a06a4619432f86fe0cba327c0810ece0e0a325c3650afa141230bc5690a6a076c44a456b86624bec2b5874c8ba312bc382859f07ce0ad446c886f241e1ccc4df45958eae192a2c2c2af0c4a26fc0ec86210522267a2b5c3730b290d1e4b583468acb51748ee4505889a46a227fc41b12f907760ee84e4890b1c4c1608e4c8903221c72a443ba716391a21bc15729890cbe1978c80883339646f781931b390f6e24693888727226443d8f6302fe3cc21a3cfef1ebe061c82d432fa28e0d1a14bc42f2779002606a800884d7058c17686db0e89074e36886d90e8907062a881b58eba195c32f842f2939067615b94b88267058c394813282e31614584416982d22f843c88bde82d31e3c3c68bdc81ef070ca5840f5883221b2060c2c705d902f6197856a813709ac0149412812703d40b4843680eb0bec378404380861b3c329876f00ea016c2c985c11e1901d602186cf0ca61dbc32d86630cca38fc24285650b8a024c246898d00ea209c76740938086199433186530cb6159471f85c5000e0f2404d8093220e25d2049ce3f0dca1b3c37186530ede17fc04980c1106202f2060c95129560c3407b82ea817b185c27f8f068137123471f80758cca1cb46094043aa8601d42c980bd008601d404a84350a960c5436c880080eb010c05e80c10136010c05e8161033a445c14b81d3052e03fc88b817129164f6401895350dfa52ac1869053036a0704884807521d6)) (q (ReplayFast.packedGroup 6 0x152400f82cd0082237c10d89d704ce16d460589b711fa093412c814f0ed60b0a12cc259135109361cd9481052e51ca0a7c28f0499002e8cb800b06261c94a89412f80e6058c74c8275056604bc0399451034a14840a742d98c16280a159c07302c627e213fc27f0f221e34522427f948e1e3c520412f825e09d403994ab076909d613a812f00e6058c74c827f0eb61df408082b3034a4f0c0a7c14f10c10ace0b1875b0efa04044a5427f84ea04bc03981631d320acc0d2827f05760adc0eb81c31432162213fc07304ea0e8c157827f05d60b241cd42b381fe21c44a542b186c20d9c59c427580e604bc13a81a502c63a642c784a109360eec0aa833327c6047213fc329001509360378af515ee2c341268b0884eb04bc03994ab077504be03981631d320f44a03895080e701cc09786ef075a196c372865307560bbc03c86b684ab052c07e804f0cc60aa4159849b27d20c1c64d41e182f61f7409841cf8cb6194c91086b6839701ac034885483370954719819b1afd04be03986d7025e26ec4c941c780ce04720d8c65b0ca61adc91083b8825f01cc37286530cb60e7c35b8d3f021e107403d812f272214ac0d6412f80e61b94329865b073e1adc69f810f00f601dc20e837312164f6409785bf094e116c186898a825f04bc0398295073a1b94329865b073e1adc69f810f27b24b0c1b983750b7211e4246920d03c2162ca39827e825f01cc37286530cb60e7c35b8d3f021e4f642e280730cb60e7c332829508f20a4c1ce836925860e6a039c073025e1d743ad86df0daa23b42e180ed0f2611d4a3284f683572f7c0538cc0825f04bc03983a128a2264a097c073025e47b450d41a7a68a06c2097c0730742264c90c83ab075a0da41ba8373244624dc0d3812f0dde06aa097c12f0e424a920d5c1cf244648640e581c7039616fc9118937035647b434b89bb0db203b439f84a722a2053c4ce82b102e1073e9118937243216e444881c712c1069e039899306d237c40e78177039615241d68376830b00ac08e413f89ee257c9ef410b82c6138c27084dd0a5610b403387ea81e31a5c33f847923ee03c2061c4ef09d6173a039c07306ea042a039c16300e60b641ba81850a761ba40d380c3027e1cec3bd868728a904fe0c28375034e030c1b4813f0cfe0a744fb418586e60dd4061807305b6069c13a82dd030a0ee450583dc84eb10ac31f4185834e01cc16c80c306d20dd40c281630a761ba43be813f0cfe27dc8ea8274830b0e7c0d382db00e60b9c16c82dd01860da41b98163085613fc0c28a0b0c7d06163b7897d0f82082c215867f272218fc036877f072232ac336913d0b7e061422784cb007212ec01f41a785b60dd41b981a70eba162c0f08e571c6a0604a398d9a834f0dd4061807305ba0b6c0d3839f04b60f7429e858a87df1aac8dc43dda72224b490c81cb13b6186a0d3c2db00e60b6416e80c306d20dd41b9835f02c60ee4496877d071e02c4374853b0866069c32b847107dd069e0f0947325ce1dbc1ee83ed034d10ce29d81630b72151421944ff82ae106c2718528897717744b590868867154436c83ef8baa4f7a1eec9c7171d0b6e03980ff06d20b6416e80c302c605dc438809d0a8e1ba44c9877d077221c499b42d589fa2e9a039c9930eb601cc1b98a0a853b099c4f24297a20e18fa13ac2670735042e3ad892c80e7042c03980c306ea264c34b867d139a162a09fc9950b15042e039837502161d6c3ae89ec82170da40398df101860dd4496877f021645542c5867f1355042e03980c306ea042ca84858a82170dd40618073125a1dfc33e407380e60f4c1b489d101860dd41b9813f05b60ea416a946f12920f4c0bb8953005a058c2c8921f086624b413a945102162c0c27f83dd053904fe1dc892d13761b6ca5882ee80e70f4c1b480c306ea0e741cf8797027e51bc039413f912e44d409f407381a2252410583d302ee0a5c2db8267073609b414f880723f60c9c9ff878f00e50a5e219804501a20f4c4388177005a0a5c1ee8a150d2e27da1eec67f07b90a5e1e9817710e2058c14b89290a4224b43be877f0fd20fbc357878687df12ec13288270fbd036e06d861d1146235c0c082731f690c264b8878d0f1e317a161c93b1a3d030e1b980c30cc219a439f40c38cd20da41ba81631326030c16e82d92722072c16182cb06120a6c425921929fe27ec1f78775110e247c2ee8b31171a3dfc1578b028c371dbc1f789fa8613030c16182dd07710b2e33086690cb2186a161c9930cd2030c9c881cb05b20b74330865906d20dd40b1877d073e0e444a780b10dd214ec3b7897d01aa09fc04b830884ff23cc3b789fb11ca002417e81f383023dda061c9930cc20da41ba837304fe37c4061839305860ea41a387830db21c840f98a0710710b0e4c980c31a76486492e83b881870da41b98375132609fc1c7839d073e0e440618097038b0b0c165823e818737c433586610cd2196469d8a1f038a030a50fcdf10a4207168aa858881ab19640e280d484ff1984334865902c60f4ca2e89d1129e08fc3be87210e3a0abca3781b083e719a4109884b04fe071446881f2943711e4112499386ea24b2418cf951062421a085c75b132605dc085877b142914ee29d858893271d6c0bb95470a8e264a50cc75d0a7b14f499b4a158eba4612098ce3f0261) (ReplayFast.packedGroup 6 0x52c35a8015000e00ec2fd800f035a3c3c0518a77022607443338d3729ce4ad202ac2750d6a17842f585ef0b9217fc0988493023e51240a3811300aa0aec15b82af03ae1f8c146946713aa0964057428d8262196c36b8781002a1b8c37286cf10b602d412c8e531cb23974131c7330ca1015613a86b50926047c08985eb028e178424e85ef0b92096c12b81310cb61b5c3c08023002a001c1e4839f07520abc02a93650fc6098c688825924c909d6aa5801504ea194c32d86b70946215403d85e1093a198c371858d04ff0c342a94275802a196c372865309461adc087885484c710643bb8a108307060c176425f8f16008a12cc00700760936006865c845f095c37283a905dd00563e280150be208ba121c363051908be4ef801528c6434400a80ed045e106c1a9422f802a056407681cd1b7906567548e8d04e6372a073c195000d01e603c820f040639e203ccec504023a5200ccc132435005607386d70d9e1c0c073821f0f8a057418f829b00f2006436b865b0cca1b942fd86cf01de106c00a89c5106e0cc41d183550532245447393591efe23ea102c65b03390786332865304c6001c1e48ecf1d523c447378e870485071e003803b1caa1eac75e40e78ca6196c35b807928c21f1203cc0790dae1b3c35a922e80f31f1420d80e700361b5c36780790d161d1203cc7c50836039c00d84df00f1039e36b86cf040a039c3e2865b0bca459c0e386530df208149f28e3f0b9217ec2fe801b182a00643a081e1000e00ec72a8ebd1df63aa402584010a0d08163e285c9038e17ec2fe801b182a0064003803b0cb6198c37186530df217942a591671f221d040f08e551d7a3bec7548957001a012c200864683c317ec40f88e30f76122c2d28d270ac5071e3e281c70037145400d41c7838e1f1416e81570dae1b3c2f589850a45071e36b86cf038e1d1403cc0790682071e1e087c4822704fc0898862838308040ff8e96815f09a40578006837f3c442ec8f0a8337066c72985d71ca9066e2ed87cc832f177476640ad801a001c01d83c91332051c3d280ad07c649bc6bd87bd1afd02ae0038e471d9a378c7138d8f097e02aa0cac4bd098237aa0c7c0a904ed060e2ff92bc82e7001c4e189e1079e28020a3c565000d030e06188031ca504fe02580451b8504ce36b86dd00a2044c18587b482634e949d5403f800e0f24933401980321f1407c86d70d9e00fc35a8a0e807f00fc4a6412f800e0f242fd8e551c8e4bfc93287631ac9042e43a895a807f1f1401f815708360064084c01b0a45023e7678e55032a37b201fc7c5007e275405a91070cb61b9417882ed091213b4a5c403f811e02a43e280190836006c047868b02f603a40988e77220e09045f981e106da001c2fd85fd182a0404200852302a24dac0078135000e00ec14a803f1df904067288de9032e3bea047c08f0202106432d9167004617ec2fe87c50032006c60a841b0dae198c37286cf1022121c02680e306a60d3a080d54b011e25a400c940681cf0b743a240af9c76391c6c082491cb900fe057803e811f006402dc7b125020ae200cc7c50be200643e293e5011e17ac02d40c38292051c722403f9cc23a5a00cc08f003205ec2f8808f003205ec00383c90cc6194c22e86e3007e152c36b865b0d9e4dfc8b38747103e008c78683a50eee3b8200cc5eb0bde023c4ea803f0dae1b3c3a187471366088c24984a52892047c00c81d10d9e1b5c3a3839d06a601544f0408f8f8a17c43e2851f011e053c28e80e90b2a1362047c08f0f8a039c06186630dc600fc2a5851d0a3e1b5c36780e90e5a226c24f810106a61d12080c6e5021d039e2f887c4818700fc24088830cc61b8c01f854b0a2a196c32991670df2008c40f81230916158a047c5eb0f89010643b8e52807f17a402087c50bbe00fc02d40418bca023c33280410dca0d6c36786d70e8e0e741ae40418bc2010205ac43b2716386c0c48dd8815f08140ff8e5e808302bc02085e90bca194c37c8e3f0dae1b3c3a18747083a088c074849d2712207c8c98480815f0104047c49d0e5901062f4804100b6177c3e2406da74221ec6c0818d1c35016e0cd8d811caa063c70d40418bd237c401fc17b0dae1b3c9f294ab0e8d00e60398009008200e401f80c3116a149201cc0730082002401c803f82c63a643ad9391021225bc17686db0dce4a440994039811e37c49c88950801301cc09780410d2e05cc00482c92952284c05a4009825e010434b875b0012039c05b867f1edd0026020875b025e1a9c0b9816300e63a6434b80e9037e1cfc05b896f0d0208bc057831b08ae123424d845304a608b40a787890b7e016c265871f0966042c09f80390e520404172806d07e205c4474803f0012060c171417380e61a5c4fa808f811e1a5c3ad817702e621042a482cd04be0bc20c8cb8f24e61f620a7c01f038d0106020812f00e606440a782c929520d6c330873e83231d643ae85890321053e03981631d32053c2c4829d029e01cc0b18e990a12163a0a7c12f029e01cc02081631d3207042e189a7091a03a405b41c1896207020dfc0e908b202da0c8c9ad1cae38740c88e48808304bc0208073037e15cca558489077506fe03981bf0ba6086c0b18e99066a4ffc13f8932829f01cc2e283db13ad0106097808f00e6058c4388df102ee05cc01686a71082)))) (q (q (q (ReplayFast.packedGroup 6 0x17e02e80130042006400a852127b622748a6818e8093006474680491d52001c01d8efd2332090489292990329017600c8e55001a004c01080150a424f6c92084cb0f72001c00c805b1e22102401d85fb0bfe04d40ab815d02a237b475e8e1101e6083c1f482f505fa07d4746405b802a4692009c019004200542fd801303360642009c05b0032008400a88b11cba06fc009405b8032008400a80070bf617f402d843d0936123435a922109ae0fdc0cd80c303622e3c9398d09198e01741de850f07ce00349a18e5280bb3be439b8eb680b700640108015244202a40cd8b8f131a015e00c8f070e6e3af2010c0150dae1b8c01080230bca2fac3984023802a072c029804f0032001c367808700aa127401181730fa6015c2bb83cf261228ba02bc01f003a00543f789f30c4627aa02ac087002a072c0298051009e00642fd8f111d1a3bec2c182d88047014c02780150396021c0b987d300a217ec4e789cb00aa140495a4021803202a40108023093a179433186e300320182011c65b00421b5c2f2878100460064003803b0ca617ec2ff8e551e1a00343bb84931dc2047c77d804b0802015c78886b7051a0a0475e8e8d00f2051439a87a680af001c00c811f1df610040258e55001a005401d922909da34fc26b8ea91d7a07ec10e814526da466489292c50329015600a85fb193d008600c85f3014a001c36b865b0bf6008424e849300aa16c4985881f1df63c1c02b93910b06016c4458ab1079e2a1202dc0191d9e395408581991336366202bc019000e17ec047805680ab00640108055272206b424985f30dca17fc2e38e3f29560c3403d82eb100a075a02ac0190926127425285f30b92015400c85c9000e198c2658ef5103e39540478f071bda12fc02f814a80ab04c405281470032001c01d86650ca6171c71f946f259e04fc0bd82951826027c4cf8183025e1f8c1264021803217cc05281470b921b5c32d80210b624c2c82b8783241a015416e9391093a207c7838e331d7a38442c180fb0e6e0c0202ac0190be6029400385fb093a207c77d8f071bda120402a40579bda015625f888a804300642f980a5028e00542fd80a305ba4e4400781ad26d6015424984a30b8e38fc186807b05ce18ec9b28021122e071a02ac0190cc6194c2fe849909164d2c71f85c6804344fc65f8ad50af2346a00cc0550042277c00c40558bde008600c806700d60054010852b0032005402a802100ae194c367876900e600fa02ac0190042015402bc0150396014c028804f0dae1b8c2fd8beb1302074450289fd1402280c31193b325fd01560108057003200749c7805480af006400a890111fe1e4447a40558042006400a807300da14fc44d403f810e00540e58053009e17ec47888ff11ee23ec31187d280430064032801d007e4a042c0814f22f6008201fc0150032014c02786d70cb61b8c2f08beb0bd607443c08a0504be282200cc0b500ae01544e980ad026603f405a8057007e015400a866500b6044c9b28b8f00320172089c6530d9e1da407782e12a5601742078112815b02d41d680b5075204cc07e803f00aa005436b865b0f024d940118b8f073e0abc3208a6d015904ce35a80b482271b5c37184f10cb61e040118015171e4f640e8878b1a5503f602b803f00aa005436b86e30a424e4c208939109f502d66a88f9100aa162400a8d3f00f600fc02b86630dc609fa02bc057016a1b941d78df505dd02d67c8805700aa02be00a92231a7d015e32986cf01461da402b40ad9dca392a02bc05b0146015401f89d50cb61b5c3c08023002a015a051c22f014502ae00a90e2813f00549108a1680bb001c13480af032e17747858d97049239b201fc09f007e0ebc1048c1e807f082432986cf0ed2017404f80a50226005401f80550bea08240e080ab052e486c00a85f5014a044c14b85ff255e00542fd9365171e2b3c1b78255231629d4787924b03b629ea055c05d0382029404f8015007e01542fa82090dae196c2fd82e1056e0ae405783a30f06008c2d38295171e2b3c2ee92b480bb027c01f80550412199437285ff01560bac957806d00ba0d546f8405d84b20172055c2090ca61b3c3b4809f043e00fc0aa820900aa09d415c806d0c560c1a01fc2090ca61b3c3b482090dca0bb404f820900aa095c02d80a50382005433286e5051a04c405a858f280e4d7421e835b026602ac92580fd243609040568e5d1ca600fc3998aa6815b02b410185dd1e1503f62fd8269015e199c07e814b25690a36077828e80b7015402d42578dca17fc4ea92af05e1082604f83ad013e095c02a801500e60704003803b07920a341d485f5014a030c0898208852f030c00a800700760f24104d365171e2b24932800d0bba3c2c1048e6c851f106c3f3428d845e027a13ac2b7013d02d600a9407016a004a0e0c6b5013d017605280150bea1b5c37186650a7e37c42e0927f00b9027e051809f00aa1bba0d8c1c11cea082c73c40fd966a29ac1b18ad0813f027c00a81cf0775027e02a80a3002a01cc3318665036226441b982b906d209d407e8bbf12f6027a13ac015039e3e44763898883071b940c14259871637c20dbd3d30775052e00384bf080e00342ee81b68147196c32986b7002a34fc10e81cf068101562e485ef0bd6178413a86b501de015425182b72a561d9c90d80c326ca) (ReplayFast.packedGroup 6 0x34c0d5814724a1024e24984a3094a0d4ca21846f0c0e1d2c1fb86b504aa00b2038c0710262024c63a8071093a124c25184a50bc20cb405790ff032606243c5824d96962d6c5b58b3716121bd41bf864a8327128c252832d21fe124c0b0824d0f162d6c5bc8b3716120d9419740af8aaa02bc0c48b3b16de2e945a78b7d16be0d9492886770846230445f884710a2112405080ca83131f8489b40af823e1d742aa8541015e2dbc5a78b7d16be19dc25584232a6a00b459d83f506ca494446888c1117e2e84423885107ce11242628193216d024e099809318ea01c424e85e1031109362a1809e831306243c58b7916d62c840468b3700c231b20c4c5550a861e2c0b08b4b16d62c8433b86f50c7a2cdc04fc25506d21ab435987bf0769024e63a80710926178409980af0b7a0234592875d28ce150c292825704aa010430886ad05761acc0c48093130e092425c408d86d21fda038c071094a128c1a9874b0c4212942518353093a285c1af8a5114aa476c52e4071894a128c1a9874b106612740458c752a0a058c23e849307f6189437f86d9250a17842aa824d0cd6150c239809f0d521ad431084a509460d4c04584930092285c402808d06f20d7c1cd826d0526076412c868f00b2230445c920f2276183c6408b7680b301c402c425996a62c4c49f94e116a109362a98253078e1494220824d02bd027e310849d100a027a12bc0e322d109561a683ba8467059459c4007800e08ca129c00725cd093e00383ee81e3001c078424d800e0b2a004c007001100e600380388493001c44c422f800e1cfa112c0070e7908260038728840b001caa34091800e0242101c00727e107b6003949c83d7001c14441e9800e240a0f0c0070c0507460038252839f001c11241cb800e099a058c007016102de00380b6838f001c9eb41c1800e460a0dfc00728b906c600391ee835b001ca27419b800e32aa0ccc0072901065e00391e8832b001c2154191800e173a0c7c00727a9062600393368307001c935417f800e4bda0bdc007061d05ce003858682ab001c336414b893a052a0a7c1eb0f29052e296858c828f472c22441458f162cda09fc78b169504ce19983350f2904c60898a64825f130c5c2412196520d945a98b291626559c57d411f8dda1bd468e41138f162982085cb87173e2dec5ae85d11745035606a8afa8203059437840fd86ca0d9c5d9409381262e9a07bc029005e10e43aa40e986d2174a073cb2716862c4457c82c106f644b2061c36701850396115822715bd03565848b071602174457f40d397be0d9c6b940cb8a020dc408883d6815f02bc5d240c386ca2b7a05ec6f50c9502d61eb8737068d02be5b7850116f902b65bd85a1170d02ae163831881530d9c64840a596da2e9c5ae8b4d17322bc459c84230d1e0f3202ec05d174d028e48386c10d222c1a04fc05b01270d9c579408f8b960adc1b5823105ae0eea046c00729520da430192f30a21022637d8d70810f2d2c5a08371167d01e68118f47030240ba036c3691299018659b837d1641017e19480c080bb2d745bd8b0b16461cbc5cf405b969e2dbc5cd91db174d01665b3874916d9015e0bf809280ab04e409040498d9a1b22010c0df0041011642580d480830dac069403f8d4207a201dc24f01ed008e38981ec804301440654019827a0f5200ac4030e9d004e4d4896e801f02f44c6400d8ce61802003c015000e01ac033800d0a56001c02a80190112003601f8023000f006400380210111001e0078007001a196c32986b708360aec3d4400f8042016c003c0191e0e0084006800700760f24372801312ea03b40208f11008a4bbc08d939109b2003c7088373008e099420681e105c23af2022c0191e0e001c6f684bf1e220f244ba80150cb617fc0d992af0e663a1c6884041815e0032009c0191e0e003400a80070076004c78880412722003c708804704ca3af41d781ce808300640208d991e0e001c6f684bf1e2200541028733292101060068205254d004e00c8021001a02ac00995551bd9004e00c80131b3200540038f07080e050c35a8d3f09ae3aa40fd821d01b20122010c49d003202a400c8021001a198c371881f0bd2152a010c01900423c4401f80191e0e003400a86d70cc61b8c2f484931d26152c786944904c50086010803f8be20032010c015001a006436b86630dc617a424988c71d26152c786944900ae1942009c00700323c1c00680e5280637b471984bf0026062452a401380324fb46e580451e0e00340728ded0286001c9538241080e00ec767825b04ba3aa402c88131cdd003600c8015000e0f242fd85ff00420034034805100a6072c0098e5525fe397450e8a291e0a075c9408a390aea23ea009c00d029e0034033806b0042006400a852b00aa00fc07380410bb2279a006c0130836008400a9393000e00340308e5d0812004c00c805f083610f402e8021002a17ec2fe8dd90a56130409a815d02a239140078df7091a083c28794470202120a030c0130042016e00a924100b5003600a802100c2004c20d8021002a1b94295815d05da006402f802100ba00340468019000e0f24310897501d2196c71f845b0fba52e2006c05f0042004c02e843d0836003400a802100c317d4009400d801a006400a8007248214ac02d81510f8e37cc70c84c1233a119c789935b1e05)) (q (ReplayFast.packedGroup 6 0x1d5c0be839f074e0a6c1bc8209019a02bc07380e102ae149c87791b5093a16b442c81bf132e02a408540e182fa053c1d3838f07160e7c07380e08413027c1c5838f029e0394160817d073e0e9c1bc81890b2216b408580cd015e44b44c442038ae2147c28e8766829f05f41d1839f029d07de04f80e502fa0e8c1cf8391071e0e2c1d385bb057a0aec989952126f616441018315021607dc5b5954b062a1e4405741f782e21d5c0d48557095a2d6c57782b5085221bc2258b96837f2e740d48b688357030c4d1409f871e06fc0d581f70356027c0df80e502fa0e7c1c7838b074e0de415b8b1b092608242c88b1916262b7421486790d0a29320c1c1831d55053e15e82bb029d080e44a8570813f080ca3d820302fa0e7c1c7838b074e027c104cb1b0312039c25182b70ece055c070c0131311027e101817d07460e7c1d382090d463b0c21a80e1090e03bc207809e8413080c1c782092a421ad41d18b21221a2c5c2cc8b1284131724a908520840705f41d1839f056e0af415d814f0b5a0e3c58d838f037e07de3c88b20819b1a5c06641bfaa960e3c59141b5aa962c8a072c38f07160394587414f8e2a053a066ce992a861b2c06640e581ca06ae38a817d07460e7c15b82bd0576053e0b192530dd61d140ab883281cb0e2c0728b35056e053c1d1839f07220e3c59b879116624dec98781210e3a1a5c3ad94bb0c3e0f0c31783f50ffe093a0c4c0790be504861098120829f0e7c1c5814f0d963a6459c414f87160e9c1c7839f02fa053c5df8e93060a552c0c4937b00f214944b78a7e831300e453f414f874e0e2c1cf80e5166a05f459c869d23c2550c0668009149d03961c8838b15ee0e2c59b868d03b60e8c1cf838b074e2ccca41888f0f42053c15b80e482fb0e2c48a83a3073e0e441c783a702fa244442e8189036a06ac4bf81a912e506d651b81a913dd06ae11581db0d1a053c3fd91c11272520c4984189aa9625041b28a4b06ca1c5411581890e22076c346814f0ff6470430781938c42058c3a2418990ba23ea0bec391053606240be890c83130e3c488417d90ba14bc49a416192ca080a02cc5e30bbe01620a7c3b507760de4667414b86d249fa0a3c69b0eba1a040ce8199017a070421a838d054d04c63ab8cc282570d9435d8229108a0d243cf83de819b0f1403c40a5a3ee029406641238a32006c28d87da80170ca40054121a60a11aa049c3370125047e0b18719066e20043a2851b1065043e28985170ecd042e0978b6281fb177c03c40e1876a03841dd40f78632043c4ec40cba87e032c42b40e78bd601e206dc6310631032ea1f81230b422d4a05ec19908e63a8205bc22b09cd02d625482088153109c16240a581320552046cb27162206a45a54079aa9601e2043c5f90d1a1eba03cc05900e2178403c947b1d261c844c440798bc213e4038405980f215fc04685e100e247843ad855522be44f4052826101ce455407b83fd01fa129434b8e9d016e0de40b882f7015e02f437680a900b201ec0fb80870242032c280885310c2483c1cf839d207e1cd44df80db163d021e5a8810b167d016603c80a50bc201c413080e701fa15fc046915f0aaa455425184a50eb61a5c05b8e930db202bc74e837902e202f437682f70aa6195c3ca87670d6e073410e8a17016a05f41af811100b222fc42880cb010e2d44085c64b165503f61c5878481cf17840388261014a02348af80790afe47843ad85550a8613e434b8e9d015e05c41bc89d102c202f40738155037e201411f40e78dda19bc8a08b2b161e2cd459380d3a76a2cca05ecb5b16d62cdc05e8b4a815f2ce45d185ab16d90296038883f00f301e404685e100e247842aa80a526f6042a03cc08d0bc201c48f0875b0aaa457c05284a526f61a5c74e84f92a4e127405b837902ee02bc37680a901ce034c03c842916822cb457f836502ca14dc8d440e796aa2d0c5978b0106ca141203cc0af0dda034c21488690b3e21bc07380d5249a01e4426869308d223aa069cb3d16522bec33b92ac815f2c8459b8b5b170a2de41b281650582167c91c40a9a7b24c8c05a40a58bc251ec038408d8bc201c42478495011a027e76193e70b7647848af838b235600b41fc85e6811b122c2c6407180e2298c0a58071170e124c2bf808d100a0292046c5e1013e0232016c02d01ed024e15b90a480e302bc3c58071093a02a42c6809314c102be53280a980e2127424984a3094a17842c684b1012602a405780f7117a154c06993910cd6197c23981b505462384765808d07360a4c30a821710fe4654605863a815f02a4038849d0b1a024c3ae85e10aaa05842a180af005a034c3c5849d01fa32846128c6702621bd428686c481fb124c33b811f0d1e108c09880fd02561ae435e86f508da24f45e04131893a124c0cc824c825719dc07e87651182211c8e48aee823f30bc6648c6f0dea18f2057c49d0b1a027e2a1809e815301c424e858d012612c425184a50bc2155405480f7117a154c0699391084206d41eb85bd07a2203c020839d068e1cdc0578d1c815301c424e858d0126047c24985e10aaa150c04f802d01a648d4054867a81a712c424984a30e4e4c8427a83f70256053a054c6770eba034c0cc80a881a70e6c06982b706e60eda069c677015302a43b288c1108e4724579409f8266027a057ccc10cee) (ReplayFast.packedGroup 6 0x1a5ca838a591f5a1e7c2148e8b0b22514438f954b14c61d4452e86710c8a294433f9143266200bc6238a4b149e297c1158086844308840118a550956552c53186f52a4e2934389824914c22624998838b09f21c743cc85910b5a297c52987d514b10926a938a4d0d2e552c53187511da64c948b7849d14a6293c5258a5d151629442118693058208ac900422189961a5c52a954b14c617242b69527149a08849929485149e0de401794e106be253495592528443552c53180b38f222982004c009016502a600480a8831300240c440e58012039202cc00900b1048e0048122823f002408f4133801204ca087c009021d00b6004802c80e300240384079801201e2073c00901cd084e0048632841300242ca42038012193a0f4c0092a55010e0048042839b002431541b180120cb20d5c00910cd01260048048834700243664199801211020cbc0090e0d060e004822082eb00240e64165801220d20a3c009106504ae004880a82530024402411980121fc2080c0090f2903f600487d681bb00243e140b9801212ca055c0090559020600484b480d700243d9406980121ea2033c00905a50196004919280630024018405380120202028c00906a5013e0b2812a809b02c4176401d8f1a008a004c00900ce0194034806b128e0074027814700a62444011878b12720c5c24e925f126a246424981470cee17e4491876111ba013448e81290e5e2434080861101fa242448a81ab06f21a0a027c1470012019c032806900d60d0a00fc493004500760288009028e019c032806900d604644a34009803e00740c188dd00ce019402781bd0011007ea93801d028e23746a083790172212448680231222245411582c11ade24c200ec18310ba051c46e8053003e00742d685b10b6605d405589351246247448a892707ce15a40b285e1210902ae0c185ad0b6616c442e814701ba02ac46e8911126a248c48e890d0c2e249a0c1c4f911ba060c2498e9d06f251ec0a3891d1272245405c86ed121a12743258918830751ec0a380230f2224e20bdc69702a9051eaa5894082331e2c49c4101845a0aa434d8db481570e5c05540518e36014206ec721072a0402055c11901ba06c2028c051009e02aa080c2cf063903f6028804d2a6d02ae19580aa8173549c34b885d009a01a41578391234d02d65cd8b970f162e62059c5e301f9029605281e9018d029e12482048147060c274923680c7159c080404582c21f2a011c0071726296c01183691662018c581916f00e6457a011c0071726549c58d8a5b00462bac101869712560254581806316620e2c99284f911920d64a289243007201148f6943111861fd43a680a7168902568b7956f22be00e419a946880c7001c5c995271636296c0118aeb0406283490a88c52a96084c5c84023800e2e4c34b8a5b0d020adca9386b7163651e45988023058226ec72d83791606018c41291d906ca54945c840638c42483c4da8b8d0c5a0c52011c00717261b2c9418b910e3a2e3434b8681056e1adc31095271636296c59883650046051c0318b028047296c0038b930d964a0c5c88b3106ca1c545c786ed0e3a2e3434b8681056e1adc3109527163608244328c7b1605001e05c83150046552c5c887710116001c04a8b570b8654445c5867124aa1c645bf8a5b070e2e44495801b0162146428d8b650b12068c1f29223150e256204ac92b092e047a003c681056e311c5c6808b00462dfc52d954b070e2e443b88b730b2602545ab848d000e2d140598b8b00821bcc598836507d5025625787090a6a19344378379109a483c05e82791605008e340817b16e6008c0cb8b57056e51046238b1b171a051c3978b0280472cc452d954b17220d940bd8b730eba1a043b882b7188e2e340a38b0306fe008c38d833101462d5c04a8c8107ce02d48b040a397161a64246819d168a18848ed8b6480472c0c1bf822b171a1a245b98b1b141a076c4129215241e234c01180a282f71d743b8892b0e3212c40e581910c8606641cd82b7066e4a3205cc3152a9605ec598924501722e42086c369059225b205ccb030d222bac113867914b609343a98b652526230445c87fd241e44ec1278b1b0e1a0e043bc82551a862e342fc81db17a2224c13e83e108c6108405c810d16ad095652d929311821ff458182270cf2076413e8b8b0bee19244498b4508ca12345ab424f82f654d4598424d95d6552c2c8817b1662093445c913b248a54d45818b1b0702217a126cb910426296a0bdcaeb2a962e4452d836102f62c6ca3e9215118a084e9498b6482f7084c38d817b047f156410bc801011602c20bdc21306560b1c0b1871b1cf64aec18c88010dc2022c0bd4213aa961dc4496420996fe0e448af91430b2227245b9924d091a2d12101c3672a962e420fbc105240d05f60a68bbf025a0b34176414f88f2073a085c41d10d903960dd81b9010103862bb9250819b1c5401789ba81531b3410183ba805f0adc017409f96b606a45a8402f813e03941d1839f07220e3c1c583a705360de40fb814f05ee05c438980a90aaa1ad406691712342478438e9429005e5012066c22b297606fc34681db1efe033413d87f90e6a552c3ce8b6b15de422405740cd8d1a076c8e140a9829e02a40fb838b071e0e9c18a85210b9a00e44c440a981ca0e441c5838f029e05c411581f7013e))) (q (q (ReplayFast.packedGroup 6 0x5c0d282dd20ee0b9c8338f5720c64e44810813920da0bf400a9087003211e423b908b210a135409393cb0fa1006683180d720420bf48318e35083644f40e7826d0bca07f484587ed02290056810906d05fa081c7ab906301ae04e40238035000a038c89e826d03fa1fb440a879b06460ffc28580c7227a00a404c8097002900167ab906301ae408422f800508ee421200ac0471c6a073c2e48015210a504c1fb84cb12c6184c1798155080e4b8c8414011800a4212001c02100ea06941ce800300ea069400880730032005c264814f00fa063a008c0750022000c01b401980ea008400881a50006006401bc5cd0045006636c80730efa1c642e285c108fe1542008c00300ea132400b81570162106c10b400380ea1dbc249807500420a143e0820b019e005c9c880a1027603ec071913d018e09b41458029006e0bf40428503000601fc04d94470996182409287f303c5000e00c801100065372042c01701c610dc063407fa17206047c94075802e01d40d7952880eb037c01080172aaa041c08885e90042037c00b81530742021407a939100ea0e94482955500fe06ac23b847b09e6040c08984d10cb20d6c096821d05d504b6042874b12ee1ce44f48d228223037c2f89554820f0e8407a86d30db605fa081d113031a3e4a07acd9b031a3b42051d0e71242412c17e90fc8043008400b8f8d030242c40c6910f05ce0d5c03f83ad06e607c45748ade806f07cc84e40218042069400b82e705ba1dbc0518207006e4e4405040a3a12606047b640a19e8a0604816401b80364952042cf95031a445203ac0a11e89012e20f886c806f03ec17d813b064201d2010c01701be5554010835700fe02144428037058e50ac02540a1831a411a025c1630095021606f95550f3206bc063407f81be5554a6b8db90205012e4bc878b00964c24119404ba6122e1a01bc0370346018201bc72b0f16557c27e4021a722005e1e980df002e012c1d683ab0742528c0c5844700fe00840a681bd010a0bd417c812d254a00dc0128107263217b40629529050e16bc1ae88730eee2212042c3d3002e037c02583ad29460eac0c583a1088e01fc010814d037a082c05088310e6e05241928815105617a4439891b010a1ddc6458777070902861e9801701be012c1d694a30756062c1d0844700fe00840a689fe810b1e648af85ed114101fe10583d301f604ec17d80750fa220741928737106217c4a32404b8342260c0c68f36806f3ddc0c3900080433f5c0c38f44802f02147f38f57033e068401b83d301be0eb41d583a12946062c22380a1002e1074846401787a6037c7ab8fe7006e02140cf81a1075a528c1d5818b0742111c05083ff00fe005c810814101b200d439a886b1fd609b4138804b20da00844de40a18282082c06c80530142419c0b5824505410286108821d20da4234138873510d5005e7f383d31eae067c0d083ab03160eb4a51820b0742005c22340859fce3d5c0cf81a1006e0f4c09a814d02b240840c5804701e6021409287cf01420eb40ec94a2814302841e9815b106201f471a8403137a11dc0e740a183720f4a042c3d302b620c40a6902100fa132c26784d1211622ec4de4037822202840cf81a107a6061c0a18447006e408417d83ab031500de08880a1030e067c0d08085014620c40a1844707a6037c17a814d025a06f49528025075a132c2f69529294616bc06c8873006e1ddc4a240a385ea38d407a902102c6028a07ac143088e03d417d818a82870e841e940f587560f4a042c0a10222268408880a1033e068405083d3075a0eac1d094a30316021422340378286172408880a1033e06841e98187006e0eb41d583a1037606e4a51818b088e082c39b88d905f2539c846906d01ea134a128d2970b11093e16682ea849b0cccab282ea8387070c12887ac8493243c5c74069843201a2113c5ef28d1085e29187190a55080e0ab819683d721e42a8865f086a52142e241dfaa96496c2a6859304ee447a0ecc20b0825048e091801b0a324cec02841b1895617e438788188227038c0f5410d865254f4189872727b102ce0d890fe811f128c10180770201017e2d485eb02d901060a88196803f0104310808714ca023c52f870900be292caa58a6301662304907810d003e077c1818a4c821b0104310808700be077c3134041811e297caa58a6301662304907808714ca1834086801faa96298c05988b9010e299402f8a4b0d2201045248679044e1d4c0478a5f0bf21e8c89d86c108c21e3400f8a52821b021c532808f14be552c53180b31182483c45b81d900be292c4da8a4d277622ac089408faa96298c0438a65011e04340efd54b14c6021c532878b0d8e2982086c08714ca0104524954b14c602cc45c915b149a213c3c58a4f14c2350c21f810c811f18b4089405f810e2994aa58a63003a552c531808714ca044c0208a492a96298c05988b922b6021c53281a303be29344278a4f07120122020c041010e2994aa58a630f16298438d8373042e017a020c0412a96298c0438a65098e1e3404981a300450106aa58a63010e29943c5878d14c2008c0d18041093a1cb404740798bde01e2059c08714ca044c0438a6514aa1e3401180b304430d7c19b80a88167021c532878d01c2008c24e8a50810f552c5318a550442295c9bd802301664dec01185bb14a6) (ReplayFast.packedGroup 6 0x44001839b0772012407c400780360da41af800304da18b402a80070c5a0174592400786d218b4136801b00aa004419b800307360ee40d1954b000e007459c400786be0da4316826d00360154008833700060e6c1dc81a32a960dfc00e800700d218b444086910c4201b44da803b1a7228342cd882880db1a4444491c11042233450683f3120d01a600d954b04da27c402ac33702c6022c38d82c700aa058406d405d8c42017444489b5174101764108a0d1675015e163804d1001015638d823e80a30044036404f888a007a001c00303461c540769465100100ee310862d1791000e02880030e2a3a4c2c88d4106f2549c424916f2a96003c01d8b2315ea2c445878b150ea21134115867701c2110c45c8b192a7e16e4589403baa961c547498003001e01440278d4106f221248b780110076188419b83bb01ba1d2c20d810880a300441af894c809f000c6a083792a4e1c54749884922de0044aa5833d07760d7c007804f00760092027c33d0e2a064a007c81f0b5a003a01dc03b15fa2d9c5958b6d04561bcc417403b80762e645a68b3916162e0caa08a0c80771bd401d8b47160a2ccc33b80b680771bd48ed867115f202dc593402596462c4458a91db1639000e38a8e931a820de4a938697109245bc008808b2a961234078867f0366311c31c92790c6e07342508051026a0eec01d852d2a4210bc0cd92dd004a070c043800306e600f65738ae515e22b746368ade8007021c068892f22de1cac12088a500060714022892507a6020c2998839068e165c22a8327103620248fe829f04e6236c45484011f46015c7d9403b89421c5424e8e93091a047c2df40198582090a008c0cd0032058c008803d011619fc02a86ad0d6a11443a281550db600ec177404b8eae1212022c871040901062b4804e806b1a5c0ce402b8bd601e2014c3b3002e0ed2012c09103d900860e8822e80330af415d803d008a22bc008c0190576012c01e82b70042055c008402180320adc00b80348033012c15d804100ba1a6402a803d002e0094034839f057a0aec00c8045055e552c0148075004204dc8b8884b28fe1acc34f4029804a01a402a839f057a0aec00b8019007a0114015808b055e46ac0d683d30d62189c0144021801e008400f84b715e901760348055073e0af415d804b002e006401e804500560abcaa585c500ea259c9f7831722e20172012c06900aa0e7c15e82bb0096005c00c803d008a00ac1578399004a45c40a8848d0732552c284805d803e008c02e895312ba15d4490859c80eb0f4c00f406980aa0e7c00b82bd057600f4022802b01160adc4c791f304b608bc0ca86ab03a645440f581dd003d009615d802480ab012c15d803d02ae0092025c03d0df9011603586fc807b0cf41d4802b0576552c00b8101032e07342c7804280570af408f4019857a0adc00c839f005500d6009801e80571c6c0458163023e011200cc71b0ad5005e00b83ad01d60ebc00c95550181006600c8017075a03ac1d783a72a9600d401589bb0db65554176403585760adc1d683af0096054c008402b861231349fd8c4e8053074c0f581de804b03f40cb874a803300640a9802a803300641d780e880330abc00c8035007a0ebc1d38025075a43dc02a82f5005245c486d81db056e005c0258b35049205a41b180891ad900a61d7801701d60aec4969443062e056c41640258052015401e802505ea005c1d683af074e04840be82e9009601d481a820103b601a435a904c80d3050439a8327102e206c1f1883d07b2407499c8fa900fa41240ad80690f6e0ffc05d8f4080fb102c3144075828203cc17e8075171e1ad4874820f064e205c1f1811727520f642b7819f20d227740108489280e26ba03ac7350e6e43a40c190e480ab015400cc1630031015600b83ad075e0e9c17686db009626ec46a404b875a0ebc1358183046900d61d683af074e00d2023d54b161500feaa58b3880530eb417a83af074e05f401488c2807b0abc1d780e9075a0ebc1d3803d006a168a01ec3ad075e0e9c57b8381167600d6aae82ec804b00940a6802b802e3b8a012c3a7075e009417a8029875a0ebc09082e9054a39ea012c8ef004a3ffc17e8fd4804b0bec17c8fd0804324840514019875a3a6200bc2bb0372040200ac2b115e10046375811d005652c4127400b807e084c035874a800b0e6c02440038e2a02c492940019a32000c7ab801727224084000800520da002c83880d903fe00441d283a120ee41ec09d82fd048e1f92008c003002e0004002906d001641c49c8902121020bfc1388011012e043400a91d32545005601e8af48023000c0059071002e0004002906d21024e4481082ff03fe3d5c06c80df2aaa54a422f85f108ee0044843400b802e000406f81532aaa4bbc0129529018a123c055400581be4e4400283ad074e0a0c062802700161f22002c0df02a655549c890211eae00d483880d90b92011c2f485f10216422c843908d027a133c10640018006005c9c890211eae418c0d282e705ba419c83b8015000200143e0824500aa4204145913c800b0a0c75f4001802a000c00b81a505ba41dc1739067040e4e4481080e308ee000417a82fb21020a2c062802703f246cc1a84001a04211e48458477210a1354071845f1eae418c06b8139000a0004843840502ae012c84640158006)) (q (ReplayFast.packedGroup 6 0xd942bd8d4e801f2e940308c6d003d00063c585bd0f220c5400785ad00fa0002007c0310f220c540d485010e0a003c1b18add056e0002018c78b0b79003e37a84ab0ea2003c2c885b30a621b440d88c4524320de46a7849d0aee3082007c6f51d3a0de424e8d4f0aee1584610400d8002552c24e937b17462db45bd8031001a2d741c584f9243216b40078b9f0ba22e1a018d54b2a4e02ba006d54b116a2c8c24e8b4d0b664c3c7478d6a8003552c24e937b2a4e007c02b800d071613e490c87990b5a0164168800100a607e403780d4801b552c24e8057003e549c9bd82f7006219dc249806b001a2dac58a8b2b0dda0d946a3876516c622e42d6915b22be28340b8400d8dea1274a9380310cee4dec17b801f0846023438e91e1243245d42c88379025e1a14434924d001a2cca046d54b08be1274a93803126f60bdc02b801f00ce01e41f3808d0b5a01640bb812f210a17444bc408d8dea007ca93915f1d3a05c41bc864b166e034c587407980f22c7a044caef0f162bca03dd54b05a900061c482370026474c30881f5267e01ec1dc822700010216aa594a4802f0da400b4001a8760002032c21522d201941e94081aa962e1a038c13f169d012e25586f70095015602a80710f222c8400f8575010201543c88a0d242a2314042408186ca007a02ac00300a901fe14d802f0a5e48645ce4071aa4e01562e4826d0ec20154496406b9652027c589406789460fea02fd54b174500b60e5802c80a7466c0004039865200e2022c329058e1c941c681ee805b011401685a900a600ac033402d808a017c27485a9005a12c40b7802b00d6046202fc02d09620642022c5a9005605b2016c5130b5212c4016805f0e3e415c8f0915507ee4f1c4dc804480bf16a40168513096201c402f805309f601fc24983f680ff145c0478657010101c60388517021e01fc040c02b1de901fe765810128c6088c50b40718a2e01c403f839b073e124c02f869b020201dc8b4802b1dea19ac2668eca80ff043c2f883b880e31c8c28b8515073a0ea4038855d0926017c0d38955020101c616e83ab073a007c038931500be0dcca4c40718c6a0e4a035c4a3094a3bd432f866b0cae16a4a45914d0962019c28b810100e201ac36d8383017d01c632f866b00d63b2c08589c080d71ad4489821902ce1b6c0e440678b52522c8a684b126c6511c279405383ee4f1c0c4405183ae061437540458b62071a021c06b0be500e61c68028806f03b41298435223900c60468b3e802f058c74c803900a20b2400b82ed026624b200bc017059200dc03d824d00620c340954037806e054c03f4037802e058c74c803901221d7c01b8133031201c408080290776019c08d86ad0d6605ca01bc1631d3200e4028892c80630b240404017806200e402281631d32024416480431d0200a41a5933b066a05d40e68d3b002e00da021c053006200e40b18e9901220b240408043066a0e940e680988087014c018803902c602442e986ef04a2010a040d2230499014e0188039008a024416484a3026606242e982eb002e03940dc821d1a760c341ad40458b82124c2e3403980620b241c593310c3213e4923802906964cec36c866b066a04cc0298491082a06642df40378312162c01b403180621c7c998403180a200c4252932f125900c6164803106b600e4199824d0caa174a01cc045059200c41ad814b1e020144048810100a6103c27994690072007a018c045059219ac11e8231047602e404080ef0112014c0eb841505d60bc401883a301fe491a040c2c90cc21964022809b21e2020407683a5012e014a040c2c902c6020439186610cb243c402881b71a75026e022809b020251a41db409b808a01dc1d881bd026600a204bc6610cb20bac10e86b6808b024419a80e902a60eec022801e80a3025c19c85d302a6014204bc337012d02662c58042812f025c0768050812f02440a3874a81230b24048914f05920244176815d05e2086c0b2409182ae02440b282c925f20932048d2f900a1022610f8344810b1d245cb4083809a1d2a03fc10128d101e60df8b3480eb007c009c011002e0114041807d00f2004c1d4839f008a01d415b82bb057a004400b86b528be254c3cb84e50f0e1ddc39a8ba480f30af415b91f323a245ec218867f00fe01d4022807928da005c042854f0eda220c24e824a810b005c02280110107179401c407f8eb605ea03cc15709b1004e0228075056e0aec00b82030025011603a82b705760af4008801700f200e4359849d094651cc3568101010607a408d807f0576005c0088079007201d408082b70d661274a3986ad0106046caa584a3057a07a435a8369008a1dbc02b83ed17462dac5cb8b4b0c922bba041c01700260f4c1d4887102be041404e80a680ff0ed40d2887102e501e603a8011002e17cc2e6831480eb005c008807500fa552c03c892c80fb00bc74e4079802e039a03ac009007101b600883b880d302b45d3405d8aaa210c24e8056809b0cec026405791f2007a026c33d020100ee01d81632636013201dc08b0e360e3401d928501621c5a02ac007008e1e340018b0c809b022c198871b250a0b1c026801b00a900ee045801d871a02f2003c08b066e001c00e871b00ad007619b8011000e0eec01481a3000609b41cd86ef01d1001e19b816304da0da400386e10e96) (ReplayFast.packedGroup 6 0x8005000600ec00740058012008c0028003164a003c19b800701162c34922869b16762e6c16086f300162e242ad800d00520de41218af30d020dbc010880c801b00245c4800506e6006c00f8af30b260102005c0050012000c0078007161a2e6c3798b25248a2cec160802300160dcc00d801f15e62df42ba8a33117e012c5b7400b800a00240038b0d17361bcc33892451676022c19b807500462534014837900162bcc114804e801708b40e080370849000e0018017004600143c88b3700aa2c248af8027003d0016002800100131dc4011800f0f1a00ba002c0191965000624e8013000200340028017006600fa002c5c90076497c041805d0022068c0739237082e3b2c02684930bca074c1dd854b06be032c04680c92182442487a9127128644ba000c013001a0cfc0048425000200ec00240018026003400484250926067434a800b0002025c03880990bee1bcc8d4801e801700bc02f8031008e015c311801c801300940058031003e004c19f802f1966014c01580470cea0054361808109260024000400b8026002c01d802d0111002e19f8013001a00d40448221001500d619f8013001a0d8c005802d812e004c37983630072007a005c5c924be020c02e80110346039c28f9237011a3b2c20b804d0202129424980490bca074c0fd839b0a96002c06580670192430487a912f03ca26c49a0402580260afc5708b47169e01c4379803b00ba143458840138006004a006c02d00ea0094006402d804a025c00f802d0de6005c0128033006a02241b180398cf212742498071000215f441d91d6804b005c0d1804d00da0de401a803b015200b431c862d01ce000c31084a50926010c2c8800106be127402e925f003e016c012803d0ee6233c46588471042475c4278b26806b04a41b981b9093a55240ea8100805b005c00c802f005a025c24983730c4201ec01f80390132127400ec2bf0ce6000400c8cb30ea608ac00e8058805b00d40238053003232cc0178621248a01f403d8045003e015c344802c806b014c00c8cb3005e18843488017007e007c016c05f0032127415f809700c60204016806b00b214044534033828a2cea015c02f0032003c24e801f055e1a6c25184a5092600aca398035016601ec1c48611006601941dc4035803200bc0078493094a128c0728035248a01ea01ac2af0d360e340f382ab0522474c33480a4805f01bc02c8051003232cc136807d00d2007c1c681b5006a01840299131104600c4025806b0e3200ba030c33706e60a941dd815b23da4aac10b802e80a300d428e851f00a2518c1044051806a01a41bc80191966016428a806b003e01cc01f809102f202043ae806107361c6c058805080c301a400c8cb3006a016428a806b003e01cc01f8053071a06d48988061104501ce034838900df001c0234069802201a4024803508361a2c45683b880d3048c01a4061809600c201ac337006a0de40148035003232cc9428369036a0df401f4035806a00ec0da4035803232cc92b80570d120bd419b874b2896188492a806b006a1b0446788cb241e20844df8ef1136a0004042807d0582007c29c91310102014c1168224806b01ac00c8cb30b3601a404d80230056452a00ec5f72a8a2e0a00cc0172a4e000c047401380260032004c01f0ce617dc02f8423087a005c01f80092a4e01bc0da80470d260b7c098887d06be0244aa486050069002601f875700be1d7422f800f196601ec016868f0e0201ac04d8009008e0074022838d00a6015c2c282291c01002693188cf077d0006000801916bd0006030802300120e3c000406180c21e440018b5a80030004589838b0006027c59440018d2e0002037c3910d4a000200cc0610f1a1e2c037802316b624fc02e81a3066e00ec036809316262d641bc801915c501be030878b000e2d6a025c5f7009501463ae871b0662058c36382c70d7e058407b402f81160cdc400801b023e146c017807700a20782017d4630125009e0398094802700bc004400180121e0c00b87150e3e008c17b808f0f222dac0008b368013002415780091166455c90c8799034e038c06385e9004e08e4a00889e8013002439089ba801301e474e85ad001217b490c879900de35041dc9227227a004a03cc5e91d39004e03c8013003d01e657f8b07008e2c0457d8b090ba215a4043406f8d2e4fd46a08017011e005c74e85ad00f2164434b93f51a8248642f6879900de2bdc57f8b0716022bec57a8b09095e0b0437685d124ee136c3b18823056e09ba037d2190d2e4fd48b88e9d0b5a00243cc8ebf010e004e009849d00fe01ba00ac0c300290066379801880d3552c034409baa9636aa04cd54b13c50096aa58024807b552c01e4015aa96005204bd54b01690246aa589a4811f552c057405baa96016a046d54b062101feaa5888c80fb552c1e54079aa9636c2035d54b16f50186aa58b5c80b3552c5b64057aa962e7a029d54b15e100c6aa58b98800300040188b8e800300045908053001a0adc577836300fd014e0b882af001900c6000875b0ada0154018837924321bd42558751164205c403c82c1017a52f457788bf0abd00c602a856d00021d6c37a8b210582090c0188171017a2bba018c39102e1000600082c11641003eaa5892c8003000437a84ab174a1c2c030800f14f6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30786 : (runProg 6 (evenMask 217) (s30786,get4 s30786 0) p30786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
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
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5956 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5980 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5984 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6032 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6056 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6072 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6084 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 45] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h64 h78 h79 h90 h96 h104 h106 h114 h120
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s30786 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3543,Z7103,(R u1 Z5 1)⟩,⟨(R u4 Z978 4),(R Z4600 u114 114),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1822 4),Z5296,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2576,Z6188,Z2576,Z2576⟩⟩,⟨⟨(R u68 Z174 68),Z3778,Z7366,(R u68 Z174 68)⟩,⟨Z1160,(R Z4825 u78 78),Z1160,Z1160⟩,⟨Z2021,Z5559,Z2021,Z2021⟩,⟨(R u120 (R u117 Z2783 117) 120),Z6416,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4044 u78 78),Z7708,(R u65 Z421 65)⟩,⟨Z1363,(R (R Z4929 u15 15) u79 79),Z1363,Z1363⟩,⟨Z2245,(R (R Z5762 u106 106) u114 114),Z2245,Z2245⟩,⟨(R u57 Z3000 57),Z6644,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z654,Z4248,Z654,Z654⟩,⟨Z1571,(R (R (R Z5030 u15 15) u79 79) u114 114),Z1571,Z1571⟩,⟨Z2377,Z5970,Z2377,Z2377⟩,⟨(R Z3258 u128 128),Z6834,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3591,Z7184,(R u65 Z26 65)⟩,⟨(R u68 Z1015 68),Z4666,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1871,Z5446,Z1871,Z1871⟩,⟨Z2666,Z6242,Z2666,Z2666⟩⟩,⟨⟨Z228,Z3823,Z7429,Z228⟩,⟨(R (R Z1208 u32 32) u56 56),(R (R Z4861 u78 78) u106 106),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨(R u120 (R u104 Z2072 104) 120),(R Z5669 u106 106),(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨(R u117 Z2845 117),Z6464,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z4086 u15 15) u79 79),Z7792,(R Z514 u15 15)⟩,⟨(R (R Z1415 u26 26) u32 32),(R (R Z4963 u15 15) u79 79),(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨(R Z2289 u106 106),Z5789,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u121 Z3038 121),Z6727,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z670,Z4366,Z670,Z670⟩,⟨(R u96 Z1635 96),(R (R Z5050 u15 15) u79 79),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2413,Z6030,Z2413,Z2413⟩,⟨Z3339,Z6892,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3651,Z7244,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1076,Z4724,Z1076,Z1076⟩,⟨Z1931,Z5480,Z1931,Z1931⟩,⟨(R u53 Z2725 53),Z6302,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z306 u15 15),Z3877,Z7483,(R Z306 u15 15)⟩,⟨(R u57 Z1248 57),(R Z4881 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2154,Z5706,Z2154,Z2154⟩,⟨(R u57 Z2922 57),Z6522,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4116 u15 15) u79 79),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1450,(R (R Z4993 u15 15) u79 79),Z1450,Z1450⟩,⟨Z2328,(R Z5817 u114 114),Z2328,Z2328⟩,⟨Z3098,Z6755,Z3098,Z3098⟩⟩,⟨⟨(R u65 Z840 65),(R Z4474 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1692 65),(R Z5154 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2450 u79 79),Z6072,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3413,Z6964,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3725,Z7302,(R u4 Z158 4)⟩,⟨Z1123,(R (R (R Z4748 u15 15) u78 78) u79 79),Z1123,Z1123⟩,⟨Z1988,Z5507,Z1988,Z1988⟩,⟨(R u117 Z2745 117),Z6354,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z366 68),(R Z3982 u78 78),Z7592,(R u68 Z366 68)⟩,⟨(R u90 Z1328 90),(R (R Z4909 u15 15) u79 79),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2220,Z5730,Z2220,Z2220⟩,⟨(R u121 Z2941 121),Z6586,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z599,Z4182,Z599,Z599⟩,⟨Z1508,(R (R (R Z5012 u15 15) u79 79) u106 106),Z1508,Z1508⟩,⟨Z2354,Z5852,Z2354,Z2354⟩,⟨Z3158,Z6783,Z3158,Z3158⟩⟩,⟨⟨Z941,(R Z4556 u106 106),Z941,Z941⟩,⟨Z1765,Z5192,Z1765,Z1765⟩,⟨(R u104 Z2482 104),Z6126,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3470,Z7058,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3548,Z7123,(R u1 Z12 1)⟩,⟨(R u4 Z986 4),Z4616,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1834 4),Z5305,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2613,Z6202,Z2613,Z2613⟩⟩,⟨⟨(R u1 Z186 1),Z3786,Z7390,(R u1 Z186 1)⟩,⟨Z1169,(R Z4842 u78 78),Z1169,Z1169⟩,⟨(R u104 Z2057 104),Z5570,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u53 Z2817 53),Z6430,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4052 u15 15) u79 79),Z7727,(R u65 Z428 65)⟩,⟨Z1373,(R (R Z4934 u15 15) u79 79),Z1373,Z1373⟩,⟨Z2254,(R Z5769 u106 106),Z2254,Z2254⟩,⟨(R u57 Z3010 57),Z6678,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z658,Z4322,Z658,Z658⟩,⟨(R u96 Z1581 96),(R (R Z5035 u15 15) u79 79),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R (R Z2397 u78 78) u106 106),Z5982,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨Z3263,Z6844,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3596,Z7193,(R u65 Z30 65)⟩,⟨(R u53 Z1032 53),(R Z4676 u114 114),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u53 Z1885 53),Z5453,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R Z2691 u56 56),Z6256,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨Z249,Z3837,Z7440,Z249⟩,⟨(R u120 Z1212 120),(R (R Z4866 u78 78) u106 106),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2083,Z5677,Z2083,Z2083⟩,⟨(R u120 (R u104 Z2891 104) 120),Z6478,(R u120 (R u104 Z2891 104) 120),(R u120 (R u104 Z2891 104) 120)⟩⟩,⟨⟨Z523,(R (R Z4094 u15 15) u79 79),Z7843,Z523⟩,⟨(R u96 (R u90 Z1421 90) 96),(R (R Z4968 u15 15) u79 79),(R u96 (R u90 Z1421 90) 96),(R u96 (R u90 Z1421 90) 96)⟩,⟨Z2293,(R Z5796 u114 114),Z2293,Z2293⟩,⟨Z3050,Z6735,Z3050,Z3050⟩⟩,⟨⟨Z758,Z4386,Z758,Z758⟩,⟨(R u96 Z1643 96),Z5066,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2428,Z6042,Z2428,Z2428⟩,⟨Z3353,Z6908,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3677,Z7260,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1093,(R (R (R Z4733 u15 15) u78 78) u79 79),Z1093,Z1093⟩,⟨(R Z1948 u40 40),(R Z5488 u114 114),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u53 Z2731 53),Z6312,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z330,Z3881,Z7518,Z330⟩,⟨(R u121 (R u90 Z1268 90) 121),(R (R Z4891 u78 78) u114 114),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2162,(R Z5714 u106 106),Z2162,Z2162⟩,⟨(R u57 Z2929 57),Z6538,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4122,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1472,(R (R Z4997 u15 15) u79 79),Z1472,Z1472⟩,⟨Z2336,(R Z5823 u114 114),Z2336,Z2336⟩,⟨Z3102,Z6764,Z3102,Z3102⟩⟩,⟨⟨Z859,(R Z4490 u114 114),Z859,Z859⟩,⟨Z1712,Z5163,Z1712,Z1712⟩,⟨Z2454,Z6084,Z2454,Z2454⟩,⟨Z3422,Z6978,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3733,Z7323,(R u68 Z162 68)⟩,⟨Z1127,(R (R Z4762 u78 78) u114 114),Z1127,Z1127⟩,⟨(R Z1998 u40 40),Z5530,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u117 Z2750 117),Z6370,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u104 (R u68 Z373 68) 104),(R Z3994 u78 78),Z7603,(R u104 (R u68 Z373 68) 104)⟩,⟨(R u90 Z1335 90),(R (R Z4913 u15 15) u79 79),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2225,Z5737,Z2225,Z2225⟩,⟨(R u121 Z2945 121),Z6594,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z621 u15 15),Z4196,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u96 (R u90 Z1527 90) 96),(R (R (R Z5016 u15 15) u79 79) u106 106),(R u96 (R u90 Z1527 90) 96),(R u96 (R u90 Z1527 90) 96)⟩,⟨Z2358,(R Z5861 u114 114),Z2358,Z2358⟩,⟨(R Z3206 u128 128),Z6790,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z950,(R (R Z4566 u106 106) u114 114),Z950,Z950⟩,⟨Z1787,Z5234,Z1787,Z1787⟩,⟨(R u104 Z2489 104),Z6142,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3489,Z7065,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3577,Z7148,(R u1 Z16 1)⟩,⟨(R u68 Z999 68),(R Z4628 u114 114),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1853 68),Z5312,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2639,Z6218,Z2639,Z2639⟩⟩,⟨⟨(R u65 Z207 65),Z3797,Z7400,(R u65 Z207 65)⟩,⟨Z1177,(R Z4848 u78 78),Z1177,Z1177⟩,⟨(R u120 (R u104 Z2062 104) 120),Z5586,(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R u53 Z2821 53),Z6438,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z440,(R (R Z4064 u15 15) u79 79),Z7744,Z440⟩,⟨Z1384,(R (R Z4954 u15 15) u79 79),Z1384,Z1384⟩,⟨Z2267,(R (R Z5776 u106 106) u114 114),Z2267,Z2267⟩,⟨(R u57 Z3014 57),Z6694,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z662,Z4342,Z662,Z662⟩,⟨(R u96 Z1588 96),(R (R Z5040 u15 15) u79 79),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2401,Z5994,Z2401,Z2401⟩,⟨(R u64 Z3276 64),Z6859,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3620,Z7212,(R u65 Z34 65)⟩,⟨(R u117 Z1058 117),(R Z4690 u114 114),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1907 117),Z5462,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u120 Z2699 120),Z6274,(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨(R Z275 u78 78),Z3860,Z7457,(R Z275 u78 78)⟩,⟨(R u120 Z1218 120),(R (R Z4870 u78 78) u114 114),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R u121 Z2121 121),Z5685,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u120 Z2898 120),Z6494,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R Z544 u79 79),(R (R (R Z4100 u15 15) u79 79) u114 114),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u96 Z1427 96),(R (R Z4972 u15 15) u79 79),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2316,(R Z5804 u114 114),Z2316,Z2316⟩,⟨(R u64 Z3064 64),Z6739,(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R Z4398 u114 114),(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨(R u96 Z1653 96),Z5108,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2433,Z6052,Z2433,Z2433⟩,⟨Z3373,Z6923,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3710,Z7275,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1107,(R (R (R Z4739 u15 15) u78 78) u79 79),Z1107,Z1107⟩,⟨(R u104 Z1952 104),(R Z5494 u114 114),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u117 Z2737 117),Z6322,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3885,Z7561,(R u4 Z335 4)⟩,⟨(R u121 Z1279 121),(R Z4896 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2198,Z5718,Z2198,Z2198⟩,⟨(R u121 Z2933 121),Z6556,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4150 u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1481,(R (R (R Z5002 u15 15) u79 79) u106 106),Z1481,Z1481⟩,⟨Z2346,Z5831,Z2346,Z2346⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6769,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z888 u26 26),Z4506,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1734,Z5171,Z1734,Z1734⟩,⟨(R u64 Z2460 64),Z6092,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3428,Z7040,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3739,Z7339,(R u68 Z166 68)⟩,⟨Z1134,(R Z4775 u78 78),Z1134,Z1134⟩,⟨(R u104 Z2005 104),Z5540,(R u104 Z2005 104),(R u104 Z2005 104)⟩,⟨(R u53 Z2758 53),Z6390,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z387,(R Z4016 u78 78),Z7648,Z387⟩,⟨(R u90 Z1339 90),(R (R Z4919 u15 15) u79 79),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2236,Z5746,Z2236,Z2236⟩,⟨(R u57 Z2949 57),Z6616,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z645,(R Z4214 u106 106),Z645,Z645⟩,⟨(R u90 Z1533 90),(R (R Z5021 u15 15) u79 79),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2362,Z5868,Z2362,Z2362⟩,⟨Z3211,Z6809,Z3211,Z3211⟩⟩,⟨⟨Z964,(R Z4578 u106 106),Z964,Z964⟩,⟨Z1805,Z5266,Z1805,Z1805⟩,⟨(R u104 Z2498 104),Z6160,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3501,Z7072,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3583,Z7168,(R u65 Z22 65)⟩,⟨(R u68 Z1008 68),(R Z4650 u114 114),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1860 68),(R Z5425 u114 114),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2660,Z6226,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z214 65),Z3805,Z7414,(R u65 Z214 65)⟩,⟨Z1181,(R Z4857 u78 78),Z1181,Z1181⟩,⟨(R u104 Z2067 104),(R Z5664 u106 106),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u120 (R u117 Z2835 117) 120),Z6452,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R Z466 u26 26),(R (R Z4076 u15 15) u79 79),Z7764,(R Z466 u26 26)⟩,⟨Z1391,(R (R Z4958 u15 15) u79 79),Z1391,Z1391⟩,⟨Z2276,(R Z5782 u106 106),Z2276,Z2276⟩,⟨(R u121 Z3028 121),Z6718,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z666,Z4352,Z666,Z666⟩,⟨Z1597,(R (R (R Z5045 u15 15) u79 79) u114 114),Z1597,Z1597⟩,⟨Z2406,Z6014,Z2406,Z2406⟩,⟨Z3319,Z6878,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3642,Z7224,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1065 117),Z4704,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1914 117),(R Z5472 u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u120 Z2710 120),Z6286,(R u120 Z2710 120),(R u120 Z2710 120)⟩⟩,⟨⟨Z281,Z3873,Z7470,Z281⟩,⟨(R u120 Z1224 120),(R Z4875 u78 78),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u121 Z2128 121),(R Z5697 u114 114),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2916 57),Z6508,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4112 u15 15) u79 79),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u90 Z1436 90),(R (R Z4977 u15 15) u79 79),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2321,Z5809,Z2321,Z2321⟩,⟨Z3072,Z6745,Z3072,Z3072⟩⟩,⟨⟨(R u96 Z803 96),Z4414,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R (R u96 Z1657 96) u128 128),Z5135,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2441,Z6060,Z2441,Z2441⟩,⟨Z3385,Z6934,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3718,Z7295,(R u4 Z153 4)⟩,⟨Z1114,(R (R (R Z4743 u15 15) u78 78) u79 79),Z1114,Z1114⟩,⟨(R u104 Z1965 104),Z5500,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u117 Z2741 117),Z6338,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3891,Z7578,(R u4 Z346 4)⟩,⟨(R u90 Z1320 90),(R Z4903 u78 78),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2212,Z5723,Z2212,Z2212⟩,⟨(R u121 Z2937 121),Z6574,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4166 u114 114),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1497,(R (R (R Z5006 u15 15) u79 79) u114 114),Z1497,Z1497⟩,⟨Z2350,(R Z5841 u114 114),Z2350,Z2350⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6776,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z917,(R Z4530 u114 114),Z917,Z917⟩,⟨(R Z1761 u114 114),Z5185,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2467,Z6110,Z2467,Z2467⟩,⟨Z3445,Z7053,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3757,Z7357,(R u68 Z170 68)⟩,⟨Z1146,(R Z4806 u78 78),Z1146,Z1146⟩,⟨(R u104 Z2012 104),(R Z5549 u106 106),(R u104 Z2012 104),(R u104 Z2012 104)⟩,⟨(R u53 Z2762 53),Z6406,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4030 u78 78),Z7692,(R u1 Z396 1)⟩,⟨Z1346,(R (R Z4925 u15 15) u79 79),Z1346,Z1346⟩,⟨Z2240,(R Z5754 u106 106),Z2240,Z2240⟩,⟨(R u121 Z2973 121),Z6634,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R Z4230 u114 114),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1553,(R (R Z5026 u15 15) u79 79),Z1553,Z1553⟩,⟨Z2366,Z5956,Z2366,Z2366⟩,⟨Z3237,Z6816,Z3237,Z3237⟩⟩,⟨⟨Z969,Z4592,Z969,Z969⟩,⟨Z1815,Z5283,Z1815,Z1815⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6178,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3538,Z7079,Z3538,Z3538⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3545,Z7113,(R u1 Z6 1)⟩,⟨(R u4 Z980 4),Z4604,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1827 4),Z5297,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2581,Z6190,Z2581,Z2581⟩⟩,⟨⟨Z175,Z3780,Z7373,Z175⟩,⟨Z1161,(R (R Z4839 u78 78) u106 106),Z1161,Z1161⟩,⟨Z2022,Z5564,Z2022,Z2022⟩,⟨(R u117 Z2787 117),Z6418,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4046 u78 78),Z7713,(R u65 Z422 65)⟩,⟨Z1367,(R (R Z4930 u15 15) u79 79),Z1367,Z1367⟩,⟨Z2247,(R Z5766 u106 106),Z2247,Z2247⟩,⟨(R u57 Z3001 57),Z6646,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z655,Z4250,Z655,Z655⟩,⟨(R (R Z1574 u15 15) u32 32),(R (R Z5031 u15 15) u79 79),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨Z2388,Z5974,Z2388,Z2388⟩,⟨(R Z3259 u128 128),Z6835,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3593,Z7185,(R u65 Z27 65)⟩,⟨(R u68 Z1016 68),Z4668,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u53 Z1874 53),Z5447,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2668,Z6246,Z2668,Z2668⟩⟩,⟨⟨Z242,Z3830,Z7430,Z242⟩,⟨Z1209,(R (R (R Z4862 u78 78) u106 106) u114 114),Z1209,Z1209⟩,⟨(R u120 (R u104 Z2073 104) 120),(R Z5670 u106 106),(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u117 Z2846 117),Z6466,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4088 u15 15) u79 79),Z7799,(R Z515 u15 15)⟩,⟨(R Z1418 u26 26),(R (R Z4964 u15 15) u79 79),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R Z2290 u106 106),Z5793,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 Z3039 121),Z6732,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z671,Z4368,Z671,Z671⟩,⟨(R u96 Z1637 96),(R (R Z5054 u15 15) u79 79),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2415,Z6032,Z2415,Z2415⟩,⟨Z3341,Z6893,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3671,Z7248,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1087,Z4726,Z1087,Z1087⟩,⟨Z1942,Z5481,Z1942,Z1942⟩,⟨(R u53 Z2726 53),Z6304,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z323,Z3878,Z7484,Z323⟩,⟨(R u57 Z1253 57),(R Z4882 u78 78),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2157,Z5707,Z2157,Z2157⟩,⟨(R u57 Z2926 57),Z6524,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4118 u15 15) u79 79),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1469,(R (R Z4994 u15 15) u79 79),Z1469,Z1469⟩,⟨Z2330,Z5818,Z2330,Z2330⟩,⟨(R Z3099 u128 128),Z6759,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u65 Z843 65),Z4480,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1698 65),(R Z5155 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2451 u79 79),Z6074,(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨Z3417,Z6967,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3727,Z7303,(R u68 Z159 68)⟩,⟨Z1124,(R (R (R Z4749 u15 15) u78 78) u79 79),Z1124,Z1124⟩,⟨Z1990,Z5508,Z1990,Z1990⟩,⟨(R u117 Z2747 117),Z6358,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u104 (R u68 Z367 68) 104),(R Z3984 u78 78),Z7593,(R u104 (R u68 Z367 68) 104)⟩,⟨(R u90 Z1329 90),(R (R Z4910 u15 15) u79 79),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨Z2221,Z5731,Z2221,Z2221⟩,⟨(R u121 Z2942 121),Z6588,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z607,Z4184,Z607,Z607⟩,⟨Z1509,(R (R (R Z5013 u15 15) u79 79) u106 106),Z1509,Z1509⟩,⟨Z2355,(R Z5854 u114 114),Z2355,Z2355⟩,⟨(R u64 Z3174 64),Z6784,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨Z942,(R Z4558 u106 106),Z942,Z942⟩,⟨Z1770,(R Z5212 u106 106),Z1770,Z1770⟩,⟨Z2484,Z6130,Z2484,Z2484⟩,⟨Z3471,Z7059,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3550,Z7124,(R u1 Z13 1)⟩,⟨(R u4 Z987 4),Z4620,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1838 4),Z5306,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2623,Z6206,Z2623,Z2623⟩⟩,⟨⟨(R u1 Z188 1),Z3787,Z7392,(R u1 Z188 1)⟩,⟨Z1172,(R (R Z4843 u78 78) u114 114),Z1172,Z1172⟩,⟨(R u104 Z2058 104),Z5571,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u53 Z2818 53),Z6432,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4054 u15 15) u79 79),Z7728,(R u65 Z430 65)⟩,⟨Z1375,(R (R Z4935 u15 15) u79 79),Z1375,Z1375⟩,⟨Z2256,(R Z5771 u106 106),Z2256,Z2256⟩,⟨(R u57 Z3011 57),Z6682,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z659,(R Z4330 u106 106),Z659,Z659⟩,⟨(R u96 Z1583 96),(R (R (R Z5036 u15 15) u79 79) u114 114),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R Z2398 u78 78),Z5984,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨(R u64 Z3265 64),Z6851,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3606,Z7197,(R u65 Z31 65)⟩,⟨(R u53 Z1038 53),(R Z4682 u114 114),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1900 117),Z5456,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2692 u56 56),Z6258,(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨Z250,Z3839,Z7448,Z250⟩,⟨(R u96 Z1213 96),(R (R Z4867 u78 78) u106 106),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u57 Z2086 57),Z5678,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u120 Z2892 120),Z6480,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z529,(R (R Z4096 u15 15) u79 79),Z7844,Z529⟩,⟨(R u90 Z1424 90),(R (R (R Z4969 u15 15) u79 79) u106 106),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2294 u106 106),Z5800,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3052,Z6736,Z3052,Z3052⟩⟩,⟨⟨Z773,Z4390,Z773,Z773⟩,⟨(R u96 Z1644 96),Z5090,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2429,Z6044,Z2429,Z2429⟩,⟨Z3355,Z6914,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3679,Z7261,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1100,(R (R (R Z4734 u15 15) u78 78) u79 79),Z1100,Z1100⟩,⟨Z1949,Z5489,Z1949,Z1949⟩,⟨(R u53 Z2732 53),Z6314,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z332 u79 79),Z3882,Z7522,(R Z332 u79 79)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z4892 u78 78) u114 114),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2189,(R Z5715 u106 106),Z2189,Z2189⟩,⟨(R u121 Z2930 121),Z6549,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4130,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1473,(R (R Z4999 u15 15) u79 79),Z1473,Z1473⟩,⟨Z2342,(R Z5826 u114 114),Z2342,Z2342⟩,⟨(R Z3103 u128 128),Z6766,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z864,Z4496,Z864,Z864⟩,⟨Z1718,Z5165,Z1718,Z1718⟩,⟨Z2455,Z6086,Z2455,Z2455⟩,⟨Z3424,Z6997,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3735,Z7327,(R u68 Z163 68)⟩,⟨Z1128,(R Z4763 u78 78),Z1128,Z1128⟩,⟨(R Z2001 u40 40),Z5531,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u117 Z2751 117),Z6374,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4002 u78 78),Z7627,(R u68 Z377 68)⟩,⟨(R u90 Z1336 90),(R (R Z4914 u15 15) u79 79),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2228,(R Z5738 u114 114),Z2228,Z2228⟩,⟨Z2946,Z6602,Z2946,Z2946⟩⟩,⟨⟨(R Z622 u15 15),Z4198,(R Z622 u15 15),(R Z622 u15 15)⟩,⟨(R u96 Z1528 96),(R (R (R Z5018 u15 15) u79 79) u106 106),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2359,(R Z5862 u114 114),Z2359,Z2359⟩,⟨(R Z3207 u128 128),Z6791,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z952,(R (R Z4568 u106 106) u114 114),Z952,Z952⟩,⟨Z1788,Z5249,Z1788,Z1788⟩,⟨(R u104 Z2491 104),Z6150,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3495,Z7069,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3578,Z7154,(R u1 Z18 1)⟩,⟨(R u68 Z1002 68),Z4644,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1854 68),Z5419,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2645,Z6220,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z208 65),Z3799,Z7407,(R u65 Z208 65)⟩,⟨Z1178,(R (R Z4849 u78 78) u106 106),Z1178,Z1178⟩,⟨(R u120 (R u104 Z2064 104) 120),Z5656,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u53 Z2822 53),Z6440,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z461 u26 26),(R (R Z4066 u15 15) u79 79),Z7750,(R Z461 u26 26)⟩,⟨Z1388,(R (R Z4955 u15 15) u79 79),Z1388,Z1388⟩,⟨Z2273,(R (R Z5777 u106 106) u114 114),Z2273,Z2273⟩,⟨(R u57 Z3015 57),Z6702,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z663,Z4344,Z663,Z663⟩,⟨Z1590,(R (R Z5041 u15 15) u79 79),Z1590,Z1590⟩,⟨Z2402,Z5998,Z2402,Z2402⟩,⟨(R u64 (R (R Z3286 u32 32) u56 56) 64),Z6865,(R u64 (R (R Z3286 u32 32) u56 56) 64),(R u64 (R (R Z3286 u32 32) u56 56) 64)⟩⟩⟩,⟨⟨⟨Z35,Z3633,Z7217,Z35⟩,⟨(R u117 Z1059 117),(R Z4692 u114 114),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1909 117),Z5463,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2700,Z6278,Z2700,Z2700⟩⟩,⟨⟨(R Z276 u78 78),Z3861,Z7463,(R Z276 u78 78)⟩,⟨(R u96 Z1219 96),(R Z4871 u78 78),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u121 Z2123 121),Z5686,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u120 (R u104 Z2901 104) 120),Z6498,(R u120 (R u104 Z2901 104) 120),(R u120 (R u104 Z2901 104) 120)⟩⟩,⟨⟨(R Z545 u79 79),(R (R Z4102 u15 15) u79 79),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u96 (R u90 Z1431 90) 96),(R (R (R Z4973 u15 15) u79 79) u114 114),(R u96 (R u90 Z1431 90) 96),(R u96 (R u90 Z1431 90) 96)⟩,⟨Z2318,(R Z5805 u114 114),Z2318,Z2318⟩,⟨(R u64 Z3069 64),Z6740,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),(R Z4400 u114 114),(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨(R (R u96 Z1654 96) u128 128),Z5112,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2435,Z6054,Z2435,Z2435⟩,⟨Z3376,Z6924,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3712,Z7287,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1108,(R (R (R Z4740 u15 15) u78 78) u79 79),Z1108,Z1108⟩,⟨(R u104 Z1954 104),(R Z5496 u114 114),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u117 Z2738 117),Z6330,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3886,Z7562,(R u4 Z339 4)⟩,⟨(R u121 Z1280 121),(R Z4897 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2200,(R Z5719 u114 114),Z2200,Z2200⟩,⟨(R u121 Z2934 121),Z6560,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4154,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1487,(R (R Z5003 u15 15) u79 79),Z1487,Z1487⟩,⟨Z2347,Z5836,Z2347,Z2347⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6770,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u90 Z895 90),Z4508,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1736,Z5176,Z1736,Z1736⟩,⟨Z2461,Z6094,Z2461,Z2461⟩,⟨Z3430,Z7042,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3741,Z7344,(R u68 Z167 68)⟩,⟨Z1135,(R Z4777 u78 78),Z1135,Z1135⟩,⟨(R u104 Z2007 104),Z5541,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u53 Z2759 53),Z6394,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4022 u78 78),Z7656,(R u1 Z389 1)⟩,⟨(R u90 Z1340 90),(R (R Z4920 u15 15) u79 79),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2237,Z5751,Z2237,Z2237⟩,⟨(R u57 Z2951 57),Z6618,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4216 u106 106),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u96 (R u90 Z1537 90) 96),(R (R Z5022 u15 15) u79 79),(R u96 (R u90 Z1537 90) 96),(R u96 (R u90 Z1537 90) 96)⟩,⟨Z2363,Z5872,Z2363,Z2363⟩,⟨(R u64 Z3216 64),Z6810,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨Z966,(R Z4580 u106 106),Z966,Z966⟩,⟨Z1808,Z5267,Z1808,Z1808⟩,⟨(R Z2503 u128 128),Z6162,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3503,Z7073,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3585,Z7175,(R u65 Z23 65)⟩,⟨(R u68 Z1010 68),(R Z4652 u114 114),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u104 (R u68 Z1862 68) 104),Z5426,(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨Z2661,Z6234,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z218 65),Z3806,Z7418,(R u65 Z218 65)⟩,⟨Z1182,(R Z4858 u78 78),Z1182,Z1182⟩,⟨(R u120 (R u104 Z2068 104) 120),(R Z5665 u106 106),(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨(R u120 (R u117 Z2836 117) 120),Z6454,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u90 Z469 90),(R (R Z4078 u15 15) u79 79),Z7772,(R u90 Z469 90)⟩,⟨Z1392,(R (R Z4959 u15 15) u79 79),Z1392,Z1392⟩,⟨Z2278,(R Z5786 u106 106),Z2278,Z2278⟩,⟨(R u121 Z3029 121),Z6719,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨Z667,Z4358,Z667,Z667⟩,⟨(R Z1605 u79 79),(R (R (R Z5046 u15 15) u79 79) u114 114),(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨Z2407,Z6016,Z2407,Z2407⟩,⟨Z3327,Z6879,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3644,Z7235,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1067 117),Z4706,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1917 117),Z5476,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R Z2716 u114 114),Z6294,(R Z2716 u114 114),(R Z2716 u114 114)⟩⟩,⟨⟨Z291,Z3874,Z7479,Z291⟩,⟨(R u120 (R u96 Z1226 96) 120),(R Z4876 u78 78),(R u120 (R u96 Z1226 96) 120),(R u120 (R u96 Z1226 96) 120)⟩,⟨Z2141,Z5700,Z2141,Z2141⟩,⟨(R u57 Z2917 57),Z6514,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4113 u15 15) u79 79),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 Z1438 96),(R (R Z4978 u15 15) u79 79),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2322,Z5810,Z2322,Z2322⟩,⟨Z3076,Z6746,Z3076,Z3076⟩⟩,⟨⟨(R u96 Z804 96),Z4416,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R (R u96 Z1658 96) u128 128),Z5137,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2444,Z6062,Z2444,Z2444⟩,⟨Z3386,Z6941,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3719,Z7296,(R u4 Z154 4)⟩,⟨Z1116,(R (R (R Z4744 u15 15) u78 78) u79 79),Z1116,Z1116⟩,⟨(R u104 Z1966 104),Z5501,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u117 Z2742 117),Z6340,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z351 4),Z3915,Z7579,(R u4 Z351 4)⟩,⟨(R u90 Z1325 90),(R (R Z4904 u15 15) u79 79),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2215,Z5724,Z2215,Z2215⟩,⟨(R u121 Z2938 121),Z6582,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4167 u114 114),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1498,(R (R Z5009 u15 15) u79 79),Z1498,Z1498⟩,⟨Z2351,(R Z5842 u114 114),Z2351,Z2351⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6780,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z935,Z4548,Z935,Z935⟩,⟨(R (R Z1762 u106 106) u114 114),Z5186,(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨(R u64 Z2470 64),Z6114,(R u64 Z2470 64),(R u64 Z2470 64)⟩,⟨Z3451,Z7055,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3763,Z7358,(R u68 Z171 68)⟩,⟨Z1151,(R Z4810 u78 78),Z1151,Z1151⟩,⟨(R u104 Z2013 104),Z5552,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u53 Z2763 53),Z6408,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4032 u78 78),Z7693,(R u1 Z398 1)⟩,⟨Z1347,(R (R Z4926 u15 15) u79 79),Z1347,Z1347⟩,⟨Z2241,(R Z5758 u106 106),Z2241,Z2241⟩,⟨(R u121 (R u90 Z2976 90) 121),Z6638,(R u121 (R u90 Z2976 90) 121),(R u121 (R u90 Z2976 90) 121)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4232 u114 114),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1564,(R (R Z5027 u15 15) u79 79),Z1564,Z1564⟩,⟨Z2367,Z5958,Z2367,Z2367⟩,⟨Z3254,Z6824,Z3254,Z3254⟩⟩,⟨⟨Z970,Z4593,Z970,Z970⟩,⟨Z1816,Z5284,Z1816,Z1816⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6182,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3539,Z7080,Z3539,Z3539⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3546,Z7114,(R u1 Z7 1)⟩,⟨(R u4 Z982 4),Z4612,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1828 4),(R Z5301 u114 114),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2582,Z6194,Z2582,Z2582⟩⟩,⟨⟨(R u1 Z176 1),Z3782,Z7379,(R u1 Z176 1)⟩,⟨Z1163,(R Z4840 u78 78),Z1163,Z1163⟩,⟨Z2023,(R Z5566 u114 114),Z2023,Z2023⟩,⟨(R u117 Z2788 117),Z6422,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4048 u78 78),Z7723,(R u65 Z424 65)⟩,⟨Z1370,(R (R (R Z4931 u15 15) u79 79) u114 114),Z1370,Z1370⟩,⟨Z2248,(R Z5767 u106 106),Z2248,Z2248⟩,⟨(R u57 Z3002 57),Z6673,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z656,Z4252,Z656,Z656⟩,⟨(R (R Z1576 u15 15) u32 32),(R (R Z5033 u15 15) u79 79),(R (R Z1576 u15 15) u32 32),(R (R Z1576 u15 15) u32 32)⟩,⟨(R Z2395 u106 106),Z5978,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R Z3260 u128 128),Z6839,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3594,Z7189,(R u65 Z28 65)⟩,⟨Z1023,Z4672,Z1023,Z1023⟩,⟨(R u53 Z1877 53),Z5451,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2680,Z6250,Z2680,Z2680⟩⟩,⟨⟨Z243,Z3833,Z7435,Z243⟩,⟨(R u96 Z1210 96),(R (R Z4863 u78 78) u106 106),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u120 (R u104 Z2076 104) 120),(R Z5671 u106 106),(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u117 Z2847 117),Z6468,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z517,(R (R Z4090 u15 15) u79 79),Z7808,Z517⟩,⟨(R Z1419 u32 32),(R (R Z4965 u15 15) u79 79),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R Z2291 u106 106),Z5794,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u121 Z3040 121),Z6733,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨Z672,Z4374,Z672,Z672⟩,⟨(R u96 Z1638 96),(R (R Z5055 u15 15) u79 79),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2418,Z6034,Z2418,Z2418⟩,⟨Z3351,Z6897,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3674,Z7252,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1088,Z4728,Z1088,Z1088⟩,⟨(R Z1945 u40 40),Z5483,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u53 Z2728 53),Z6306,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z328 u79 79),Z3879,Z7499,(R Z328 u79 79)⟩,⟨(R u57 Z1254 57),(R Z4887 u78 78),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2159,(R Z5709 u106 106),Z2159,Z2159⟩,⟨(R u57 Z2927 57),Z6526,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4119 u15 15) u79 79),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1470,(R (R Z4995 u15 15) u79 79),Z1470,Z1470⟩,⟨Z2332,Z5821,Z2332,Z2332⟩,⟨(R Z3100 u128 128),Z6760,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u65 Z849 65),Z4482,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1700 65),(R Z5156 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2452 u79 79),Z6076,(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3418,Z6975,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3729,Z7304,(R u68 Z160 68)⟩,⟨Z1125,(R (R (R Z4750 u15 15) u78 78) u79 79),Z1125,Z1125⟩,⟨Z1992,Z5525,Z1992,Z1992⟩,⟨(R u117 Z2748 117),Z6362,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z371 68),(R Z3990 u78 78),Z7600,(R u68 Z371 68)⟩,⟨(R u90 Z1330 90),(R (R (R Z4911 u15 15) u79 79) u106 106),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2222,(R Z5732 u114 114),Z2222,Z2222⟩,⟨(R u121 Z2943 121),Z6590,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z609,Z4186,Z609,Z609⟩,⟨Z1510,(R (R (R Z5014 u15 15) u79 79) u106 106),Z1510,Z1510⟩,⟨Z2356,(R Z5855 u114 114),Z2356,Z2356⟩,⟨Z3183,Z6788,Z3183,Z3183⟩⟩,⟨⟨Z944,(R Z4562 u106 106),Z944,Z944⟩,⟨Z1773,Z5215,Z1773,Z1773⟩,⟨(R u104 Z2485 104),Z6134,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3473,Z7063,Z3473,Z3473⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3574,Z7133,(R u1 Z14 1)⟩,⟨(R u4 Z989 4),Z4624,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1848 68),Z5310,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2634,Z6208,Z2634,Z2634⟩⟩,⟨⟨(R u65 Z202 65),Z3789,Z7393,(R u65 Z202 65)⟩,⟨Z1174,(R Z4846 u78 78),Z1174,Z1174⟩,⟨(R u120 (R u104 Z2059 104) 120),(R Z5575 u114 114),(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨(R u53 Z2819 53),Z6434,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4056 u15 15) u79 79),Z7730,(R u65 Z431 65)⟩,⟨Z1377,(R (R Z4936 u15 15) u79 79),Z1377,Z1377⟩,⟨Z2258,(R Z5772 u106 106),Z2258,Z2258⟩,⟨(R u57 Z3012 57),Z6690,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z660,Z4334,Z660,Z660⟩,⟨(R u96 Z1584 96),(R (R Z5037 u15 15) u79 79),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R (R Z2399 u78 78) u106 106),Z5986,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨(R u64 Z3267 64),Z6852,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3611,Z7198,(R u65 Z32 65)⟩,⟨(R u117 Z1053 117),(R Z4686 u114 114),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1903 117),Z5457,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u120 Z2697 120),Z6262,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨Z254,Z3840,Z7449,Z254⟩,⟨(R u96 Z1216 96),(R Z4868 u78 78),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u57 Z2089 57),Z5679,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u120 (R u104 Z2895 104) 120),Z6482,(R u120 (R u104 Z2895 104) 120),(R u120 (R u104 Z2895 104) 120)⟩⟩,⟨⟨(R Z540 u79 79),(R (R (R Z4097 u15 15) u79 79) u114 114),Z7846,(R Z540 u79 79)⟩,⟨(R u96 Z1425 96),(R (R Z4970 u15 15) u79 79),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2295,Z5801,Z2295,Z2295⟩,⟨(R u64 Z3057 64),Z6737,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z4394,(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u96 Z1646 96),Z5095,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2430,Z6046,Z2430,Z2430⟩,⟨Z3357,Z6917,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3684,Z7263,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1101,(R (R (R Z4736 u15 15) u78 78) u79 79),Z1101,Z1101⟩,⟨(R Z1950 u40 40),Z5492,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u53 Z2735 53),Z6316,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z333 u79 79),Z3883,Z7535,(R Z333 u79 79)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z4893 u78 78) u114 114),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2194,(R Z5716 u106 106),Z2194,Z2194⟩,⟨(R u121 Z2931 121),Z6550,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4134,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1476,(R (R Z5000 u15 15) u79 79),Z1476,Z1476⟩,⟨Z2344,(R Z5827 u114 114),Z2344,Z2344⟩,⟨(R Z3104 u128 128),Z6767,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z877,Z4502,Z877,Z877⟩,⟨Z1726,Z5169,Z1726,Z1726⟩,⟨(R u64 Z2457 64),Z6088,(R u64 Z2457 64),(R u64 Z2457 64)⟩,⟨Z3425,Z7005,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3737,Z7328,(R u68 Z164 68)⟩,⟨Z1129,(R Z4765 u78 78),Z1129,Z1129⟩,⟨Z2003,Z5535,Z2003,Z2003⟩,⟨(R u117 Z2752 117),Z6382,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u104 (R u68 Z378 68) 104),(R (R Z4010 u78 78) u106 106),Z7639,(R u104 (R u68 Z378 68) 104)⟩,⟨(R u90 Z1337 90),(R (R (R Z4915 u15 15) u79 79) u114 114),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2233,(R Z5741 u114 114),Z2233,Z2233⟩,⟨(R u57 Z2947 57),Z6610,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z623 u15 15),Z4206,(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R u96 Z1530 96),(R (R (R Z5019 u15 15) u79 79) u106 106),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2360,Z5866,Z2360,Z2360⟩,⟨(R Z3208 u128 128),Z6802,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z954,(R Z4570 u106 106),Z954,Z954⟩,⟨Z1789,Z5256,Z1789,Z1789⟩,⟨Z2493,Z6154,Z2493,Z2493⟩,⟨Z3498,Z7070,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3581,Z7163,(R u65 Z20 65)⟩,⟨(R u68 Z1004 68),Z4648,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u104 (R u68 Z1857 68) 104),Z5420,(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨Z2649,Z6222,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z212 65),Z3801,Z7408,(R u65 Z212 65)⟩,⟨Z1179,(R Z4850 u78 78),Z1179,Z1179⟩,⟨(R u104 Z2065 104),Z5661,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6442,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨Z462,(R (R Z4068 u15 15) u79 79),Z7759,Z462⟩,⟨Z1389,(R (R (R Z4956 u15 15) u79 79) u106 106),Z1389,Z1389⟩,⟨Z2274,(R (R Z5778 u106 106) u114 114),Z2274,Z2274⟩,⟨(R u121 Z3026 121),Z6713,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z664,(R Z4346 u114 114),Z664,Z664⟩,⟨Z1592,(R (R (R Z5042 u15 15) u79 79) u114 114),Z1592,Z1592⟩,⟨Z2403,Z6002,Z2403,Z2403⟩,⟨(R u64 (R (R Z3290 u32 32) u56 56) 64),Z6874,(R u64 (R (R Z3290 u32 32) u56 56) 64),(R u64 (R (R Z3290 u32 32) u56 56) 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3637,Z7218,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1062 117),Z4698,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1911 117),(R Z5466 u106 106),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2701,Z6280,Z2701,Z2701⟩⟩,⟨⟨(R Z279 u78 78),Z3866,Z7464,(R Z279 u78 78)⟩,⟨(R u96 Z1222 96),(R Z4873 u78 78),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u121 Z2125 121),Z5691,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u120 (R u104 Z2904 104) 120),Z6502,(R u120 (R u104 Z2904 104) 120),(R u120 (R u104 Z2904 104) 120)⟩⟩,⟨⟨Z546,(R (R Z4104 u15 15) u79 79),Z546,Z546⟩,⟨(R u96 (R u90 Z1432 90) 96),(R (R Z4974 u15 15) u79 79),(R u96 (R u90 Z1432 90) 96),(R u96 (R u90 Z1432 90) 96)⟩,⟨Z2319,(R Z5806 u114 114),Z2319,Z2319⟩,⟨(R u64 Z3070 64),Z6743,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4402,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R (R u96 Z1655 96) u128 128),Z5114,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2438,Z6056,Z2438,Z2438⟩,⟨Z3382,Z6927,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3713,Z7290,(R u4 Z144 4)⟩,⟨Z1110,(R (R (R (R Z4741 u15 15) u78 78) u79 79) u106 106),Z1110,Z1110⟩,⟨(R u104 Z1961 104),(R Z5497 u114 114),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u117 Z2739 117),Z6334,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3887,Z7574,(R u4 Z340 4)⟩,⟨(R u90 Z1315 90),(R Z4901 u78 78),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2207,Z5720,Z2207,Z2207⟩,⟨(R u121 Z2935 121),Z6562,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4158,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1495,(R (R Z5004 u15 15) u79 79),Z1495,Z1495⟩,⟨Z2348,Z5837,Z2348,Z2348⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6774,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u90 Z901 90),Z4520,(R u90 Z901 90),(R u90 Z901 90)⟩,⟨Z1738,Z5177,Z1738,Z1738⟩,⟨(R u64 Z2464 64),Z6102,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3441,Z7044,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3754,Z7348,(R u68 Z168 68)⟩,⟨Z1137,(R Z4781 u78 78),Z1137,Z1137⟩,⟨(R u104 Z2008 104),(R Z5544 u106 106),(R u104 Z2008 104),(R u104 Z2008 104)⟩,⟨(R u53 Z2760 53),Z6402,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4024 u78 78),Z7682,(R u1 Z392 1)⟩,⟨Z1341,(R (R Z4922 u15 15) u79 79),Z1341,Z1341⟩,⟨Z2238,Z5752,Z2238,Z2238⟩,⟨(R u57 Z2952 57),Z6620,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z4226,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R u96 (R u90 Z1539 90) 96),(R (R (R Z5023 u15 15) u79 79) u114 114),(R u96 (R u90 Z1539 90) 96),(R u96 (R u90 Z1539 90) 96)⟩,⟨Z2364,Z5923,Z2364,Z2364⟩,⟨(R u64 Z3219 64),Z6813,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z967,(R Z4584 u106 106),Z967,Z967⟩,⟨Z1813,(R Z5275 u106 106),Z1813,Z1813⟩,⟨Z2507,Z6170,Z2507,Z2507⟩,⟨Z3505,Z7077,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3586,Z7179,(R u65 Z24 65)⟩,⟨(R u68 Z1012 68),Z4656,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u104 (R u68 Z1863 68) 104),Z5429,(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨Z2662,Z6236,Z2662,Z2662⟩⟩,⟨⟨(R u65 Z219 65),Z3808,Z7419,(R u65 Z219 65)⟩,⟨(R Z1205 u56 56),(R (R Z4859 u78 78) u106 106),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u120 (R u104 Z2070 104) 120),(R (R Z5666 u106 106) u114 114),(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨(R u117 Z2843 117),Z6460,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z4080 u15 15) u79 79),Z7787,(R (R Z488 u78 78) u106 106)⟩,⟨Z1393,(R (R (R Z4960 u15 15) u79 79) u114 114),Z1393,Z1393⟩,⟨Z2285,(R Z5787 u106 106),Z2285,Z2285⟩,⟨(R u121 Z3036 121),Z6722,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z668,Z4362,Z668,Z668⟩,⟨(R u96 Z1633 96),(R (R Z5048 u15 15) u79 79),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2409,Z6018,Z2409,Z2409⟩,⟨Z3331,Z6886,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3647,Z7238,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1069 117),Z4708,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1924,Z5478,Z1924,Z1924⟩,⟨(R u53 Z2722 53),Z6298,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z302 u15 15),Z3875,Z7480,(R Z302 u15 15)⟩,⟨(R u120 (R u96 Z1228 96) 120),(R (R Z4877 u78 78) u114 114),(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨Z2147,Z5701,Z2147,Z2147⟩,⟨(R u57 Z2918 57),Z6518,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4114 u15 15) u79 79),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 Z1439 96),(R (R Z4991 u15 15) u79 79),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2323,Z5815,Z2323,Z2323⟩,⟨Z3086,Z6751,Z3086,Z3086⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4418,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u1 Z1663 1),Z5146,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2448,Z6068,Z2448,Z2448⟩,⟨Z3388,Z6942,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3721,Z7297,(R u4 Z155 4)⟩,⟨Z1119,(R (R (R (R Z4745 u15 15) u78 78) u79 79) u114 114),Z1119,Z1119⟩,⟨Z1975,Z5502,Z1975,Z1975⟩,⟨(R u117 Z2743 117),Z6342,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z361 68),(R (R (R Z3976 u15 15) u78 78) u79 79),Z7584,(R u68 Z361 68)⟩,⟨(R u90 Z1326 90),(R (R Z4906 u15 15) u79 79),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2216,Z5725,Z2216,Z2216⟩,⟨(R u121 Z2939 121),Z6584,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4170,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1499,(R (R Z5010 u15 15) u79 79),Z1499,Z1499⟩,⟨Z2352,Z5845,Z2352,Z2352⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6781,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z938,Z4550,Z938,Z938⟩,⟨(R (R Z1763 u106 106) u114 114),Z5190,(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨(R u64 Z2473 64),Z6118,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3458,Z7056,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3775,Z7359,(R u68 Z172 68)⟩,⟨Z1155,(R Z4819 u78 78),Z1155,Z1155⟩,⟨Z2016,Z5557,Z2016,Z2016⟩,⟨(R u120 (R u117 Z2781 117) 120),Z6410,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4038 u78 78),Z7701,(R u65 Z415 65)⟩,⟨Z1349,(R (R (R Z4927 u15 15) u79 79) u106 106),Z1349,Z1349⟩,⟨Z2242,(R Z5759 u106 106),Z2242,Z2242⟩,⟨(R u121 (R u90 Z2979 90) 121),Z6640,(R u121 (R u90 Z2979 90) 121),(R u121 (R u90 Z2979 90) 121)⟩⟩,⟨⟨(R Z651 u79 79),Z4242,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1566,(R (R Z5028 u15 15) u79 79),Z1566,Z1566⟩,⟨Z2368,Z5962,Z2368,Z2368⟩,⟨Z3256,Z6825,Z3256,Z3256⟩⟩,⟨⟨(R u4 Z973 4),Z4596,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1817,Z5290,Z1817,Z1817⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6184,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3540,Z7096,Z3540,Z3540⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3547,Z7119,(R u1 Z9 1)⟩,⟨(R u4 Z984 4),Z4614,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1833 4),(R Z5302 u114 114),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2585,Z6198,Z2585,Z2585⟩⟩,⟨⟨(R u1 Z180 1),Z3784,Z7388,(R u1 Z180 1)⟩,⟨Z1167,(R Z4841 u78 78),Z1167,Z1167⟩,⟨Z2029,Z5567,Z2029,Z2029⟩,⟨(R u117 Z2789 117),Z6424,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4050 u15 15) u79 79),Z7724,(R u65 Z427 65)⟩,⟨Z1372,(R (R Z4932 u15 15) u79 79),Z1372,Z1372⟩,⟨Z2252,(R (R Z5768 u106 106) u114 114),Z2252,Z2252⟩,⟨(R u57 Z3003 57),Z6674,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z657,Z4314,Z657,Z657⟩,⟨(R u96 Z1580 96),(R (R Z5034 u15 15) u79 79),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R (R Z2396 u78 78) u106 106),Z5980,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨(R Z3261 u128 128),Z6843,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3595,Z7191,(R u65 Z29 65)⟩,⟨(R u53 Z1027 53),(R Z4674 u114 114),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u53 Z1879 53),Z5452,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2681,Z6254,Z2681,Z2681⟩⟩,⟨⟨Z248,Z3835,Z7439,Z248⟩,⟨Z1211,(R (R Z4865 u78 78) u106 106),Z1211,Z1211⟩,⟨(R u104 Z2078 104),Z5675,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u117 Z2848 117),Z6474,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R Z518 u15 15),(R (R Z4092 u15 15) u79 79),Z7812,(R Z518 u15 15)⟩,⟨(R (R Z1420 u26 26) u32 32),(R (R Z4967 u15 15) u79 79),(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨(R Z2292 u106 106),Z5795,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u121 Z3041 121),Z6734,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨Z676,(R Z4382 u106 106),Z676,Z676⟩,⟨(R u96 Z1640 96),(R (R Z5056 u15 15) u79 79),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R Z2423 u15 15),Z6036,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3352,Z6902,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3675,Z7253,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1090,Z4732,Z1090,Z1090⟩,⟨(R Z1946 u40 40),Z5487,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u53 Z2729 53),Z6310,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z329 u79 79),Z3880,Z7508,(R Z329 u79 79)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z4888 u78 78),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2161,(R Z5710 u106 106),Z2161,Z2161⟩,⟨(R u57 Z2928 57),Z6533,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4120 u15 15) u79 79),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1471,(R (R (R Z4996 u15 15) u79 79) u114 114),Z1471,Z1471⟩,⟨Z2334,Z5822,Z2334,Z2334⟩,⟨(R Z3101 u128 128),Z6761,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u65 Z851 65),Z4488,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1706,Z5158,Z1706,Z1706⟩,⟨(R Z2453 u79 79),Z6082,(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨Z3420,Z6977,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3732,Z7316,(R u68 Z161 68)⟩,⟨Z1126,(R Z4761 u78 78),Z1126,Z1126⟩,⟨Z1995,Z5529,Z1995,Z1995⟩,⟨(R u117 Z2749 117),Z6366,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z372 68),(R Z3992 u78 78),Z7601,(R u68 Z372 68)⟩,⟨(R u90 Z1331 90),(R (R Z4912 u15 15) u79 79),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2224,Z5733,Z2224,Z2224⟩,⟨(R u121 Z2944 121),Z6592,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z620 u15 15),Z4194,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1520,(R (R (R (R Z5015 u15 15) u79 79) u106 106) u114 114),Z1520,Z1520⟩,⟨Z2357,(R Z5856 u114 114),Z2357,Z2357⟩,⟨(R Z3205 u128 128),Z6789,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z948,(R Z4564 u106 106),Z948,Z948⟩,⟨Z1782,Z5220,Z1782,Z1782⟩,⟨Z2487,Z6138,Z2487,Z2487⟩,⟨Z3488,Z7064,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3575,Z7141,(R u1 Z15 1)⟩,⟨(R u4 Z990 4),(R Z4626 u114 114),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u104 (R u68 Z1851 68) 104),Z5311,(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨Z2635,Z6214,Z2635,Z2635⟩⟩,⟨⟨(R u65 Z206 65),Z3792,Z7399,(R u65 Z206 65)⟩,⟨Z1176,(R Z4847 u78 78),Z1176,Z1176⟩,⟨(R u104 Z2061 104),(R Z5576 u114 114),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u53 Z2820 53),Z6436,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z436,(R (R Z4062 u15 15) u79 79),Z7737,Z436⟩,⟨Z1379,(R (R Z4952 u15 15) u79 79),Z1379,Z1379⟩,⟨Z2264,(R Z5773 u106 106),Z2264,Z2264⟩,⟨(R u57 Z3013 57),Z6692,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z661,Z4338,Z661,Z661⟩,⟨(R u96 Z1586 96),(R (R Z5039 u15 15) u79 79),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R (R Z2400 u78 78) u106 106),Z5990,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R u64 Z3270 64),Z6853,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3613,Z7199,(R u65 Z33 65)⟩,⟨(R u117 Z1056 117),(R Z4688 u114 114),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1905 117),Z5461,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u120 Z2698 120),Z6266,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨Z264,Z3854,Z7450,Z264⟩,⟨(R u120 (R u96 Z1217 96) 120),(R Z4869 u78 78),(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨(R u57 Z2095 57),Z5680,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u120 (R u104 Z2897 104) 120),Z6484,(R u120 (R u104 Z2897 104) 120),(R u120 (R u104 Z2897 104) 120)⟩⟩,⟨⟨(R Z541 u79 79),(R (R (R Z4098 u15 15) u79 79) u114 114),Z7849,(R Z541 u79 79)⟩,⟨(R u96 Z1426 96),(R (R Z4971 u15 15) u79 79),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2299,(R Z5802 u114 114),Z2299,Z2299⟩,⟨(R u64 Z3063 64),Z6738,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R Z780 u15 15),Z4396,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u96 Z1649 96),Z5100,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2432,Z6050,Z2432,Z2432⟩,⟨Z3359,Z6919,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3707,Z7269,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1103,(R (R (R Z4737 u15 15) u78 78) u79 79),Z1103,Z1103⟩,⟨(R u104 Z1951 104),Z5493,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u53 Z2736 53),Z6318,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z334,Z3884,Z7542,Z334⟩,⟨(R u121 Z1274 121),(R Z4895 u78 78),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2196,Z5717,Z2196,Z2196⟩,⟨(R u121 Z2932 121),Z6554,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4142,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1479,(R (R Z5001 u15 15) u79 79),Z1479,Z1479⟩,⟨Z2345,Z5830,Z2345,Z2345⟩,⟨Z3105,Z6768,Z3105,Z3105⟩⟩,⟨⟨(R Z885 u26 26),Z4504,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1729,Z5170,Z1729,Z1729⟩,⟨Z2458,Z6090,Z2458,Z2458⟩,⟨Z3427,Z7038,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3738,Z7338,(R u68 Z165 68)⟩,⟨Z1132,(R Z4767 u78 78),Z1132,Z1132⟩,⟨(R u104 Z2004 104),Z5539,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2753,Z6386,Z2753,Z2753⟩⟩,⟨⟨(R u104 (R u68 Z379 68) 104),(R Z4013 u78 78),Z7643,(R u104 (R u68 Z379 68) 104)⟩,⟨(R u90 Z1338 90),(R (R Z4918 u15 15) u79 79),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2234,Z5745,Z2234,Z2234⟩,⟨(R u57 Z2948 57),Z6614,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z644,Z4212,Z644,Z644⟩,⟨(R u90 Z1531 90),(R (R (R Z5020 u15 15) u79 79) u106 106),(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨Z2361,Z5867,Z2361,Z2361⟩,⟨Z3209,Z6808,Z3209,Z3209⟩⟩,⟨⟨Z961,(R Z4572 u106 106),Z961,Z961⟩,⟨Z1797,Z5257,Z1797,Z1797⟩,⟨(R u104 Z2495 104),Z6158,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3500,Z7071,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3582,Z7167,(R u65 Z21 65)⟩,⟨(R u68 Z1006 68),(R Z4649 u114 114),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1859 68),Z5424,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2658,Z6224,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z213 65),Z3803,Z7412,(R u65 Z213 65)⟩,⟨Z1180,(R Z4851 u78 78),Z1180,Z1180⟩,⟨(R u120 (R u104 Z2066 104) 120),(R Z5663 u106 106),(R u120 (R u104 Z2066 104) 120),(R u120 (R u104 Z2066 104) 120)⟩,⟨(R u120 (R u117 Z2834 117) 120),Z6450,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R Z464 u26 26),(R (R Z4074 u15 15) u79 79),Z7763,(R Z464 u26 26)⟩,⟨Z1390,(R (R Z4957 u15 15) u79 79),Z1390,Z1390⟩,⟨Z2275,(R Z5781 u106 106),Z2275,Z2275⟩,⟨(R u121 Z3027 121),Z6716,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z665,Z4350,Z665,Z665⟩,⟨Z1594,(R (R (R Z5044 u15 15) u79 79) u114 114),Z1594,Z1594⟩,⟨Z2404,Z6010,Z2404,Z2404⟩,⟨Z3317,Z6876,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3641,Z7223,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1064 117),Z4700,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1913 117),(R Z5471 u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u120 Z2709 120),Z6282,(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨(R Z280 u78 78),Z3868,Z7469,(R Z280 u78 78)⟩,⟨(R u120 (R u96 Z1223 96) 120),(R Z4874 u78 78),(R u120 (R u96 Z1223 96) 120),(R u120 (R u96 Z1223 96) 120)⟩,⟨(R u121 Z2126 121),Z5692,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R u120 Z2907 120) u128 128),Z6506,(R (R u120 Z2907 120) u128 128),(R (R u120 Z2907 120) u128 128)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4110 u15 15) u79 79),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 (R u90 Z1433 90) 96),(R (R Z4976 u15 15) u79 79),(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,⟨Z2320,Z5808,Z2320,Z2320⟩,⟨(R u64 Z3071 64),Z6744,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R Z784 u32 32),Z4410,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R (R u96 Z1656 96) u128 128),Z5131,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2439,Z6058,Z2439,Z2439⟩,⟨Z3384,Z6928,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3716,Z7294,(R u4 Z152 4)⟩,⟨Z1113,(R (R (R Z4742 u15 15) u78 78) u79 79),Z1113,Z1113⟩,⟨(R u104 Z1963 104),(R Z5498 u114 114),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u117 Z2740 117),Z6336,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3890,Z7576,(R u4 Z345 4)⟩,⟨(R u90 Z1316 90),(R Z4902 u78 78),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2210,Z5722,Z2210,Z2210⟩,⟨(R u121 Z2936 121),Z6570,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4162,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1496,(R (R Z5005 u15 15) u79 79),Z1496,Z1496⟩,⟨Z2349,(R Z5838 u114 114),Z2349,Z2349⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6775,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z913 u114 114),Z4528,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R Z1760 u106 106),(R Z5182 u114 114),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u64 Z2466 64),Z6106,(R u64 Z2466 64),(R u64 Z2466 64)⟩,⟨Z3443,Z7049,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3756,Z7349,(R u68 Z169 68)⟩,⟨Z1139,(R Z4783 u78 78),Z1139,Z1139⟩,⟨(R u104 Z2010 104),(R Z5548 u106 106),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u53 Z2761 53),Z6404,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4028 u78 78) u114 114),Z7688,(R u1 Z395 1)⟩,⟨Z1344,(R (R Z4923 u15 15) u79 79),Z1344,Z1344⟩,⟨Z2239,(R Z5753 u106 106),Z2239,Z2239⟩,⟨(R u57 Z2954 57),Z6622,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z4228,(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨(R u96 Z1541 96),(R (R Z5024 u15 15) u79 79),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2365,Z5954,Z2365,Z2365⟩,⟨(R u64 Z3221 64),Z6814,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z968,(R Z4586 u106 106),Z968,Z968⟩,⟨Z1814,Z5282,Z1814,Z1814⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6174,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3531,Z7078,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3589,Z7183,(R u65 Z25 65)⟩,⟨(R u68 Z1013 68),Z4662,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1864 68),Z5430,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2665,Z6238,Z2665,Z2665⟩⟩,⟨⟨Z225,Z3809,Z7423,Z225⟩,⟨(R (R Z1207 u32 32) u56 56),(R (R Z4860 u78 78) u106 106),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R u104 Z2071 104),(R Z5667 u106 106),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u117 Z2844 117),Z6462,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z493,(R (R (R Z4082 u15 15) u79 79) u106 106),Z7791,Z493⟩,⟨Z1394,(R (R Z4961 u15 15) u79 79),Z1394,Z1394⟩,⟨Z2287,(R Z5788 u106 106),Z2287,Z2287⟩,⟨(R u121 Z3037 121),Z6724,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z669,Z4364,Z669,Z669⟩,⟨(R u96 Z1634 96),(R (R Z5049 u15 15) u79 79),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2412,Z6022,Z2412,Z2412⟩,⟨Z3337,Z6888,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3649,Z7243,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1070,Z4722,Z1070,Z1070⟩,⟨Z1929,Z5479,Z1929,Z1929⟩,⟨(R u53 Z2724 53),Z6300,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R Z303 u15 15),Z3876,Z7481,(R Z303 u15 15)⟩,⟨Z1235,(R Z4878 u78 78),Z1235,Z1235⟩,⟨Z2151,Z5705,Z2151,Z2151⟩,⟨(R u57 Z2920 57),Z6520,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4115 u15 15) u79 79),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1447,(R (R (R Z4992 u15 15) u79 79) u106 106),Z1447,Z1447⟩,⟨Z2325,Z5816,Z2325,Z2325⟩,⟨Z3092,Z6754,Z3092,Z3092⟩⟩,⟨⟨(R u1 Z814 1),Z4420,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1689 65),Z5147,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2449 u79 79),Z6070,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3412,Z6952,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3722,Z7298,(R u4 Z157 4)⟩,⟨Z1121,(R (R (R Z4746 u15 15) u78 78) u79 79),Z1121,Z1121⟩,⟨Z1977,Z5506,Z1977,Z1977⟩,⟨(R u117 Z2744 117),Z6350,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z365 68),(R Z3978 u78 78),Z7588,(R u68 Z365 68)⟩,⟨(R u90 Z1327 90),(R (R Z4907 u15 15) u79 79),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2219,Z5729,Z2219,Z2219⟩,⟨(R u121 Z2940 121),Z6585,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z595,Z4178,Z595,Z595⟩,⟨Z1500,(R (R Z5011 u15 15) u79 79),Z1500,Z1500⟩,⟨Z2353,Z5846,Z2353,Z2353⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6782,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z940,Z4552,Z940,Z940⟩,⟨(R (R Z1764 u106 106) u114 114),Z5191,(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨Z2481,Z6122,Z2481,Z2481⟩,⟨Z3469,Z7057,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3776,Z7365,(R u68 Z173 68)⟩,⟨Z1156,(R Z4824 u78 78),Z1156,Z1156⟩,⟨Z2018,Z5558,Z2018,Z2018⟩,⟨(R u120 (R u117 Z2782 117) 120),Z6414,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4040 u78 78),Z7707,(R u65 Z418 65)⟩,⟨Z1358,(R (R Z4928 u15 15) u79 79),Z1358,Z1358⟩,⟨Z2243,(R Z5761 u106 106),Z2243,Z2243⟩,⟨Z2999,Z6642,Z2999,Z2999⟩⟩,⟨⟨Z653,Z4244,Z653,Z653⟩,⟨Z1568,(R (R Z5029 u15 15) u79 79),Z1568,Z1568⟩,⟨Z2376,Z5966,Z2376,Z2376⟩,⟨Z3257,Z6830,Z3257,Z3257⟩⟩,⟨⟨(R u4 Z976 4),(R Z4598 u114 114),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1818,(R Z5292 u114 114),Z1818,Z1818⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6186,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3542,Z7098,Z3542,Z3542⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30786 ok30786)
