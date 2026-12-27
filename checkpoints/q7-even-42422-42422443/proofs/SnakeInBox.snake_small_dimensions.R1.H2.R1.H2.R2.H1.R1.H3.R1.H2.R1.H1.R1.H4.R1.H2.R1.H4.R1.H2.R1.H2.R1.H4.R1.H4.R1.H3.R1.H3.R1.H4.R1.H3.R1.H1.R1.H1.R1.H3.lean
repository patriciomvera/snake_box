import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s22686 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260777) (lf 90117) (lf 90117)) (node (lf 15637749927) (lf 100063074762798) (lf 15637749927) (lf 15637749927)) (node (lf 15638077641) (lf 882808887701962812) (lf 15638077641) (lf 15638077641)) (lf 1941733)) (node (node (lf 1006739467) (lf 918833289090400308) (lf 1006739467) (lf 1006739467)) (node (lf 1482805) (lf 9371873829932193398836) (lf 1482805) (lf 1482805)) (node (lf 14027432081) (lf 6789140490831622602772) (lf 14027432081) (lf 14027432081)) (lf 8523800679)) (node (node (lf 7822230218758660702340) (lf 918828892587393068) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 864792845361676440) (lf 954865383637680186) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 12691900403601361141784) (lf 1044943972181000224) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3211535)) (node (node (lf 122606218043535) (lf 1144039660281905252) (lf 122606218043535) (lf 122606218043535)) (node (lf 4362543153) (lf 1026932873280389196) (lf 4362543153) (lf 4362543153)) (lf 134705812644005) (lf 3473723))) (node (node (node (lf 1335435) (lf 3424627) (lf 1335435) (lf 1335435)) (node (lf 26941055082509) (lf 112158239719470) (lf 26941055082509) (lf 26941055082509)) (node (lf 1679437) (lf 675616912067182604) (lf 1679437) (lf 1679437)) (lf 7449731119)) (node (node (lf 13758734477) (lf 864793392096739386) (lf 13758734477) (lf 13758734477)) (node (lf 9002857885867424759972) (lf 1035926878395613236) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1744981) (lf 7674737328758622568468) (lf 1744981) (lf 1744981)) (lf 8120901689)) (node (node (lf 1253401) (lf 981883685417205812) (lf 1253401) (lf 1253401)) (node (lf 35738222026797) (lf 1144016568390123578) (lf 35738222026797) (lf 35738222026797)) (node (lf 999919527894007962) (lf 6789194543922755797030) (lf 999919527894007962) (lf 999919527894007962)) (lf 3244315)) (node (node (lf 87650737709102135901454371) (lf 7084369473998944649260) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 14161584323) (lf 8486484175180238897236) (lf 14161584323) (lf 14161584323)) (lf 135805324288167) (lf 3293511))) (node (node (node (lf 319495) (lf 94568604295212) (lf 319495) (lf 319495)) (node (lf 26941189316623) (lf 126451891093550) (lf 26941189316623) (lf 26941189316623)) (node (lf 1062962225558880396) (lf 675618011578810382) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 974947)) (node (node (lf 5435957263) (lf 105562042662976) (lf 5435957263) (lf 5435957263)) (node (lf 101717107859607) (lf 8043735279319965663286) (lf 101717107859607) (lf 101717107859607)) (node (lf 1098997070630109332) (lf 7674701301061115166742) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 140203773386943)) (node (node (lf 14564139161) (lf 927847086958428224) (lf 14564139161) (lf 14564139161)) (node (lf 1548461) (lf 954868681635692608) (lf 1548461) (lf 1548461)) (node (lf 17114587343) (lf 8560172052492199690288) (lf 17114587343) (lf 17114587343)) (lf 3227943)) (node (node (lf 8412526040113556504708) (lf 864785693971841068) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670170696942895236) (lf 117655798153302) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 108807456308923179341512744) (lf 3490133))) (node (node (node (lf 1187975) (lf 1035922479140667397) (lf 1187975) (lf 1187975)) (node (lf 105564995944616) (lf 7600923348458071916596) (lf 105564995944616) (lf 105564995944616)) (node (lf 114912858267791) (lf 7674674275065304383502) (lf 114912858267791) (lf 114912858267791)) (lf 8121131093)) (node (node (lf 1812111379) (lf 117655797940229) (lf 1812111379) (lf 1812111379)) (node (lf 31339772813353) (lf 864793390553235514) (lf 31339772813353) (lf 31339772813353)) (node (lf 119311441649815) (lf 828759092217905184) (lf 119311441649815) (lf 119311441649815)) (lf 3416479)) (node (node (lf 10403094669) (lf 1144026466142371916) (lf 10403094669) (lf 10403094669)) (node (lf 140200686117047) (lf 1035933474928508992) (lf 140200686117047) (lf 140200686117047)) (node (lf 14899937488) (lf 8560181067388035842110) (lf 14899937488) (lf 14899937488)) (lf 3506485)) (node (node (lf 1035927981128999046) (lf 9371927868729675431980) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 5973286983) (lf 846753702403866636) (lf 5973286983) (lf 5973286983)) (lf 1941731) (lf 3244381)))) (node (node (node (node (lf 155659) (lf 3391851) (lf 155659) (lf 155659)) (node (lf 12416589993) (lf 102262634922030) (lf 12416589993) (lf 12416589993)) (node (lf 6107537483) (lf 103360737542204) (lf 6107537483) (lf 6107537483)) (lf 1941677)) (node (node (lf 9597722763) (lf 98964099989509) (lf 9597722763) (lf 9597722763)) (node (lf 31339638464533) (lf 954862085102796852) (lf 31339638464533) (lf 31339638464533)) (node (lf 6107603027) (lf 7305658332095684329492) (lf 6107603027) (lf 6107603027)) (lf 7986798647)) (node (node (lf 84023517546404981246148614) (lf 94568604106796) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 94905178124558541550600218) (lf 8486484160886587736122) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14564368585) (lf 6936768495413189017636) (lf 14564368585) (lf 14564368585)) (lf 3326223)) (node (node (lf 999903581552459926) (lf 139648580960376) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 106115691389105) (lf 112158240014412) (lf 106115691389105) (lf 106115691389105)) (lf 9003074085041039229092) (lf 3547567))) (node (node (node (lf 1597603) (lf 3252619) (lf 1597603) (lf 1597603)) (node (lf 90673421238059478307651596) (lf 981901273039798318) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 51132727140365) (lf 828739301008474124) (lf 51132727140365) (lf 51132727140365)) (lf 139654017630414)) (node (node (lf 9961593089371192508422) (lf 963872583899070522) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 34638441930791) (lf 7084387493895012302902) (lf 34638441930791) (lf 34638441930791)) (node (lf 51132995510293) (lf 792716001010778134) (lf 51132995510293) (lf 51132995510293)) (lf 1007707)) (node (node (lf 5972893719) (lf 1144013272002838580) (lf 5972893719) (lf 5972893719)) (node (lf 12953559227) (lf 8043699256020504772672) (lf 12953559227) (lf 12953559227)) (node (lf 52232909938767) (lf 8560118003799113007142) (lf 52232909938767) (lf 52232909938767)) (lf 3277089)) (node (node (lf 12013854883) (lf 819749698234925100) (lf 12013854883) (lf 12013854883)) (node (lf 8338874188302428700867) (lf 8486529211176512684116) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 9076870068535266394278) (lf 3457357))) (node (node (node (lf 1368199) (lf 113260301967438) (lf 1368199) (lf 1368199)) (node (lf 91277957880799342247591950) (lf 7084369478396991160372) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 44535523139599) (lf 7674521152677973508110) (lf 44535523139599) (lf 44535523139599)) (lf 2023669)) (node (node (lf 3288604689) (lf 105562176946240) (lf 3288604689) (lf 3288604689)) (node (lf 100617327796375) (lf 9371927874227233570870) (lf 100617327796375) (lf 100617327796375)) (node (lf 52232775721043) (lf 8560226081394077073430) (lf 52232775721043) (lf 52232775721043)) (lf 140203706269886)) (node (node (lf 1270064574753816586) (lf 1026926278760759360) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 69823350956091) (lf 963875880890449984) (lf 69823350956091) (lf 69823350956091)) (node (lf 122610245099679) (lf 1044931877553274928) (lf 122610245099679) (lf 122610245099679)) (lf 3375405)) (node (node (lf 88858040197222780681601030) (lf 918828890037256236) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 98531217785703672605851654) (lf 9371972930014716657754) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 128108541542568) (lf 3178841))) (node (node (node (lf 1187973) (lf 1144008872412823596) (lf 1187973) (lf 1187973)) (node (lf 864788446778294416) (lf 8412580087702768582708) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 8191291231262545068174) (lf 675621310113693716) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 7852433461)) (node (node (lf 10403111059) (lf 125353386180708) (lf 10403111059) (lf 10403111059)) (node (lf 35737953542169) (lf 8043699252721969889338) (lf 35737953542169) (lf 35737953542169)) (node (lf 135804653068439) (lf 936845484885409824) (lf 135804653068439) (lf 135804653068439)) (lf 3547567)) (node (node (lf 103364428988556) (lf 116558836662356) (lf 103364428988556) (lf 103364428988556)) (node (lf 140200551866527) (lf 1144019866925072448) (lf 140200551866527) (lf 140200551866527)) (node (lf 811075) (lf 8560226107782356140102) (lf 811075) (lf 811075)) (lf 3424567)) (node (node (lf 3288670247) (lf 9371972904725949218860) (lf 3288670247) (lf 3288670247)) (node (lf 7047028805) (lf 846761398985261082) (lf 7047028805) (lf 7047028805)) (lf 1958091) (lf 3375461)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539307) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3959791659) (lf 954868679756480558) (lf 3959791659) (lf 3959791659)) (node (lf 13758980291) (lf 1044959922079203408) (lf 13758980291) (lf 13758980291)) (lf 8523751535)) (node (node (lf 13624270987) (lf 1144013269854748677) (lf 13624270987) (lf 13624270987)) (node (lf 93091568025196665124454420) (lf 981883682330198068) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14295916739) (lf 7674638249566820237332) (lf 14295916739) (lf 14295916739)) (lf 17114783927)) (node (node (lf 118209782161559) (lf 105563719991342) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015911276699) (lf 8486529196882861523002) (lf 105015911276699) (lf 105015911276699)) (node (lf 52233044189211) (lf 6936804524210208047140) (lf 52233044189211) (lf 52233044189211)) (lf 3293461)) (node (node (lf 158331889188880) (lf 1026915279751725100) (lf 158331889188880) (lf 158331889188880)) (node (lf 106115624304824) (lf 954876378217087054) (lf 106115624304824) (lf 106115624304824)) (lf 65427989127207) (lf 3227973))) (node (node (node (lf 303109) (lf 3219847) (lf 303109) (lf 303109)) (node (lf 103915728511141) (lf 119854284357678) (lf 103915728511141) (lf 103915728511141)) (node (lf 100344827939107644646129676) (lf 7231916387398939181068) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 7584194641)) (node (node (lf 711647915559436422) (lf 102263507845178) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 34638307581975) (lf 9371783759039157452854) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311307530389) (lf 1044917583901622294) (lf 119311307530389) (lf 119311307530389)) (lf 1999036)) (node (node (lf 3825475609) (lf 100066162311222) (lf 3825475609) (lf 3825475609)) (node (lf 12685107373) (lf 9371864829330008408128) (lf 12685107373) (lf 12685107373)) (node (lf 1576329145188270158) (lf 7010591507102250238000) (lf 1576329145188270158) (lf 1576329145188270158)) (lf 3424547)) (node (node (lf 88253503491431971867082756) (lf 837764096207568940) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 55531042054213) (lf 1035944470044786772) (lf 55531042054213) (lf 55531042054213)) (lf 62129454243941) (lf 3490127))) (node (node (node (lf 598021) (lf 126454441500774) (lf 598021) (lf 598021)) (node (lf 35737416622125) (lf 819754096281436212) (lf 35737416622125) (lf 35737416622125)) (node (lf 43435743043599) (lf 1044913185855111182) (lf 43435743043599) (lf 43435743043599)) (lf 2023651)) (node (node (lf 11879456911) (lf 112158239719431) (lf 11879456911) (lf 11879456911)) (node (lf 7010591510958326464662) (lf 1035927977907241014) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48934106488855) (lf 8560081968405024210970) (lf 48934106488855) (lf 48934106488855)) (lf 8523751489)) (node (node (lf 14698111123) (lf 1144019869072605248) (lf 14698111123) (lf 14698111123)) (node (lf 34638576148527) (lf 8486484164185122619456) (lf 34638576148527) (lf 34638576148527)) (node (lf 122609976598687) (lf 7969876246530466807864) (lf 122609976598687) (lf 122609976598687)) (lf 3359023)) (node (node (lf 88859811120685952352403462) (lf 8043735273822407524396) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 127008023109831) (lf 1144034160576233562) (lf 127008023109831) (lf 127008023109831)) (lf 893027) (lf 3293529))) (node (node (node (lf 1253521) (lf 105562176487470) (lf 1253521) (lf 1253521)) (node (lf 3959873587) (lf 9371810779537410097204) (lf 3959873587) (lf 3959873587)) (node (lf 62127843434573) (lf 8559982885914686996500) (lf 62127843434573) (lf 62127843434573)) (lf 16443547861)) (node (node (lf 46732801122323) (lf 126451891093509) (lf 46732801122323) (lf 46732801122323)) (node (lf 94300641436780481776779288) (lf 918836586618650682) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 9076798002144061571222) (lf 855785088431357984) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3227913)) (node (node (lf 103364428988556) (lf 1144031963700510806) (lf 103364428988556) (lf 103364428988556)) (node (lf 1581121) (lf 9371900864724097204300) (lf 1581121) (lf 1581121)) (lf 1859779) (lf 3211577)) (node (node (lf 3825541157) (lf 1144008871808729132) (lf 3825541157) (lf 3825541157)) (node (lf 13490512069) (lf 846773493613166640) (lf 13490512069) (lf 13490512069)) (lf 1071986468854513834) (lf 3506533)))) (node (node (node (node (lf 1204359) (lf 3457393) (lf 1204359) (lf 1204359)) (node (lf 12550758539) (lf 1035933474257109038) (lf 12550758539) (lf 12550758539)) (node (lf 14698537163) (lf 666609712812425228) (lf 14698537163) (lf 14698537163)) (lf 7449927759)) (node (node (lf 9887797105876965343236) (lf 1035927978913873974) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 103916265447573) (lf 1026919678603984948) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430134419) (lf 828743701471100948) (lf 14430134419) (lf 14430134419)) (lf 66528440295513)) (node (node (lf 7895918115861830975622) (lf 819754098831573044) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 846779546229620890) (lf 1035930176393625658) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 122060489244874) (lf 7231970443788607258660) (lf 122060489244874) (lf 122060489244874)) (lf 3227927)) (node (node (lf 1297071879269580816) (lf 7084360466799689891884) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 4765294659) (lf 9371972923417646891086) (lf 4765294659) (lf 4765294659)) (lf 108202919607636519910162470) (lf 3162439))) (node (node (node (lf 1351813) (lf 3441023) (lf 1351813) (lf 1351813)) (node (lf 8707709976289488486564) (lf 125351842578478) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912724033677) (lf 882782498953134092) (lf 114912724033677) (lf 114912724033677)) (lf 7583965233)) (node (node (lf 1187857) (lf 963875882433953856) (lf 1187857) (lf 1187857)) (node (lf 101717107957927) (lf 9371810780636921724982) (lf 101717107957927) (lf 101717107957927)) (node (lf 134704738771093) (lf 7674638250666331865110) (lf 134704738771093) (lf 134704738771093)) (lf 8523735103)) (node (node (lf 12416393367) (lf 1035930179480633402) (lf 12416393367) (lf 12416393367)) (node (lf 12953559213) (lf 927847084408291392) (lf 12953559213) (lf 12953559213)) (node (lf 14967070879) (lf 8560118009296671146032) (lf 14967070879) (lf 14967070879)) (lf 3260709)) (node (node (lf 125906229502117) (lf 7822284272944942678060) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681115941660810297348) (lf 1144030862041350228) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 66528037642341) (lf 3342673))) (node (node (node (lf 335897) (lf 94566925844524) (lf 335897) (lf 335897)) (node (lf 35737416605737) (lf 837768494254080052) (lf 35737416605737) (lf 35737416605737)) (node (lf 114912858300615) (lf 6789194530728616263694) (lf 114912858300615) (lf 114912858300615)) (lf 1728691)) (node (node (lf 14027202705) (lf 116557293158484) (lf 14027202705) (lf 14027202705)) (node (lf 9076653869361651826838) (lf 7896071256936496496698) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511432038389123694614) (lf 792724797103849504) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3195139)) (node (node (lf 120407194820747) (lf 981896879556739148) (lf 120407194820747) (lf 120407194820747)) (node (lf 106115691405495) (lf 8486529200181396406336) (lf 106115691405495) (lf 106115691405495)) (node (lf 14967054545) (lf 1044936275599786040) (lf 14967054545) (lf 14967054545)) (lf 3522863)) (node (node (lf 127005875298467) (lf 9371900847131911159852) (lf 127005875298467) (lf 127005875298467)) (node (lf 8486466157489772093574) (lf 1144039658134306916) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 811051) (lf 3440987))) (node (node (node (lf 1646745) (lf 9060614190) (lf 1646745) (lf 1646745)) (node (lf 12550856883) (lf 918833288083767348) (lf 12550856883) (lf 12550856883)) (node (lf 12396576851988690042896) (lf 81370034733076) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 8523817079)) (node (node (lf 83418980840614172431630340) (lf 139647037456496) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 864792845495992488) (lf 9371873833230728282170) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1777753) (lf 103360267517984) (lf 1777753) (lf 1777753)) (lf 3195149)) (node (node (lf 122606218076311) (lf 1144034162723766362) (lf 122606218076311) (lf 122606218076311)) (node (lf 35738356162593) (lf 981896876469731404) (lf 35738356162593) (lf 35738356162593)) (lf 107598678076773038304280612) (lf 3326265)) (node (node (lf 7046897705) (lf 98963563118638) (lf 7046897705) (lf 7046897705)) (node (lf 14027399365) (lf 1044931878828441648) (lf 14027399365) (lf 14027399365)) (lf 7584194605) (lf 3424615))))) (node (node (node (node (node (lf 155653) (lf 3309929) (lf 155653) (lf 155653)) (node (lf 11879653541) (lf 1144014369366392878) (lf 11879653541) (lf 11879653541)) (node (lf 15638143177) (lf 891816086956720188) (lf 15638143177) (lf 15638143177)) (lf 15906676941)) (node (node (lf 1812045835) (lf 1035926877187244037) (lf 1812045835) (lf 1812045835)) (node (lf 29140480991253) (lf 8043735278220454035508) (lf 29140480991253) (lf 29140480991253)) (node (lf 941365585509941392) (lf 7231862348601457147924) (lf 941365585509941392) (lf 941365585509941392)) (lf 8523800663)) (node (node (lf 1237015) (lf 927836091842150444) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 9371900854828492554298) (lf 1531963) (lf 1531963)) (node (lf 14564384981) (lf 1044949469739221024) (lf 14564384981) (lf 14564384981)) (lf 3244303)) (node (node (lf 122608365592727) (lf 126454441377894) (lf 122608365592727) (lf 122608365592727)) (node (lf 4362543137) (lf 9371972922318135263308) (lf 4362543137) (lf 4362543137)) (lf 128108474179749) (lf 3506491))) (node (node (node (lf 1597579) (lf 3473779) (lf 1597579) (lf 1597579)) (node (lf 33538124849165) (lf 1144026463994478638) (lf 33538124849165) (lf 33538124849165)) (node (lf 51132458688581) (lf 7231799293808627335180) (lf 51132458688581) (lf 51132458688581)) (lf 17114718439)) (node (node (lf 7527046280383705464964) (lf 918836587625283642) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 9002857885867424759956) (lf 98964100481076) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 51133264076869) (lf 8560226080294565445652) (lf 51133264076869) (lf 51133264076869)) (lf 66527500640313)) (node (node (lf 1677910037) (lf 1026919681690992692) (lf 1677910037) (lf 1677910037)) (node (lf 33539064504365) (lf 1144016568390189114) (lf 33539064504365) (lf 33539064504365)) (node (lf 51133398294605) (lf 6936768496512700645414) (lf 51133398294605) (lf 51133398294605)) (lf 3178785)) (node (node (lf 11208532131) (lf 7527091331768779194412) (lf 11208532131) (lf 11208532131)) (node (lf 13624729795) (lf 981901274516242516) (lf 13624729795) (lf 13624729795)) (lf 128108608413863) (lf 3342663))) (node (node (node (lf 581639) (lf 10604306478) (lf 581639) (lf 581639)) (node (lf 34637904994319) (lf 8053981230) (lf 34637904994319) (lf 34637904994319)) (node (lf 1062963875027648652) (lf 6124994650483552600078) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 974899)) (node (node (lf 2214731789) (lf 105560632983559) (lf 2214731789) (lf 2214731789)) (node (lf 135802102669463) (lf 954863184077553718) (lf 135802102669463) (lf 135802102669463)) (node (lf 1098995421161226388) (lf 7674728322658879438870) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 140204243271902)) (node (node (lf 1269787) (lf 954868684722700352) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 954868682172563520) (lf 1564735) (lf 1564735)) (node (lf 14966972575) (lf 8560181059691454447664) (lf 14966972575) (lf 14966972575)) (lf 3260711)) (node (node (lf 8412526040113757855876) (lf 864785694508711980) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8412670172896167501956) (lf 1144031961552912470) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 108807751456828358694338600) (lf 3539285))) (node (node (node (lf 1253511) (lf 94566926385196) (lf 1253511) (lf 1253511)) (node (lf 97318323159184) (lf 7822284277342989189172) (lf 97318323159184) (lf 97318323159184)) (node (lf 122609439662223) (lf 846754801445732366) (lf 122609439662223) (lf 122609439662223)) (lf 8121131061)) (node (node (lf 1812127763) (lf 1035947767908483077) (lf 1812127763) (lf 1812127763)) (node (lf 66524279136309) (lf 864793391090106426) (lf 66524279136309) (lf 66524279136309)) (node (lf 135804250415255) (lf 855780690384781344) (lf 135804250415255) (lf 135804250415255)) (lf 3449251)) (node (node (lf 12684845205) (lf 1026933975342153806) (lf 12684845205) (lf 12684845205)) (node (lf 140200686117023) (lf 1035933475465379904) (lf 140200686117023) (lf 140200686117023)) (node (lf 1769680) (lf 7674737355146901635140) (lf 1769680) (lf 1769680)) (lf 3522869)) (node (node (lf 1035927981061849222) (lf 8486529189186280128556) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7047028807) (lf 846754801915494414) (lf 7047028807) (lf 7047028807)) (lf 1941707) (lf 3244383)))) (node (node (node (node (lf 286731) (lf 3441003) (lf 286731) (lf 286731)) (node (lf 15637815465) (lf 1144016568389681198) (lf 15637815465) (lf 15637815465)) (node (lf 6107553867) (lf 999902478013808700) (lf 6107553867) (lf 6107553867)) (lf 15906480301)) (node (node (lf 10403029131) (lf 98964972961844) (lf 10403029131) (lf 10403029131)) (node (lf 33538661720085) (lf 9371900851529957670964) (lf 33538661720085) (lf 33538661720085)) (node (lf 6107619411) (lf 7674593213570546450452) (lf 6107619411) (lf 6107619411)) (lf 7986667575)) (node (node (lf 10256777044238889312262) (lf 94568604172332) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 94905178115550791936065562) (lf 981886980865081402) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 14564368537) (lf 7231916400593078714404) (lf 14564368537) (lf 14564368537)) (lf 3178773)) (node (node (lf 999903581552459918) (lf 810742494416715820) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 106115557171377) (lf 1144026463994773580) (lf 106115557171377) (lf 106115557171377)) (lf 9003074083391570215076) (lf 3424579))) (node (node (node (lf 7158066364012550996100) (lf 3408249) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90673421238057828838834188) (lf 116555749425198) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 51132458639373) (lf 936825693675978764) (lf 51132458639373) (lf 51132458639373)) (lf 7584211049)) (node (node (lf 9961593105863934074886) (lf 981886982408585274) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 34638441930775) (lf 7527109351664846848054) (lf 34638441930775) (lf 34638441930775)) (node (lf 102762974726248130400632900) (lf 828744798566613014) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1007675)) (node (node (lf 2214797333) (lf 864791194616987702) (lf 2214797333) (lf 2214797333)) (node (lf 12953559227) (lf 8412634137495366893632) (lf 12953559227) (lf 12953559227)) (node (lf 69825364451415) (lf 7305766428382346068006) (lf 69825364451415) (lf 69825364451415)) (lf 3293473)) (node (node (lf 8338730055520019054755) (lf 7084387488397454164012) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1613893) (lf 1026937270790029396) (lf 1613893) (lf 1613893)) (lf 8781695141208057757862) (lf 3490125))) (node (node (node (lf 1630343) (lf 117658348478550) (lf 1630343) (lf 1630343)) (node (lf 91277957943850287122137102) (lf 7527091336166825705524) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 52232238784583) (lf 792711602964267022) (lf 52232238784583) (lf 52232238784583)) (lf 2007267)) (node (node (lf 5436088337) (lf 1144019867394883648) (lf 5436088337) (lf 5436088337)) (node (lf 105015642742935) (lf 1026920778115612726) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232775721031) (lf 7010510430214329516058) (lf 52232775721031) (lf 52232775721031)) (lf 1148553160883421374)) (node (node (lf 10671579275) (lf 1035933478015516736) (lf 10671579275) (lf 10671579275)) (node (lf 35738356211759) (lf 963875881427320896) (lf 35738356211759) (lf 35738356211759)) (node (lf 140202699612367) (lf 8560289146082511536176) (lf 140202699612367) (lf 140202699612367)) (lf 3440941)) (node (node (lf 88859811084653856798556166) (lf 9371864818334892130348) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98531217821732469624815622) (lf 1035947768579670106) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1049465172316979368) (lf 3211609))) (node (node (node (lf 1253509) (lf 98964972404782) (lf 1253509) (lf 1253509)) (node (lf 1466419) (lf 8486367063997741006900) (lf 1466419) (lf 1466419)) (node (lf 8781650092566125265038) (lf 6789077440436839301140) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 2007269)) (node (node (lf 12013723795) (lf 125353252028516) (lf 12013723795) (lf 12013723795)) (node (lf 66524816023605) (lf 8412634134196832010298) (lf 66524816023605) (lf 66524816023605)) (node (lf 135804116066455) (lf 96763197653024) (lf 135804116066455) (lf 135804116066455)) (lf 3383707)) (node (node (lf 10335977612) (lf 116558836727892) (lf 10335977612) (lf 10335977612)) (node (lf 140200551833759) (lf 9371873843126332932172) (lf 140200551833759) (lf 140200551833759)) (node (lf 811043) (lf 1044949469739319376) (lf 811043) (lf 811043)) (lf 3473719)) (node (node (lf 3825541159) (lf 1035922479812231212) (lf 3825541159) (lf 3825541159)) (node (lf 5973352521) (lf 103360737280032) (lf 5973352521) (lf 5973352521)) (lf 1958059) (lf 3391845)))) (node (node (node (node (lf 1138821) (lf 3285391) (lf 1138821) (lf 1138821)) (node (lf 3959808043) (lf 963875879145439278) (lf 3959808043) (lf 3959808043)) (node (lf 14698520779) (lf 639588115048153100) (lf 14698520779) (lf 14698520779)) (lf 7584211023)) (node (node (lf 13624369291) (lf 1144013269854748679) (lf 13624369291) (lf 13624369291)) (node (lf 101716973740197) (lf 981883682867068980) (lf 101716973740197) (lf 101716973740197)) (node (lf 14295916691) (lf 8560081965106489327636) (lf 14295916691) (lf 14295916691)) (lf 16577781975)) (node (node (lf 118209782145171) (lf 125354929586222) (lf 118209782145171) (lf 118209782145171)) (node (lf 855787295844221098) (lf 1026922977138868282) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 104576584825608357357961290) (lf 7231952429390097743908) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3326229)) (node (node (lf 158333969637400) (lf 94565516558380) (lf 158333969637400) (lf 158333969637400)) (node (lf 106115624304816) (lf 954876378753957966) (lf 106115624304816) (lf 106115624304816)) (lf 57731273252903) (lf 3260741))) (node (node (node (lf 565253) (lf 3416479) (lf 565253) (lf 565253)) (node (lf 130304007577765) (lf 119854821228590) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827939109294114897932) (lf 7674638245168773726220) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 7584161873)) (node (node (lf 7600770206283894702214) (lf 102263642062906) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 65425170161703) (lf 7822284278442500816950) (lf 65425170161703) (lf 65425170161703)) (node (lf 117112149942421) (lf 7674584207470803320854) (lf 117112149942421) (lf 117112149942421)) (lf 1933500)) (node (node (lf 5972959257) (lf 864793393640243258) (lf 5972959257) (lf 5972959257)) (node (lf 12685107373) (lf 8043708263219759530048) (lf 12685107373) (lf 12685107373)) (node (lf 14967070935) (lf 7305739412282139934768) (lf 14967070935) (lf 14967070935)) (lf 3178789)) (node (node (lf 88255274378863047984037892) (lf 837764096744439852) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 55531042086981) (lf 1035944470581657684) (lf 55531042086981) (lf 55531042086981)) (lf 66527500755045) (lf 3211601))) (node (node (node (lf 204817) (lf 10604306544) (lf 204817) (lf 204817)) (node (lf 62125695688749) (lf 7084387492795500675124) (lf 62125695688749) (lf 62125695688749)) (node (lf 52232104501263) (lf 6493992582353198022670) (lf 52232104501263) (lf 52232104501263)) (lf 2023635)) (node (node (lf 14026940559) (lf 1144026463994478597) (lf 14026940559) (lf 14026940559)) (node (lf 9076653869361651925158) (lf 100063612108854) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232641372183) (lf 8560226083593100328986) (lf 52232641372183) (lf 52232641372183)) (lf 8121098305)) (node (node (lf 14698373275) (lf 927853684028194892) (lf 14698373275) (lf 14698373275)) (node (lf 69823216705591) (lf 981890279399964736) (lf 69823216705591) (lf 69823216705591)) (node (lf 140202699579551) (lf 882806688208945208) (lf 140202699579551) (lf 140202699579551)) (lf 3408175)) (node (node (lf 100616656707747) (lf 8412670155297269645356) (lf 100616656707747) (lf 100616656707747)) (node (lf 7896134315035445444742) (lf 1035953266137808996) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1007725) (lf 3342681))) (node (node (node (lf 1384593) (lf 125353251864622) (lf 1384593) (lf 1384593)) (node (lf 12282405043) (lf 8412634130898297126964) (lf 12282405043) (lf 12282405043)) (node (lf 62127843434513) (lf 792714901499150356) (lf 62127843434513) (lf 62127843434513)) (lf 16443547829)) (node (node (lf 46732801155093) (lf 1144040757645852677) (lf 46732801155093) (lf 46732801155093)) (node (lf 101717107974313) (lf 9371864826031473524794) (lf 101717107974313) (lf 101717107974313)) (node (lf 9076770979996205891734) (lf 936849882931986464) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3260681)) (node (node (lf 12617678988) (lf 1026940572411920474) (lf 12617678988) (lf 12617678988)) (node (lf 35738356228145) (lf 963882477960216652) (lf 35738356228145) (lf 35738356228145)) (lf 1859747) (lf 3227961)) (node (node (lf 7046766629) (lf 1144008871808794668) (lf 7046766629) (lf 7046766629)) (node (lf 14027399367) (lf 1022431476434206768) (lf 14027399367) (lf 14027399367)) (lf 1941613) (lf 3539301)))) (node (node (node (node (lf 1335431) (lf 3482023) (lf 1335431) (lf 1335431)) (node (lf 1417261) (lf 105560632983598) (lf 1417261) (lf 1417261)) (node (lf 13893197963) (lf 6051198665889813790732) (lf 13893197963) (lf 13893197963)) (lf 7449927727)) (node (node (lf 81000834017446539126980612) (lf 100064618741814) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 101716973625493) (lf 1026919679140855860) (lf 101716973625493) (lf 101716973625493)) (node (lf 14698569923) (lf 8560117993903508357140) (lf 14698569923) (lf 14698569923)) (lf 66528440295481)) (node (node (lf 7896026202252887867526) (lf 864790095105359924) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 855786745484361882) (lf 1035930176930496570) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122060489244826) (lf 846766896073637924) (lf 122060489244826) (lf 122060489244826)) (lf 3277079)) (node (node (lf 2617548835) (lf 810742498443296812) (lf 2617548835) (lf 2617548835)) (node (lf 97322144410151951708749891) (lf 113257751642190) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 108203214782563297027211302) (lf 3211591))) (node (node (node (lf 1613957) (lf 3473791) (lf 1613957) (lf 1613957)) (node (lf 8707709976289488486540) (lf 125352379449390) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1062963875027697860) (lf 8560226075896518934540) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 111225344864161882050265136)) (node (node (lf 1140973581) (lf 1026926277083037760) (lf 1140973581) (lf 1140973581)) (node (lf 101717107957911) (lf 918834387058524214) (lf 101717107957911) (lf 101717107957911)) (node (lf 134704470204565) (lf 8560081966206000955414) (lf 134704470204565) (lf 134704470204565)) (lf 8523604031)) (node (node (lf 14563877015) (lf 102265185501242) (lf 14563877015) (lf 14563877015)) (node (lf 1581245) (lf 9371873836529263165504) (lf 1581245) (lf 1581245)) (node (lf 14967038159) (lf 8560145030894435418160) (lf 14967038159) (lf 14967038159)) (lf 3309861)) (node (node (lf 6641602578041397330052) (lf 8043645201829859950636) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 125908377247941) (lf 9371927891819419615318) (lf 125908377247941) (lf 125908377247941)) (lf 62129454227529) (lf 3375445))) (node (node (node (lf 598041) (lf 94567060062252) (lf 598041) (lf 598041)) (node (lf 35737416605713) (lf 837768494790950964) (lf 35737416605713) (lf 35737416605713)) (node (lf 114912858300559) (lf 7231916388498450808846) (lf 114912858300559) (lf 114912858300559)) (lf 1108019663920054450)) (node (node (lf 936845489248256140) (lf 116557293224020) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 9076653868811560468630) (lf 8043645209526441345082) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441748119) (lf 855775192826560544) (lf 119311441748119) (lf 119311441748119)) (lf 3227907)) (node (node (lf 120409073901723) (lf 1026932875830526028) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115691405471) (lf 1026926275673751616) (lf 106115691405471) (lf 106115691405471)) (node (lf 14899937488) (lf 882808887232200764) (lf 14899937488) (lf 14899937488)) (lf 3375413)) (node (node (lf 819747502366670982) (lf 9371909854331165917228) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1646665) (lf 1144039658134372452) (lf 1646665) (lf 1646665)) (lf 614443) (lf 3473755))) (node (node (node (lf 1646761) (lf 8926461998) (lf 1646761) (lf 1646761)) (node (lf 12550824099) (lf 9371864822732938641460) (lf 12550824099) (lf 12550824099)) (node (lf 12396716465226540187664) (lf 1044916484389994516) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 8121147495)) (node (node (lf 10182981059645284720644) (lf 139647037456504) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 864792845495992472) (lf 8043735281518988918842) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 66526426882133) (lf 891820483057057824) (lf 66526426882133) (lf 66526426882133)) (lf 3244301)) (node (node (lf 105014032031887) (lf 1035953269224816740) (lf 105014032031887) (lf 105014032031887)) (node (lf 4362592305) (lf 981896877006602316) (lf 4362592305) (lf 4362592305)) (lf 107598678058756990325784612) (lf 3359035)) (node (node (lf 11342766245) (lf 98964099989550) (lf 11342766245) (lf 11342766245)) (node (lf 14564270277) (lf 846777891659677752) (lf 14564270277) (lf 14564270277)) (lf 7315693645) (lf 3457383))))) (node (node (node (node (node (lf 90119) (lf 3342697) (lf 90119) (lf 90119)) (node (lf 12416524453) (lf 864793387331960878) (lf 12416524453) (lf 12416524453)) (node (lf 1663051) (lf 936852083230507068) (lf 1663051) (lf 1663051)) (lf 15906676909)) (node (node (lf 2885787659) (lf 98964972896308) (lf 2885787659) (lf 2885787659)) (node (lf 33538930286629) (lf 8412670159695316156468) (lf 33538930286629) (lf 33538930286629)) (node (lf 1728595) (lf 8560027921910960783380) (lf 1728595) (lf 1728595)) (lf 8523800631)) (node (node (lf 10256632912558071889926) (lf 981879287370694700) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 94905178124558541550665770) (lf 8486466146488078221370) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14564384969) (lf 127550328897568) (lf 14564384969) (lf 14564384969)) (lf 3260687)) (node (node (lf 855771350710796430) (lf 10604183664) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362477601) (lf 1035940072535146572) (lf 4362477601) (lf 4362477601)) (lf 134705543946405) (lf 3522875))) (node (node (node (lf 1335443) (lf 3506547) (lf 1335443) (lf 1335443)) (node (lf 90673421238059478307651620) (lf 1035941170838618158) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 51132727140421) (lf 8559964867118130970636) (lf 51132727140421) (lf 51132727140421)) (lf 16040911055)) (node (node (lf 43433863553039) (lf 927843786880041018) (lf 43433863553039) (lf 43433863553039)) (node (lf 9002857885867424645268) (lf 1144013269855240244) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 51133264076821) (lf 6051225692985136201750) (lf 51133264076821) (lf 51133264076821)) (lf 113643491687329514818043960)) (node (node (lf 2214797335) (lf 98966650617908) (lf 2214797335) (lf 2214797335)) (node (lf 35738221977645) (lf 7822338327135587500096) (lf 35738221977645) (lf 35738221977645)) (node (lf 191321265045580) (lf 8560081975002093977638) (lf 191321265045580) (lf 191321265045580)) (lf 3211553)) (node (node (lf 12013838499) (lf 8412535047308448284716) (lf 12013838499) (lf 12013838499)) (node (lf 14161600707) (lf 981901275053113428) (lf 14161600707) (lf 14161600707)) (lf 131407143297191) (lf 3375437))) (node (node (node (lf 1171591) (lf 100066162434102) (lf 1171591) (lf 1171591)) (node (lf 34637770711055) (lf 139646433361966) (lf 34637770711055) (lf 34637770711055)) (node (lf 1695823) (lf 6493929531958414721038) (lf 1695823) (lf 1695823)) (lf 811059)) (node (node (lf 3288473613) (lf 105562176880704) (lf 3288473613) (lf 3288473613)) (node (lf 105015642841255) (lf 954863184614424630) (lf 105015642841255) (lf 105015642841255)) (node (lf 1098997070629994644) (lf 8560172038198548529174) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 140204243271870)) (node (node (lf 50031738707987) (lf 963875883977457728) (lf 50031738707987) (lf 50031738707987)) (node (lf 35738356244535) (lf 9371900858127027437632) (lf 35738356244535) (lf 35738356244535)) (node (lf 17114587295) (lf 936845485690978352) (lf 17114587295) (lf 17114587295)) (lf 3309863)) (node (node (lf 1368103) (lf 9371810775139363586092) (lf 1368103) (lf 1368103)) (node (lf 56630687948871) (lf 1026940569324912730) (lf 56630687948871) (lf 56630687948871)) (lf 108807751488355205487591464) (lf 3424599))) (node (node (node (lf 1384583) (lf 94567060602924) (lf 1384583) (lf 1384583)) (node (lf 105564995944592) (lf 7896071253637961613364) (lf 105564995944592) (lf 105564995944592)) (node (lf 131405532684431) (lf 7305766415188206534670) (lf 131405532684431) (lf 131405532684431)) (lf 7852564565)) (node (node (lf 10134659219) (lf 1035953265466703877) (lf 10134659219) (lf 10134659219)) (node (lf 66524816023607) (lf 9371810782835944980538) (lf 66524816023607) (lf 66524816023607)) (node (lf 122609976631447) (lf 882802288551657504) (lf 122609976631447) (lf 122609976631447)) (lf 3482023)) (node (node (lf 12684845197) (lf 113260301844558) (lf 12684845197) (lf 12684845197)) (node (lf 105015911309471) (lf 105561170247744) (lf 105015911309471) (lf 105015911309471)) (node (lf 827491) (lf 8560181070686570725444) (lf 827491) (lf 827491)) (lf 3359031)) (node (node (lf 1384489) (lf 1026915280557473836) (lf 1384489) (lf 1384489)) (node (lf 5436416069) (lf 846758100450377748) (lf 5436416069) (lf 5436416069)) (lf 1941675) (lf 3318163)))) (node (node (node (node (lf 548875) (lf 3457387) (lf 548875) (lf 548875)) (node (lf 15637881001) (lf 918839882200645678) (lf 15637881001) (lf 15637881001)) (node (lf 6107521035) (lf 1044938474623098940) (lf 6107521035) (lf 6107521035)) (lf 1957999)) (node (node (lf 10403045515) (lf 98964099989511) (lf 10403045515) (lf 10403045515)) (node (lf 93091568025198314593337380) (lf 963869283820683316) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430150867) (lf 6789194534027151147028) (lf 14430150867) (lf 14430150867)) (lf 17114783975)) (node (node (lf 100615985504407) (lf 1144008873956327468) (lf 100615985504407) (lf 100615985504407)) (node (lf 94905178124557991190806554) (lf 981886981401952314) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 977398781112287384) (lf 792723700545093668) (lf 977398781112287384) (lf 977398781112287384)) (lf 3195157)) (node (node (lf 999903581552427150) (lf 864785690750468140) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 869299194305118384) (lf 1144026463994839116) (lf 869299194305118384) (lf 869299194305118384)) (lf 1892455) (lf 3178821))) (node (node (node (lf 106501) (lf 3449251) (lf 106501) (lf 106501)) (node (lf 97318390292645) (lf 116556286296110) (lf 97318390292645) (lf 97318390292645)) (node (lf 100344827939109294114947140) (lf 1044912086343483404) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 62129856913489)) (node (node (lf 113810124972175) (lf 1026922978682372154) (lf 113810124972175) (lf 113810124972175)) (node (lf 65425170178103) (lf 837769593765707830) (lf 65425170178103) (lf 65425170178103)) (node (lf 102762974726246480931749908) (lf 936831191234117654) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 1999084)) (node (node (lf 3825410069) (lf 1026920781202620470) (lf 3825410069) (lf 3825410069)) (node (lf 103916399665325) (lf 918839884616663104) (lf 103916399665325) (lf 103916399665325)) (node (lf 69825364451407) (lf 7674701309857208188966) (lf 69825364451407) (lf 69825364451407)) (lf 3326241)) (node (node (lf 1351717) (lf 8412553061706957799468) (lf 1351717) (lf 1351717)) (node (lf 55531042021443) (lf 1026937271326900308) (lf 55531042021443) (lf 55531042021443)) (lf 9076870067985174806694) (lf 3408207))) (node (node (node (lf 139269) (lf 125354929586181) (lf 139269) (lf 139269)) (node (lf 91277957943849737030778894) (lf 7822239241346715402292) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 44535523106831) (lf 828740400520101902) (lf 44535523106831) (lf 44535523106831)) (lf 2007251)) (node (node (lf 5436219409) (lf 1144019867529101376) (lf 5436219409) (lf 5436219409)) (node (lf 135802505322647) (lf 1026920778652483638) (lf 135802505322647) (lf 135802505322647)) (node (lf 65427317923927) (lf 6789194537325686030362) (lf 65427317923927) (lf 65427317923927)) (lf 8523817073)) (node (node (lf 12550660251) (lf 105563720384576) (lf 12550660251) (lf 12550660251)) (node (lf 69823350956087) (lf 9371909865326282195008) (lf 69823350956087) (lf 69823350956087)) (node (lf 140202699612319) (lf 7305766438277950718008) (lf 140202699612319) (lf 140202699612319)) (lf 3457325)) (node (node (lf 88859811120682653817520134) (lf 927836088755142700) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98531217821735768159698950) (lf 119854821408858) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 128108541313192) (lf 3227993))) (node (node (node (lf 1384581) (lf 102263507337262) (lf 1384581) (lf 1384581)) (node (lf 3691421747) (lf 864790092018352180) (lf 3691421747) (lf 3691421747)) (node (lf 8781650092016033906830) (lf 8559964871516177481748) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 2007253)) (node (node (lf 14161207443) (lf 1144039658738401380) (lf 14161207443) (lf 14161207443)) (node (lf 94298575369917379513745432) (lf 8486421110491804434490) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 9076798002144061571270) (lf 999895880608120864) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3178761)) (node (node (lf 12617728148) (lf 117658348290134) (lf 12617728148) (lf 12617728148)) (node (lf 864796144299327646) (lf 954875278705459276) (lf 864796144299327646) (lf 864796144299327646)) (lf 1876195) (lf 3522871)) (node (node (lf 7046766631) (lf 1035922480349102124) (lf 7046766631) (lf 7046766631)) (node (lf 7047094345) (lf 846766896543399972) (lf 7047094345) (lf 7047094345)) (lf 1859755) (lf 3424613)))) (node (node (node (node (lf 1204357) (lf 3375473) (lf 1204357) (lf 1204357)) (node (lf 12550774955) (lf 981890277923356718) (lf 12550774955) (lf 12550774955)) (node (lf 13758980235) (lf 6493893502061884063756) (lf 13758980235) (lf 13758980235)) (lf 7584210991)) (node (node (lf 1155085) (lf 1144013270459334708) (lf 1155085) (lf 1155085)) (node (lf 101716973740181) (lf 9371927873127721943092) (lf 101716973740181) (lf 101716973740181)) (node (lf 14698602707) (lf 7231952420594004721684) (lf 14698602707) (lf 14698602707)) (lf 16577781943)) (node (node (lf 118209782210711) (lf 10604118062) (lf 118209782210711) (lf 118209782210711)) (node (lf 855787295844221082) (lf 1026922977675739194) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 104576584816600607743361050) (lf 828752497564123172) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3162391)) (node (node (lf 158333969637392) (lf 94566053429292) (lf 158333969637392) (lf 158333969637392)) (node (lf 106115624272048) (lf 1026933972255146062) (lf 106115624272048) (lf 106115624272048)) (lf 108203214782563847118798918) (lf 3293509))) (node (node (node (lf 1155205) (lf 3383707) (lf 1155205) (lf 1155205)) (node (lf 103915728511117) (lf 1144034160575987758) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912724082885) (lf 792710506405560332) (lf 114912724082885) (lf 114912724082885)) (lf 7584161841)) (node (node (lf 927820697673220230) (lf 1144016568994218042) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 93696104730989123407855654) (lf 8412580088802280210486) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134704738771141) (lf 7674593214670058078230) (lf 134704738771141) (lf 134704738771141)) (lf 16376496316)) (node (node (lf 5973155865) (lf 918836589168787514) (lf 5973155865) (lf 5973155865)) (node (lf 1548475) (lf 8412643144694621651008) (lf 1548475) (lf 1548475)) (node (lf 14967070927) (lf 828759094633889840) (lf 14967070927) (lf 14967070927)) (lf 3195173)) (node (node (lf 88255274414891845003001860) (lf 9371783753541599313964) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926090784102505085681668) (lf 116556286525524) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 66528037642343) (lf 3244369))) (node (node (node (lf 335889) (lf 139648581017726) (lf 335889) (lf 335889)) (node (lf 62125695688745) (lf 7527109350565335220276) (lf 62125695688745) (lf 62125695688745)) (node (lf 100949364644900102929465414) (lf 7010510423617259749390) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 2023603)) (node (node (lf 11879456909) (lf 1144026463994478599) (lf 11879456909) (lf 11879456909)) (node (lf 9076653869361651925142) (lf 7527136375461634375738) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038939215151174) (lf 792723697592205344) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 211114689232960)) (node (node (lf 102815008776339) (lf 954875281792467020) (lf 102815008776339) (lf 102815008776339)) (node (lf 69823216705583) (lf 981890279936835648) (lf 69823216705583) (lf 69823216705583)) (node (lf 140202699514015) (lf 8560172056890246201400) (lf 140202699514015) (lf 140202699514015)) (lf 3440943)) (node (node (lf 127004935774371) (lf 954857686519414828) (lf 127004935774371) (lf 127004935774371)) (node (lf 8486430125394151096454) (lf 1035953266674679908) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 892971) (lf 3359067))) (node (node (node (lf 1646737) (lf 126450682675205) (lf 1646737) (lf 1646737)) (node (lf 12550840499) (lf 8486421107193269551156) (lf 12550840499) (lf 12550840499)) (node (lf 62127843418185) (lf 828743699054985236) (lf 62127843418185) (lf 62127843418185)) (lf 16443416757)) (node (node (lf 10182836929063844724740) (lf 139646433361925) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 106115288719529) (lf 927843785336537146) (lf 106115288719529) (lf 106115288719529)) (node (lf 9076798002144061472918) (lf 101161244229664) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3293449)) (node (node (lf 87421577519247) (lf 119857371545690) (lf 87421577519247) (lf 87421577519247)) (node (lf 35738356228129) (lf 963882478497087564) (lf 35738356228129) (lf 35738356228129)) (lf 1876069) (lf 3277113)) (node (node (lf 3825606697) (lf 864790088797028398) (lf 3825606697) (lf 3825606697)) (node (lf 14564270279) (lf 96763667775536) (lf 14564270279) (lf 14564270279)) (lf 7584194661) (lf 3359079)))) (node (node (node (node (lf 1597575) (lf 3359091) (lf 1597575) (lf 1597575)) (node (lf 26941055131661) (lf 105561169854510) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698504387) (lf 7231790286609372577804) (lf 14698504387) (lf 14698504387)) (lf 8523735119)) (node (node (lf 9887797121270128132100) (lf 100064618807350) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 134702591025301) (lf 9371972909123995729972) (lf 134702591025301) (lf 134702591025301)) (node (lf 14698569875) (lf 7674701299961603538964) (lf 14698569875) (lf 14698569875)) (lf 8121032793)) (node (node (lf 7896026205551489900678) (lf 918833290633904180) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1548349) (lf 9371981919621785370682) (lf 1548349) (lf 1548349)) (node (lf 122060489179290) (lf 882795693092667428) (lf 122060489179290) (lf 122060489179290)) (lf 3293463)) (node (node (lf 2885984291) (lf 810742498980167724) (lf 2885984291) (lf 2885984291)) (node (lf 13356277955) (lf 1144027563506466894) (lf 13356277955) (lf 13356277955)) (lf 131407277777095) (lf 3227975))) (node (node (node (lf 122887) (lf 3539327) (lf 122887) (lf 122887)) (node (lf 8707709974640019669132) (lf 1144039658134208558) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 936861435992506508) (lf 666610812324053006) (lf 936861435992506508) (lf 936861435992506508)) (lf 958547)) (node (node (lf 2214731791) (lf 1035933474257108997) (lf 2214731791) (lf 2214731791)) (node (lf 105015777091735) (lf 918834387595395126) (lf 105015777091735) (lf 105015777091735)) (node (lf 1098997070630109380) (lf 7674674279463350894614) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 69826975227999)) (node (node (lf 12416393365) (lf 102265185566778) (lf 12416393365) (lf 12416393365)) (node (lf 12685058221) (lf 8043735284817523802176) (lf 12685058221) (lf 12685058221)) (node (lf 17114587351) (lf 7674728336952530599984) (lf 17114587351) (lf 17114587351)) (lf 3162407)) (node (node (lf 8412490009117514285188) (lf 8412580083304722071596) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7822338331541218279556) (lf 9371972927815693402198) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 66527500738633) (lf 3424597))) (node (node (node (lf 598057) (lf 864785695381127212) (lf 598057) (lf 598057)) (node (lf 62126769446957) (lf 9371783757939645825076) (lf 62126769446957) (lf 62126769446957)) (node (lf 122609573945543) (lf 7674638246268285353998) (lf 122609573945543) (lf 122609573945543)) (lf 2007157)) (node (node (lf 1204243) (lf 1144030862041055239) (lf 1204243) (lf 1204243)) (node (lf 1515577) (lf 8412580091001303466042) (lf 1515577) (lf 1515577)) (node (lf 122610110881991) (lf 936839987327189024) (lf 122610110881991) (lf 122610110881991)) (lf 3260675)) (node (node (lf 120409073868947) (lf 112160790151244) (lf 120409073868947) (lf 120409073868947)) (node (lf 140200686117051) (lf 1026926276210622528) (lf 140200686117051) (lf 140200686117051)) (node (lf 1818840) (lf 8560172059089269456956) (lf 1818840) (lf 1818840)) (lf 3424565)) (node (node (lf 1035920284480454790) (lf 981879284283686956) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 4899528773) (lf 126451891175526) (lf 4899528773) (lf 4899528773)) (lf 109412288176133264657432618) (lf 3490139))) (node (node (node (lf 7379454317793767374980) (lf 9060679726) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12550824083) (lf 927840486801653812) (lf 12550824083) (lf 12550824083)) (node (lf 14027448525) (lf 6125057704176870785044) (lf 14027448525) (lf 14027448525)) (lf 8121147479)) (node (node (lf 14295408787) (lf 94568603566124) (lf 14295408787) (lf 14295408787)) (node (lf 833265998702641304) (lf 8486457139288823463994) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 12691760790363645214744) (lf 936856480001851424) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3260685)) (node (node (lf 122606218076303) (lf 125354929684580) (lf 122606218076303) (lf 122606218076303)) (node (lf 4362592289) (lf 9371927886321861476428) (lf 4362592289) (lf 4362592289)) (lf 107598678076771388835266596) (lf 3391803)) (node (node (lf 11879653543) (lf 837769590141796398) (lf 11879653543) (lf 11879653543)) (node (lf 15638012101) (lf 101161714286648) (lf 15638012101) (lf 15638012101)) (lf 7315693613) (lf 3539303))))) (node (node (node (node (node (lf 155655) (lf 3359083) (lf 155655) (lf 155655)) (node (lf 15637749925) (lf 102262098051118) (lf 15637749925) (lf 15637749925)) (node (lf 5302231115) (lf 972880880249536572) (lf 5302231115) (lf 5302231115)) (lf 1941709)) (node (node (lf 1812062219) (lf 98965107114036) (lf 1812062219) (lf 1812062219)) (node (lf 33538930286613) (lf 954862084565925940) (lf 33538930286613) (lf 33538930286613)) (node (lf 5839167571) (lf 7010510426915794632724) (lf 5839167571) (lf 5839167571)) (lf 7986798679)) (node (node (lf 10256777027746147745798) (lf 1026915283644481580) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 94905178124558541550665754) (lf 963872582355566650) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14564384921) (lf 6789194542823244169252) (lf 14564384921) (lf 14564384921)) (lf 3293455)) (node (node (lf 999886538786652302) (lf 139648580960368) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 106115691421873) (lf 9371981929517390020684) (lf 106115691421873) (lf 106115691421873)) (lf 9003074085041039229124) (lf 3350935))) (node (node (node (lf 1597587) (lf 3539315) (lf 1597587) (lf 1597587)) (node (lf 90673421184014633310388236) (lf 113257751363630) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 44535388872717) (lf 792710503452639244) (lf 44535388872717) (lf 44535388872717)) (lf 17114718415)) (node (node (lf 9961448974183116652550) (lf 954865384644313146) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1499191) (lf 1144013269855305780) (lf 1499191) (lf 1499191)) (node (lf 48933972254741) (lf 6789095455934860443670) (lf 48933972254741) (lf 48933972254741)) (lf 1040507)) (node (node (lf 3825410071) (lf 98966650683444) (lf 3825410071) (lf 3825410071)) (node (lf 106115557187757) (lf 7896125303430559924288) (lf 106115557187757) (lf 106115557187757)) (node (lf 1826911) (lf 7674674288259443916838) (lf 1826911) (lf 1826911)) (lf 3244321)) (node (node (lf 11476983971) (lf 819749697698054188) (lf 11476983971) (lf 11476983971)) (node (lf 14161633475) (lf 9371927890719907987540) (lf 14161633475) (lf 14161633475)) (lf 9076870068535266394310) (lf 3440973))) (node (node (node (lf 1237127) (lf 102265185689658) (lf 1237127) (lf 1237127)) (node (lf 91277957943850287122169894) (lf 139646433427502) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 44535523139655) (lf 7305586271203111387150) (lf 44535523139655) (lf 44535523139655)) (lf 111830139851395718072385586)) (node (node (lf 5435957261) (lf 105562042728512) (lf 5435957261) (lf 5435957261)) (node (lf 105015642841239) (lf 981884781841825846) (lf 105015642841239) (lf 105015642841239)) (node (lf 1761367) (lf 7674737329858134196246) (lf 1761367) (lf 1761367)) (lf 140204243140798)) (node (node (lf 50031738707979) (lf 981890282486972480) (lf 50031738707979) (lf 50031738707979)) (node (lf 35738356244527) (lf 8412679173491640680512) (lf 35738356244527) (lf 35738356244527)) (node (lf 140202699612375) (lf 8560226095687728234544) (lf 140202699612375) (lf 140202699612375)) (lf 3326247)) (node (node (lf 56628540203047) (lf 918828889500385324) (lf 56628540203047) (lf 56628540203047)) (node (lf 98530627489893313900199942) (lf 1026940569861783642) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 128108541542600) (lf 3473751))) (node (node (node (lf 1646727) (lf 94566926450732) (lf 1646727) (lf 1646727)) (node (lf 105564995911824) (lf 8043645206227906461748) (lf 105564995911824) (lf 105564995911824)) (node (lf 8781650092566125297862) (lf 7674701296663068655630) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 7852564533)) (node (node (lf 10403094675) (lf 125353251962980) (lf 10403094675) (lf 10403094675)) (node (lf 35737953542185) (lf 7600977394952135344186) (lf 35737953542185) (lf 35737953542185)) (node (lf 118211661586583) (lf 891809487940616224) (lf 118211661586583) (lf 118211661586583)) (lf 3514795)) (node (node (lf 12684796045) (lf 981901277603250260) (lf 12684796045) (lf 12684796045)) (node (lf 140200551866551) (lf 1144019866925006912) (lf 140200551866551) (lf 140200551866551)) (node (lf 843875) (lf 8560226106682844512324) (lf 843875) (lf 843875)) (lf 3408183)) (node (node (lf 2751782949) (lf 1026915281094344748) (lf 2751782949) (lf 2751782949)) (node (lf 5973286981) (lf 846759199962005526) (lf 5973286981) (lf 5973286981)) (lf 1958115) (lf 3514795)))) (node (node (node (node (lf 286739) (lf 3506539) (lf 286739) (lf 286739)) (node (lf 3154485291) (lf 927847081589604398) (lf 3154485291) (lf 3154485291)) (node (lf 13893214411) (lf 1044939574134726718) (lf 13893214411) (lf 13893214411)) (lf 7584211047)) (node (node (lf 11476787339) (lf 98965107179572) (lf 11476787339) (lf 11476787339)) (node (lf 93091568007182266614972436) (lf 963869284357554228) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14698586323) (lf 6936768486617095995412) (lf 14698586323) (lf 14698586323)) (lf 17114783959)) (node (node (lf 118208171548823) (lf 102265185058862) (lf 118208171548823) (lf 118208171548823)) (node (lf 105016045559963) (lf 9371927876426256826426) (lf 105016045559963) (lf 105016045559963)) (node (lf 1794139) (lf 8560081973902582349860) (lf 1794139) (lf 1794139)) (lf 3277077)) (node (node (lf 1297071879269580816) (lf 981879282806931500) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 869299194305118384) (lf 8412670173988967317582) (lf 869299194305118384) (lf 869299194305118384)) (lf 61029942616103) (lf 3195205))) (node (node (node (lf 172037) (lf 3187075) (lf 172037) (lf 172037)) (node (lf 103915460059277) (lf 1144030862041055278) (lf 103915460059277) (lf 103915460059277)) (node (lf 100344827939109294114947084) (lf 6789194529629104635916) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 7584210993)) (node (node (lf 113810124955787) (lf 102263641997370) (lf 113810124955787) (lf 113810124955787)) (node (lf 31339772698647) (lf 837769594302578742) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311307530437) (lf 82469546360854) (lf 119311307530437) (lf 119311307530437)) (lf 16376496316)) (node (node (lf 5972893717) (lf 100066162245686) (lf 5972893717) (lf 5972893717)) (node (lf 12685107381) (lf 918839885153534016) (lf 12685107381) (lf 12685107381)) (node (lf 69825364418639) (lf 6936804530807277813808) (lf 69825364418639) (lf 69825364418639)) (lf 3359011)) (node (node (lf 55528894341157) (lf 8486340038001930223660) (lf 55528894341157) (lf 55528894341157)) (node (lf 55530505183301) (lf 9371972926716181774420) (lf 55530505183301) (lf 55530505183301)) (lf 1908841) (lf 3440975))) (node (node (node (lf 335877) (lf 125354929586183) (lf 335877) (lf 335877)) (node (lf 1450033) (lf 819754095744565300) (lf 1450033) (lf 1450033)) (node (lf 52232238784527) (lf 936826793187606542) (lf 52232238784527) (lf 52232238784527)) (lf 2007219)) (node (node (lf 9731956877) (lf 1035940071326973957) (lf 9731956877) (lf 9731956877)) (node (lf 135801968320663) (lf 9371972910223507357750) (lf 135801968320663) (lf 135801968320663)) (node (lf 52232775720983) (lf 7674638252865355120666) (lf 52232775720983) (lf 52232775720983)) (lf 8523817025)) (node (node (lf 14698143899) (lf 105563720450112) (lf 14698143899) (lf 14698143899)) (node (lf 69823350956079) (lf 8412697187890150195264) (lf 69823350956079) (lf 69823350956079)) (node (lf 140202699579599) (lf 7674701319752812838968) (lf 140202699579599) (lf 140202699579599)) (lf 3522861)) (node (node (lf 88859811120685952419553286) (lf 927836089292013612) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 118211393151171) (lf 1144034160576168026) (lf 118211393151171) (lf 118211393151171)) (lf 128108407095464) (lf 3277145))) (node (node (node (lf 1646725) (lf 105562042269742) (lf 1646725) (lf 1646725)) (node (lf 3959857203) (lf 864790092555223092) (lf 3959857203) (lf 3959857203)) (node (lf 1712209) (lf 7674539170375017906196) (lf 1712209) (lf 1712209)) (lf 2007221)) (node (node (lf 1220629) (lf 126451354222597) (lf 1220629) (lf 1220629)) (node (lf 94300641405253634983526424) (lf 918836586081779770) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 8191327264458147414166) (lf 1044931877552914464) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3211529)) (node (node (lf 12617728140) (lf 117658348355670) (lf 12617728140) (lf 12617728140)) (node (lf 1144019871287689374) (lf 954875279242330188) (lf 1144019871287689374) (lf 1144019871287689374)) (lf 1892579) (lf 3178809)) (node (node (lf 3288670245) (lf 94566053969964) (lf 3288670245) (lf 3288670245)) (node (lf 7047159881) (lf 846767996055027750) (lf 7047159881) (lf 7047159881)) (lf 1663147) (lf 3457381)))) (node (node (node (node (lf 1138823) (lf 3441009) (lf 1138823) (lf 1138823)) (node (lf 12550758563) (lf 1026926274868150318) (lf 12550758563) (lf 12550758563)) (node (lf 13893198019) (lf 7674485122781442850828) (lf 13893198019) (lf 13893198019)) (lf 8523735143)) (node (node (lf 9887652990688889487364) (lf 864791193073483830) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 99517816152213) (lf 8486529193584326639668) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430134467) (lf 7969822183543728963604) (lf 14430134467) (lf 14430134467)) (lf 16577650871)) (node (node (lf 6715326495144419672198) (lf 10604183598) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 855787295844155546) (lf 9371972912422530613306) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 104576584825607806998102042) (lf 8560118002699601379364) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3211543)) (node (node (lf 1297071879269580816) (lf 1144008871808188460) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 106115490054320) (lf 1026933972792016974) (lf 106115490054320) (lf 106115490054320)) (lf 108203214782563847118798886) (lf 3342661))) (node (node (node (lf 1220741) (lf 3408255) (lf 1220741) (lf 1220741)) (node (lf 130304812884109) (lf 1035953265466703918) (lf 130304812884109) (lf 130304812884109)) (node (lf 130306155323589) (lf 8560081960708442816524) (lf 130306155323589) (lf 130306155323589)) (lf 62129454063665)) (node (node (lf 927828394254614662) (lf 954868683179196480) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 105015777091763) (lf 864791191529979958) (lf 105015777091763) (lf 105015777091763)) (node (lf 119311307415701) (lf 6789194535126662774806) (lf 119311307415701) (lf 119311307415701)) (lf 2089087)) (node (node (lf 10268893333) (lf 927843788423544890) (lf 10268893333) (lf 10268893333)) (node (lf 12953559213) (lf 927847083871420480) (lf 12953559213) (lf 12953559213)) (node (lf 17114587355) (lf 8191183127821809025072) (lf 17114587355) (lf 17114587355)) (lf 3227941)) (node (node (lf 125905692598437) (lf 7527136367765052981292) (lf 125905692598437) (lf 125905692598437)) (node (lf 97926681079912863791333380) (lf 1144030862041284692) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 62129454243913) (lf 3260753))) (node (node (node (lf 598033) (lf 139648581034110) (lf 598033) (lf 598033)) (node (lf 62126769446959) (lf 8486340042399976734772) (lf 62126769446959) (lf 62126769446959)) (node (lf 100949364644900102929465358) (lf 7305658328797149446158) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1859763)) (node (node (lf 14026940557) (lf 1035944469373550597) (lf 14026940557) (lf 14026940557)) (node (lf 9076626847213796245654) (lf 7600923351756606799930) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103367511432038939215052822) (lf 846766893925957664) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3162371)) (node (node (lf 120407194820755) (lf 963882481047224396) (lf 120407194820755) (lf 120407194820755)) (node (lf 69823216672815) (lf 9371927879724791709760) (lf 69823216672815) (lf 69823216672815)) (node (lf 9371950412022486253726) (lf 972878680756518968) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3457327)) (node (node (lf 127005875314855) (lf 954857687056285740) (lf 127005875314855) (lf 127005875314855)) (node (lf 8486466154191170060422) (lf 125352379547748) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 909411) (lf 3391835))) (node (node (node (lf 1384601) (lf 126452897726510) (lf 1384601) (lf 1384601)) (node (lf 12148170915) (lf 918833287546896436) (lf 12148170915) (lf 12148170915)) (node (lf 62127843418129) (lf 936830091722489876) (lf 62127843418129) (lf 62127843418129)) (lf 2023543)) (node (node (lf 10182981044251920580612) (lf 139646433361927) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 106115288719513) (lf 927843785873408058) (lf 106115288719513) (lf 106115288719513)) (node (lf 9076798001593970114710) (lf 1044936275599491104) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3326217)) (node (node (lf 105014032031895) (lf 119857371611226) (lf 105014032031895) (lf 105014032031895)) (node (lf 4362592313) (lf 9371909871923351961676) (lf 4362592313) (lf 4362592313)) (lf 107598678076773038304280644) (lf 3309881)) (node (node (lf 7046832169) (lf 918833285130780718) (lf 7046832169) (lf 7046832169)) (node (lf 15638012103) (lf 1044959919931719728) (lf 15638012103) (lf 15638012103)) (lf 7584194637) (lf 3408231)))) (node (node (node (node (lf 1204363) (lf 3391859) (lf 1204363) (lf 1204363)) (node (lf 24741897609229) (lf 1144019866924613678) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698504331) (lf 666609716838957068) (lf 14698504331) (lf 14698504331)) (lf 8523735087)) (node (node (lf 9887797121270329483268) (lf 1144014369970962486) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 6936804533563976614036) (lf 1035926877858742324) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8043744303020015894674) (lf 882786896999645204) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 8121032761)) (node (node (lf 7896026205551422750854) (lf 927840489888661556) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 35738222026805) (lf 102262635364410) (lf 35738222026805) (lf 35738222026805)) (node (lf 120410617757850) (lf 1044925280483508260) (lf 120410617757850) (lf 120410617757850)) (lf 3326231)) (node (node (lf 3422855203) (lf 9371756731943835041836) (lf 3422855203) (lf 3422855203)) (node (lf 13624713411) (lf 8412697198885266473044) (lf 13624713411) (lf 13624713411)) (lf 131407277777063) (lf 3260743))) (node (node (node (lf 188423) (lf 3342721) (lf 188423) (lf 188423)) (node (lf 34637904994343) (lf 126451354222638) (lf 34637904994343) (lf 34637904994343)) (node (lf 1062963875027697804) (lf 7674512145478718750734) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 1007735)) (node (node (lf 3288473615) (lf 1035933476472012864) (lf 3288473615) (lf 3288473615)) (node (lf 135802505339063) (lf 9371864823832450269238) (lf 135802505339063) (lf 135802505339063)) (node (lf 972894631594852500) (lf 8560117995003019984918) (lf 972894631594852500) (lf 972894631594852500)) (lf 115457101795695841518534718)) (node (node (lf 14563877013) (lf 918839887703670848) (lf 14563877013) (lf 14563877013)) (node (lf 1548469) (lf 8412670166292385923136) (lf 1548469) (lf 1548469)) (node (lf 14967038111) (lf 882802290162434096) (lf 14967038111) (lf 14967038111)) (lf 3211559)) (node (node (lf 8412526037914533249156) (lf 8486367059599694495788) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8412634141899923931268) (lf 1035945569556414550) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 66528037642313) (lf 3473749))) (node (node (node (lf 79791760605869320014184452) (lf 864785695515344940) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 864788446778294416) (lf 7527136372163099492404) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 131405666967751) (lf 8560081961807954444302) (lf 131405666967751) (lf 131405666967751)) (lf 8121131109)) (node (node (lf 1543675923) (lf 1144030862645379156) (lf 1543675923) (lf 1543675923)) (node (lf 35737953558581) (lf 8486367067296275890234) (lf 35737953558581) (lf 35737953558581)) (node (lf 122610110881943) (lf 1044926379994693664) (lf 122610110881943) (lf 122610110881943)) (lf 3293443)) (node (node (lf 8043618172539877081226) (lf 112160790216780) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115691372703) (lf 9371972915721065496640) (lf 106115691372703) (lf 106115691372703)) (node (lf 1818832) (lf 7674737351848366751806) (lf 1818832) (lf 1818832)) (lf 3473717)) (node (node (lf 8486322021408760414342) (lf 981879284820557868) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5436416071) (lf 139646433427568) (lf 5436416071) (lf 5436416071)) (lf 1958125) (lf 3539291))) (node (node (node (lf 1138699) (lf 864790093427638324) (lf 1138699) (lf 1138699)) (node (lf 6863008549520194945170) (lf 927840487338524724) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14027448465) (lf 6493992585651732906004) (lf 14027448465) (lf 14027448465)) (lf 8121147447)) (node (node (lf 14295670933) (lf 864785697058848812) (lf 14295670933) (lf 14295670933)) (node (lf 864792845495894168) (lf 954865383100809274) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 12691900403601495359512) (lf 1044942872669356064) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3162383)) (node (node (lf 105014031999119) (lf 125354929750116) (lf 105014031999119) (lf 105014031999119)) (node (lf 35737953509409) (lf 1026932872743518284) (lf 35737953509409) (lf 35737953509409)) (lf 130307766132933) (lf 3440955)) (node (node (lf 12416524455) (lf 864791188308672558) (lf 12416524455) (lf 12416524455)) (node (lf 14564335817) (lf 855787289937690684) (lf 14564335817) (lf 14564335817)) (lf 7315497005) (lf 3211625))))))
set_option maxRecDepth 524288 in
private def p22686 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x94c12340a5814a27ea081ca6f0206296a0ecc5af0b6209ac54d41038bd6373a052c38d15261aa405281a9034618342f581c503b22a9c313862314fe2a8420581030d8211442178213041e296c4ce8333062510be2b3842f05f70bec2ee44519546188c2fa8a9b0cd61142217c5670fee249c2a98a8f0d0e0ae61e2859a8473206c3ed410383b22a9c447862303c21a4444680a5004206a41c68a9303b22a9c313888f0c46078415c8aa10c1a071449386910ace29fc447836b0472040c08a8a8f0d0e0f14245859b09b20b563fd881b0f8d08e616a830100e208e215cc6910a4e249c1b586c6847302d40c641d9871a2a4c05281a9111e222c0ec85270a5a14ac53f8a8f124e18940f08aa304aa045434b835f031a0b5423280ad05ee13d4282807c83b302940ec838d15261aa40d481a3038a223c11c8a7f0c4a07842178aa30b4a095430682b90efa296c1aa858c8efb17ac314c35906250ae610982b906b2296a2d2c5eb0bbe093c12985a483b31a043428aa103b22942217c38d152618340e2862914b610bc1a0899c8c530e345498331133a0714354860d041e18a211cc239154518a61948a6f0b3f0d3c128858d8d7e373412345478bba1f6c40d880c885f083c35483550d7e20ec3728757048e094419d8a6e8473111435b838d15261aa405281a9034618342f585df038a18a40ec8a5106ae1a1435f883b0dca1d5c2178247049e094c12b899d14de0ce411c442f841e26741098a5b0bd61b444938a6f06660d6c189438d814a06a40d1838d1542167c312862303b227ec53f8aa7085e145e29c892689af09c4182442f8bd210bc2978498885f294434286a7085e18342f485e70bbe1afc41b86e10efa207c26b84850c9a123c2c48a89153619942b2864704e2296c278851c89af29442f485210286135c52d84f182b6249a26bc21304e20c321c6c0a50b1a0e3433b86890d021a1c5288aa7151e151c24a85170a8e12543138029111e0f541fa84d709e122361b086c688a3179c2ef84508b4b08e44ce451789ee135e16586c6871b159c05281a30c1a07141c685970b5e09ac54d85b1154509ae2f385df04d510be2f584d6871b1fd4375842f15120e3455144d786860d544938a5b02b60c6a24cca8f092f125428c442f8bbe0c9a1c6c38d085d11462c48d7b0b1510be2ef86ac871b1fa42b385e90bbe193432e866b153616c42fa857707560ecc53c851f0882059435943278cda1ab2135c66b0b11092e289842f03b71f5441a87a4814b223c0ed81dd0b4a1a54312862314fe2a9c052824b0a4e14b42978a93151e125427b424b8c462a9c55186950b4a27ec125826b124e2a3c447888b0a7e13dc0c681890932125c046802a857317ac109820f14b6267413c8327062509ae493835f04ab1b44537424b8c462a9c3538aa30c1a0714341824b06861afc41d86e50eae249c1a1836506be093652d8a6f0426095c123424b8c462a9c34186a7154616942cf860d038a092c13582b904f2296c10983550d7e20dc41d86e10dca1df43ab8305048e0c741278257071e29ba125c9270c462a9c34186a70c4a29fc551860d1baa1afc41b883b0dc21b943eb88090eae145c52d8213049a091c1298257133a29bc6eb824b0bba18d4607424b9546114431a8d60814b188c55386a70c4a29fc55185a50b3e27ec153860d038a2234444810305820b2c1648dcb151e1a0c297824b014a249c6ea86bf106e20e441d86e10dc61b943be87d710121f143ab851714b6084c123824f04a6095412b899d14de0e346eb85dd08a235846a684d707de04d46e14dd78bbe17d454d83391b2d0e363228305063a0e3228bc62514fe188c553852f0d4e17ac18d815b02862a4c245840b0a2d37562f5834f06aa29bc52d8dcf86560c4a125c60d0bd6093452d83131b9e092c1a78dd3865629ba125c6a70d7e37341254dd190361d5a6e7c25304ae26741938a6e849b1a9c1098355049a1afc6e6c757103620ea6e5c115124d372607281009b8f01240ed4dc586e60bb26e1c2f100be1dd4379c8130de53706024859f03b90a9601c81fb034606fa14fc29f0c9e0a926dfc04903fa076a6dec12b01c203d40c98dbb8e1a36e641887249b6f125428d4db584ea0c4a276c6550cb213b26d9c63908f536c601b813d00f936be2b785a50be136b60d181bd037619cc1514dab834606f26d4c1fd03f608e267eccfd19fe0f946814cfb99f634041ee8cfe99f70f8c1f48cfa99fb0fb41f48cfc9b4f05042018da499bf07a40fb8cde9b4b01240ff807c9b47012c1fb807c9b4318d431c8d0287170e2c11a82689b3f15bc346865a8e6b20c439a4d9d83f601240d181de8f3320bc3cc4d9b8a8a15726ccc6011b2f19ac3574d95880201f22e8c5d10baa191c1828d93904220b43bf431786b60c5a6c3c48f02b314d46c3415782ae05640154d91906a1dea6c7c6590a410c5e10a8327062d35f62b286670bfa35f26c6c7d509120ecc37587bb0955161e2b685869b170c5418b864f0bca1ad26c4c6070d65361e20c85189b0b15b41dd858a9b0720dc6c0c8330ef935fe13783049afb06bc2be4d7b87fa17326bcc4950a4135de2ee883705f720cc40442f985f601dc17c4d7586c61b226b9c66d0d6935c628f8659063135be28f849b093a00aa6b6c6910d95172610982111329171e2e3807b0b91) (ReplayFast.packedGroup 6 0x17f4128820f064a15e4112881f8fda20b43a5480784a2201a40ac26d05be0ad2406cdd10f0120266c986468f8f1f1c02f409f80be1f1c04f4807841e091a3fcc7f9105a1eba3fdc81b0fdd02a601e80a88de320a4378805e8f731ee40c887870e591ba623d86e900bd1fd609c807c8fbb1f2438ac82f0e291f5e419881f0c8d1dce0c887730e311f5606481988f9b1f2c386c8310e191f1e37986ee8f8b037c08347b38276045a37ccdb90df11ec61eb846c8ed320b43b447a98cce1e9641688210c8d1e1641487cc8efb1c8c37fc82f0dfd1dde3e6877390521c9a3acc5270ac11d5e26b87808eab00f43a9c05f0de220a43a8c72703210b5634384d505aa165239bc7b30de720c437c46eb80be1bcc3e746e98de220a43da46e790521cda28bc0d300f913160a0807c897f12fc32684c484471e143c487de83b31a3431186c4812717941118a5b03b2024c54944ed89da1b12223c82d0f8907661118a5b088e2a9c29b81d889eb123c28c44d98fce1ec2111c609133a08443008a9b0aca181c53c8aa30d5617cc2ef84f504462a9c36186770d1a1a445508a510c1e145c54984090bba202c41687f909b2071c4fd451784462a9c2ef84f508671b0c32985e30a31088e3038a790446102428b8a9284472a8c3688a6f0c2213d4304899d0422180454d85650c0e29e435585f30bba201c406883510361e0428b8a9308660c741d4855f0d622a24237865d0a460ecc1114433911e222c2198a51124e0d7c19d855f0aba0e4c1c883ff02820824372c0d900f9145e55186d114de13d42f1833b08a113d627a8517152513d63038a79154613d42918a8907520cec53786d1154e151449346e38f121e1227ac60714f210242938609133a08443008a9b0aca2a8c35585f30dc62a9c30885dd101a206c3ed8513091613d449346e38c0e29e420485270c12267410886011536159455186ab0be61b8c2ee880d10361f6c289848b124e154c54746e38c26150453f46e18ed6135e40d87fa88cb15146ba44338d560d4c26b42238aca1fa43d2857d044610ca11cc6ab068a135a049c601153618244ce8aa30c0e29e40ec8447154e150453f840b0d52024c19a83a908ca2a243d4823904990ae62b382b88d830f142ca4685866a1aca340c3130c9e1aba32bc209060116be1fe807c84f7123c28f415d842e0c646b8827b04fa05722d2c72904331bcc02f42178bde085c10c8d6e8a0f20a43b944f58a7e2a3a278c7e50eed13be375874889db195418941d9866a0762249c80d0bb9076635986b10bbe1794324864f15461b0c18981d9154d114635884178c9a1462130c14d04c10f3e41a87d4875319b43584365866a3622132c0e9023d098613c83650629092624884930055075e1b486ca8127024c2238aa68127024c2f581d6815f09940398260812702bc0498aa703af149c49381d586d21b22057c0af151e024c55385270bd2189c53f85291526249c0ad83691b1e0c6a057c92701262a9c347852706d21b1a049c92708a2024c0eb40a589ea194c2774093911e222c13d827d014a024c20b8a930a5a29fa052c0a514fe075449340a5924e053432c84f1151e09e4528827d04f6195c2288527111e222c44480af00560f3c1d484ed0a0e140c08089fb06ae092423380a50c4a2a8455181c719b6332c64386d11b79092628183fb111611f45518249078502be2938451124e02bc0c544f18a4e14ac27885211525105e20d8417005513c629584f115251146493835b08a229ba24ec56f0c4a0f4434985ac8127107420f8527111e222c049802b093a146a2cfc68f0d85111e2238aa285ef0bdc1c8459b8dd6201c2ee45998bba091c40488330ea5163637387dc8a0b142c03e441590661f5a0aec41f0829024e049815d082b10740154411882a104401544d98b62165a24cc81b0f5111966c48a79080e11c42fc86b10c9e19b418c8a8902a60ecc54985230859111e0ec86d114de09ae195825584aa0c4c32786b084ab179435941d983b2249a126c4890a46144a124c6d11ba636620ecc35b04a9075e0a6831a83ab149c296852f15262a3c0ad8d7882071ba43ac40a58bbe17ac0528103133a0d046d44103814a040c0ea8aa70d021a1455081d714a1075608186770c7e02940fd820104d62a6c2fe85650c1a0714313862314fe2a8c4fd8aa1041e094c0ec8687151e07543a887530eaa1bac37086e3102a20243fc863b0bba111c2cc41d5954627ec1268343124e074e2a986c6820702940fd820104d62a6c2fe856503fa18340e28103154e189c3118a7f154627ec550820f04a607645fc85970fea1fdc3fc86eb0dc21b8c40a88090eaa18ec2ee84490491040e08180a503f608041358a9b0aca18340e2888f03a62a8c2288a6f08ca29fc3128aa103c627ec0ec81d50b2e296c3fc882d06aa1d5412644658a4e17a4296852f09322a4a228c6d11545074e30681c503a629bc4fd86a7041e167a0e9c6a70c1a07140e98a5113f6083c0ea8a5b06aa16341298aa283ab09e4195877c83a7074c1ab89fa83a71a9c30686bf10761b943ab89fb049a2a8a081caa3035202944fd81d314a2040c0ea8aa10d1207ec100826b1536159430681c503b209342cb8755071b20b43fc410386860d2c1a88102849b029430685eb0bbe07141c6899d1b520ce4199824c885f084c123438d841e)) (q (ReplayFast.packedGroup 6 0x1bcc380472181523904380414981c6052408387190e41390637980988167022406780b29c7f080c0df4e3d84da0b7c14645af807616ba71dc583078538e604480a29c6f1994333865f151138d640487ea9c67038c0824e31817e02f46744299827a0a641804e2f810e02a2716c0cb0182312a641c02f006600c46414e2b894a03da714c73b0ddd389e3308663151520461f888109c33085470c864f0631389624387309c47187c35f42758cde0cbc13a86af8d5e38862f283189c3f0cac13c83590629382e2fd8e0a9c3b01c41334e1b881210c270cc60906661aba70bc0e90231385634883670d89384e2f5831a8c5309e431446258c4a1a4c1e885a69c23100c2e74e0f835e199c2bc46438c861afa6fec66f0d5d13b61ae832b1bfa13b43574e0d835e0a32705c3b30af937ee19486c70d9219546fd4e098d1219fc5ee4af588162bd2703c61f147d381606581988b1304dc08b41b983721622370c6e10569380e107859a8b4b16940c74e0182760472323c7630c8d37fe0ff81e089db177c2f284ec9bfb192432786c51bf717ac18946758cea03fc2604df9891a13026fbc6050b1537d632a83149be718241a086b49be3104c28f4def866a362a6f6c2151b6937ae20985189bd313d42f183269bcf0e841de4de58d1a188c3614de38cd21e926f0c7890f69377e0d281ba82bb054c194815c9bbb0e741e94ddb87663766255842d09321efa6ebc65f091613ec40d4dd58c461a341fa84030b4d374e311868d0ade169c10085ce9b9f123425e4dcd8402371a40dc3b31035372e04680b09b9303a409c81169b8b08342e640b7811a02da6e1c5b3102717ec409481b8a46206c1264dc188fa157a20ac837082a09326dec6d90e0136e619d833506d936ce04680b29b5b14646d5c5e30d59119e19d86b2881f11f420784669b5319b46c74d93867636226c7c33b0d612a862bb883f89561f043f8483586763662419c32b1b3120c63008326905f181c357482d8c4e167a414c6070d5902463138090904f080c0e148258c0219ac3564823891220762058512903712ac3de87d8903303a408b44978a66125a409c3b30aed1ebe10585cc89ab189c36144478f5e111c26a44698bd211a2408c39d07ad0936204824c813f00b404f424b8d52092a047c045011d106e00b841a85ab159c16a45d3807236b22e8c5d30ba11b0634386c0901f07d46e2480187d636ca3f5c6ab15411f1601f87c4849b1aa4126438b81aa0e2a184c6ab061115de2b2857681eb00bc07a45958ace16520d9c031036506d601881b4836300c40d843b780660eda1dac03307690ee601983b8813700b404d409d805a027204bc02d012d02660168098821300fc0844107807e041a085c03f0215041601f810481f300bc07c40a7807a029a055c03d0155072e02081ca839b01040e641c9808207220e8c04103a103ee01780fa839f01040e740f7805e03da1e4c04307910f2e02183ca878f010c1e343cd80860f322cbc5670b2d1f9e41987ea8e6320d439846f5906a1bd23b2c8350ec9004640980108f27204c3c9474390261d0a39cc8130e711bf640986fc8f6f204c400470590261c123cfc8130f6d1e76409879e8db720a436d479190521e423a0c8290e811c6641487188f1320a43ce476d8f121db23b1c7890ec51d3e3c4874e8f831f9c3e047ab8fce1eaa249c81b09251fb640d8818873720b41cd41a1905a06823aec82d0eb91ef641687bc8f2f20b43f647878f0e1e5a402c78710091f4e3c387d290071e1c41f47a38f0e1e8a3f2c7e510051d163f287448e771f9439d46d990621b623c7c8310f1d1b5e41786d68e7b20bc39e4647904e191a405c8250c8d1e2e41186468e63207432345dd90221772397c80f0bb91bde40585dc87371e2c1cd41a18e62068237ac72f0341017e37b805e8ddf1bd402f46ed8dde017a36ec6ed00bd004636e80108dbf1b7c00846db8db6004236cc6d9002135fe41e86be860b1aac182430d8d560c32183c6ab060d0c2e355830a8d7f1a9c35f45138d52144a28ac6a90a2915e62b285788af715942bd457d8aca15f222cc04b08b11ece02387b29af707f46e04d7983f6371a6bac0371b91099602382648b5b07ec6d541dd809207720efc04903bd078e02481e287af012c1eb43d580960f521e9c04b07a50f6602583d883c301240f041bd807206f20d5c573035502d602280b4816f011405b456f8ade16b208cc0470231046e023811a823f011c08f411d808e0472058c045016102ce02280b2814700d40514101806e040208bc047022d16262b685888b5715bc2d545a98ade16a22d3c56f0b4d06ee01c81ba838700e40e141bf807206fa0e0c03903810efe01d83be877b00ec1de43c180760f021e1c03b0785162e2b6858a9a9b00e46a646d78dae0042048c5410d85023e058808f012217c22b8c3d70ae20e9432d4d6f82e605b404580a288b311641d183d49ac317f40d782248f6334d41c18cea8837008c20d87b09a9b019400d81be99b7011c02482da9997159c30d8689038e165a3bdc12d1b8513be277877a990f0a341128c0f8ebe1d3640d874c97f30e041464aa1842635fa446c1af111920860d7882093f709bc146488f8d56084c1a88304911b17f42b28667064a09b416f857911130a343f7c7ef10361d7a11cc211064208e2410c6670aca) (q (ReplayFast.packedGroup 6 0x81c72a4293840a0a4a796c20d1e593c161fe8f0483bf08040ef4e858bea3a1211ec5e1047939d609e8e748d8318643604e1986663862718c0c11c6138b60668e2c8f8b048c3e2438b84120e2a75dc3f11d753b5e0678ed68ce70dac3394e638d1a398a7b7c6071ae537761f88ddc88b30fcc22c4d79834635e22d6c0390b593db6108835306090c4e1b3831293f7198c4fd47cd825e1f327b5c3410d65088e111830a898b08242624f698416173a7b3c4e302353d961f580cd0db93d8e1ff850c9ec312cc25d865a9b9705d46e546058c0a13f27afc19b03650f562d183d482fb05f46d94e3b87fa38ea1c4c2090712387417f4f5d8b0606fa715c0e1025e38aa09ac1f9026a1bc27adc4cb09fd3d6614480fa9eaf12a47734dd39ba6171a7aac38503313d4e1c181989ea3081c2e7472b8e761caa79ec0d30169365606b8f3c8b3b082c6ca445f8b3a117c1ea4f4f81ae05ca75cc0d909050ed61f284a3084a3ae41da4f4d81a2023a7a5c40708593d2605e87270e06065c1a780aa8c7f190431f85dc9e8f159c307859a9e8b1ac4359866f01253d0e3fd857c85ab0f142d982d49dbf037c76f42bf87ca0e6422582be9cb3048c72c4f418f9e13fa79fc6f31e293cf621c80a29e7710a479cc0811e7136162e386031b09164e12285929e7302ec04c4f2388963c8a79bc3f500f93cd60438efe9d9b3b3404c4f3387e611841e94f318f46017a797c69d09fd164e2c981ce8d2b1c8c0c845cb8d2a172a75cceb909f93cb60a082fc9df70f2c77d83b883bf168c0ef4eb59d6a0642795c7230331161e0dd8587037d3ca60a08f278806143273cce79031d3c961ce83f107793c5604180989df304ac78a454f8d1e153c77c4f2387be0f1a790c1250ee6041a78fc20d00f93b7e0918e4f1dbd3c7604080bb01513c6e73e81189e331c940c842cd858e0b3432d4f1787ea0f4a78ac0df1dcd0afe26983c6856f0afc15b865a9cdb1bcc3c78e6c90af123c28d485590ae215403e4f138c4e1b22788c20d060139b621583b5001a026200bc0431cd9005600a801900f9004e009801700f93c260bc8f089e1f10ac04c4f0d873e0efa149c293037d0a760808295053a196a282c2070076035c21c8f051c7600742824f0b8256394a784c4df1c2d3c1e01781990e4a1c9c38686f1000e03da782c583077d3c0e22780a89cbb0ff472e4f01848a029a77fc44d01513bf6039807b0146008c1de4e4d805e393270bc13b1c2d3bee3c7879a9df3189c3654e67863e0d1c3f5482d8a9e20b219ec33d1ccd3b0e3138ec30d913bde070828901e9026e110809a8eef06443bb84fc9deb16041524ef3805200941e0807902013bc6070812f094a1f3607b87cd09f9139627280ed02313bbe07487b29ddb079c0cd81b49ca3048c06f8e509dd701c403a850c9dd303242d24ee7832236ec07b4ee587e2118c6ee4d9581b23652771c03307ce08623f3c087014d17b63f387f6847b17b411e856d04752ea62da8ba89dc3048c76fc0df02093b762da8b58970b16c45c24edb8e1e03da76cc0cf011202c22b9c039006a08f22b6c56d0ae638fa76bc08901693b5638d81069da7124c3c0830a9da301cc03883009d9f01e403d830097672eb42d88bb28fbb041c3ee84fc96c716c45b14ecd8df2064273cce790e453b2e6c8875a9d9304940834ec782820c02550c5fb07662a82608c3f9077d2fde608863917ed3b160ee82d69d8705ec2364d978c961ab26b6c3411b2d19ce31385551ad906e633981b88dd71bac27e4ec18dde13c440746058f3a1f3a2c3c6050b0d3afe09d84e102353af609d84e107ea143275dc39d07813ae63c987ce9d6f139c275865a9d6b1c9438680f49aeb04dc6ba4eb38cda20a26e6c56f1b9a169a758c60b04793a1632f8e849d5f03641c94ead88261472755c3b31d293aa610281c29d4f00940df4ea5865e37f271ec1af1c791b062b386c09d4718cc22a41d78c4e15540eb4ea182720472314c32b0c5136163388d849bd73a0c2bc45518a6637aa052c551022a029274fc25d044927ee17589fa862709e41894e9d8d3a12aa74dc59b0e911e2e249878a9d3315046f24e3d9c7a09b43234e978ff61f6a74ac577085a3a4e3d587f09d2314dc3614e8f840e070a746c26d0e613a2e3488e8984e6196a743c21106093a162dc85769d071f9c41541b98c0a06e272fce5f07793a0614481b09cff046c73ec0ed01d6196a73dc3c70e131e8c38444438276138408c443d8886178c21e47b981961ee423c471185da13c43884e798e2a04122bfc02d018e1b7221bc57f086e0efa73bc0c3005a00fc06f8e4d9c9a1bb273ac29b020139ce20185cc88d71e8c38f446988d211aa731c6230d952ac61a7834706962ac2399ce630e65387603b8e1c9ce3041400781c8887f177c2f4843e9cdf1e1c3894e6d87c61bc2735c07b04cd39a634886c69ccf18246fe42d983e200c401f812704310b4616c865505a1399625784b50cb5135e26b878a9cc71cf40e54e39819e38e2730c39d077a140c6ee4e5f88fa0f4a72ec5830781396e06984610169396606f80f69caf06940df4e558b0206fa373c2c30576196a04bc6e70df6025a729c0e101ed39463e28e4f8e2e393638680f69c97002404c4e49836a391e0e68e458e7a1cca721c73b0e213906157819b03991c8604087208e03) (ReplayFast.packedGroup 6 0x147c28c81430a4e0c1c371883d14fa1afc30e81590af129f6366867f08a214d42998a7ca02b14e4228473383361ccc0da50138a72215a808c6cd035e2eaa5cac33b0d9a1b3c4e6834105020cec3679010939b0cfc53641c5904a2a620d5c2b5038a06aa2bcc6cd04e227342bc8b9494fb2a348068a7c8af315e47b650118d9a29b418e827113823db42bc900f904a2d6a2bcc1af0bfa15e228ec61d0a5a1afa28dc51b0a3a19346d5500d8c3a14bc35f500b846605042ae500980e601c417e42338aba3d8c2af422d845a08cc2f84e839d061a92803cdbf072d40160738f7a9997159c26b8ccaa0070b741278396901715941d9880aa00304dc08d47698cc215943b44dc38aaa1a3426a4417882e1ab22f6c60b0bda370a74ec6611d393fe600c8ff883271aac19185ff0f1615a42b5819317d53ffe3918052837f040403b81be9ffb19342f1851e9ff71d741464ff980c604027fbc2091b613fd6023804503093fce19d8f749d4b13ec7de47699f063e620cac1c70efe1da415a419380221ca4029c19300a6065264bc407192d370e3308dc28b2f071c2cb4db58c4e1554364432f865e36d42f28ea48e5f17f43974ff18bea094c7078fef903e35827f6c24f05ba0e527f5c1af1c1e3fa63f782909fcf09bc10881af06163b2c1484fe586b209527ebc3351fad3eee2fd84090aca1a9c330861f04263eec2cd869d0fd2204a7f1c6090d653f862fe8fdf84de0c8c74381af0af13a761d98e9d10253f7633786b09fb70c2c7eccd910fd13efe1b5869103a53b06337833f0d61188631084070b35380e2048e029b6f0ca47df457382a6387a2a4c1f51d81107e0a78548883b02f40c8402b8bde107420f8573005515262a48db68bb336042ec82fa9faf1ac4326864f02a60c642f7851e9fab36447434ed3826e3b4a2ccc5670c36071c2cc48238a5a208a130c33504c11f5e3558d810fad3f4e74f85fd035e0dec7cd4fd1831a062404680b49cd701d47354fcf8aca3e827e6c3471d3d37f63038dfc842f054c10b431b8a9a0da40ad831a8faf17643eb4f8f8a9a3e3a7e5c3f907853f264f285b313d53f1e1a28e9e9d1b19fc7464fc58c46169a7e1c3fb07853eee2048523091215942fd83b31f761bda2c5c6010b153f062aa8e62861b1224186403b807600e42c54fbf829a0c527dec661076620fc7cc481b8912206a7ddc7bd095519162b386190816124a2ecc5d90c8a0c127dcc4190a39133626687a49f6f0fb43784fb58c9a147a7a5c3b31e953ece1f684789f470ecc7d147438e861ca27d8c049009615ba38dc1c90e861c6a395c72b03691cde39b84788b2f183c2da867b0b2d3ebe0548fad8efa0642766c08301863b327d5c0e101e93ad6070812b1d693ea66dd81909f4f00bc01984ac8f6b1ed43c883b69f4b106429a851c8ec31f043b04fa3895a3e4c70d4fa18d5609c411c868b101118b61d986650aca102429185f70ff6126424988130c5a10b27cfce931c35202e25587c1101527ee2ff831f0cc206bc1d989fb0fde15f270dc5231c353e7629f811503113e6e108831f044a303c4fd4f8b8cc23e2a7ccc3b31d093e5e18f89fa82af14e4756849b02ad3e562fa84890cc210241d98f7d1d0a050c3f887ab0f8210c42568f93812a03bc0b84f918a723e3e0a78eac8447088c64a430d861a32527c6c7970ded3e2e2b3867b1ef13e16311868d0b511f7e0738100861b1aac3ec87df0f4a1b8c2ec830c99330fec1de4c958a463e122f5cc950bd6326269ac523081234d27c4c3a107fa0ef27c3c02702bd3e062b28e3c9bdb148c7c04d5181aa028a69ac5471f09325e2ff8492992b326425284a91aa117ae64a84a3192d0cb61968dec8a43333469b85111a690c6e18d85eb0bde1b2c32985209f0319941d98f811f0b122420485149efb148c7be4f838e621fa27c0ce970af93dfe1fd83c09efb19942fa85b909120ecc20485771d2e1452522c17301aa35ba1cfc39f0779265e522899713e13dee09f81009aaf17a42904d5382760462522c25d04a2291264ccd571932129c6a943a7874e127a4cbc257132d3de635484890fad37461098271038e1dae15a82471ba21daa769c0e50231126e24d841d0a313ac63558ed29d3f0c7c0d78e871d9627ea2a8c31f0bea15442778e869c7f18244ea4e15864a09441078d60862738542f583128c1716cc6654551835e084474f4495892a154211dc60b1d6238fc11d4f778c2a187c5db4f758d661ac42ef86490d893a6e29b84518d66178c228422984a6083c74d82288d03182410a86808dc31a240e386e10b62332a743c26f06463a1a2bcc6670f021dfc3fd875d0af21a7c146438f85ba0e3a5d4c5b917513c1e0958f069eaf04ac7ab450587fe141214ec13d05393b9e0958ee69cbf0fcc72f4571809615c2125c409049504d61f781349eb70f847ad4f2181c63c822c9c1ed0b2539b60618e6c9d8715547614f73824a064273bc1251ced39ce1068e729cc30fe4730481b8cca206a2e9c1fb0ba53db61388f6c9eb304b47ac4ef7825a3bda79ac0c11e69026e062809a9dff030477f4f0381823c0a7b8c12b01ed1c8605d87209d0307c474041a18ad6068237ac56b0de90e6e2b4839a9003033440046038c0635b27b3c13b1ecd0f561fb83d49ebb081c7ae4437880210da22fc3f708bd37f619f8dfc9cab)))) (q (q (ReplayFast.packedGroup 6 0x3a42219c5370bbe10ca370c14105fd167e2ef859e8c1714f42cf45d196be1b4c5ec44658236007c07480b5031501c60388465104a3b045a885d106760c3474d8f750a8a0d0c4b989211f7624122e8cb511d8211944128303054e174430586e1128e25cc49089fb12091b8637089588c1714dc81c86490ca636b22e8cb511d82209428d85d1068a0d4450a45d1a03e1b4c4c58a6688cb174419d8d990dc215e433f82710d56119c2f184650c16125c3b38987130225c424387688ecf15e44b0460b8af225e2232cec10cc219fc28d846516fa2a545e78bc905c616e47418f988baf0b941718a708ba315e47608a73104a2d442e890430a37053c29c851a8ba32d5c2c7c6d3179d119627c84fb0aba14fc29c8bba861b119c19d85df0d62192436141938da62dca038c58f00e20dc424486e10cc219fc13886ab08ce2094760833b0bbe18243588f7508ca19241a186c30a4e14f42e885d70c1610243b4830d109a213c4838913028e051410886150325182e4808fbb12b5175e48e8769124517464ae896d1bae25f22c7c07109121b842bc867f04e21aac15384671d820cec3008609204640942c7834307220e4c10482fd00d604f4522458f8646122437086610af219fc13886ab1d0e3eec3bf8b830f4a148c60440718ba21224370867f04e21aac4128b510c1601c453a86d3127e1da44a4407193ee0b8c5a88ec1104a1b8433084a10cfe09c42a28d9b1bca157c11984f907fe01ac038813f090635bc31384d5063a1b2432483430d5a1f5c3b3882b056a1a942c7904514f9163e33086d31ba23f242eb858f1f422efa4fbc2e316a22094330867f04e20c0c153868f153e14f42cf86c71b3637942ef860d068613e4359831d208d182e760882509121b84330867f04e21aac53285451b36379427c860b13ee1fdc291880b1f162a5a2e8c4890dc215e433f82710d563f3c7608a73104a2d4481283231ef220ac2e884fb16ee2d344fd8bbc9f9f122437085790cfe09c43558ec114e620945a8902506463de441585d1208613e47b5c53f0ab9174635582710cfe15e4370902506460b8c33085d1068a40843524b518c123daa4c5cb4f1f7626ea370cd9313161b848208303054e3f3c4ba86d3128d262e6c984890dc241044c586610cfe09c43558303054e20946c488290682192481c854114ea1b4c4a488ff207a250253ac94d12fa3f1c48446e19b2629d4820898b05c60a047c7842104e215146f288251b1220a41a086490d8e0d0c80f86d316a240d43708a149f8b1a347e24a75891241044c582e30cc2128433f82710a8a37942ae8a7509f220946c48829063a0d0432486c70d860d0c30690478fae20ac3528dd10da641162dc8edc9ba30b8c33f8fc91f762d6c51c8bd304a23742820d0411b26262c6c488250682410e2bc895113023f1c48650419b2641044c585791f222d5c4128d89068a2f241a08fbb13c141066c990430a7e150c2bc9041208a13ec3698b4c9ef3122433085790cfe09c47bc87d70aca0d145af50458af22f0c27d9040a08715742af84f908fa4106244898b05c619842bc867f04e21aac6c48825063a0d042e8834516ce2cec5af903d138917463eb85d110561a9481086d317b23f7c4f8503f8826181c20b503d8aca17d4309840b04221e2a81dc3fb0a193f3e20985372076146254fc53d0d1e40e253ad029207d262e6c9898b1bfa299648d86d31249262e532898b098e12846cd85451bca08cc2af8071027611f47e883431bfa262c24386610cfe09c46c48825063a182c3eb87f694cb37f44c584870cc215e46c488251b260d0454e8a711f9e267a4c5cdfd131629943698a8c931729d46c488251b260c741a0868f04e214f46f286c70686182c3fb8d81060a223c4c5460b8c161b4c4fa859714d5182e54c89f90c162a7a53ac5791b2629ce53886d3154927de33f82710d5629cc53a903d13ed29966c98a64a07f0d8c6cd854508ca157c1198627090204ec7e8503d8b66332a81dc65320730db4363503780f240c281acb4f16563e3c4a450338b6a16cc54c403b8c0200ea35ac5e30d6940c60388482a05f1dfc185502d8a7a167c2ef84668dbf1f9436f502b842217e43c550298d1e0d8c0e9502788de1582447c271111d40964f889e90ed2272a811cfdd1b322a9454e87691b1229ea810cb5f0b722d9a80fcbc513ba3eec548501d863e0a3280dc6091ae540661ce83be8fbb04a43ee50178982130c28483bea023068c7ae4ffb8bd211027ddc65f04e20b8c0d78e8706463fec3bf4f6d8d5608442fc8492931708444c54b9587f6130a20ac4150d7d15e636686cf172a0d4c2bc8d990d661ac43378a7c8af32e547ee8da90af21b345ca86b31eda2a1c1918e3e9edb2e5435986091b1215e46cc86cd1f760c8c4f289c720223db44ee50118d661824366901512113eee5ca8d891b321b3453b8a9920222a447dd89f8a02340544924579972a3f742bc8b951b321b3436783530d6629f62f9860914da2d6c7ef89c08af32e547ee8a7d0af236a45ca8d891b321b3435986091c7e27744f289c71edb3eec4c94a7d8af236a45ca8d891b321b341a9867f04e21aac7b6877f0eba1acc35885f30cba29f480b8a8705c64044146501789121e942b28c090a462dfa53ecbc51fbe2a422bccb951b320d4c33f82710d621acc32685e30c12) (q (ReplayFast.packedGroup 6 0x1a440484b058d12332a57ecf8d0bad2bb62fd8eaa95bf133c083419b8336015c02a87450e761f940e68eed05c6170a569c17f01611c6e38d81048c3f1bcc386861f01312ae60708ee695530f7c10c4aa39e7e1bb254fc20d0b5d29f63338fea94eb0dfc2d247dd81c61f72521c20d1b6127f63198bf693df0abc76f47d782461f5a288c7450e0d052628884d302911c862268720932f0dfc774498581923d52427c0bb109d24e60658190916b01040f686ec869b0d344fe45b38b6616c413048b38dfe3caa456c53f06d522864cb88a116cd027e110809e915701c45db4217842e2da240acbd9102a2a92454cae506a22ae2453c74f0455097e2eb8fd91d0d077610081dc80d301b4034825e914b00c40f885a4914717846cb48a1943e094c4e24815835e27c2365c26f0cce08440d78d61181e0a3230fc0091ee117261078ff08b572edc5dc85b9175d14be06185178256063a27bc3ff0a2d11b650a825313750c6e022804b09ee22cc18d88a5115e1b3445a8627012211b43248daa863713dc297842f0b560c6c45545ab89ee14bc21788290a06229c45985c90b5510be324864d085d172629688b5108e1a3c49c88af0da622822d5c8a309f2206c41288ac8a5f13dc0318067115214342978de90b5622aa297c52f0a5222d420b88aa8b5722cc031804b0092019403384f91152122c2868825064e22b42e785df05aa16ac2a945898c461a347d844f7908e151445a88b30d9a22ba277c3f51d7e138401383d281f307fc6e3400f81f2003c0da442f808e012c27b441f9b7a02a218dcdab092d056e0ad831b0caa196436543cf81023eba1c7c2af03990dae0728588867b012c79b432f82ee3bba15cce6709de3852130c26113090a4e19483a884c3098458f82b917be0cbc569829316ca0d145ef829316ca098458f832f15a609c42a28de51d822d445ee8e0914862a8c4f785c9038e186c16f82510ed5091e30d8246865f0dac21742b984c22c7c1978b6505720c7c190833c865f107c5e6833b1b26119c1d48f451b320ce45c485f3176a19a45eb89ef0812148c24483b3079d0ae61308b1f06920ae47608b5115463a1c4f742b98efe1d743c0874d04c22c7c760882516a22a8c5eb89ef04de199c10881af17f23582149c54506c60e3a130c26105720cac1ad839107260cbc14988148667082413142b98572290c30f8b65148620945eb8365171229d419989ee94eb17ec20f8bcd08121594354820f0bba1d3c70a8ec115450ae65ef854506d20e3c15c8b64902b0824804826285732f7c15c8a748667182419986b2883f107c29c8984883f26140a78f91083e404c7d2855d0abe08cc1ff9030867b27bc19e8aa2900f0b4c0bb82d6885f1adc3488a74865b14f436342b98d222b4c3478bc10cee398c5ee86c90c1a189c5218b9b0696071c15c87fd02061db440a8aa3065a201c4f7438f9cc62f7436486c71cd2290c30686270cee1a3c5698b9b1782071c15c87f70ffa3604081876d056a37ec58f42b586a209c4217888f056a093c18e838e94eb2f7c3638545130920360a7880c85731a1c15c495b863a0c8c7a241958d120652406c4670676178c7da86b08c7f12246f1451d8c7e14723d6c3631b691cbe0ec81dc8d83159435582110e5d091e1a8888f038e2034123438d841a0bf215cc61905710ce619c8fe285f718641e285670dee0bec1c687ad1d461b0210bc217157115be2d6856f12b616a247ec25d11f929ce1b08e6885ab186416a4a658b7216cc5b04a57956e01c457046cb9aae1b2a4fdc5b30d8117be2f7843a86af0d541ab8aa8844b08ac06282248bb7093440d87db0d3a1fec340421f8bb6087a4fbc1431f2512b624483b30a4612b2321c6a70c3a101c24987811076190c18249af87663e7c3b4498b8b62260a4b9c55509a925c62448fa292730d8c49c495b87ee3d424acc3691273151436349218a8a241248ecacf00e22c5a489cba9176524065a08b3f0b722d0a465cb91172616e45c7421f843e10c242bc24d1d2e1da22a5c3f507ad106620c854b0a3113d642b84f502c6178c6b9488988023c7a2a9c9391632154c44489008aa72c642a98afd1b52232a2a9c51b1612181c57684090c1226bc3008b110be6154c582848b0a4619941d98ec114ae0f3e0d7876912261fa429383ce9227157c2ae846f09f23762482c36b1cd10f3e1e7824c9203119c56f45538aa62c7458c86cd1635154e2a9868f0d8e0d8c58c88cb95be22263698b1a8e331c643a08e70909f0204053484d81aa09a240ec6d316410c661928e3c842f071457283351b322d7c46588cd042e2d5c1b283a916622d142918f9516cd085e10b83188dd7122c294881c8ba30eac07784c280071f7400186ea838b15e40e2884d14e2198c2e8484d80e215e40e28813168920ae6dd80fa838b3b0436985d10cc6197c0e24813867e0ea23ebc0df1c991cce0f387328f4b1a0c80647698cca382a0e9c68f03a51ad61ad8db68d03199440945d78bfa383a149c3330d0106960d2829286330cd40a983190c9e1ad46b845d180e215e413887a50bd20ea4412831d067e17442eb8a730ed216e43ab86d313891e965a286d3176d1da62bc8b67154a3f1c4f8476780e6173a3abc5fd1c1e06bc44445e98682406a219c88f0eae165a0cac271032a223a20bc53708661ab420b86490bd2) (ReplayFast.packedGroup 6 0x409a467ca170b72197c2b286271612150474c882d0d861b244ff8a191426192433b83430c1e122c4148a0d0812233c46b8ea51421235e24586a9064e18244c6891106d22814138902a919f148c35686b1142218244098335131a27d412f8a04917b1b3450f488386ae27fc1a98a04861308447b6878106111c6e13982a08e3300bc09580c90db9002e0f487190e06029c004800b0e3521d60718ade8157113c055486181763eb4427482f86aa388a3e1c33b13991eee1958d888ec30c9c352c5df0d8518f632f8deb0d49180e2d08d9c83931f9c28881c88c030abc58c457b81ae120a218c3f909050eee06a82628477065c402872c842b0854471823b082e23ca11dc8ef0d9a23c210ac031042a08ec46b8523119e364c6fe88bd11e2220c175866107760cd42a9806f10e90eee10a823b11ae148c6c488ce84770ea411d833f110508ee11d8667077508ee18e8031005e08ec148826f066a154a11dc75f0ff608ec1ddc82511c908ee0198d7d0682218210ac031006600bc10a85530476220c1378431119e0eec47286670af6235c2f48f6f10c20c747f48d7c8af708ec44183bb11ca199c2b282150aa609bc3548031006600bc2448fa70f7e1eec3e187fb0e621d8c2bd828f0d3623c21ddc431119e08542a9823b110609bc018802f1b320c7430083bb11ae12243348fa70ec20a42300c02d006600bc61c8167193d10c610a85530476220c137802d0066102430184310f4e1e5c3de875d0c7a19ac4728601105e19a419388d6905f00c40178fa70522235c18e8d728cd700c401986670af918f601680330812180c21887a70eba1e5c10a85530476220c1378031005e18f42be829111ca0c746cc46038be617ec2ff88e51ada218211dc33f18450856618866b0bd2085419a802d006600bc41788cf0142180c60f8c391de608ea417c66b0bd2235c19a802d006226bc6cc88e48cd70cd4016803310c230c44418c3511ae12243348fa70f7e1fec24c8d7d11ca19ac41788cf081217fc2184c35805a00cc6b98f6f1b3217cc46788e5081210c47498d7c98630cd4611cdfd119e00b40188d99102623944d788d689ef0a44607822a88ab090c3f344478d0e0f1430c85290816122c2238454806b00d427b433d806a0cf20abc03502ad291601a8a44898b00d4262415d806a05722cec0350b392fe601a8d6e882300d42084249806a09225efc0351b492f7601a8da697af00d46d1407d806a01f2453cbd7114e35142138d3e914f10ac4534bd7986a30cc2128c308dcb00d41ff86e4836f01ec21c8efd036e0f0a114c6150451239e02188e68c7f1aa431f409b83de026a30fc0c30c3d2c660718b18979b030c7b945d58bf63d2a10fc5d5043d29f62fe8a7c96fb08445be46cb86461b2a4fec46f13f912b633284ac935f17ec4d7419586a206525d9c32317652f062fd8dec81eb048c07a4ad381a22b4a3f3c0bd0fcd0cb6347832c82b70da40ad4bbf8cde3a2a150c66f05410a8e33782a2977b19bc72a464b8c96193432484b90539202e332880a845317e41144bbb8d5234d25dac26f20391d5e33387569767199c7f3402b8bc600aa5d4c6631d1918b6354862c95730e7472f4aa99f5a3c0a4cbc1f5132d03d606f80f4954723ac2b8c5a30ae123ae3378ef491cf032c554400d8246037c269800d1da90d5e1a7835691bb308c2148cc28d03093474b868089d3137c70044e58266064208ec13909ca1b9c08b811d09d239f2444c0351111231e2698f208137088404d800b03651c160168aa2878f02f455c400d8e0a1e74054800d078d2306096828905d922ee1cc83dd07711606102865b0b02173a458c20505363a9c73a488b87ca00cc06581310dd9221625b813f20751fe603a80730b99165633e8613078a16d42ca87f908a921fe0988f5290f7030c78a487387ca0fb46b2486f805e00b460c45ab975e06bc33385fd0502086c46e826f04220c8c2d585d716fa3fac3ab886d0fd21fcc09681f5168a36443a7830b044a08ac0708e531c9a1c3c1ed86fd1e2a10841d783c3067634647478d5c90db199c191821116fa1d5c1b9825e8feb00d402387f490d7030422680aa90cf0aac7704863806a29141c9485d98be34ec1228d2490b3189c2a086c8848f0a2466a406f84de399c765901c80db1a441b086c480d7084c123406999ee0e1469c403b84f20b6a01cc6671c1900d601a803b00d600e40368ec116a20c04034806f10de21cc43d886b10b20bac2fe8325035e3444683833506f63f7c436406f806a00ec03788bb11d61b4c473406f806a3b04037887f11161b4c442406f806a2d44034803b10c621740d788c7007201b403788c10b9e094c2dc8d0e90c700d45a8806900da01ac76083011162219c3698862916300e41288325035e0ae44108d091a0e0cd434f88b0806f1b3c01b4b898bfa2e22453c4291a7917762548d0c8847108c21588a70bb92e6e13687a88faf00fc3eb45398cde363a01bc6d104c100d601b8035067605ca28cc48f0a7214623d4c5650f512e4e2138f389723192432984c2971f06bc29183b31a392e262b2859b0e923582550c66515412df62eb83231fdd2d961d98d7c807719ac01d4b1f8092011c32c865305b51cde79c844d0e6d2c761f890189637390c77b423782d605b411b80a29633049473c4b119aea12c425c865a9613))) (q (ReplayFast.packedGroup 6 0x35540f98d129853010401e8c42984334540f98d5898331cd40da49e7809207f403e486f90de326c0f98c8090df07c40fc8c848f8f279c63c886f187a31a460c8c750f8e31ea4f3c0c1019630f237ec46f08ee279c72c870f0dfa30b46108cf518523cec6264c2d9a0a314479d8c2c93cf11bc23b89e71881311611a80ae825b02047814123825a04ac0918caa85b3311462f8c5918a6316c1f482d8937b01144de4c498026028a619cc6f0c6631c2610c3ed03f21f5a60bcc5d0c66317a60acc370c6630ca609cc130186032c6194c13984e031c6744953982a312c05d8c2688ef11dc4a980c70182304a4a9cc2b0176313a23bc0c3019602f460b447388ee11cc4a949e7807a00bc6108cb1195e32ac79d812d13cd219e6308c4910ce319a3e3cf3b07da00fc09381f90f8d311e098812518d530e602280cf00f930d67188e2d18b930c6674863319dd308e6498633192129d61fc8a74983f064460ac0c3017a3052415ccef192620ac61b4bfd99de324c62f83c719a12fd64a785b91291263e36688c888db11b412e8257131d2446488825311fd29d606b8a7490e3095c4ca485f84a6287242dc85b10e2094c42f4baf8b9a162403e4ba988723c121f8c04b07e201f25cac01f02352e0e2dc85b113d92c6601e8c46960b02fc0628c129607007c0514afd82563ea407d4adf9bba0f4c1d2c3a509852b2662880bf1425216e12e825710b522fe45f85b5119129d60098d94905704ac415852e947b03a408d4a2f8c7230ea512c639194528664418a1e8e2304b438880fa942731ec3eb8cb093cf279c37d4a0d8cde0a5c32d49ff93fe28340fb81e91a5128364ff8d2103da34e24ffc1eb03f207d469249e99cde22ea452c1311149279e0fc8fb68d271a4c27949e58b72097a3abc26f06462df47f6875680170904005400d88a600324f1c12d1c990d661098358866703541994419891e106201ac04500691ed62268f350e120f22007c12d0512003a3bbc1330eed06962c181a50cb6123445e447987ca1ed423c49d981a601140a088888b5b036420084828823068c6bd804907fa160c2d6822d08223c324e9c9d31361144e6bc82010a251a1e49782e304c105762b2826f0d561a1c7c1815c903f06bc6b0881f0ed1274e4c989a7032a27aa4e6c3270bc609ea4dec0d100f926b62c18e8e85a3011c02482d0934b0124100807c932309b458249078cca363464a460f8c2a184c3078a2491e719943348a9c8fdf00e43f78d7c91e301d403d826291df23bc31c863519a523be667863319a116ae54589d90b562c0a472c17502d1227e2d8825e90db36a45b6480b906a2e0a31ecaab04da29520dec27703790e2631e838913d118f631e880b137a21b453989a490db279c40589bd132237944f184ed135a01c44e989e508660c741d4483f86ce39a2405c9e70da627923ddc1f514e90c16137831f060918f62a289068ae7228c32d438993ce1b344f2429384de21b20aec5b10bad054e2768ec102ba0a4c54587bb14f60cac6cc8a9d154a054c18ac143051d054e0a984ed02ba2a547be8aa682ab09f40aa831482bb0cac6cc815c86b318542cd415d8672057212ac3b3107e1da20aec4ed065605744f4828f09da27cc19582551b12272a12ac14309da0cac4f8815313c23df41d489d882bb0cac0a984ed02ba2f245ec8bdb0f762e0c2b98143052609545d78359192a148c51e8acf0fb2094c13682e30cfe18fc5fe838917e915ce195828f8d621acc3278e2082bb0cac27681af02ba050c147857307521acc5dc860717822e322b9c28f02ba050c0d7832b09da15cc1d486b3176e181c5e08b8a8ae70cac7f285b90bae1fa435485fd035e159419584ed07521acc303857309122ea45e08abe8ae71aa45b88a2f1eee380a147c5fd035e199c195815309da2f3c5e885b90bae1fcc3b18573159209b4171867f051e18f407784f91b122fe47a785628ae70cac7f2415d8656362c1ad84ed13120cac6c5835b1c3e054c276815d179e24bc136867f0ae61aa434e83a91b122edc5c584890a46202a2b9c6a90aca175c3f48ba909120ea45db415d9c3e0cac2fe81af0cce15940a984ed0b72175c3f487f30ec605745648a030d52083c30a859b0812362455f415d865609b4171828f01de05b20a9c4ed11ca0a040a9815d0ae620d470c806700ca018c4348d4d11da23e447d889f0b9e0bf40d785b905c6345a472c4ed02a6057413a88948f5309bc3d448e3972a1302467ce37153619a45d646178c2e184470348bd87fa0e841e0459583060daa289c71b054209dc6e3448588720ef2125c02d018a086210ec8bd082e285445e8575043a283441486490b7217d43548091141e102c3098dfd13ea36242b28365068228144c6821115f9087650b85b90bea1aa42b28409043a148c50888130bd20ea419a89f5131a28142eb82110fd2166c7a386110c26286450f8e99141d087650b88e3142216e42fa865f064e18244c680af0b2a149c10e824b08e2283c46788bc849719b42048e95075612f424285130fb61fec40985d713e9087629384090bea1aa42b285590a061b345098a1f091615042898a0f0fb6184c2388c971a8a08741254595942e238c50884090aba140c50986cd143e233c6f28a0f143214a4238859491c710242dc85f50cbe122434083b31f7a149c74a88d789f2) (q (ReplayFast.packedGroup 6 0x374a009c0151e12156429b85410a8a059c162882502e60cec7608341004207041888f1710e611dc7e2801316b23bac64c8ec704d216dc091891118420e2c595823501fa16fc0828cc880270b1478b887308ee3b040b983410042070419d84a10a1614241df85b70026195c09186fd0b6e0c4407e85bf032221bc15581050e4a0a646128e6d11b9005e48f89b6802711dc06d8c210716005c00981e5165608d41c28e771971005e23b8c210716036c00981e5165604ac78381990e4a1c3430f8e5908ea005a0b3c33502e503f66218753131624da00ac0150ab203f4759813f0a1a0fec21e81671b110a1e2018c130b9a081c6c2401581fa364c2a0854502d602cc2ac80fd01423acc5ac884d104a181c70883a307b223f441283651bfa00544818c170b7e11346a1422f845e17c2142c287191a0a1463f433181922c12154c2a90c722172118c5df1ff503f607e82311dd605b40b7827f827e08f67608b511606040211ac6330c7235046a1873718bd08c61d480fd846a04fc13f80fd16b23bac19b850c81fb09fc11a84b7097212c428480ff01fa3da43d781d90d1a0e1c1188df7015d03f619d823501fe059c25884b904fe0cc40ec868d047a03f2198c23504fe03fc0b385410a8a12dc2ac824f104a17a419a85bf12060a64238863684ff08d42ac854504fe0cc4201839506c236e2198c13f07a614341fd833087a712dc198c167184223bc1b887c706621bcc392805286630e2c04189111e1e21ec4538bf30c6a359a13fc2350a8a150409f8559104a09fc2018e111ba614340398ddd07a60c9c0118609014623f445382998c0224fa13fc825046a1514769855911de0cc45ac8fc3053209fa198c55911de08d42a283270bbe12dc4fe88251da63b0415b827f82ce09fa15bc2f90d220adc362427f87162444610827f0b263b342398bf506611806369895e8b270e2c610827f1d9a0e14453447397e63b321c5cc150c6a28ba11ac97b07162d64775823504c50e2e284850b0a8a15044bd84a10ab205ac11a80d50716354471c8c49175e279c011801f188a07941018f850a96354c1b88387024627bc02987230e4a1cf4386847310ce0aa46458ca3193a30fc2c98ca088e7014c392870d0e5211cc57e8963186618cc64d860118d927be4f784730c66284a4bdc97b0a8a15047758b590ab220947e18e1111de2444610816b06763b045a880b31d8e070c0518c351906008c00f8f171aa63f1443985b718821d4c2df886f020a33140708f5692f719b441284a10ab215042a2850915be374c4bd80b302d50e560ec8dc5072925ee4778c2112f618d461183c7182d25ee6108c3511de2ff41c2897b14492cae611863514490cde19b8e6a936f297c5958ad504be26da5f9c639114d24465fb8bf28e6f109c39b48fd91fa24425fbc63917ed0cde19b826297ef18cc6a44bf39a8a18d46b54afd9cb22bf24f7ccad18ee33cc4f78cdc93fb2fdc4fe863517e50df61be83831a6130866d08c30983b12a4623412794a6298c524807114dd002e093800a983705dc70b45ef8116028a14fc61f1e3106f615181bd053d0e8e7e283a31bba17ba170c0e520010a1e0d4828b050e341a005c2af001504160c887250e1a1c8c38a80df020a03d47ab82e1185921ce01f88729317310c4c58752873f0fec1cf4b5980f62d62609c4030b9a2d6603b850c968f39ac70e850c8937126c1624a97827628f24dfc20b137906261b18188874737541d141239882048a1ecc3f507b10e8e7c28fc5074636ba123cce719de33b4625824708a626fc53f487184223ac242fc21d142d057e0af825d10bd057e43889c2802b16fc6a34013802a004c0af41a99a1234bc1448c8e81fb12c407e81a8886710cc12989c2937f40cc2dc8a968867094c4d089bf086626aa59acb59168e2cd42238b4e96c719b42614b19825616924c5c3e907c6358a0aec927127a25bc4bb89831216122c0ae48a586fe22924bdc5171b763c2a11ac16b046a05b24b1cc8918fa00c4473424798e6091c670465b85121c422b6c043008200f462b42318ada080c1188ddf0cb500860108c4e802f005c66447d7805e00cc0168c1c8f8f1f5c3e345b7856216dc49bcd6907ba359a439c0431631048e0918c69024e31d2433c87310ce32f248fcb631dba2d7215bc4b909620ada31bcc3b1ad60cc62158d6684ff31340928131196e18dc65f423d815e0cc40b7823d04fd21ce72c8f5919651f5e0648c128f8f304c06680c518551bf623b87c70dfa340c67981f90fad1f1e3e38c76905720ac69c8d0f0512324a188c02f006200b460d42c580463e1a13fc3110cb506a67c28d9f03520b1413f40178e4a1c34393802f1cb2005c66345bf931625fc2da897a8b6f0f7c43942b18b7616fc2db8bd4855730840f881f91a3d0aa61548d4f19820abc69642a9855632f41548cb485570aac1588d269207259449b8963123e240c2dc8b7c931716e44c54c4f804a057a2f7c5e50bdd3136092813119792d8e2dc8b62988f33846548cd913de31ca614c03f185123f612b88fc8b1717342e382070b15310e06581910e4e1ca437888e710e530d60648c3495fb3c2c57e8ca705123292433ce590e161c3438a8725031e032c05e8866988304ac6234c3d82823c425d7c20b175d284e50983df1a010e8e1d183d28faf33f43eb8cac985b) (ReplayFast.packedGroup 6 0xa1e3328aec817f0d5414387ea801702fc00543a58a9620441d240f981f2401a1d1c2eb05be24c21cfc91f16b629941304395873a3c12151c3f91bcd09ce13982a2871709bc43843838efa38ba009c22d00250db6092818e869f01d43b342a18542261a1a0c66f1d110cde06b85ee86631594355826f1f0635f2190c14d051d0c4635587a8861f0c7c190899e861304045fc414f829e3ee2183c57911550b661308a5716810b163bf875d0f021fec0d78d7d0ba20a4215bcb4116b60ecc59642b1884e1c82155c045009611a2150c93b06aa245214cc29906920d5450d429995c20d3c50342879b0620ba142c61d0bfe084474386430dc619046bf42778b3e1ab212bcf390e02213a123c3df0f6908de44188a9143108d63cc83ca84671c8c39287150de6392c083423181c63b22117c2531369078e0658aa8824704ac09140eb9bfe03aa0f0c5450531070e35486448383148c48340ab818202aa0dec13310e906a60f888c0830f079c720417b87f212120aec1e71ebd056e2a6815a829717ec4b841498bfe108a001c1290005049e06187048247030c1e741058e2a1f12075cd7903c609dc15040138406004a010c02f0ef5005e2fa85f90711004e0de81c2801b004c006813f0466003400980171e261354348802101fe0d0c6f28da916a220941d483350b7e02dc369897f121624c44468926816f24cc47f891b04be2522010c01700263c4c1b180210bd202ba010c013002e003425b84d50c92379411a8013002e3c4c1b48363001a12dc26a86910c4e03ac6f280ff05f20b141ff847d08fe2d4441283a900420c740b180b7030e11840918105186e33446a18cef1976352c06188c6820b247c369810502920e0c65b8c2f1a6634dc6668125024d0526672842b184d049e0418148820b2e145c040178026003409f82330026005c75982aa81d73b4c48282e0802f003409f8017002608ca047c6b10d66192435240179b523acc006808f0972004c6f284f901fe0ac427a88250d5a177c2f082b70abe11bc07585bf002d023e0478607001a004c48282e10752058c0c380150abd02de41280b70246352205bc825123e095c12e87b0811f003425c86ac802b0ffc05b400d802a04ec00682c51d663d8a006c00d0026379416283ff01ae15ec3138b51004338e420d80a2802b004c0828dc1001a0414162801309aa192400a81650d61005600984d50ca2189c00680150042049c0448237011d049e00983ff0c4e003400a8de508362d4405141058042004c27c800d024e0b142378d93014204146f28ead01d620a44128ec106ca1b4c32e815d12fd049e009800d002a0b141ff848281d725044a3894b088e2512010c0211b1200340b28021002600340c38dc11dad0086009800d002a008476b80891c72135478986270ca205ec2af823702da116c11740218026003400a818716a217ba00ac0d70abd00360098015001a04ec0108e011aa61a4407586c3024e14341fd8230824f179c7328230804300340098905152e05aa006c013061a00340098de5002a05ac16c8b59201640fc4148365004219243278ec520710036009800d06c63c4c0e0400d802a00347598b46801b004c4828de5002a0a1c27c8f8f02d605cc0a1814d02960c742af846f08fa12041ec860f016a3f44142887306860b645ac82332016078409089ff105237f441283410cba070c0918311048e247c0d48b35024e20ac2fa887304de0c1c3c087fb0fda19ac2bb863b07560ec4774800c85b33acc00ac013061a0052158c4030ff2120c2af42ab8abe142475c425797060e2200bc06907020e0c6774015802e004c00a84d50d223c4c1b68173061e05aa00bc2c507fe005400984831dd605cc0b588250cda1d8419a86530936405a00ac013120a005c775801506c621647e8813b08c900560b980131bca241400b8b5903c2304c5a386e113fe3bac18e855f07fe3d8c2418121027605ac2228f1302f60534614828504ae1f5c4128ec10682070c0918015183e1d4c391872905621bfc16c8f1d186d048e091815f0da6217a12bc39f1e4a3b0a00bc1730026005c26a86491bca2e44408816b1b563b0a091c2570865005e0098905002e0d8c36386490ca6238c0918a9703833f44155818c8247048c0c540178026005c5c887608247157c05bc0d30905005e4098013120a05ac54b8143096a0fec6f283d9063a128427c82f9024637a441286ad077e171c2ef860900521b2405781e303820d0c1b480b70ada27fc18882850abe11bc123891f1056005c2198a0e848f02bc2e386d302be091c3a98383056201a200bc0af0b8e0be43078017166a06a448f882b080e1594219830913190b16009855e8557034c2af429986d2256436486551c2502de0bd80b6850b0cc44a941a98aa62b5c56c844715b500566758ce5183a31ca006ccfb001a337c31a8ac919fe34142548c7a801b33b46738c4b18e600346544013802a004c073813f0352058c7ee8100846b100c2c541a9802600540b183a882cf0a5c1038e5681fb0a140d440138026005407e810582ca362207ec0150026022c0b28b5101460ea477540138ab2005400988250a8a05cc21e853701fa0c3c1628eb31efd03f6009843f0d8a036e3248828802700540b385370a8215141628f170042209406d8013008a05f40468eeb049219b480b40db8806))))) (q (q (q (ReplayFast.packedGroup 6 0x2022242ca710b1629b2227c1950a821572145c24d0fb21ef442b828b09590f6625284fc87af00f4061802d0ea50e1e19c83d7205a0e1c5ac8eeb04c50e1e1c3855d0a82158c06c88f11b12120a1ebc38707510ebe2e887b28703037c25480f686fb113c091437b864a3854607803883b7076c2ea4329863e1aac108825d171102fe182837d07020dec19d8d9909423b045a886b30bca18a419480bf0a4e14ac2288b7a817f1a0c7a289c915e20c8c05f8a2086531a0c3668b7f14ee271c577832904220c8c7f0874b06863584127839287030e0401b8b2d0d9a0eba1c0c03707020ebe5b78da9165d0df61bd833b06fa0e041d48b6e87031b34436437d86fa2aec1be86cd15790df61bd837d094209842bc8aef04fa25721bec37d0d9a0cec5bd90150c890df6182848709420cec34186a70a561b346cc8f451702121441c86450c221afc1a9827d15e10dee01b8b2f0d9a2cb2194cb6d07b22dfa182cb7516e6064c3668b768327255c0c9854514e62dcc006818883272c9c0c98b74846f08dc5588328858b1444427427b86fa09ec1bb837b19c109ee1be8cf10702338a0cac66d1be6363c4188eb30d621ab419a85e3032a123c6c3851904f6105c0b18b63075616c44a685f3075e253c18286ab0aca1b347428b31138a2cec3f48211080e0876309859a832b19b435883351d6637cc6c7850309420654162800d043a0ebe57186cd15c9087628184a10cda363c6f98eb30d620cd40ca82c5001a1ab42f9881310621aac10e8b691386024c5978b4b16aa2d74308821104de1024341848b0aca0f5a10ec503094219b46c78df31d661ac419a8195058a0034409821d0d9a29c210ec503094219b46c78df31d661ac419a8195058a0034418821d060b1b345af421d8a0612843368d8f1be63acc3588335032a0b14006821d0d9a271210ec4a10a0619b46c78df31d661ac419a8195058a16e418e85c904390b1635685f30d620c7413087c3165a2b8480789c116a62d24461826f0cc61aac2b28211035e122c33e833106221cc41d7874b0efe1d6c6b0822506160a3414881f5028a278a0cac66d0d5a177c3588335063a204c4188df31b1e140c2b0856d001a151448282610ec21b246f282f9015e194c33b8343032a296458589b1160e2c4c55686630d52122c7c0419584c206545468a9113362a64527848b0aca197c7d0419588b6171c130826f05d6198c18289d300d20b141a68acb032a2f4a2b6c61904c215b43678bd88adb15b4130865f0aca1aac01b8aa5102a2f3c5e1826f05d62ed4245867d0c8d186630c86410da6024c01b89f30572291a30cc6d30da22f6a2b0c5df0ac216c630c85b08c831b4c01b8b228c331b4c2d9c6d1131116c613086cf130d15b601b8b208ac30034130897d0ac224bc34886c5068624ec4928e9f121115860068925001a24ec7e3800d1211153e596803717150f5e333878a869b0d342d98a3f0b7229021a6ca3b0ada28e21a2cfc10a9e0f5a194c34d065208da094c12901be1f142528e4e862f0d2418b43338c321e2a194ca03068a282a0f0c14d03c106262a283632052158442c903703110a161918284862f0d5450a427d829a0ca435a835b062e0e441c986550cb209f4199829d02d1062e2d8899083130d8c0c586411e7a2e540c446e18bee17fc4e04307860e0982363ca4b00e229e2352c6d316dd1a2e3678b0c8cd71b344a74669887e195e23f82608ca326244a886d3130d19164af86cd12b919060468f3c8c6f034c6d942cd91460b3230fc8a314190d0645183408027228c009461b91463c6a307c8a31cfd10464518410834b228c0d2411d91460472116c8a30459160645185808c03228c37345f191462c422f7c8a31e99179e4518f60853b228c14e45e191463ada2e8c8a31cf9173e4518bbe8b7f228c2f8439987320f2a2dbc7b71e810e161c28942860f2b0c1838afe88e32be42388af2870b253c27d89448663199c198437d870a0df20a5c6650295167e1fb8aa2801f07c400742558cca095211ac2350db9164e06c83ff09890f1e25383c68b1f22b4170447b914223f41d1c2610d9e2532171c2e307462464172892685c7246c4a782e3125501ee1ef83c91bc211ea03cc07900f60bf217acfb50d590b6e17a86910e5e0b6a129c25310b9162e3668a6e8af708342e7807905f9153621c8f24845f08bc50544f3935226cc4ca806b13d913562298e2e897b13cc58e84bc83bb168c0ee438d827a0e320c2c35f0309057e0af8260899b133426a854d1511000e01f8002886708840d9434d88660d322bbca07145601c4500456d8b6a16e451b454d85ca2932266c4cd09a9152e24784c0899b0b7c1758ac4899313242664547835e17f4115449b8d12186c24d453780ca018c18082d08a171b340a9447388e6097a284c0370b1e2f4227ac6cd165d13565318b4305c62aca24dc1c7069609b416f876a890b1a2c5cd44818da62c8a23fc6cf168111de2348a1a88eb27942dc847386861d5a234c85f143911965aa86d117a1116e10882131325111e36989f2887f1b443668b42887b1b4c553440f8da21b3459c43578e4621fa0c6c43f087a2044207418b831a28f40c5434d86ae0d3444144338692220a211c6ab04de19a471a441b971a2dc40388abe87b3121c18843d386d23c4a1e7c40b0a8e1baa1dfc5b90bad) (ReplayFast.packedGroup 6 0xd0c541825f13a106360c68b3d17461b4c5d2418d82a606345d241ad8d9a2e9a081cba5174628a430a86b7124215145608de50cfe2e840e385970da61fdc3fe8b3d1b02040c3b6836302a60ad457d418d8d9a2e8a085c1250ee6042a0b5c13b01f9006600c859282b700647fb415780322a7a07ec0190dc9028e00c888880fb0064521402b803200aa033c01902ad019600c84c480c700642ce4061803216ba025c0190491012600c8db0808f006403e403b807624c4369892a807702443248d8e803300ec00c401d814605aa00cc019006e232436688c48037058c2a54019809600ec00c8b510a823c4c584806b1b72023a00cc01b00c2019c2418eb31052006403180670ab2075200cc067003601842418eb310520124324806500c63b0418080470c9e0b5c0ad8825003a0f0400c81011b3603f20adc8db116e1b4c46c40fd80ca018c18082e30bd5012e0318019003a019c02588df1d8220945a8803b112a04041e088ed1a9a21a40d788cd10d2018403288f904d2097468585dd18fd012e02581950ab9012e00d806300c201940338eb310aa01840338543090501162fd82c68037006c01d80450096263c466404b8da21b4c47d404591f200dc462403b80c6018400c833b1d82364c6d48b510611006e2b1801b008a012c130831b007603f4462836310a503f64128ec116a223a44438e9f10c9012e006853d085e09da022c2ab10860cb40eb801b00761624025804501fa094c4298847108a212c42886ab042639a41e2852718ca357c224863105f5006e01d8589035a006c0f081d7108603f6424818d038e214200dc36910a60184032835d04ce056c03182ff00c6018400d801d00ca019c19a868506ca3b041d48609077a06ec7fc885b189203f44538880835b056c0f0884482b71a441b381ac80770124023834303a60b6413c815b11361a4401d415b869623140ad885284f30b641a181d30b1209e4168834b09da019403385cd00c601840248045008e099c17f88bf05510b4617286d3113909e600d804705a22c7c2e7827905b614da172c4ed112d0b660e981e11085074e0e982ab04a7075c42441d38686074c12988ae83a7074c16c887d068e232216cc3431fe5074e5a881d284a70cb4006856283a701942c480670b9a0d0c030826305ca074c43b83511132248442841d3809201142da82d903a6210c129884085cb0d0c43c834705ca231216cc5b500961b4c16c83c511720b9619d839285b335a431c8d42831b012c024804503190aae2a2855e83af150415541d5885e14320d6c27919b5063662a8d2b089a34b20adc35b029a3fd20a7c16f200a05ca075c2e505be024a035c5550c4e036c2aa806b063a023a035c5551bca1eb4057806b02b6053c1a4806f0ce6075c2a98a071362083c0e3849b14b20cfc075406b86920984037807112e61a340a78349031a2ec40358a2a831b06546cd415b8f5a06340a785550c4e056c0ea8ad482b7056c3d6806f0aaa189c1e989ab15b628142ff86a90812083c6f286c90aa60d0c2cc415b8f5a056c0d6418d831a0c0c0d6c3490ce6106416c418d829e0d245968b530aaa1aac1a4806f0812286c370845b06a216646f28b60829f0d2403785550ce6189c3d686c906d2113c130857705b209444d8807113a9028e06b80a281b7036c361406f8ce61eb41a48ab714023b04527855504c2198c17581d7155a01bc0d6814f158e063455d844f1b3620945a88ac31f862b2c5c789a683af075c1b48335029a37d21a4c82d069106366fe882d031a0d260068d9a831b155433987ad05f2370c4168a4f1f1e2b1c5a88ab704c20bac50080af134e094419285211a5e059423e818c81d703ac69142a191d615ca049c9270542296c35580930a36119c549882516a229bc54d899d0aca17f4108839f0a7e150c2a28a8f14fe2a9c20583490c3a35dc3d2439f8542296c5a8899d0422209454d85fd0aca024c2338a6f0a362a4c1938a890d560e7c2918a791b82098453f86130816124c3688781154e08e44908a50873f157c237855d09f20a8452d8b51133a08444128a9b0bfa159404986ad0cba119c537851b15260c9c54486ab058e29e46e0826114fe184c2058493079e1b443c08a8f154e08e47df8a50858f12242048dda8543024c34241c5906207140ca866d066a37bc7b786af0caa0b1a0e2c66d105214f425e85950cda1ab42ef81951b9e20c458e82610a7a14ec24686751b1e07142b1892f08621a5c06c8ed1069e15cc163827b0b4e0a841cf45958cda2c846c7803715c112f629e84bd0d9a19b46c786d312a1138e3698b30897b26243368d8f0da2253a1cfc6ad0c1220948078a6d15c227041cf825e858f37e425e82c70b2912f624684bc875f0ebc2718e00852f160c14b861f0bce22f214ec0e502363d9c14e458b93d203da2b6ce7b1c5d11ae23582308ac33d24298452b896215ca28cc2af0a230494719450382660fbc3a9429d89b60a721c1c0bd07061072200c401134902360468e5a88bb11746ee448f86d6039476982c30576192c26d8572890b0dc470e427184e206546cd8a7114da17a44cc85f907522094759855d063a0cd45348a5f0a4e150c529856514c20844321835513e909c65318485104a105c2a2808f1bca24845348a6713ea0c7419a8a6b1492159433286a90912294c344888f04e2)) (q (ReplayFast.packedGroup 6 0x1662b5856700b22fac0958133026204945f28c0717f62f9c02d82a705760b0416185f117de391c0a3405b97d604945f3812b17ca03940988bfb0266301c02d81210ad2159c2b282e1053a3afc26384a1096e300c77d8c00833b114c2b641478ad61594140829b036a2fb20a2c52303b6208a097c6f9127103ce71481b481e320945ed4085845e2c82010c021003a181c04284670d0a2b92042c08506ca1202042c3651641008600e8021010a364c53840a58d52102c10e4085810a00845b38d9300390216137802116a20674244857511e600742b286a91b2627145b48217064608441df89e50fd20d0c6c88731061619f44a881431f3a2d32010cb51033a0074010808504ba111a042c01d033a2d44010843d003a06745a88021088e00740ce8b51004215441bb86ca804315d44798421154a27c440a88f711ea17f40108f9b04c1008614982b904220c7c13784890aca1aa412c825b014a1fbc01c83b1075a1d7c3ad80210e9a364439880f30a8e08e418581c10356051437d8741010a1b6a052c25b04b20a4c2fe837305d23a1c010878107623d0a008c0111db5025e287812e803b2d4400e4085839e1bd200ec085003a199c2ba85650d52025c2d58489014a235446989cb15e617f40d7826f064608440d880f11ac2089411581f7004206ac04c80f30df60a445d987410ebe1d6c0a287fb1b221cc42be8e87075a1b6c37a82b3047e073a078c32304de06bc24486670e961d74188828d0d362e32010c211064609bc0d785fd0912199c37886dd0df61cf40e080f1038608ac3a587490f2e1d741888d91051a0c2c743869b028e0ab401082b9039e15f40d083ad0dad073e2c881ce838706ac04c41c184220c8c13781af0bfa199c5d984f7028e02620d8c5bd171906ae1918083081a099a052c575012e16ac244801d081217ec1d98523014a067e0d78b6510ae09543f8852709f21eac813842c814b02144f985b913e1025e04b80a4829706bc2918b6517821fc40a187ab0f82052a052c085171a16e45c540978a1e06ac042801d012e0cd418a8565192a2f040e087d90f7a12b4141863f0d3227ca04bc01d035e2d945e089af0fe2050c04a87c1095a03bc19a8170810b021400e80970fd2175c5a889ca812f021404b801d0a1e029457981b1171902960cf840b16d62dc424486670aea1594354826f0e622e3420d867b0cfa2e1c5bb849d07a218941008e11014a25820cfc5f50aca1aa45c6819f0a1e06c600b84e2833f2bcc1ac8a22810b02140cec50f0aea04ba04bc097176d04be0d58b510b55025e5c58085803a148c24486670d022a842048aed08de13e43ac401d8aea29ec54584090a4623cc24481c30a4e007455088d715d9007653d81c30a4e2a2c244857511e617ec29183b30812224444985650d5202143df87db095a12ac0978c9501de038427c83ef02863eac385870f0e261ce43e98097085a1e9c3cb876903e62a947cc84ff1eb613241cd819f0dae06c403f855b0436007204bc46f151629ec1d9857511e6122429180850f7e12ac27c87590385021654585fb0a460ecc20487fb09321da42168e1b03e6031c13e8085043e025c0ce427d951618b4552412f8912148c1d984ad025e12aa0e1c5fb1516148c1d984091122224c12686811036215c3ed87d903e60fbc24c87bd085a386c25680c7025e1bb402f8735100a067431686e90386176c2e2419d833a087c0d842798a4615742af84f908de011213ac81d164509a6108826f07662d9440f87ef0fd20dcc7ea4267891208441378bb306161e043c187fb0b1a35f4254851484a72cec20b8b3283af1b344a641c789ea2cc20d5cec10356005c0e38657176d071e0d5801716a20cd41898b41150e275451580af05f2133419282511a5d06ae5a881ab002e209459f86d3175906ae00b81ab038e2d143698bb8838f040c00b8ec10bea15d42b286a9038e1b4c4eb8a2d1512075c30a820f10421d242cd891308163a6446541d7945a385454441c78bea15d42b286a91372284430a820f1202298c0eb85c90fd20c742cd8d89038d075e4dc85d714c506ae21f801782a636a40d5801703ae1b344b5401783ae20cc129897f04a62d440d581d712ee20cc00b81530c22099c0a9890b04d209ae107891684d310242b286a71776166c0a187e904ea2d940494267865636244af42538a1606aa0ebcda904f906ae1298b511b52054c19584671b1220cc6c78ec10bbe179413e82610c92193c135828f0c5219e41a18143125e099c5bc8a3115222f144ee868704da2d942f687e917961d942b781ab03ad099e4ae8c950fb61f643fd87bd0a46122474e897c84a736a413e896884931984331865f1509084e4b4896d12fa25d46eb895c83af373407c85a90af60fdc7b4839683ab3b040e9ca0903aa075c487854503a6282a0ebc1d716a236a419d855d2016053c5ac83bb072d075e0e98a0b0d1e14f436185df08ce28240eaca070da628120e9ca090d9a281a0e2c1c50aad071e204818883771a5c1a041ad817e2cc20c9d0370ac506260c48b250d4a2db20c4c1ad16e206240c9902912a906264aa8b6d035a2dc4263800d124206220d6cb6d0d9a2dba081cba5035a040c4b341ad835a2e9c367833b167906b65d28ba3031a1b4c59e418d974a2e8c0d68ba3174a36645cf85b9031a2bec7ba8fdd0672) (q (ReplayFast.packedGroup 6 0x186c2cf8c030796132c605818117d62f8c05e84e48097016c60382c117f600ac25085650ad20b24167800f0bce30041f383b90f2a1f9403a8c0d0f1e1c9409b82cb17fe01645f681f117d60dd402580b9031d012e1008bd70802300c60280431115003e01582cb17fe0b045fd82cf0592016c60382a717ca09cc00787710ffe012c6008075181a40440e18bec80eb159c2b286a303f20fbc2e1404b80b600ac1d584be801f2f942508bfb0aca1c3439a800f17da068c15286710ae6012c5f28c07181238ac5f4808b02e500ae1658bff05822fec02d8c07054e01642b385650056303435181f907de170c402877903620bc2033c5690aca129c1dc402b85962ffc1608bfb059e0b24153856b0aca00ac03a8bf106e6019c2b9834111d635d45f68be503520a2460c877080cf0b3c164864d016604ac03a8bf100560b2c5ff82c117f6016c60382a700b2010c1f0809f180a03340338c010742397438d8bed1aea00c45f282890a91027e02d8c0707c2010c02c8beb0192019c6008f8907423974210843917da027c5f040b380ea2fc401582cb17fe0b045fd805b180e0a9c02c85690ace131c2738c0300860f841e587a10f3213c440782811aea2f9438c8bea80eb03b408981150222018c60280ff09ce300c03a80c1018e02ca07fc0ed00560b2c5ff82c117f60b3c16482a70ad615940dd80ff0ae5070e0d481b186ea2faa076c02b05962ffc1608bfb059e0b24153856b0aca03b42b9834101ff23ac6ba8bed17ca0a240da87350ee20ddc0d440ed859e0b2432680ed01fe01d4095cc0307ee15c207fc0ff180a04360658bea81ff02e42008beb021a030c05e80b397c23b645f1407580b6301c1f0804300560b045fd80590ad615940338c0108221c6c5f68d7500622f9437682891831019e02d8c0707c2010c15380590ad2159c2b280331dc6017c3ba87a30f0e0f2c1dc84fb094e0bbc5f282811ae900ae10082c117f60b3c1648055036207c40fa80ed17da2fc40d184111af63004059859f0056300c2e9813700ce01d413140b380b6301c02c8569098e04440318c05076a3022015c22d00560e9a033c5690aca018c4df8047180a2f8c06a844d17c2109c23c405b827603fc02d806717de0b045fd81b103f2136c7938c0c80cf016c07f81eb03ce07b40338bfb17da303434b84db0576100c2c0406783d607b45fd8f291819016e02d8beb054e15ac2b3806717de073439e872301fe04ec02c89390255016e153856b0ace019c5f781cd0e8e1e8c02d8569098e137c08a84e11816300c79183cd180a11142298be3016618dc0b4406780ce2faa0d0c4e11806010c02c812107c63cc2033c2cb17fe016c160827317f603fc5f2813b054e0dd4099806718020fec0e185170e461c9c3cc850703522fb409081a0838704ec286406780ce016c5f281c1895230220d5c0431d7a300a099c0cb019230145f881fd01f9019e1608bfb05962ffc1ba805b04e60b3c16480ff17ca04ec153856503861c441448bed00ce15cc47585851d7a30346008c03008622ec3c6878f0f32222c090812b9ec63012033c1fb034604ec32680ed09b6186c793858707f60e846f38067093d03fe02d8be5054e15ac2b384a117d603fc25a84af0c020b345fd827317fe06c41ba871105122fb409981cd02562fbc0d0d011181904ce39e8ffe81ff2fac250805b17ca04ec153856b0ace1594600813301fe0b040d58bef0342073439f870d0f1e3dc445d80dd0886300a07fcc0101fe04cc5f584a100b62f94153856b0ace15945fd81b103821924327867103862fbc16981cd0e7e1c343c78f0b11762fa460184e11835070e15382cb054a2ffc5f683750cb5070660080ff00b6130a0d8c1eb03f207c45f78c0d17da0b2416782a081ff2fac250813b00b215a42b280ed09b6354c0d58bfb0362079402e81f507722fc43c780fd0e4a03fa0d8c4db01da354c0d584910ca619643268beb0942016c5f2802f027601642b4856503620ee43c787870e263c2c7b88be9000e05d437680bd17c506c6153856b07ca0fa41ee8c05181a300c03183a51e662fc42d18be317de201c12081c917d106ae0998beb0942016c5f2813b054e15ac2b485670aca0af41608bff17de06840e6873f0e821c343c787031e163dc41dc8be90012015c0ba8f0117c5068602c85690aca079402e81e903da0ee45f88c0d0f1e03f461e8725180a0dc470241338942016c5f282a700b215ac2b485670aca0a0413982c117de03ec385870f0e7a1e4c0e6805d077104ae153856b0ace12d4257860117f607e40e68bef05920b3c2b941259ca62fa2090c5690ace131c2708c0307c60f2a02dc05b02422faa02dc05b17f604ec0f281f503d607e40f88bf117de30345f680fd05920b3c09282970806187c6028c01008e26f426d80d517c6167c5f082b11805048602d8bfb054e01642b585690ace15940908d75094212e425884b7059a30045ff8375024a2fbc0e6873f0e7a1e3c39183b900ae063a092c2c9059e17c2090c05b17f60a9c02c856b0ace0a04090873d039a2fbc1658bff06ea0bb4283872700a5048602d871b05022fec09d82a700b21dbc39182ed06fe2fc410180fd01ff24e4602405b8276016424782bb05820b0c08a85f117de2214179829b01fe01047758c01067a2fb47948f630066079c6028c4317d5) (ReplayFast.packedGroup 6 0x1c5f880090ad615a440c811706d62fa400f80dd17ca00440178bfb02ae2f7c6068bef07de0104058871917c6021c36b401197ca007c2b3856500223034103840117da2fbc1448733048202c45f1401197ca2fa403a87ff0e1a38ac604400797d600440098bfb0012001c1708be500f6301c0b58a9703ca080c5f480a117d901ee0088009000e0b845f280591812129403d842108722f84061829e80f700440098bfb0012001c1708be51812129403d408983e203fc7218f5880f713e402c85690ace1574350845d18060f8428087d10f921f943cc80750792303422285ac800f00440098bfb07f201ec0038c0680f7036409d816b00c6279c0f28203181a2fbc03d8bec8027082407b400780220fe40308be5098e001c02a83ef181a018c087801280ab01641ec8c0880270b745f2801100b201741f08c03073a117c21b801317da03fc39a8725083a17bc5f14013873a117c2c18f05086a004a003c4f900220fe403084c700b21f443e487850e761f943cc872700ea3034031800700ae12140cc400797ca00442b48567000e0f2c02a80c3180603fc5f0839d17522fb2030c4c701b2016409b815b00c6011c4f38bfb181a07941018bef17da01ec603805b8d460fbc2db80748023016c5fd801100c2131c5f58c05180e0fac0658009000e163c2ad4007980e2fac02c8be5181200bc25283d90f9a1f2c3e78785000e1c34393821901f60b9c0cc406197d63014065800900b215ac2b482e117ca00bc0448be3007a02cc06e80e917d2021c03040b381122f8c01e800905c22f940178beb180a004460383eb0196016c5fd80590ea2016409a86f1181a07c40f58bed08222fba044c10d17c200241708be517d630140088c0707d6032c02d8bfb01122b4c5ff81110166047a088c375005e00240128dbf17de01040f58b18821b00241708c05012a04345f1811104ca05a2088c2e111c904365f5800905c22f940918445089a377460140ed8ad615a408d80dd00c31b5c34a401197d6016c5fd8c05001201642b5856902760fec0768c0d041626fc0308be301aa00f45f0802d0102043408d82e101ba2f9400884a10a1904362b484c709be13846058c03025a1c2479140ed8276032c00480590ad615a40fc83ed01da2fb41018047137a03545f18be1007a00b42bf808103421b5c06e811a81db07e4004803103422a5c1708be917ca028658d80fe80f700c42b38565024206840cd87a080b704e4104805b02ae1fd41f88c0d07f6300c5f58c0704121fd41ed8c05001215ac2b485670aca032c03d8be505c2131c00783cb05020a6c3cd8bed0e6a07cc0da407b980a032c2b4856701422f840768be3089a18cc03d40ed9db202ce0c0855a814303bc602809501422f8c4728139001220640b440a1889a048a02dcc0500b2034406a8beb17c62f840508c0707d6016c1eb40a1827200240508be5096e0a72050c02d010200f402c856b0ad2159c0f18c0b1e122fa407082470022027660184a11d79016e02e80d517c203445f1808117d602e41048139180a002402d8be506fa302c17e82810cde04740bc8eb517d1016e00485690ace0b84263800f0cde0a542f08c0307961c2477f400f9aea12843bb400980b2003c5f7800902720af45ff809d1802016c0f281ed03d230345f8806101a203545f58be317c20914430405b81422f94017809d180200240078bef0082016c60382a700b215ac2b381cd0e8a02cc10280ed17e203dc60283eb021a1bba07bc3f901b21fd2076c00901660814153856b0ace003c5f781cd0e7a1c8c0508be5005e027460082bd17fe010402d8c0700b23d9460283f90fea2fac06b83790a5e2f82059c2a70ad6159c0078bef039a1cfc39a809d1802002409c805b180e15945f6815d043602cc1f583ef180a3034031820d17e229d41108be081371cd437985650a9a3c945f08421013502ce153856b0ace003c5f781cd0aca00240508747100a1d145f2802f013a300409c804100b6301c02c86ef0172055c606869d0b85028604e8c0100120b0c15d800f17de0a9c2b585670aca03942f38d751cea0a045f681e71c91027600482bd17fe04e40078bef00b6301c153856b0ad2159c2b283e7013a2f9407280b303ce07b40f48bed181a2fc473a84a107721e543c687450f3207441228be3137e0fdc60183cb0996131c60581810231027602d8c0707ce002415e8bff001e2fbc15380590ad6159c25380670f2a1e1c3a28713039a07440f4824517e22f8c0688dcb024900260078bef00b6301c153856b0ace2fec0f581cd0e7e1e3c0768be5001230041f3806680132fec0078bef03d60a9c2b58567039a1cfc39a80ed17ca03fc5f6827300b6301c3a3880500ea303438686f300b20ff44d685831eba086c01483c11e0a128421080a101ee2f84004809c81ff15ac2b28289036903b602d8c0717f60a9c2b58567001e2fbc0f581cd0e8e201403a8c0d0e7a1c8c09b80b31802031c6ba84b309760b345ff8beb00b20dd43ea819917e202e41058060818f0ff438d8297040e160c2e540b3854e15ac2b3800f17de073439f878f00b6301c2b48565013f0f9c045c3b90097128c604402b97d6030c5f0400f80b6301c2b485670aca0b0416482cf17f600ac250800f026e179c60083e707721e543c6878f0fca1e643928075181a012c4758573091a)))) (q (q (ReplayFast.packedGroup 6 0xa9c28840078012301c00a8be5027e1e4437d878d0f3200cc0128c03000e03545c98be0804b15a42b3844d079100563c3871300022f9c02c801387023022004cbeb0f0e1c4c0008be700122f9406f84a71ee10046061800f82c22f82004c0330f1a2fac0048be90f221f84025816118122f84215852480131c540008be7007e15ac2b4823101c606f426886d71816300c03f808701062f8c5f08463019e02d2003c7870f2a00045f3803f00b2159c2b283f5067a079402f80c1019a2f8c5f889bf13ce01941018c0d17de2fec0cd8bec800b2fbc5fd818717d90006002800900262fa40bb817917fe302c0008be505c2003c263800718050006002801317d205d45f180011802004460383e717d60164033878f0e4a1072009c0011802004460383e717d6004c5f284a700ce39bc7854013800230040088c0707ce001400485690ace159417084c700262f8c0bf8bff001e300c1cc879b0f1e022a007c00905c22fac00780c901962fc460283f300c1003e00482e109ce13ac26380011802004460383e717d601642b58565001e0a04337861f0bc22fb414a8bfb06ea07c439581968027002417084c70026302c0008c010022301c1f38beb006601642b585690aca00f405e800f050219bc0ce8c0309d6139c2f0861f052a2fb45fd81f101e5004e0008c010022301c0028beb001206045f183c70b1e2f92008c13b0012004451e8be917d60b845f2811b01ba009401380050002300401980590026300c27783f5088a0e0c5f1817f1e6602b45ff8155068a3014023823707ca032c0f28753008203e45f7401380b215940e0858a802300145f58001180215a42b38565098e137c2708c0b18060f741cc879b0f121e3c38187e3076e10840038be900222f8c0bf8bff00261aec29840139806111422580151809004605e84d4800f000460083dd0ace0e643c487e3000a2fac02c817502ee2f8c5ff84530ac100165f5800906d600146038eef02d90016004836b17ca0004600805907ce129c033878f0f0e1f2c38984fd1e16131c1328be88003001c5f8805917d600043948984800300140008c05001215a43ce80111c0213a426384e118163c8c60140118f3a0024002836b17ca2fac0178001180a001c5f880590ad2159c60383eb0022300c05383cb17f6131c75040118002301460383eb0f3e0044004800506d6001c5f88013098e377422288008027301c5f28be91de23022008c009000a0dac5f2802f000e2fc40008c05019a01646e48eef04ca2fac5fd8c07098e07d41f580550fa21f3c39d87e511ce086407f8075180601045f68c0d17de068c0ef4005800e2fc40008c05019a0164002817502ee05e45f58be317fe302c1218379116602aa002c00717e2000460280cd00b22fa40028c0b0302060c5f58be317fe0de44598454800b00043ac800717e2000460280cd001204ec5f5801117d200145f280e505c212dc6ba8ebf1ece136c14e861f18062fec5f6804307be2292008c001180a001c5f880090ad23c24074832f152e05d46058ebf17fe131c5f18c0304863c8c384886a800b00bc5f583fb0276001c5f88001180a033402c80e100220014043808317c62f840bf8c3917fe07941bc85a51dce0f7c04e401181c22fac017800717e2000460280cd00b215ac2b489391dce1c8c25081ab0dad00065f58001180e00240088eef0f660ebc1b58027096a05ec0b44011800e2fc40648001180e04ec00480590ad615940088be501ca0b8425b8f6709b60a746ba8bfb0502187c0fa81910e562fb2008c0111806010c0038bf101920004603813b0012016401781910e461e6439e8073094215646058013023628f4076802717d205ec0418be0802704ec2b48567098e04841e583cd181a0174229801317c62fbc100803480e701640c887250e1a1c8c3cc813b001215a42b38ee71e1603745f4811b1e1205d42638c0b17c6114c1e64011800e2fc40648001180e002475f84e11572037407284a11dce2f92000c3f9000e2fc4004805917d60324008807300020dac5f2807702722fec0fa837f014210e40538c030a9a12840448f0717da0fbc1ca8c0c814f032402183e10f7502861fc801100e60004004836b02e501ee2b4856707c208d203bc00906d6011c40c80d702d101ce017802d17ca2f8409b80d7008d00060008c0d07de001c5f881f700222fac06483f900f6300c1ce8073021e011c0698be3007a140a039c0591e661d545f1400197d6001c5f8800900e600045f7801f180601dc03d81f503de2fec5f6813903462ef430181a50c1d01de2b3802f0062085403b8be517da168401482971eb901ee02180c9001201642b4856704321b7439487990796131c26582e118162f940c18bff06f2145a03bc031005a2fb45d48be0803f0e7422f8437003d00060f4800080e7001c5f88beb0192002402c805d07c2300c1ce845f086e007c5f780130e7a1a5200fc1df0b46069c22c85be802715ac2b3801e8023001c5f88beb019201642b5856700e601dc0f2801100263034106840117f62fbc1bf81970e461cf400fc1cb047e09045ff817f17c5004e0f280c900b20fbc0008bef03fe2fec1bf823b00e9000606480590ad6159c0008be302fe2ffc11f837903961d0c0cb4001808215ac2b3824103961cf43a086dd0e060004053401183ca01dc0398beb07f2) (q (ReplayFast.packedGroup 6 0x2f9c01f805900521bfc39e800517e2031437787e5005a3034009800981a62fac5f180091e3a300c229802f8ab2302a016c01f0ace159401a4005801604fc0038c01001e0fe40008be70ace006406c80fd13ce080c0024029803e000c0008be7007e016436e80c317d5007e0038c01001612dc09f800f03ca03f45f881f503ee07bc5fd8c0d17da160c458400b980e002c00f8be0801700b4012800f000e30040008be70a9a05846018beb17d20f84235800a803f00b404a801f17da00bc0168095003e2fb40188007180200045f3856b0ace2fec019803d181a39742c1802907420e740b381bf177a300c2b980c707c2002c30187a117de1d141c7403d804a016402d4033805a000c0038c0100022f9c01f856b0ad2009c06e80e71cba2fa460680830dbe01d2018c007180200bc5fd81f903ea07ac6068bf117de39740138410805f39d4073816e803f001c600800f07f2007c0f781f117e22fec06c815a803f009402c801f181a0fbc02d8bfb005e1f3c797402f8006001c600800f07f200045f3803f00b2086412580b902b62fc200fc02f17f62fac0128003001e001c600800117ce00fc02c80c300f6042c60182a7055e007c5f7402f805a009400180071802003c1fc800117ce00fc02c813d00fa018c5f580b917e201ec0c88c0301361c92016c025001e001c600800117ce01642b585670aca12840178be117d6030c016877702160644601805d07de0a9c391872504660e74606801f0e7a1cd42108f0517de2fb40c381b517f60a041c6402f894200940008be702c22fa40178bea804b131c012402f9e42015c3ee402d87c218140054025801e001c600800100662f9a001c00f000e30040008be7005e00c4016804f00a201345f28bed17c2004460380250942000c2638033899e1344605845d180500960038c01001e00bc5f2803117da00b45f08011180e035c21c8567042a0fe40008be70a9a06dc1518e3b180601243498c0d09a22fec35188e08023035c1fc813f096e06dc023400f800e30040008be7180a003c60383fb17d6032c008802f005a2f945f0813f096e05845f48f21098e1432008c01117c230145f580cb000e30040078c0707f600045f38059181210a449c823302e6131c09f84b70a1900466028beb0066001c6008025001e301c0b08be500022f9c06f80cb00b224e477387230e4a1ca425087150e6a1e7c76484c7007a300c1ce8ddd1e4a111421087b91f6601746068e5d1e520042012c03317c6010c5f2800117ce037c5f58be3180a032c0038c0100b224e4773872309421e640128c031b323aea012c3df0049010e5f58c0500b205845f08c09025e3cea019cc0500022f9c5f480e300862f8c043803280872fac0008be717d2301406580071802010c0418be11e42131c01e8c031dca157a01ecc0517d6016449c87230f3215a42b383df007a0f22021c00117ce038c01f856b0ad21b643928beb180a016449c4041800239445f3403d888a3b5a007c00f17d500ce0608007180200045f3803f00b215ac2b486d9002a1c5c222844d020e300c2638ddc802b15ac2b4841e801f3014065800f17ca00542528c08802b000477c8be6801f301427c855b01960fac0038c0100022f9c00a84a10eee131c2688c031dca37745f18445001e1bfc39184e4801f38bc78e800e802b032c1f58007180200045f3805903221c8c3cc800b18063c9421087b9088a37742638f210466003e0078be8801715a42b384d10795001e0058c070aca15a4003809e8017002c5f5401197f603fc5f6400b80022f9c0058be501be001c2b48565181212a47ab80570771002e00380330ad215940058c0d07d20edc5f5801117f600540008be7007e01642b3856500322fc40fb80c900be201401ac6350b8100465f585690aca001c0058c0d07d20edc09f803300022f9c2b381f900822fc40088c0507fe036407e89e704062fbc5f6869f030e170c4028746801704fc019800b006a30140318bf1007a2fec5f5804180022f9c01f8059132d00f601a8c050ad21594003800b076e04fc05180d7181210ac5f040358aca15a4003800b00220eda00acc0500231094604400b80ba015c1f283dd180a300c5f58009880600245f189d901a62fec009873d06ad002609f806317e2100c0008be7001201f44d28bfb00162fba004c56b0ace035c5f0800917de090416281ca8013035c5f080810b46005422280a91ce61bfc1ab8bfa800f1e543c6878f0f0e1d1437f87250e262fac00383db00ba015c1f383e507d20f746038c05181a300c0048bf100222f9400980d301ae2f8c5f0884f1e3a09042228bef002b0f5401481dc80231c54008401380022f9c2b58567027e01f44d28bfb071e2fba008c00117ce3b8407a8517054e0a0416f8f2d17f5002600383e9181a0f9460283e7180e1e1c389800117ce0164031813f00262f92003cbeb0f1a1c540008be70012301c00a8be5027e001c06480cb026600445f88c0517de2fa400c851917f5001e00a8be500661e1c5f58009180e1e3c392800117ce00fc02c805f03ca001c5f881f503de2fec5f6829b1d8e0dc41b6400780022f9c01f80590f0e00cc02f81e50012301c00a8be5027e2fac3c687150f321e3c2b4856701fa30140038be301a226f419e84031806303415f83c9116a07cc605844517de2fb40be8d7917d2) (ReplayFast.packedGroup 6 0xf6108826f064601041858b990f02101c309803c808b2d4401481530a7220d42d580071c4e0cec0248027136a267c1c480450d5609bc2b28f990fd2114429989db0cfa3892024c5390052009c0a980071b52389c590833b1b322a945a889f1064608441378bb717b220545b287e90fe636443a787630616151c4fb8290808f00841d98a95161e09bc19187ef05ba3f841a18390808b0e2401089e080533b047f980271b5210841b0838716a20cec18683970a8214f403c900917f2120c0248b590ac5009e0a98029008a364c0038da9067606246cc8aeb00e2009c01d40459b26202c014c153005201146c98af2808b3b046c98045124224d2022cd93082e2ba435480070cbe159431e8aab0cfe011419681d910b20c142a98ae70916135c4fd404586c624d2021c53d04ed00a6021833b000e36a46c9818900e20c347ba80290a8a0d842dc892e8053001c6c98da9031201c419d8b511eea3b041a183610052097c4d1404396a2001c6c98ec113962e2c23a8a7a808309bc1df821106463f6a01ec32300023db2009c565076610242fd821109121aac5b281af06621fa442b86bd0b3500260098bda800f00243558007067636646d48b511d823d14130803f008600f40c68bad13ae1024108895b0082093c5be862b1711010e5a8833b1b323b0401f80091e8a09bc23385f31b1e19741308d9311a227245c0821112b606bc66b8041049e29146438b7d01de07e409885bb1766049c27b4041835e0e4c68483430c6a097a01fc8271d520e5a01ec00906763d1413782610d56001c6cc8b511b260dc401e8389178e08444ad84090a46088c0008cf90286014c0b78723012a38e437f82290fce318a01ecd8f0cba0cec7a280071b3236a45a88d93076600f44ef852304f2149c40d828b09f2356c7e58562807b0ecc004833b1e8a09bc108895b103e400c3f74009800e0cec6cc8da900122d446c98b0d160226cc5788b1502963d12003c00706761ac4326880d02b22592003c4670bc6125c4068009127a0cec6cc8b51000e1594000895b0711001e19d8f4504de001c6c980bf080e098430984670bc61ac4326851f028617cc4068b511216256c438400784c2184c23385e306761ac4326851f028617cc7a28ec100122d446c9841701e22e344f98b23000e1594203838a80772b2c01d8acf007a0c342a2892c807b2ad43698acc80771b345664033929a253c00e86cd12a100765a888ff0bf200cc409891b003a251c2278825075225044a483350aca0efc49987e90422029200ec417003900ce412803b127e250c4a483b316a223fc2ff803312a2105c4a38ec10a461224204819f123500ee4a688251292250c4a78bf50cd6254420b88291b12251c324866f063a1224048891b128200ec4a283850a520b544a581d916a20cd41a180b68077105c4a384890d5225242b2894f0cc214f41968de508d20d0c4a5818b0cf624ac211883f126500e65e7802117b100d601b8033929e1b341d14031829a05ba017c4bf09223042016cf7b097214aa015c3a91b26291409e87de805329dc014833b0da6297a014ca77075206243698a5f0012295436386cd14f6009e23385df00d900964bc80131301008e1098260803f1e5c3ae85d70d3e00e200ec94f03ae194200cc6cd1789005636689688027128400e40118a460112007c06f0075002e12488ce80133f5c00b400781262c8c19189f2800b2a1c0388a588007249449d89090d9625f2000c003180e00045f38025000a2f940948c08800700145f2800f17d600245f080c30006300c0008be700b215640c88c0b0e46134c08240038022001c600839d00122f8400780031e2e131c730842100150046004802a801700045f38059046600c2001c00117ce00145f280df0006003c01f844508c22f8c05d808100290026005800718020024250800f087200145f2800117ce15645f58c0b09a63be460180bd1cc211845f1400b80121284002804117c900260028be500022f9c00487a30e3e1f14007800718021534601800100162f9a004c0071802003c2a68c0302f6008c0048c0d07c600045f385690ace0f2c005c4d3005d002600780071802365410d80d7000a2f940008be70a0a2fb400487390e1e03d41448bfb0282028a004c00517ca15ac2b2815d1d022fbc5ee8bfa800b001c600800f07f215ac2b2800b027e12dc00f800517c210e406b801102f60f0c0238bed004e3bf47bd821b037206cc7228012800b001c600800b096e04fc00783f900022f9c02c8565005200245f8801901b2018c07e89e7040600145fd8c0d17de2fb439f874507c60abc39a871d18063bb455c8281098e040406e8108801300a402b80071802002c25b800117ce002460683e318063c94210802d0de61c94018cbcd17d500b600780991e72020c5f1808d17d1002600f800b027e001c600800f07f215ac2b2802d0e0e00240238013040e1cfc5f68735086500b60148057003e001c600800b096e000c00783f900022f9c01f856b0ad21d1439d801301a62fac5f18081005a1c8c00487030db603747bd814717f60dfc1b64009801600a402b801f0012003a016c00f000e30041fc801f00161d1400980d317c6020439d84b7000600045f3803f0ad615a437f86d7109e03741208f7b17de051c06385128053007c0058003000e300400783f90002))) (q (ReplayFast.packedGroup 6 0x17e42338b5a801f0c8c30e852d1d0e003c37185fd107a1afc33c800716b9009e2b3867b0665003e30e800e8043000c3368ec1001a007628788250035000e4128ec100060034287801b00061ac4760800d104a007404b833b0cd100764128ec100061ab430486b1105200342878489001200e41308679066a0cec15b8b5b15c229b419889c0803700dc0048038800720a44128195000600bc26040039b1e1ab430480af104a3b0441486ad0c121ac419a81631b1e06542ae80030a4e0034287801b038a3dac00e8343004200241308037154a27c45ec8e9f164100866c786b1066a1ab430488291d8206b4138800916ce2b844e08285166d007635686091d82209441486b1066a058c6c781950aba000c00d800d0a1e071413d827100122d9c5ad826115c2270414c8fe08037150c021400385ba3b3c76884830a8611ec0048002803300845af400d801a006c284400d96a2006c412801d1d82003400b80251b260cec01f80190d9a2c2c548802713b900760038b54801b0034019401b801a006c00e404386de09ec019401b80922d4400d8034805b04fc0c9401b9d82006c19d8d8f08a2010c324864f0a6a14cc0a8802d02e62fe419b8046805b1f7c016819280570cec760839300560e42024cd930069011e7758562808300245b3401d804a3b04006882516a23f5c00d85ab008200747d2804714e22b944e28b5f04a62d9435582110bfa15943f48621143d011e00e804900871ac47fe86b2803b01045a88ec11fae209400d80250286010c2288535003a260413a830f008d0076572801d16cd010e0a1804116a23b047eb8825003616ac012831d008601245388ae5138a09bc5b282111fb501260208b511d823f5c412801b0b560c740218047136a29745b287f30e9e38540e94047904a16ac48682691251010e4128980808320944c08b511d823f5c412801b0b560104494401b832a0ea4336801b139901067eb8b51004a01045988ae5138a181c24a841304de08441918b69169a0bd4243867d02860c448174041808225847eb8d890c0e104c17a816508820eac6be87f30ec626240d786d31f2e2c82020cb511219003628d800d007a2c3c0128b57104a2f247608a9516a2278415c8a34801b003401ec33506410036760851b001a0024548400d807a146c5a88825008e01040068b4f13762ccc10883230a862d4c2ae8dc1032a2ca4081846d103d00365a880070676364c01f800d0086009e35380270d723f82023c0091615010630e851b16a21a9c4128041000e0cec6c9803f001a009c021c00913b9009e2b2826f042206bc2398323004e346c5bc81490d3e1fba020c03d0a3620945a78b5113762d5418b8fe0807b3b0401e88250d9e146c5a889df01262f1c15c8a32807b146c34540318cbe198c54c401d96d229c401e89c4801b2f14004c009001a001a007c21108161a9c74385d90dc620dc28e400d80121b34012400980121b4c018804300121b4c7608031104a011423480330a8a366c047800d063a09dc00e800e8063002436986cd00622d444e240319d82002436686d314e200c44128b5f20420efc3f48041008e2d5a020c56514e217dc354840900420ea419a8ae504222df4317859a80633b045a880090da61b344128031038e29c44e28b5f10523acc1b280210c9a2b945ab8df102860102018c0310087078401940318062010c0068d9b006500c65a88825001e16e40228031063a36247ba8343136d01161388032801f19b456e8b3f00e2003c01d4031904a11dc00ec5b90cda2d442e489b9135601c44d089210039003e490803280130024309800f00621b444c48b511d82146c4f9809301e21194205802106520ea419a8b228063003c019800916a23b0428d89c30126209423285f916ba15940d78045014a1fa43a485d70c6a3584113831d12b602540188ae2808b2d444e1820f1439003e35b800f0a8a379402286d510061cb45a8882500a6057c05785c7123e33ba022c5451bca24845a881e11d8220940af80af01260be404785c704f60c741a184f3009203ac022834d00d1012601d8ad1113e2aba022c20f012603ac136849b06f62f52007c009082e25dc20586a9129e184c7608825012625fc5a8890b04ba0c941358b888013002400785450a822592007c009008a150c2d9894e801301240078465008a00247608dc10aba157c4128b2f09f206542378b5d001600445a140098da23b046e0855d104a06540048096801f01246f2804b009a260c4bb89650ace1aa4584882d001e25bc24580910cee2d4476088251216024c227897f00160c62026cb5103c23b044128349139e024c5cb8af70572289a025cb39069200ca024c417008e1b4428d8988808f146c0194045881e2e7200fc21104de1594353801f0ded00966d48024804f08442dc826f06460efc0208a7d0fe6050c077874f02e202542a3402586762d4401380490bee14e4014842102a6001c41a85ab008a009452e8b170b7200845b28b0f0f2e114440b853508e22be430980850c7500960228b510052054c29c88350b560cec0138421000e084402580471792247454e826f0646088c0a1816f02da009471c8d750309012e02282110d562d4401481530a7220d42d5833b004e01242fb800708ce363c22885e30c9a14d428f8143007a2a745408f99080e184c3f485650b35) (q (ReplayFast.packedGroup 5 0x1a1400586a9000a27044d883891336264c4ea89eb04de399c2b284890cf62022002c0010d6e00a420b8b511d82209400482610006177c342800b0d660c7419386230c4e18340188007001a001452789211249003610786a9001a2d6c5708b41166e2d842fe826f0912102c013400d801a2c4c5d58bd304de399c2b3867b0c7e1dfa006c251041e1aa415c8af51711002e5a989dd178a2a445858fcd1461000e000841700160cd41d4860b104a00241b28003011e149c011400b800600245a889090006000400488251d821adc0148007127600cc49282b912f9000e00085450006157a003c009000209844128ec10d6e00a423b89f914723f4c0ea40038002182c5a88d9b0a8a01ac0ca80db206e3d8a000c825001a3b0400080110006003c0038015066a00245a8800b0d5209845368b5b13822d0457086790aca17f4244826f1fc2004c10883310d72153c3c583ab0c0e101421d4015800e004400b8034800f209476080030022000400680071b1e0cec2338d930cf2192400b85630abe177c00a814f0a4e006477580d5069e13741c985a70686185c20a8644803336245a8827f17f1005e6c48b510006000476085630abe053c29f85431dd62fe4016823c80230094020800f801a3b0400e8003800206542b14001801a3b04001866d001e20942878001002e006c00c400f801a143c0008017007a00d2000cb51000619b4760800d104a0084000802500310006010800100122b840048001000619b44128d931f962bbc00080091362000c3368ec1001a209419d803f15fe29645c78b128003002400f800f0042000c3368037000e0004183802f002900066c980070af219e4001866d0cba11bc760800d104a004413783230676000431f877f0fb23a1c1a186bb0056093455d401194ee004454c403784c2000c3368ec1001a209433c847f09122d6c5368b37066211f415b401f8042007c01b8021003e20941c480030cda1974237800d0086002401c80118812148c008869d050d003e01080030cda003c00f80370076010e23386cd1c7d00ee4128389001a11bc0a280090073364c4e340378d9a270200fc0071385003e7608825001e024c2bc801f00763b04010882514d2000c3368923005f0d7c015401f9d82003c04985790cf2084430e800d081614b401080030cda1aa42b285fd092620ec36686bf068601140158a4e801f084430e800d081614b401080030cda11bc35488250646003c1a1835506a600bc01b8565035e1b0400f859b0b1a13640038b430e92093422b8257045500de01080030cda209401d8a1700570cec6c9802b10c605bc17b8eaf047900be41285f30bfa) (ReplayFast.packedGroup 0 0x9000220947608b51082e1adc01482610062000c2ef8623064e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22686 : (runProg 6 (evenMask 217) (s22686,get4 s22686 0) p22686).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4099 := (m.poolC true [14, 49] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6593 := (m.poolC false [30, 51] [48] 0 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  intro h15 h64 h78 h80 h87 h112 h120 h124 h126
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u110 := (R u126 (R u112 (R u78 Z2390 78) 112) 126)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u126 (R u121 (R u117 Z3136 117) 121) 126)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s22686 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3797,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u68 Z1006 68),(R (R Z5218 u87 87) u120 120),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1863 68),Z6537,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u126 (R u117 Z2784 117) 126)⟩,⟨⟨(R u1 Z176 1),Z4268,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1288,Z5372,Z1288,Z1288⟩,⟨(R u112 Z2071 112),Z7084,(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R u57 Z3010 57)⟩,⟨⟨Z490,(R Z4909 u15 15),Z490,Z490⟩,⟨(R Z1446 u124 124),(R Z5548 u124 124),(R Z1446 u124 124),(R Z1446 u124 124)⟩,⟨(R Z2268 u48 48),(R Z7472 u80 80),(R Z2268 u48 48),(R Z2268 u48 48)⟩,Z3384⟩,⟨⟨Z749,(R Z5046 u15 15),Z749,Z749⟩,⟨(R u64 Z1624 64),(R Z5695 u124 124),(R u64 Z1624 64),(R u64 Z1624 64)⟩,Z2601,Z3594⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3837,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1088,(R (R Z5255 u87 87) u124 124),Z1088,Z1088⟩,⟨Z1924,(R Z6749 u80 80),Z1924,Z1924⟩,(R u53 Z2822 53)⟩,⟨⟨(R u78 Z274 78),Z4372,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1336,(R Z5409 u124 124),Z1336,Z1336⟩,⟨Z2136,Z7152,Z2136,Z2136⟩,(R u64 Z3071 64)⟩,⟨⟨Z546,(R Z4944 u15 15),Z546,Z546⟩,⟨Z1502,(R Z5583 u120 120),Z1502,Z1502⟩,⟨(R Z2347 u125 125),Z7567,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3445⟩,⟨⟨Z833,Z5089,Z833,Z833⟩,⟨(R u65 Z1694 65),Z5763,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2648,Z3649⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4052 u15 15),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1135,(R (R Z5304 u87 87) u124 124),Z1135,Z1135⟩,⟨(R Z1975 u110 110),(R Z6902 u80 80),(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u57 Z2920 57)⟩,⟨⟨(R u4 Z341 4),(R Z4454 u120 120),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1375,Z5465,Z1375,Z1375⟩,⟨(R Z2185 u110 110),Z7259,(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3257⟩,⟨⟨(R u68 Z592 68),(R Z4980 u15 15),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R Z5613 u120 120),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u112 Z2435 112),Z7665,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3501⟩,⟨⟨Z915,(R Z5123 u120 120),Z915,Z915⟩,⟨Z1762,(R (R Z5811 u120 120) u124 124),Z1762,Z1762⟩,Z2689,Z3713⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4169,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R (R Z1230 u87 87) u120 120),Z5341,(R (R Z1230 u87 87) u120 120),(R (R Z1230 u87 87) u120 120)⟩,⟨Z2010,Z6986,Z2010,Z2010⟩,(R u57 Z2949 57)⟩,⟨⟨(R u1 Z392 1),(R Z4609 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1396,(R Z5517 u120 120),Z1396,Z1396⟩,⟨Z2224,(R Z7423 u80 80),Z2224,Z2224⟩,Z3331⟩,⟨⟨(R u78 Z683 78),(R Z5001 u15 15),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1586,(R Z5643 u120 120),Z1586,Z1586⟩,⟨(R (R u112 (R Z2505 u80 80) 112) u128 128),Z7780,(R (R u112 (R Z2505 u80 80) 112) u128 128),(R (R u112 (R Z2505 u80 80) 112) u128 128)⟩,Z3569⟩,⟨⟨(R Z968 u87 87),Z5171,(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R u4 Z1827 4),Z5989,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u117 Z2738 117),Z3745⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3803,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1013 68),(R (R Z5232 u87 87) u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1879 53),(R Z6553 u110 110),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u126 (R u117 Z2788 117) 126)⟩,⟨⟨(R u65 Z202 65),(R Z4301 u124 124),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1302,(R Z5379 u124 124),Z1302,Z1302⟩,⟨(R u57 Z2089 57),Z7100,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z3014 57)⟩,⟨⟨Z517,(R (R Z4917 u15 15) u120 120),Z517,Z517⟩,⟨Z1471,Z5561,Z1471,Z1471⟩,⟨(R u112 Z2279 112),Z7502,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3390⟩,⟨⟨(R Z754 u80 80),(R (R Z5055 u15 15) u124 124),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1637,(R (R Z5702 u120 120) u124 124),Z1637,Z1637⟩,Z2608,Z3620⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3854,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1100,(R Z5269 u87 87),Z1100,Z1100⟩,⟨Z1939,(R Z6782 u80 80),Z1939,Z1939⟩,(R (R Z2857 u87 87) u120 120)⟩,⟨⟨(R Z303 u15 15),Z4388,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1346,Z5418,Z1346,Z1346⟩,⟨Z2154,(R Z7190 u80 80),Z2154,Z2154⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u4 Z555 4),(R Z4951 u15 15),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u78 Z1529 78),Z5590,(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨Z2412,Z7586,Z2412,Z2412⟩,Z3472⟩,⟨⟨(R u65 Z851 65),(R Z5099 u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1706,Z5774,Z1706,Z1706⟩,Z2661,Z3675⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4080 u15 15),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1152,Z5314,Z1152,Z1152⟩,⟨Z1981,Z6911,Z1981,Z1981⟩,(R u121 Z2930 121)⟩,⟨⟨(R u4 Z351 4),(R Z4460 u124 124),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1381,Z5487,Z1381,Z1381⟩,⟨Z2190,Z7281,Z2190,Z2190⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4985 u15 15),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1557,(R Z5621 u120 120),Z1557,Z1557⟩,⟨Z2440,(R Z7683 u110 110),Z2440,Z2440⟩,Z3527⟩,⟨⟨Z938,(R Z5135 u124 124),Z938,Z938⟩,⟨Z1788,Z5827,Z1788,Z1788⟩,(R (R Z2714 u120 120) u124 124),Z3725⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4188,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1234 u120 120),Z5346,(R Z1234 u120 120),(R Z1234 u120 120)⟩,⟨Z2025,(R Z7038 u80 80),Z2025,Z2025⟩,(R u57 Z2956 57)⟩,⟨⟨(R u65 Z424 65),(R Z4680 u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1406,Z5524,Z1406,Z1406⟩,⟨Z2234,(R Z7428 u80 80),Z2234,Z2234⟩,Z3339⟩,⟨⟨(R (R u78 Z699 78) u80 80),(R (R Z5017 u15 15) u120 120),(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨Z1595,(R Z5651 u124 124),Z1595,Z1595⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7821,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3575⟩,⟨⟨(R u4 Z976 4),Z5182,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1834 4),Z6253,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u117 Z2744 117),Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3809,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u53 Z1032 53),(R Z5237 u87 87),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1903 117),Z6666,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u53 Z2808 53)⟩,⟨⟨(R u65 Z214 65),Z4309,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1313,(R Z5393 u120 120),Z1313,Z1313⟩,⟨(R u121 Z2117 121),Z7112,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z3038 121)⟩,⟨⟨Z529,(R (R Z4924 u15 15) u87 87),Z529,Z529⟩,⟨Z1485,Z5572,Z1485,Z1485⟩,⟨Z2299,Z7512,Z2299,Z2299⟩,Z3418⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),(R Z5067 u87 87),(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5713 u120 120),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,Z2622,Z3635⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3868,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1113,(R (R Z5288 u87 87) u120 120),Z1113,Z1113⟩,⟨Z1949,Z6821,Z1949,Z1949⟩,(R u64 Z2873 64)⟩,⟨⟨(R Z328 u87 87),(R Z4410 u124 124),(R Z328 u87 87),(R Z328 u87 87)⟩,⟨Z1358,Z5430,Z1358,Z1358⟩,⟨Z2166,(R Z7200 u80 80),Z2166,Z2166⟩,(R (R u126 (R (R Z3207 u110 110) u125 125) 126) u128 128)⟩,⟨⟨(R u4 Z563 4),(R (R Z4963 u15 15) u124 124),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u78 Z1534 78),Z5597,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R (R Z2426 u15 15) u48 48),Z7634,(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩,Z3481⟩,⟨⟨Z885,(R Z5111 u120 120),Z885,Z885⟩,⟨Z1726,(R Z5779 u120 120),Z1726,Z1726⟩,Z2667,Z3686⟩⟩,⟨⟨⟨(R u4 Z151 4),(R Z4104 u15 15),(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1184,(R Z5324 u124 124),Z1184,Z1184⟩,⟨Z1990,(R Z6944 u80 80),Z1990,Z1990⟩,(R u121 Z2936 121)⟩,⟨⟨(R u68 Z366 68),(R Z4503 u124 124),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1388,(R Z5500 u124 124),Z1388,Z1388⟩,⟨Z2198,Z7341,Z2198,Z2198⟩,(R u64 Z3273 64)⟩,⟨⟨(R u78 Z632 78),(R Z4990 u15 15),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1564,Z5627,Z1564,Z1564⟩,⟨Z2445,Z7707,Z2445,Z2445⟩,Z3536⟩,⟨⟨Z943,Z5149,Z943,Z943⟩,⟨Z1808,(R Z5836 u124 124),Z1808,Z1808⟩,(R u53 Z2722 53),Z3730⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4204 u87 87),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u57 Z1248 57),Z5351,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2033,Z7066,Z2033,Z2033⟩,(R u121 Z2980 121)⟩,⟨⟨Z450,(R Z4697 u124 124),Z450,Z450⟩,⟨Z1419,(R Z5529 u124 124),Z1419,Z1419⟩,⟨Z2238,(R Z7435 u80 80),Z2238,Z2238⟩,Z3353⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z5028 u15 15),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1606,Z5671,Z1606,Z1606⟩,(R u121 (R u117 Z2550 117) 121),Z3582⟩,⟨⟨(R u4 Z984 4),(R Z5189 u120 120),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1848 68),Z6453,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R (R u117 Z2752 117) u125 125),Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3829,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1069 117),(R Z5242 u87 87),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1911 117),(R Z6733 u80 80),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u53 Z2818 53)⟩,⟨⟨(R Z250 u14 14),Z4352,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1326,(R Z5404 u120 120),Z1326,Z1326⟩,⟨(R u121 Z2125 121),(R Z7124 u110 110),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3060⟩,⟨⟨Z541,(R Z4937 u15 15),Z541,Z541⟩,⟨(R Z1498 u125 125),(R Z5577 u120 120),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7523,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3425⟩,⟨⟨(R (R Z784 u14 14) u48 48),Z5075,(R (R Z784 u14 14) u48 48),(R (R Z784 u14 14) u48 48)⟩,⟨(R u1 Z1663 1),Z5742,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2636,Z3642⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3883,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1124,(R (R Z5299 u87 87) u120 120),Z1124,Z1124⟩,⟨Z1963,(R Z6859 u110 110),Z1963,Z1963⟩,(R u64 Z2879 64)⟩,⟨⟨Z334,Z4436,Z334,Z334⟩,⟨Z1369,Z5442,Z1369,Z1369⟩,⟨Z2178,Z7232,Z2178,Z2178⟩,(R u64 Z3220 64)⟩,⟨⟨(R u68 Z580 68),(R Z4974 u15 15),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u126 Z1541 126),(R Z5605 u124 124),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u112 Z2431 112),Z7641,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3493⟩,⟨⟨Z908,Z5117,Z908,Z908⟩,⟨Z1736,(R Z5787 u124 124),Z1736,Z1736⟩,Z2677,Z3696⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4122 u87 87),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1193,(R Z5336 u120 120),Z1193,Z1193⟩,⟨Z2004,Z6971,Z2004,Z2004⟩,(R u121 Z2944 121)⟩,⟨⟨(R u68 Z379 68),(R Z4576 u120 120),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1392,Z5512,Z1392,Z1392⟩,⟨Z2215,(R Z7411 u80 80),Z2215,Z2215⟩,Z3319⟩,⟨⟨Z640,(R Z4994 u15 15),Z640,Z640⟩,⟨Z1580,Z5638,Z1580,Z1580⟩,⟨(R u112 Z2485 112),(R Z7728 u110 110),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3543⟩,⟨⟨Z958,Z5156,Z958,Z958⟩,⟨Z1816,(R Z5859 u120 120),Z1816,Z1816⟩,(R u53 Z2732 53),Z3737⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4240 u87 87) u120 120),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u121 Z1274 121),(R Z5360 u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2052 u48 48),(R (R Z7078 u80 80) u110 110),(R Z2052 u48 48),(R Z2052 u48 48)⟩,(R u57 Z3000 57)⟩,⟨⟨Z464,(R Z4720 u120 120),Z464,Z464⟩,⟨(R Z1442 u124 124),Z5541,(R Z1442 u124 124),(R Z1442 u124 124)⟩,⟨Z2242,(R (R Z7449 u80 80) u110 110),Z2242,Z2242⟩,Z3373⟩,⟨⟨Z744,(R Z5035 u15 15),Z744,Z744⟩,⟨Z1614,(R Z5683 u120 120),Z1614,Z1614⟩,Z2582,Z3587⟩,⟨⟨(R u4 Z990 4),(R (R Z5204 u87 87) u120 120),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1857 68),Z6487,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u53 Z2757 53),Z3787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3799,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u68 Z1008 68),(R Z5221 u87 87),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1864 68),Z6541,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u117 Z2785 117)⟩,⟨⟨(R u1 Z180 1),Z4293,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1296,Z5374,Z1296,Z1296⟩,⟨(R Z2079 u120 120),Z7087,(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R u57 Z3011 57)⟩,⟨⟨Z493,(R Z4910 u15 15),Z493,Z493⟩,⟨Z1447,Z5550,Z1447,Z1447⟩,⟨(R u112 Z2269 112),(R Z7477 u80 80),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3385⟩,⟨⟨Z750,(R (R Z5048 u15 15) u124 124),Z750,Z750⟩,⟨(R u64 Z1625 64),Z5697,(R u64 Z1625 64),(R u64 Z1625 64)⟩,Z2602,Z3595⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3839,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1093,(R Z5257 u87 87),Z1093,Z1093⟩,⟨Z1929,Z6756,Z1929,Z1929⟩,(R u117 Z2843 117)⟩,⟨⟨Z277,Z4376,Z277,Z277⟩,⟨Z1337,(R (R Z5412 u120 120) u124 124),Z1337,Z1337⟩,⟨Z2147,Z7161,Z2147,Z2147⟩,Z3072⟩,⟨⟨(R u4 Z548 4),(R Z4946 u15 15),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1505,(R Z5585 u124 124),Z1505,Z1505⟩,⟨Z2353,Z7568,Z2353,Z2353⟩,Z3469⟩,⟨⟨(R u65 Z840 65),Z5090,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1698 65),(R Z5764 u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2649,Z3651⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4056 u15 15) u87 87),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1137,(R (R (R Z5307 u87 87) u120 120) u124 124),Z1137,Z1137⟩,⟨(R Z1976 u110 110),Z6904,(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u57 Z2922 57)⟩,⟨⟨(R u4 Z345 4),(R Z4455 u120 120),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1377,(R Z5469 u120 120),Z1377,Z1377⟩,⟨(R Z2187 u110 110),Z7266,(R Z2187 u110 110),(R Z2187 u110 110)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨Z599,(R Z4981 u15 15),Z599,Z599⟩,⟨Z1553,(R Z5614 u124 124),Z1553,Z1553⟩,⟨(R u112 Z2436 112),Z7671,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3503⟩,⟨⟨Z916,(R Z5124 u124 124),Z916,Z916⟩,⟨Z1764,(R Z5813 u120 120),Z1764,Z1764⟩,Z2690,Z3715⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4174 u120 120),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R (R Z1231 u87 87) u120 120),Z5342,(R (R Z1231 u87 87) u120 120),(R (R Z1231 u87 87) u120 120)⟩,⟨Z2021,(R Z6997 u110 110),Z2021,Z2021⟩,(R u57 Z2950 57)⟩,⟨⟨(R u1 Z398 1),Z4629,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1398,(R Z5518 u124 124),Z1398,Z1398⟩,⟨Z2225,(R Z7425 u80 80),Z2225,Z2225⟩,Z3333⟩,⟨⟨(R u78 Z684 78),(R Z5006 u15 15),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1589,(R Z5644 u124 124),Z1589,Z1589⟩,⟨(R (R u112 (R (R Z2506 u80 80) u110 110) 112) u128 128),Z7797,(R (R u112 (R (R Z2506 u80 80) u110 110) 112) u128 128),(R (R u112 (R (R Z2506 u80 80) u110 110) 112) u128 128)⟩,Z3570⟩,⟨⟨(R Z969 u87 87),Z5178,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u4 Z1828 4),Z6061,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u117 Z2740 117),Z3753⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3805,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1015 68),(R Z5234 u87 87),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u53 Z1885 53),Z6557,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u117 Z2789 117)⟩,⟨⟨(R u65 Z206 65),(R Z4302 u124 124),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1305,Z5381,Z1305,Z1305⟩,⟨(R u57 Z2095 57),Z7101,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z3015 57)⟩,⟨⟨(R Z518 u15 15),(R (R Z4918 u15 15) u124 124),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1472,(R Z5562 u120 120),Z1472,Z1472⟩,⟨(R u112 Z2281 112),Z7504,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3412⟩,⟨⟨(R Z755 u80 80),(R Z5057 u87 87),(R Z755 u80 80),(R Z755 u80 80)⟩,⟨Z1643,(R Z5704 u120 120),Z1643,Z1643⟩,Z2611,Z3625⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3859,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1101,(R (R Z5273 u87 87) u120 120),Z1101,Z1101⟩,⟨Z1942,(R Z6787 u80 80),Z1942,Z1942⟩,(R u64 Z2864 64)⟩,⟨⟨(R Z306 u15 15),Z4392,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1347,Z5419,Z1347,Z1347⟩,⟨Z2157,(R Z7191 u80 80),Z2157,Z2157⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u4 Z557 4),(R Z4953 u15 15),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u126 Z1530 126),Z5592,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2413,Z7598,Z2413,Z2413⟩,Z3473⟩,⟨⟨Z859,Z5102,Z859,Z859⟩,⟨Z1712,(R Z5775 u120 120),Z1712,Z1712⟩,Z2662,Z3677⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4088 u15 15),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1154,Z5315,Z1154,Z1154⟩,⟨Z1982,(R Z6934 u80 80),Z1982,Z1982⟩,(R u121 Z2932 121)⟩,⟨⟨(R u4 Z352 4),Z4466,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1384,(R Z5495 u120 120),Z1384,Z1384⟩,⟨Z2194,Z7323,Z2194,Z2194⟩,(R Z3263 u125 125)⟩,⟨⟨(R u78 Z627 78),(R Z4986 u15 15),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1558,(R Z5622 u124 124),Z1558,Z1558⟩,⟨Z2441,Z7685,Z2441,Z2441⟩,Z3530⟩,⟨⟨Z940,Z5137,Z940,Z940⟩,⟨Z1789,(R Z5828 u120 120),Z1789,Z1789⟩,(R Z2716 u124 124),Z3726⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4190 u87 87),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1235,Z5347,Z1235,Z1235⟩,⟨Z2028,Z7042,Z2028,Z2028⟩,(R u126 (R u121 Z2977 121) 126)⟩,⟨⟨(R u65 Z427 65),(R Z4682 u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1407,Z5526,Z1407,Z1407⟩,⟨Z2235,(R (R Z7430 u80 80) u110 110),Z2235,Z2235⟩,Z3341⟩,⟨⟨(R (R (R u78 Z700 78) u80 80) u110 110),(R (R Z5018 u15 15) u124 124),(R (R (R u78 Z700 78) u80 80) u110 110),(R (R (R u78 Z700 78) u80 80) u110 110)⟩,⟨Z1598,Z5662,Z1598,Z1598⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7838 u110 110),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3577⟩,⟨⟨(R u4 Z978 4),(R Z5183 u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1836 4),(R Z6309 u80 80),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u117 Z2745 117),Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3823,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u53 Z1038 53),(R Z5238 u87 87),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1905 117),(R Z6716 u80 80),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u53 Z2809 53)⟩,⟨⟨(R u65 Z219 65),Z4311,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1316,(R Z5394 u124 124),Z1316,Z1316⟩,⟨(R u121 Z2119 121),Z7116,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z3039 121)⟩,⟨⟨Z535,(R (R Z4931 u15 15) u87 87),Z535,Z535⟩,⟨(R Z1495 u125 125),(R Z5573 u120 120),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2316,Z7514,Z2316,Z2316⟩,Z3420⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u48 48),(R (R Z5069 u87 87) u120 120),(R (R (R Z781 u14 14) u15 15) u48 48),(R (R (R Z781 u14 14) u15 15) u48 48)⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z5714 u124 124),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,Z2623,Z3637⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3875,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1115,(R (R Z5289 u87 87) u124 124),Z1115,Z1115⟩,⟨Z1950,Z6823,Z1950,Z1950⟩,(R u64 Z2876 64)⟩,⟨⟨Z329,(R Z4412 u124 124),Z329,Z329⟩,⟨Z1359,Z5433,Z1359,Z1359⟩,⟨Z2171,Z7209,Z2171,Z2171⟩,(R (R u126 (R (R Z3208 u110 110) u125 125) 126) u128 128)⟩,⟨⟨(R u4 Z564 4),(R Z4966 u15 15),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u126 Z1535 126),Z5600,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u112 Z2428 112),Z7636,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3488⟩,⟨⟨Z887,(R Z5112 u124 124),Z887,Z887⟩,⟨Z1729,(R Z5780 u124 124),Z1729,Z1729⟩,Z2668,Z3690⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4108 u15 15) u120 120),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1186,Z5327,Z1186,Z1186⟩,⟨Z1995,Z6947,Z1995,Z1995⟩,(R u121 Z2937 121)⟩,⟨⟨(R u68 Z367 68),Z4509,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1389,(R (R Z5503 u120 120) u124 124),Z1389,Z1389⟩,⟨Z2207,Z7386,Z2207,Z2207⟩,(R u64 Z3282 64)⟩,⟨⟨(R u78 Z635 78),(R Z4991 u15 15),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1566,(R Z5628 u120 120),Z1566,Z1566⟩,⟨Z2446,(R Z7708 u110 110),Z2446,Z2446⟩,Z3538⟩,⟨⟨Z945,Z5151,Z945,Z945⟩,⟨Z1813,(R Z5853 u120 120),Z1813,Z1813⟩,(R u53 Z2723 53),Z3732⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4230 u87 87),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u121 Z1265 121),Z5357,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2040,(R Z7070 u80 80),Z2040,Z2040⟩,(R u121 Z2981 121)⟩,⟨⟨Z456,Z4705,Z456,Z456⟩,⟨Z1422,Z5531,Z1422,Z1422⟩,⟨Z2239,(R Z7438 u80 80),Z2239,Z2239⟩,Z3355⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u110 110),(R Z5030 u15 15),(R (R (R u78 Z704 78) u80 80) u110 110),(R (R (R u78 Z704 78) u80 80) u110 110)⟩,⟨Z1611,(R Z5676 u120 120),Z1611,Z1611⟩,(R u121 (R u117 Z2551 117) 121),Z3583⟩,⟨⟨(R u4 Z986 4),(R Z5191 u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1851 68),Z6470,(R u68 Z1851 68),(R u68 Z1851 68)⟩,Z2753,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3830,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1076,(R (R Z5243 u87 87) u120 120),Z1076,Z1076⟩,⟨(R u117 Z1913 117),Z6734,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u53 Z2819 53)⟩,⟨⟨Z251,(R Z4356 u120 120),Z251,Z251⟩,⟨Z1328,(R Z5405 u124 124),Z1328,Z1328⟩,⟨(R u121 Z2126 121),Z7126,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3061⟩,⟨⟨Z543,(R Z4939 u15 15),Z543,Z543⟩,⟨(R Z1499 u125 125),(R Z5578 u124 124),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7527 u110 110),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3427⟩,⟨⟨(R u1 Z814 1),(R Z5084 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1680,(R (R Z5747 u120 120) u124 124),Z1680,Z1680⟩,Z2639,Z3644⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3884,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1126,(R (R Z5300 u87 87) u124 124),Z1126,Z1126⟩,⟨(R Z1971 u110 110),Z6872,(R Z1971 u110 110),(R Z1971 u110 110)⟩,Z2882⟩,⟨⟨(R u4 Z335 4),Z4446,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1370,(R Z5450 u120 120),Z1370,Z1370⟩,⟨Z2182,Z7236,Z2182,Z2182⟩,(R u64 Z3221 64)⟩,⟨⟨(R u68 Z581 68),(R (R Z4975 u15 15) u120 120),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5607,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R u112 Z2432 112),Z7658,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3495⟩,⟨⟨Z911,Z5119,Z911,Z911⟩,⟨Z1755,Z5795,Z1755,Z1755⟩,Z2678,Z3707⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4124 u87 87),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1196,(R Z5337 u124 124),Z1196,Z1196⟩,⟨Z2007,Z6974,Z2007,Z2007⟩,(R (R u121 Z2945 121) u125 125)⟩,⟨⟨(R Z384 u80 80),(R Z4580 u124 124),(R Z384 u80 80),(R Z384 u80 80)⟩,⟨Z1393,Z5513,Z1393,Z1393⟩,⟨Z2219,(R Z7414 u80 80),Z2219,Z2219⟩,Z3321⟩,⟨⟨Z641,(R Z4996 u15 15),Z641,Z641⟩,⟨Z1582,(R Z5639 u120 120),Z1582,Z1582⟩,⟨(R u112 (R (R Z2502 u80 80) u110 110) 112),(R Z7744 u110 110),(R u112 (R (R Z2502 u80 80) u110 110) 112),(R u112 (R (R Z2502 u80 80) u110 110) 112)⟩,Z3563⟩,⟨⟨(R Z964 u87 87),Z5164,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1818,(R Z5861 u124 124),Z1818,Z1818⟩,(R u53 Z2735 53),Z3738⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4242 u87 87) u124 124),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u121 Z1279 121),Z5362,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2055 u48 48),(R Z7080 u80 80),(R Z2055 u48 48),(R Z2055 u48 48)⟩,(R u57 Z3001 57)⟩,⟨⟨(R Z466 u14 14),(R Z4728 u124 124),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R Z1443 u124 124),Z5543,(R Z1443 u124 124),(R Z1443 u124 124)⟩,⟨Z2245,(R Z7461 u80 80),Z2245,Z2245⟩,Z3375⟩,⟨⟨Z745,(R Z5042 u15 15),Z745,Z745⟩,⟨(R u64 Z1615 64),(R Z5684 u124 124),(R u64 Z1615 64),(R u64 Z1615 64)⟩,Z2584,Z3589⟩,⟨⟨(R u68 Z999 68),(R (R Z5205 u87 87) u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1859 68),Z6493,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u53 Z2759 53),Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3800,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u68 Z1010 68),(R Z5222 u87 87),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1871,Z6545,Z1871,Z1871⟩,(R u117 Z2786 117)⟩,⟨⟨(R u1 Z181 1),(R Z4298 u120 120),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1299,Z5376,Z1299,Z1299⟩,⟨Z2083,Z7093,Z2083,Z2083⟩,(R u57 Z3012 57)⟩,⟨⟨(R Z514 u15 15),(R Z4913 u15 15),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1469,Z5554,Z1469,Z1469⟩,⟨(R u112 Z2273 112),(R (R Z7484 u80 80) u110 110),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3386⟩,⟨⟨(R Z752 u80 80),(R (R (R Z5051 u15 15) u120 120) u124 124),(R Z752 u80 80),(R Z752 u80 80)⟩,⟨(R u64 Z1626 64),(R Z5699 u124 124),(R u64 Z1626 64),(R u64 Z1626 64)⟩,Z2606,Z3596⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3840,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1098,(R Z5263 u87 87),Z1098,Z1098⟩,⟨Z1935,Z6762,Z1935,Z1935⟩,(R u117 Z2844 117)⟩,⟨⟨Z291,Z4380,Z291,Z291⟩,⟨Z1340,(R Z5414 u120 120),Z1340,Z1340⟩,⟨Z2149,Z7174,Z2149,Z2149⟩,Z3076⟩,⟨⟨(R u4 Z551 4),(R (R Z4948 u15 15) u120 120),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1511,Z5588,Z1511,Z1511⟩,⟨(R (R (R Z2374 u14 14) u48 48) u62 62),Z7576,(R (R (R Z2374 u14 14) u48 48) u62 62),(R (R (R Z2374 u14 14) u48 48) u62 62)⟩,Z3470⟩,⟨⟨(R u65 Z845 65),Z5096,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1700 65),(R Z5765 u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2658,Z3671⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4064 u15 15),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1146,(R (R Z5309 u87 87) u120 120),Z1146,Z1146⟩,⟨Z1977,Z6905,Z1977,Z1977⟩,(R u57 Z2927 57)⟩,⟨⟨(R u4 Z346 4),(R Z4456 u120 120),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1378,(R Z5470 u124 124),Z1378,Z1378⟩,⟨(R Z2188 u110 110),Z7270,(R Z2188 u110 110),(R Z2188 u110 110)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨Z618,(R Z4982 u15 15),Z618,Z618⟩,⟨Z1554,Z5616,Z1554,Z1554⟩,⟨(R u112 Z2437 112),(R Z7674 u110 110),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3505⟩,⟨⟨Z917,Z5126,Z917,Z917⟩,⟨Z1782,(R Z5824 u120 120),Z1782,Z1782⟩,Z2691,Z3719⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4176 u120 120),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R (R Z1232 u87 87) u120 120),Z5343,(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨Z2022,Z7002,Z2022,Z2022⟩,(R u57 Z2954 57)⟩,⟨⟨(R u65 Z415 65),Z4673,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1401,Z5520,Z1401,Z1401⟩,⟨Z2228,(R Z7426 u80 80),Z2228,Z2228⟩,Z3335⟩,⟨⟨(R u78 Z686 78),(R (R Z5009 u15 15) u124 124),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1591,(R (R Z5647 u120 120) u124 124),Z1591,Z1591⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7801,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3572⟩,⟨⟨Z970,(R Z5179 u120 120),Z970,Z970⟩,⟨(R u4 Z1831 4),Z6129,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u117 Z2741 117),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3806,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1016 68),(R Z5235 u87 87),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u53 Z1891 53),Z6561,(R u53 Z1891 53),(R u53 Z1891 53)⟩,Z2806⟩,⟨⟨(R u65 Z212 65),(R Z4303 u124 124),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1310,(R Z5386 u120 120),Z1310,Z1310⟩,⟨(R u121 Z2112 121),Z7107,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 Z3036 121)⟩,⟨⟨Z525,(R Z4920 u15 15),Z525,Z525⟩,⟨Z1473,(R Z5563 u124 124),Z1473,Z1473⟩,⟨(R Z2292 u124 124),(R Z7508 u110 110),(R Z2292 u124 124),(R Z2292 u124 124)⟩,Z3413⟩,⟨⟨(R Z756 u80 80),(R Z5060 u87 87),(R Z756 u80 80),(R Z756 u80 80)⟩,⟨(R Z1653 u80 80),(R Z5706 u124 124),(R Z1653 u80 80),(R Z1653 u80 80)⟩,Z2613,Z3632⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3861,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1103,(R (R Z5274 u87 87) u124 124),Z1103,Z1103⟩,⟨Z1945,(R Z6791 u80 80),Z1945,Z1945⟩,Z2865⟩,⟨⟨Z316,Z4400,Z316,Z316⟩,⟨Z1348,(R Z5427 u120 120),Z1348,Z1348⟩,⟨Z2161,(R Z7196 u80 80),Z2161,Z2161⟩,(R (R u126 (R (R Z3205 u110 110) u125 125) 126) u128 128)⟩,⟨⟨(R u4 Z560 4),(R Z4960 u15 15),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1531,(R Z5594 u120 120),Z1531,Z1531⟩,⟨Z2415,Z7599,Z2415,Z2415⟩,Z3475⟩,⟨⟨Z864,Z5109,Z864,Z864⟩,⟨Z1720,(R Z5776 u124 124),Z1720,Z1720⟩,Z2665,Z3682⟩⟩,⟨⟨⟨(R u4 Z148 4),(R Z4097 u15 15),(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1155,Z5317,Z1155,Z1155⟩,⟨Z1984,(R Z6935 u80 80),Z1984,Z1984⟩,(R u121 Z2933 121)⟩,⟨⟨(R u4 Z353 4),Z4468,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1386,(R Z5496 u124 124),Z1386,Z1386⟩,⟨Z2195,Z7332,Z2195,Z2195⟩,(R u64 Z3269 64)⟩,⟨⟨(R u78 Z628 78),(R (R Z4987 u15 15) u120 120),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1560,Z5624,Z1560,Z1560⟩,⟨Z2443,Z7698,Z2443,Z2443⟩,Z3531⟩,⟨⟨Z941,(R Z5144 u120 120),Z941,Z941⟩,⟨Z1791,(R (R Z5832 u120 120) u124 124),Z1791,Z1791⟩,(R (R Z2717 u120 120) u124 124),Z3727⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4198 u87 87),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u57 Z1239 57),(R Z5348 u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2029,Z7051,Z2029,Z2029⟩,(R u126 (R u121 Z2978 121) 126)⟩,⟨⟨(R u65 Z428 65),Z4692,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1415,Z5527,Z1415,Z1415⟩,⟨Z2236,(R Z7431 u80 80),Z2236,Z2236⟩,Z3351⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u110 110),(R (R Z5025 u15 15) u120 120),(R (R (R u78 Z701 78) u80 80) u110 110),(R (R (R u78 Z701 78) u80 80) u110 110)⟩,⟨(R Z1600 u87 87),(R Z5668 u120 120),(R Z1600 u87 87),(R Z1600 u87 87)⟩,(R u121 (R u117 Z2538 117) 121),Z3579⟩,⟨⟨(R u4 Z980 4),(R Z5184 u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1837 4),Z6361,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u117 Z2748 117),Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3826,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1058 117),(R Z5239 u87 87),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1907 117),Z6719,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u53 Z2810 53)⟩,⟨⟨Z228,Z4312,Z228,Z228⟩,⟨Z1317,Z5396,Z1317,Z1317⟩,⟨(R u121 Z2121 121),Z7120,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z3040 121)⟩,⟨⟨Z538,(R (R (R Z4933 u15 15) u87 87) u120 120),Z538,Z538⟩,⟨(R Z1496 u125 125),(R Z5574 u124 124),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2320,(R Z7518 u110 110),Z2320,Z2320⟩,Z3422⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u48 48),(R (R Z5070 u87 87) u124 124),(R (R (R Z782 u14 14) u15 15) u48 48),(R (R (R Z782 u14 14) u15 15) u48 48)⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5739 u120 120),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,Z2634,Z3639⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3881,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1116,(R Z5291 u87 87),Z1116,Z1116⟩,⟨Z1951,(R Z6825 u110 110),Z1951,Z1951⟩,(R u64 Z2877 64)⟩,⟨⟨(R Z330 u87 87),Z4420,(R Z330 u87 87),(R Z330 u87 87)⟩,⟨Z1363,Z5437,Z1363,Z1363⟩,⟨Z2176,Z7221,Z2176,Z2176⟩,(R u126 (R (R Z3209 u110 110) u125 125) 126)⟩,⟨⟨(R u4 Z566 4),(R Z4967 u15 15),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u126 (R u78 Z1536 78) 126),Z5602,(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨(R u112 Z2429 112),(R Z7639 u110 110),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3489⟩,⟨⟨Z888,Z5114,Z888,Z888⟩,⟨Z1734,(R (R Z5783 u120 120) u124 124),Z1734,Z1734⟩,Z2671,Z3691⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4118 u15 15),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1189,Z5328,Z1189,Z1189⟩,⟨Z1998,Z6962,Z1998,Z1998⟩,(R u121 Z2938 121)⟩,⟨⟨(R u68 Z372 68),Z4511,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1390,Z5509,Z1390,Z1390⟩,⟨Z2210,(R Z7399 u80 80),Z2210,Z2210⟩,(R u64 (R (R Z3287 u48 48) u62 62) 64)⟩,⟨⟨Z637,(R Z4992 u15 15),Z637,Z637⟩,⟨Z1568,(R Z5629 u124 124),Z1568,Z1568⟩,⟨Z2447,Z7710,Z2447,Z2447⟩,Z3539⟩,⟨⟨Z947,(R Z5153 u120 120),Z947,Z947⟩,⟨Z1814,(R Z5854 u124 124),Z1814,Z1814⟩,(R u53 Z2725 53),Z3733⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4233 u87 87),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u121 Z1268 121),Z5358,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2042,(R Z7071 u80 80),Z2042,Z2042⟩,(R u121 Z2982 121)⟩,⟨⟨(R Z461 u14 14),(R Z4717 u120 120),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1425,(R Z5538 u120 120),Z1425,Z1425⟩,⟨Z2240,(R (R Z7440 u80 80) u110 110),Z2240,Z2240⟩,Z3357⟩,⟨⟨Z742,(R (R Z5032 u15 15) u120 120),Z742,Z742⟩,⟨Z1612,(R Z5677 u124 124),Z1612,Z1612⟩,Z2560,Z3585⟩,⟨⟨(R u4 Z987 4),(R Z5195 u87 87),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1853 68),(R Z6477 u110 110),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u53 Z2754 53),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3833,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1079,(R (R Z5244 u87 87) u124 124),Z1079,Z1079⟩,⟨(R u117 Z1914 117),Z6740,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u53 Z2820 53)⟩,⟨⟨(R Z253 u14 14),(R Z4360 u124 124),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1330,Z5407,Z1330,Z1330⟩,⟨(R u121 Z2128 121),Z7139,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u64 Z3069 64)⟩,⟨⟨Z544,(R Z4940 u15 15),Z544,Z544⟩,⟨Z1500,Z5580,Z1500,Z1500⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7542 u110 110),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3428⟩,⟨⟨(R u1 Z817 1),(R Z5085 u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1689 65),(R Z5751 u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2645,Z3645⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3886,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1127,(R Z5302 u87 87),Z1127,Z1127⟩,⟨(R Z1972 u110 110),(R Z6886 u80 80),(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u57 Z2917 57)⟩,⟨⟨(R u4 Z339 4),Z4449,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1373,(R Z5451 u124 124),Z1373,Z1373⟩,⟨(R Z2183 u110 110),Z7242,(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3228⟩,⟨⟨(R u68 Z586 68),(R (R Z4976 u15 15) u124 124),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u126 Z1544 126),Z5609,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u112 Z2433 112),Z7661,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3498⟩,⟨⟨Z913,Z5121,Z913,Z913⟩,⟨Z1760,Z5806,Z1760,Z1760⟩,Z2680,Z3710⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4138,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1197,Z5339,Z1197,Z1197⟩,⟨Z2008,Z6976,Z2008,Z2008⟩,Z2946⟩,⟨⟨Z387,Z4587,Z387,Z387⟩,⟨Z1394,Z5515,Z1394,Z1394⟩,⟨Z2220,(R Z7417 u80 80),Z2220,Z2220⟩,Z3323⟩,⟨⟨Z644,(R (R Z4998 u15 15) u120 120),Z644,Z644⟩,⟨Z1583,(R Z5640 u124 124),Z1583,Z1583⟩,⟨(R (R u112 (R (R Z2503 u80 80) u110 110) 112) u128 128),Z7746,(R (R u112 (R (R Z2503 u80 80) u110 110) 112) u128 128),(R (R u112 (R (R Z2503 u80 80) u110 110) 112) u128 128)⟩,Z3566⟩,⟨⟨(R Z966 u87 87),(R Z5168 u120 120),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u4 Z1822 4),(R (R Z5863 u120 120) u124 124),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u53 Z2736 53),Z3739⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4244 u87 87) u124 124),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u121 Z1280 121),(R Z5369 u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u112 Z2058 112),Z7082,(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R u57 Z3002 57)⟩,⟨⟨(R u78 Z473 78),(R (R Z4904 u15 15) u87 87),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R Z1444 u124 124),Z5546,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨(R Z2264 u48 48),(R Z7462 u80 80),(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3376⟩,⟨⟨Z746,(R (R Z5043 u15 15) u120 120),Z746,Z746⟩,⟨(R u64 Z1616 64),Z5686,(R u64 Z1616 64),(R u64 Z1616 64)⟩,Z2585,Z3591⟩,⟨⟨(R u68 Z1002 68),(R Z5208 u87 87),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1860 68),(R Z6517 u110 110),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u53 Z2760 53),Z3792⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3801,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z1012 68),(R (R Z5231 u87 87) u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1874 53),Z6549,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u126 (R u117 Z2787 117) 126)⟩,⟨⟨(R u1 Z186 1),(R Z4300 u120 120),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1300,(R Z5378 u120 120),Z1300,Z1300⟩,⟨(R u57 Z2086 57),Z7098,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z3013 57)⟩,⟨⟨(R Z515 u15 15),(R Z4915 u15 15),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1470,(R Z5555 u120 120),Z1470,Z1470⟩,⟨(R u112 Z2275 112),Z7501,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3388⟩,⟨⟨(R Z753 u80 80),(R (R Z5053 u15 15) u120 120),(R Z753 u80 80),(R Z753 u80 80)⟩,⟨Z1634,Z5701,Z1634,Z1634⟩,Z2607,Z3613⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3841,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1099,(R (R Z5265 u87 87) u124 124),Z1099,Z1099⟩,⟨Z1937,(R Z6781 u80 80),Z1937,Z1937⟩,(R u117 Z2846 117)⟩,⟨⟨(R Z302 u15 15),Z4384,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1341,(R Z5416 u124 124),Z1341,Z1341⟩,⟨Z2151,Z7177,Z2151,Z2151⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u4 Z554 4),(R (R Z4949 u15 15) u124 124),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1528,Z5589,Z1528,Z1528⟩,⟨Z2401,Z7582,Z2401,Z2401⟩,Z3471⟩,⟨⟨(R u65 Z849 65),(R Z5098 u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1703 65),Z5767,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2660,Z3674⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4068 u15 15),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1151,(R (R Z5311 u87 87) u124 124),Z1151,Z1151⟩,⟨Z1978,Z6910,Z1978,Z1978⟩,(R u57 Z2929 57)⟩,⟨⟨(R u4 Z347 4),(R Z4458 u124 124),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1379,(R Z5484 u120 120),Z1379,Z1379⟩,⟨Z2189,Z7272,Z2189,Z2189⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨Z619,(R Z4983 u15 15),Z619,Z619⟩,⟨Z1555,Z5619,Z1555,Z1555⟩,⟨Z2439,Z7676,Z2439,Z2439⟩,Z3506⟩,⟨⟨Z935,(R Z5134 u120 120),Z935,Z935⟩,⟨Z1787,(R Z5825 u124 124),Z1787,Z1787⟩,(R (R Z2713 u120 120) u124 124),Z3721⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4178 u124 124),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R (R Z1233 u87 87) u120 120),Z5344,(R (R Z1233 u87 87) u120 120),(R (R Z1233 u87 87) u120 120)⟩,⟨Z2024,Z7003,Z2024,Z2024⟩,(R u57 Z2955 57)⟩,⟨⟨(R u65 Z418 65),(R Z4678 u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1405,Z5521,Z1405,Z1405⟩,⟨Z2230,(R Z7427 u80 80),Z2230,Z2230⟩,Z3337⟩,⟨⟨(R u78 Z695 78),(R Z5013 u15 15),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1592,(R Z5649 u120 120),Z1592,Z1592⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7806,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3574⟩,⟨⟨(R u4 Z973 4),(R Z5180 u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1833 4),Z6193,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u117 Z2742 117),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3808,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u53 Z1027 53),(R Z5236 u87 87),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1900 117),Z6593,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u53 Z2807 53)⟩,⟨⟨(R u65 Z213 65),(R Z4304 u124 124),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1312,(R Z5387 u124 124),Z1312,Z1312⟩,⟨(R u121 Z2115 121),Z7108,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 Z3037 121)⟩,⟨⟨Z526,(R (R Z4923 u15 15) u87 87),Z526,Z526⟩,⟨Z1476,Z5565,Z1476,Z1476⟩,⟨Z2295,Z7510,Z2295,Z2295⟩,Z3417⟩,⟨⟨(R (R Z779 u14 14) u15 15),(R Z5065 u87 87),(R (R Z779 u14 14) u15 15),(R (R Z779 u14 14) u15 15)⟩,⟨(R Z1654 u128 128),Z5711,(R Z1654 u128 128),(R Z1654 u128 128)⟩,Z2620,Z3633⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3866,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1110,(R Z5276 u87 87),Z1110,Z1110⟩,⟨Z1948,Z6818,Z1948,Z1948⟩,(R u64 Z2868 64)⟩,⟨⟨Z322,(R Z4408 u120 120),Z322,Z322⟩,⟨Z1349,(R Z5428 u124 124),Z1349,Z1349⟩,⟨Z2164,(R (R Z7198 u80 80) u110 110),Z2164,Z2164⟩,(R (R u126 (R Z3206 u125 125) 126) u128 128)⟩,⟨⟨(R u4 Z561 4),(R (R Z4962 u15 15) u120 120),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u126 Z1533 126),(R Z5595 u124 124),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2418,Z7633,Z2418,Z2418⟩,Z3477⟩,⟨⟨Z882,Z5110,Z882,Z882⟩,⟨Z1724,Z5778,Z1724,Z1724⟩,Z2666,Z3683⟩⟩,⟨⟨⟨(R u4 Z150 4),(R Z4099 u15 15),(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1182,(R Z5323 u120 120),Z1182,Z1182⟩,⟨Z1986,(R Z6940 u80 80),Z1986,Z1986⟩,(R u121 Z2934 121)⟩,⟨⟨(R u68 Z361 68),Z4493,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1387,Z5498,Z1387,Z1387⟩,⟨Z2196,Z7337,Z2196,Z2196⟩,(R u64 Z3271 64)⟩,⟨⟨(R u78 Z629 78),(R (R Z4988 u15 15) u124 124),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1562,Z5626,Z1562,Z1562⟩,⟨Z2444,Z7699,Z2444,Z2444⟩,Z3534⟩,⟨⟨Z942,(R Z5145 u124 124),Z942,Z942⟩,⟨Z1802,(R Z5834 u120 120),Z1802,Z1802⟩,(R (R Z2718 u120 120) u124 124),Z3729⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4202 u87 87),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u57 Z1242 57),(R Z5349 u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2030,Z7062,Z2030,Z2030⟩,(R u126 (R u121 Z2979 121) 126)⟩,⟨⟨Z440,(R Z4693 u120 120),Z440,Z440⟩,⟨Z1418,(R Z5528 u120 120),Z1418,Z1418⟩,⟨Z2237,(R Z7432 u80 80),Z2237,Z2237⟩,Z3352⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u110 110),(R (R Z5026 u15 15) u124 124),(R (R (R u78 Z702 78) u80 80) u110 110),(R (R (R u78 Z702 78) u80 80) u110 110)⟩,⟨(R Z1603 u87 87),(R Z5669 u124 124),(R Z1603 u87 87),(R Z1603 u87 87)⟩,(R u121 (R u117 Z2544 117) 121),Z3581⟩,⟨⟨(R u4 Z982 4),(R (R Z5187 u120 120) u124 124),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1838 4),Z6409,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u117 Z2751 117),Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3828,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1067 117),(R Z5241 u87 87),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1909 117),Z6725,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u53 Z2817 53)⟩,⟨⟨(R Z249 u14 14),Z4320,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1322,Z5403,Z1322,Z1322⟩,⟨(R u121 Z2123 121),Z7123,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z3041 121)⟩,⟨⟨Z540,(R (R (R Z4934 u15 15) u87 87) u124 124),Z540,Z540⟩,⟨(R Z1497 u125 125),Z5576,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2321,Z7520,Z2321,Z2321⟩,Z3424⟩,⟨⟨(R (R Z783 u15 15) u48 48),(R Z5072 u87 87),(R (R Z783 u15 15) u48 48),(R (R Z783 u15 15) u48 48)⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z5740 u124 124),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,Z2635,Z3641⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3882,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1122,(R Z5298 u87 87),Z1122,Z1122⟩,⟨Z1962,Z6827,Z1962,Z1962⟩,Z2878⟩,⟨⟨(R Z333 u87 87),Z4432,(R Z333 u87 87),(R Z333 u87 87)⟩,⟨Z1368,(R Z5439 u120 120),Z1368,Z1368⟩,⟨Z2177,Z7227,Z2177,Z2177⟩,Z3211⟩,⟨⟨(R u68 Z574 68),(R Z4968 u15 15),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u78 Z1540 78),(R Z5604 u120 120),(R u78 Z1540 78),(R u78 Z1540 78)⟩,⟨(R u112 Z2430 112),Z7640,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3491⟩,⟨⟨Z903,Z5115,Z903,Z903⟩,⟨Z1735,(R Z5785 u120 120),Z1735,Z1735⟩,Z2672,Z3692⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4120 u15 15),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1191,Z5335,Z1191,Z1191⟩,⟨Z2001,Z6964,Z2001,Z2001⟩,(R u121 Z2943 121)⟩,⟨⟨(R u68 Z373 68),Z4569,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1391,Z5510,Z1391,Z1391⟩,⟨Z2214,(R Z7401 u80 80),Z2214,Z2214⟩,Z3317⟩,⟨⟨Z638,(R Z4993 u15 15),Z638,Z638⟩,⟨Z1571,Z5631,Z1571,Z1571⟩,⟨Z2453,(R Z7723 u110 110),Z2453,Z2453⟩,Z3540⟩,⟨⟨Z952,(R Z5154 u124 124),Z952,Z952⟩,⟨Z1815,(R (R Z5857 u120 120) u124 124),Z1815,Z1815⟩,(R u53 Z2726 53),Z3735⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4236 u87 87),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u121 Z1270 121),(R Z5359 u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2046,(R Z7076 u80 80),Z2046,Z2046⟩,Z2999⟩,⟨⟨(R Z462 u14 14),(R Z4719 u120 120),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1426,(R Z5539 u124 124),Z1426,Z1426⟩,⟨Z2241,(R Z7442 u80 80),Z2241,Z2241⟩,Z3359⟩,⟨⟨Z743,(R (R Z5033 u15 15) u124 124),Z743,Z743⟩,⟨(R u64 Z1613 64),Z5679,(R u64 Z1613 64),(R u64 Z1613 64)⟩,Z2581,Z3586⟩,⟨⟨(R u4 Z989 4),(R Z5196 u87 87),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1854 68),Z6486,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u53 Z2756 53),Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3835,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1082,(R Z5246 u87 87),Z1082,Z1082⟩,⟨(R u117 Z1917 117),(R Z6744 u110 110),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u53 Z2821 53)⟩,⟨⟨(R Z254 u14 14),Z4368,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1335,(R Z5408 u120 120),Z1335,Z1335⟩,⟨Z2131,(R Z7148 u110 110),Z2131,Z2131⟩,(R u64 Z3070 64)⟩,⟨⟨Z545,(R Z4941 u15 15),Z545,Z545⟩,⟨Z1501,(R (R Z5581 u120 120) u124 124),Z1501,Z1501⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7562 u110 110),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3430⟩,⟨⟨(R u1 Z819 1),Z5087,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u65 Z1692 65),Z5762,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2646,Z3647⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3892,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1134,(R (R Z5303 u87 87) u120 120),Z1134,Z1134⟩,⟨(R Z1974 u110 110),Z6895,(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u57 Z2919 57)⟩,⟨⟨(R u4 Z340 4),Z4452,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1374,Z5453,Z1374,Z1374⟩,⟨(R Z2184 u110 110),Z7246,(R Z2184 u110 110),(R Z2184 u110 110)⟩,Z3237⟩,⟨⟨(R u68 Z587 68),(R Z4979 u15 15),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u126 (R u78 Z1545 78) 126),Z5611,(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨(R u112 Z2434 112),(R Z7663 u110 110),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3500⟩,⟨⟨Z914,Z5122,Z914,Z914⟩,⟨Z1761,(R Z5807 u120 120),Z1761,Z1761⟩,Z2683,Z3712⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4140,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1229 u87 87),Z5340,(R Z1229 u87 87),(R Z1229 u87 87)⟩,⟨Z2009,Z6980,Z2009,Z2009⟩,(R u57 Z2948 57)⟩,⟨⟨(R u1 Z389 1),Z4588,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1395,Z5516,Z1395,Z1395⟩,⟨Z2222,(R Z7421 u80 80),Z2222,Z2222⟩,Z3325⟩,⟨⟨Z651,(R (R Z4999 u15 15) u124 124),Z651,Z651⟩,⟨Z1585,Z5642,Z1585,Z1585⟩,⟨(R (R u112 (R (R Z2504 u80 80) u110 110) 112) u128 128),Z7776,(R (R u112 (R (R Z2504 u80 80) u110 110) 112) u128 128),(R (R u112 (R (R Z2504 u80 80) u110 110) 112) u128 128)⟩,Z3568⟩,⟨⟨Z967,(R Z5169 u124 124),Z967,Z967⟩,⟨(R u4 Z1825 4),(R (R Z5870 u120 120) u124 124),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u117 Z2737 117),Z3741⟩⟩,⟨⟨⟨Z175,Z4262,Z175,Z175⟩,⟨Z1282,(R Z5370 u124 124),Z1282,Z1282⟩,⟨(R u112 Z2065 112),Z7083,(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R u57 Z3003 57)⟩,⟨⟨(R u78 Z485 78),(R Z4908 u15 15),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R Z1445 u124 124),(R Z5547 u120 120),(R Z1445 u124 124),(R Z1445 u124 124)⟩,⟨(R Z2267 u48 48),(R Z7466 u80 80),(R Z2267 u48 48),(R Z2267 u48 48)⟩,Z3382⟩,⟨⟨Z748,(R (R Z5044 u15 15) u124 124),Z748,Z748⟩,⟨Z1623,(R Z5694 u120 120),Z1623,Z1623⟩,Z2598,Z3593⟩,⟨⟨(R u68 Z1004 68),(R Z5209 u87 87),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1862 68),Z6533,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u53 Z2763 53),Z3794⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22686 ok22686)
