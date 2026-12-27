import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s38793 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260675) (lf 7969885240535582031904) (lf 90117)) (node (lf 88255274378863047984037892) (lf 15301640199) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412634141899923931268) (lf 9298086866831360507980) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123710025113761) (lf 1130511270421233712) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1138699) (lf 3522881) (lf 1153043562209460272) (lf 1138699)) (node (lf 3020251173) (lf 9371756731943835041836) (lf 3020251173) (lf 3020251173)) (node (lf 100344827939109294114947084) (lf 123159932829786) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 108807751456828358694338600) (lf 140753059471464) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 14161191059) (lf 3457387) (lf 1153043564893814872) (lf 14161191059)) (node (lf 31339638464533) (lf 8043699249423435006004) (lf 31339638464533) (lf 31339638464533)) (node (lf 132506252353743) (lf 1135032458745413732) (lf 132506252353743) (lf 132506252353743)) (node (lf 17114734831) (lf 8191183109130111352846) (lf 17114734831) (lf 17114734831))) (node (node (lf 14698373275) (lf 1135006071204577332) (lf 14698373275) (lf 14698373275)) (node (lf 4228341803) (lf 1008906378532274230) (lf 4228341803) (lf 4228341803)) (node (lf 9224371956382669815962) (lf 1022408384944848918) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16443547829) (lf 7305739397988488773654) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1335431) (lf 3293453) (lf 1153049058693939232) (lf 1335431)) (node (lf 10847144904496058220550) (lf 17046683655) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1035941177349128326) (lf 9371954907919625748556) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9445746396616225063072) (lf 1022438074040942648) (lf 9445746396616225063072) (lf 9445746396616225063072))) (node (node (lf 9887797105876965343236) (lf 3490125) (lf 1153042463234687032) (lf 9887797105876965343236)) (node (lf 11879669927) (lf 837764096744439852) (lf 11879669927) (lf 11879669927)) (node (lf 8707854107422429315212) (lf 138553766936676) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 893003) (lf 7969786150348663422988) (lf 893003) (lf 893003))) (node (node (lf 1237015) (lf 3449251) (lf 1237015) (lf 1237015)) (node (lf 31339772796967) (lf 12080578612) (lf 31339772796967) (lf 31339772796967)) (node (lf 1728595) (lf 1022418279878557708) (lf 1728595) (lf 1728595)) (node (lf 13577312604388730732592) (lf 8560226076996030562318) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 120957017686156) (lf 918836587625283642) (lf 120957017686156) (lf 120957017686156)) (node (lf 434221) (lf 1144014369366933558) (lf 434221) (lf 434221)) (node (lf 16980353229) (lf 1022418280818081818) (lf 16980353229) (lf 16980353229)) (node (lf 13872496543863466164312) (lf 8560262110191096102934) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1613957) (lf 3277079) (lf 7674674288259443916838) (lf 1613957)) (node (lf 3825541159) (lf 1135026961925505114) (lf 3825541159) (lf 3825541159)) (node (lf 14027399365) (lf 139651802185806) (lf 14027399365) (lf 14027399365)) (node (lf 9003074085041039229124) (lf 1022438074846249028) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 13892706443) (lf 3211609) (lf 8191246189211708604484) (lf 13892706443)) (node (lf 1071953479747289230) (lf 139649520484396) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 122609573945487) (lf 1035951066443415638) (lf 122609573945487) (lf 122609573945487)) (node (lf 1859787) (lf 8191020979543525720078) (lf 1859787) (lf 1859787))) (node (node (lf 3825475609) (lf 3539327) (lf 3825475609) (lf 3825475609)) (node (lf 101717107859607) (lf 8855473082258443518004) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038939215151126) (lf 1022408384407977998) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9445818464106941382832) (lf 7969714097152671875092) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 14966841499) (lf 981896878013235276) (lf 14966841499) (lf 14966841499)) (node (lf 17114325175) (lf 9371873833230728282170) (lf 17114325175) (lf 17114325175)) (node (lf 140202833862875) (lf 1022438072430329888) (lf 140202833862875) (lf 140202833862875)) (node (lf 1153060609606975724) (lf 1153025968546758682) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 79791760605869320014184452) (lf 3309861) (lf 8191210149419573297200) (lf 79791760605869320014184452)) (node (lf 15637815465) (lf 1144040758250029158) (lf 15637815465) (lf 15637815465)) (node (lf 13758980235) (lf 1026933972792016974) (lf 13758980235) (lf 13758980235)) (node (lf 9076843046387410583718) (lf 140751447810128) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 11879456911) (lf 3440993) (lf 8560262136579375169606) (lf 11879456911)) (node (lf 1466419) (lf 9372080991117006307372) (lf 1466419) (lf 1466419)) (node (lf 53331750412361) (lf 1135026961187274842) (lf 53331750412361) (lf 53331750412361)) (node (lf 16980517101) (lf 8560027918612425900046) (lf 16980517101) (lf 16980517101))) (node (node (lf 1270046982567772170) (lf 1080958476085460999) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 66524279136309) (lf 112162400469046) (lf 66524279136309) (lf 66524279136309)) (node (lf 1794139) (lf 1022407285298987028) (lf 1794139) (lf 1794139)) (node (lf 2023603) (lf 6493974572352735019030) (lf 2023603) (lf 2023603))) (node (node (lf 1319057) (lf 1035941173053407310) (lf 1319057) (lf 1319057)) (node (lf 5570601027) (lf 1144016568389910586) (lf 5570601027) (lf 5570601027)) (node (lf 53332689952801) (lf 140752723410980) (lf 53332689952801) (lf 53332689952801)) (node (lf 9445881521099734106302) (lf 8191147090228696973344) (lf 9445881521099734106302) (lf 9445881521099734106302))))) (node (node (node (node (lf 548871) (lf 3547567) (lf 7969930276531855818784) (lf 548871)) (node (lf 125906229436579) (lf 15435874311) (lf 125906229436579) (lf 125906229436579)) (node (lf 1630279) (lf 125358016593996) (lf 1630279) (lf 1630279)) (node (lf 123709890961569) (lf 1022435874480783408) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 2885804043) (lf 3260741) (lf 7969849224932702535736) (lf 2885804043)) (node (lf 3020201997) (lf 819749695953223724) (lf 3020201997) (lf 3020201997)) (node (lf 121509793849485) (lf 14630715482) (lf 121509793849485) (lf 121509793849485)) (node (lf 132506789404841) (lf 7969633027961332547596) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 12013756563) (lf 3441009) (lf 12013756563) (lf 12013756563)) (node (lf 101716973740181) (lf 113261777895476) (lf 101716973740181) (lf 101716973740181)) (node (lf 132505178579145) (lf 1144040757646000230) (lf 132505178579145) (lf 132505178579145)) (node (lf 16040911055) (lf 7305793436785970806798) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403094669) (lf 927841587856785462) (lf 10403094669) (lf 10403094669)) (node (lf 94905178124557991190806554) (lf 1135007169977696310) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 68725718605901) (lf 1022425977131155478) (lf 68725718605901) (lf 68725718605901)) (node (lf 8121147495) (lf 8560117995003019984918) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1597579) (lf 3244303) (lf 1153018272636338212) (lf 1597579)) (node (lf 11342766243) (lf 125353386082390) (lf 11342766243) (lf 11342766243)) (node (lf 5973286983) (lf 1035940072535146572) (lf 5973286983) (lf 5973286983)) (node (lf 1876195) (lf 1022424880303865918) (lf 1876195) (lf 1876195))) (node (node (lf 9731940491) (lf 3490127) (lf 1153030369009254462) (lf 9731940491)) (node (lf 11879637135) (lf 8855355984270085161004) (lf 11879637135) (lf 11879637135)) (node (lf 52232238784583) (lf 138553901154406) (lf 52232238784583) (lf 52232238784583)) (node (lf 909355) (lf 7969822179145682452492) (lf 909355) (lf 909355))) (node (node (lf 10256777044238889312262) (lf 3375485) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 31339772698647) (lf 1008905279020646452) (lf 31339772698647) (lf 31339772698647)) (node (lf 14698569923) (lf 1022431474018287628) (lf 14698569923) (lf 14698569923)) (node (lf 132507191877809) (lf 8191345238716696985614) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14966595739) (lf 102263641784378) (lf 14966595739) (lf 14966595739)) (node (lf 1564735) (lf 8855355991966666555450) (lf 1564735) (lf 1564735)) (node (lf 53332690034767) (lf 1022435873004388378) (lf 53332690034767) (lf 53332690034767)) (node (lf 13872496542763149099064) (lf 1153043560464629782) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 319495) (lf 3195163) (lf 8191246172719034187814) (lf 319495)) (node (lf 7046766629) (lf 1080987064797626464) (lf 7046766629) (lf 7046766629)) (node (lf 15638077641) (lf 113257751429198) (lf 15638077641) (lf 15638077641)) (node (lf 9003074083391570215076) (lf 1022431477910601798) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1140973581) (lf 3342681) (lf 1153035866970128452) (lf 1140973581)) (node (lf 1450033) (lf 1135001672419557420) (lf 1450033) (lf 1450033)) (node (lf 122609439662223) (lf 125352379449430) (lf 122609439662223) (lf 122609439662223)) (node (lf 1941613) (lf 6789077437138304417806) (lf 1941613) (lf 1941613))) (node (node (lf 10805780631) (lf 9060679685) (lf 10805780631) (lf 10805780631)) (node (lf 100617327796375) (lf 1135006070466347060) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526963769431) (lf 1022424877082640398) (lf 66526963769431) (lf 66526963769431)) (node (lf 958515) (lf 7674638249566820237332) (lf 958515) (lf 958515))) (node (node (lf 14966841487) (lf 112158239719429) (lf 14966841487) (lf 14966841487)) (node (lf 516145) (lf 125356808634426) (lf 516145) (lf 516145)) (node (lf 17114603743) (lf 140754333990944) (lf 17114603743) (lf 17114603743)) (node (lf 2089087) (lf 1153040262198132762) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1646727) (lf 3309863) (lf 8191237171017337569328) (lf 1646727)) (node (lf 10994520700901422022666) (lf 139647037456504) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 14698504387) (lf 9298239990318203011150) (lf 14698504387) (lf 14698504387)) (node (lf 66527500755045) (lf 1022438076188426328) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 11879587985) (lf 3391845) (lf 8560289158177139441734) (lf 11879587985)) (node (lf 12282405043) (lf 8486322028001467220020) (lf 12282405043) (lf 12282405043)) (node (lf 53331750395921) (lf 8855464099248444571744) (lf 53331750395921) (lf 53331750395921)) (node (lf 15906676941) (lf 8191102044336818536462) (lf 15906676941) (lf 15906676941))) (node (node (lf 10404369013426299748362) (lf 1144008872412823596) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 8120639541) (lf 9298077847537477845046) (lf 8120639541) (lf 8120639541)) (node (lf 104576584825608357357895706) (lf 1022421578950361108) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1859763) (lf 8560009908611962896406) (lf 1859763) (lf 1859763))) (node (node (lf 1335331) (lf 1135020364855738446) (lf 1335331) (lf 1335331)) (node (lf 13624729795) (lf 9298140900131284402234) (lf 13624729795) (lf 13624729795)) (node (lf 53332287299617) (lf 1022424878693253158) (lf 53332287299617) (lf 53332287299617)) (node (lf 141304359002353) (lf 7305739403486046912544) (lf 141304359002353) (lf 141304359002353))))) (node (node (node (node (lf 286739) (lf 3227913) (lf 1153035864554209312) (lf 286739)) (node (lf 8412490009117514285188) (lf 983045) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 98531217785703672605851654) (lf 138552156323916) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 141302345441489) (lf 140752723509296) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 13624254603) (lf 3211591) (lf 7969885253729721565240) (lf 13624254603)) (node (lf 130304007577741) (lf 819749698234925100) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306155323533) (lf 126458870415456) (lf 130306155323533) (lf 130306155323533)) (node (lf 1080992019110461608) (lf 1153003977374351372) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 10182836929063844724740) (lf 3359091) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 134702591025301) (lf 927840487338524724) (lf 134702591025301) (lf 134702591025301)) (node (lf 132506252353737) (lf 1022398488668962828) (lf 132506252353737) (lf 132506252353737)) (node (lf 1958095) (lf 7674737325460087685134) (lf 1958095) (lf 1958095))) (node (node (lf 14832378005) (lf 981884783385329718) (lf 14832378005) (lf 14832378005)) (node (lf 1126002723126591642) (lf 9298140897932261146678) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 139103322218715) (lf 1022439171270885398) (lf 139103322218715) (lf 139103322218715)) (node (lf 8523800663) (lf 1153025968278323222) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 7158066364012550996100) (lf 3195157) (lf 1153035864822644772) (lf 7158066364012550996100)) (node (lf 12282290339) (lf 131950455947350) (lf 12282290339) (lf 12282290339)) (node (lf 7047028805) (lf 13825130574) (lf 7047028805) (lf 7047028805)) (node (lf 1876069) (lf 1022435875420307518) (lf 1876069) (lf 1876069))) (node (node (lf 13758734477) (lf 3260753) (lf 1153035866567475262) (lf 13758734477)) (node (lf 16040468623) (lf 11543429164) (lf 16040468623) (lf 16040468623)) (node (lf 100949364644900102929465414) (lf 139654083887216) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1958125) (lf 8560172032700990390284) (lf 1958125) (lf 1958125))) (node (node (lf 1253401) (lf 3473789) (lf 1253401) (lf 1253401)) (node (lf 93696104730989123407855638) (lf 9371927873127721943092) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106587207) (lf 1044959917515800588) (lf 48934106587207) (lf 48934106587207)) (node (lf 141303419314385) (lf 1153049057485979662) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 12819112079) (lf 1080966174210916410) (lf 12819112079) (lf 12819112079)) (node (lf 69823216705591) (lf 113262180548666) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825498701903) (lf 1022408385615937568) (lf 69825498701903) (lf 69825498701903)) (node (lf 1007675) (lf 7231916395095520575514) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1368199) (lf 3211553) (lf 7010591507102250238000) (lf 1368199)) (node (lf 11342766245) (lf 1035953267681312868) (lf 11342766245) (lf 11342766245)) (node (lf 5302231115) (lf 8486484171881704013902) (lf 5302231115) (lf 5302231115)) (node (lf 108203214782563847118798886) (lf 1044959921408114758) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 2214731789) (lf 3473755) (lf 8560280149878373056580) (lf 2214731789)) (node (lf 11879686313) (lf 9298140892434703007788) (lf 11879686313) (lf 11879686313)) (node (lf 8781587041621250719886) (lf 1135039055815114838) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7584194605) (lf 8191029986742780477454) (lf 7584194605) (lf 7584194605))) (node (node (lf 12416393365) (lf 837764097751072812) (lf 12416393365) (lf 12416393365)) (node (lf 7010591510958326464662) (lf 7600896327959819272246) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12691900403601495359512) (lf 1022438071222370318) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 111830139851395718072385586) (lf 8117423157731438084116) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 999903581619568782) (lf 13825064965) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 4228259873) (lf 138550948364346) (lf 4228259873) (lf 4228259873)) (node (lf 17114587343) (lf 1022421580024102948) (lf 17114587343) (lf 17114587343)) (node (lf 14093884496544902398014) (lf 7969741125347505913888) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1646725) (lf 3424567) (lf 8191246178216592326704) (lf 1646725)) (node (lf 11611234443) (lf 6862999537914772619308) (lf 11611234443) (lf 11611234443)) (node (lf 44535388921925) (lf 14630469718) (lf 44535388921925) (lf 44535388921925)) (node (lf 66527500754985) (lf 140752723837016) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1204243) (lf 3408231) (lf 1153040265822011472) (lf 1204243)) (node (lf 12550856883) (lf 7600896326860307644468) (lf 12550856883) (lf 12550856883)) (node (lf 101553901350691461298454544) (lf 9298240000213807661152) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 15906480301) (lf 7305703364793423233038) (lf 15906480301) (lf 15906480301))) (node (node (lf 1794203) (lf 12080685108) (lf 1794203) (lf 1794203)) (node (lf 101717107974297) (lf 119858981978166) (lf 101717107974297) (lf 101717107974297)) (node (lf 122610379350219) (lf 1022435872601735188) (lf 122610379350219) (lf 122610379350219)) (node (lf 8389599349) (lf 8191102048734865047574) (lf 8389599349) (lf 8389599349))) (node (node (lf 11208532131) (lf 1106006) (lf 11208532131) (lf 11208532131)) (node (lf 55530505150531) (lf 8855464078357723643962) (lf 55530505150531) (lf 55530505150531)) (node (lf 12986944728738332016672) (lf 1022438072832983078) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 141304291885296) (lf 8560118000500578123808) (lf 141304291885296) (lf 141304291885296))))) (node (node (node (node (lf 1204357) (lf 3178765) (lf 8560280130087163756576) (lf 1204357)) (node (lf 1368103) (lf 16912523388) (lf 1368103) (lf 1368103)) (node (lf 927851487757353094) (lf 9298140910026889052236) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 8302034753247350751392) (lf 1022425979412856888) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 7453250302387237781643) (lf 3342663) (lf 8191291218610912624696) (lf 7453250302387237781643)) (node (lf 8707655931444491223180) (lf 837764094462738476) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854109071898132676) (lf 139653010145376) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1080992018976014504) (lf 8560009903114404757516) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 10268876947) (lf 3252619) (lf 10268876947) (lf 10268876947)) (node (lf 9002839869819446395028) (lf 123157382692916) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8855378520966094717072) (lf 1022407284762116108) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 13577312605488510992464) (lf 8560181040999756775438) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 990879889287708812) (lf 1080963975187660854) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 1024059) (lf 1026920778652483638) (lf 1024059) (lf 1024059)) (node (lf 16980353243) (lf 1022405086678351898) (lf 16980353243) (lf 16980353243)) (node (lf 17114783975) (lf 1153030366324899862) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 565253) (lf 3326229) (lf 7231916401692590342182) (lf 565253)) (node (lf 8486322021408760414342) (lf 1008926172358901850) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13490512069) (lf 126457662455886) (lf 13490512069) (lf 13490512069)) (node (lf 107598678076773038304280612) (lf 140754334236734) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 9961593089371192508422) (lf 3424599) (lf 8191345265104976052286) (lf 9961593089371192508422)) (node (lf 16040386703) (lf 126455380754476) (lf 16040386703) (lf 16040386703)) (node (lf 122609573945547) (lf 1008926169741606998) (lf 122609573945547) (lf 122609573945547)) (node (lf 1941675) (lf 1153035863212032012) (lf 1941675) (lf 1941675))) (node (node (lf 5972893719) (lf 3408255) (lf 5972893719) (lf 5972893719)) (node (lf 101717107957911) (lf 8855464075059188760628) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232775720983) (lf 1022399588314824718) (lf 52232775720983) (lf 52232775720983)) (node (lf 9445818464107210014928) (lf 1153006176934510612) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 12819062935) (lf 927853682484691020) (lf 12819062935) (lf 12819062935)) (node (lf 1564859) (lf 8412643141396086767674) (lf 1564859) (lf 1564859)) (node (lf 69825364418639) (lf 1022424878290599968) (lf 69825364418639) (lf 69825364418639)) (node (lf 2056379) (lf 8191147086930162090010) (lf 2056379) (lf 2056379)))) (node (node (node (lf 335889) (lf 3178789) (lf 1153022671488221232) (lf 335889)) (node (lf 11879653541) (lf 1144039658738401380) (lf 11879653541) (lf 11879653541)) (node (lf 6107521035) (lf 9298167932724164952142) (lf 6107521035) (lf 6107521035)) (node (lf 135805189808295) (lf 1022435876628267088) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 5436088337) (lf 3277151) (lf 8191291226307494019142) (lf 5436088337)) (node (lf 16174686353) (lf 8855464070661142249516) (lf 16174686353) (lf 16174686353)) (node (lf 1712209) (lf 9371954915616207143002) (lf 1712209) (lf 1712209)) (node (lf 8389501005) (lf 6789122473134578204686) (lf 8389501005) (lf 8389501005))) (node (node (lf 14564139161) (lf 94567060389932) (lf 14564139161) (lf 14564139161)) (node (lf 9076653869361651826838) (lf 8264979114614571089974) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15034163352) (lf 140754333843470) (lf 15034163352) (lf 15034163352)) (node (lf 2007251) (lf 8191291198819703324692) (lf 2007251) (lf 2007251))) (node (node (lf 6509830169) (lf 113258758062158) (lf 6509830169) (lf 6509830169)) (node (lf 3825606689) (lf 1026922976333447226) (lf 3825606689) (lf 3825606689)) (node (lf 53332690051153) (lf 1022435873675477028) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304358953183) (lf 7305703374689027883040) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 1384601) (lf 3309885) (lf 1153035865627951152) (lf 1384601)) (node (lf 12550758563) (lf 8264952087519248678956) (lf 12550758563) (lf 12550758563)) (node (lf 59929625501773) (lf 16107044950) (lf 59929625501773) (lf 59929625501773)) (node (lf 66527500738601) (lf 140752253116508) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1812127763) (lf 3309929) (lf 1153043564356943952) (lf 1812127763)) (node (lf 12550824083) (lf 8855274923874838855732) (lf 12550824083) (lf 12550824083)) (node (lf 132505178595533) (lf 9298194966416557129828) (lf 132505178595533) (lf 132505178595533)) (node (lf 8523735143) (lf 1153018271159943182) (lf 8523735143) (lf 8523735143))) (node (node (lf 14698373275) (lf 981883683873701940) (lf 14698373275) (lf 14698373275)) (node (lf 833265998702641304) (lf 131953610063926) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 9224371956933029675210) (lf 140752723279892) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8389566517) (lf 7674638250666331865110) (lf 8389566517) (lf 8389566517))) (node (node (lf 1351717) (lf 15033171975) (lf 1351717) (lf 1351717)) (node (lf 11953940559313576148996) (lf 1135009369001230394) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 123710025179345) (lf 140754334040102) (lf 123710025179345) (lf 123710025179345)) (node (lf 141304157569248) (lf 8117423164328507850784) (lf 141304157569248) (lf 141304157569248)))))) (node (node (node (node (node (lf 155653) (lf 3293443) (lf 8191246169420499304480) (lf 155653)) (node (lf 88255274414891845003001860) (lf 15301927012) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1026930679425286276) (lf 13690912844) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 141302345490593) (lf 1022425978875985968) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 1006739467) (lf 3178821) (lf 1153049059767681072) (lf 1006739467)) (node (lf 3288703013) (lf 6863008545114027376684) (lf 3288703013) (lf 3288703013)) (node (lf 121510062301387) (lf 125358956118106) (lf 121510062301387) (lf 121510062301387)) (node (lf 108807751488355205353373736) (lf 140754334580840) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 10403111059) (lf 3285391) (lf 1153043565162250332) (lf 10403111059)) (node (lf 3557072917) (lf 8265060178308352278580) (lf 3557072917) (lf 3557072917)) (node (lf 123709085573265) (lf 1144039658134372452) (lf 123709085573265) (lf 123709085573265)) (node (lf 16175194319) (lf 1153022669206519822) (lf 16175194319) (lf 16175194319))) (node (node (lf 10805797013) (lf 1144013270325116980) (lf 10805797013) (lf 10805797013)) (node (lf 4228341787) (lf 1035927976699150390) (lf 4228341787) (lf 4228341787)) (node (lf 1810525) (lf 1022413882503069718) (lf 1810525) (lf 1810525)) (node (lf 138554908639412) (lf 7674674279463350894614) (lf 138554908639412) (lf 138554908639412)))) (node (node (node (lf 1597575) (lf 3326221) (lf 1153012775078117412) (lf 1597575)) (node (lf 88859811120682653817520134) (lf 17046757502) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1646665) (lf 8486529206778466173004) (lf 1646665) (lf 1646665)) (node (lf 1859683) (lf 1022439173552586808) (lf 1859683) (lf 1859683))) (node (node (lf 81000834017446539126980612) (lf 3359055) (lf 8560289150480558047288) (lf 81000834017446539126980612)) (node (lf 12819243179) (lf 9297996777246626889772) (lf 12819243179) (lf 12819243179)) (node (lf 8707854109071898083468) (lf 139653278580836) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 909411) (lf 1153018271025725452) (lf 909411) (lf 909411))) (node (node (lf 10256632912558071889926) (lf 3473785) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 31339772796951) (lf 138550545711156) (lf 31339772796951) (lf 31339772796951)) (node (lf 6107619411) (lf 1022421578413490188) (lf 6107619411) (lf 6107619411)) (node (lf 141303419363561) (lf 1153035863346249742) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10805797015) (lf 927843786880041018) (lf 10805797015) (lf 10805797015)) (node (lf 1024053) (lf 7600977394952135344186) (lf 1024053) (lf 1024053)) (node (lf 1135030266232520908) (lf 1022424877887946778) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 13872496543863466164280) (lf 1153040261929697302) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1105927) (lf 3293463) (lf 8560118003799113007142) (lf 1105927)) (node (lf 7046766631) (lf 1144034161180262490) (lf 7046766631) (lf 7046766631)) (node (lf 14564270277) (lf 981897974504931406) (lf 14564270277) (lf 14564270277)) (node (lf 9003074085041039229092) (lf 1022439174357893188) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 13892706443) (lf 3227993) (lf 8560181070686570725444) (lf 13892706443)) (node (lf 1071961176731369614) (lf 981879282807259180) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 122609439695047) (lf 1135030259721961558) (lf 122609439695047) (lf 122609439695047)) (node (lf 1859755) (lf 8559955861018387841038) (lf 1859755) (lf 1859755))) (node (node (lf 5972959257) (lf 100064618266629) (lf 5972959257) (lf 5972959257)) (node (lf 135802102669479) (lf 1035926878395613236) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511405016791359471638) (lf 1022413881966198798) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 9445818463007429755056) (lf 1153009475469443092) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 12819030159) (lf 1008918475777507404) (lf 12819030159) (lf 12819030159)) (node (lf 17114325175) (lf 12482953274) (lf 17114325175) (lf 17114325175)) (node (lf 15101321435) (lf 1022439171941974048) (lf 15101321435) (lf 15101321435)) (node (lf 1153060609606975708) (lf 1153030366593335322) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 1187975) (lf 3162407) (lf 8560145030894435418160) (lf 1187975)) (node (lf 15637881001) (lf 1144046255673950320) (lf 15637881001) (lf 15637881001)) (node (lf 13893198019) (lf 9298185947122674466894) (lf 13893198019) (lf 13893198019)) (node (lf 9076870067985174806694) (lf 140752723771472) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14026940559) (lf 3473761) (lf 1153040265150922822) (lf 14026940559)) (node (lf 3691421747) (lf 6863008549512073887796) (lf 3691421747) (lf 3691421747)) (node (lf 62128917192783) (lf 1144034160576233562) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175177933) (lf 1153011674090078222) (lf 16175177933) (lf 16175177933))) (node (node (lf 1270064574753816586) (lf 94567060668460) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 8120639543) (lf 8486421108292781178934) (lf 8120639543) (lf 8120639543)) (node (lf 52233044189211) (lf 1022408384810631188) (lf 52233044189211) (lf 52233044189211)) (node (lf 2056419) (lf 7305631311597431685142) (lf 2056419) (lf 2056419))) (node (node (lf 1843361) (lf 1080977169192976462) (lf 1843361) (lf 1843361)) (node (lf 13356277955) (lf 8265123232001670463546) (lf 13356277955) (lf 13356277955)) (node (lf 53332555800657) (lf 1022413883576811558) (lf 53332555800657) (lf 53332555800657)) (node (lf 9445881521099733975230) (lf 8560081971703559094304) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 155659) (lf 3383707) (lf 8117504229121800667168) (lf 155659)) (node (lf 99517413531813) (lf 15436144742) (lf 99517413531813) (lf 99517413531813)) (node (lf 56630151028807) (lf 126457528238156) (lf 56630151028807) (lf 56630151028807)) (node (lf 141302345474257) (lf 1022438073504071728) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 9597722763) (lf 3293509) (lf 8560145035292481929272) (lf 9597722763)) (node (lf 97318390292621) (lf 8043600165833586163756) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510062301381) (lf 138553095848026) (lf 121510062301381) (lf 121510062301381)) (node (lf 132506789388489) (lf 1152999579327774732) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 14161240211) (lf 3457393) (lf 14161240211) (lf 14161240211)) (node (lf 99517816152213) (lf 8412643138097551884340) (lf 99517816152213) (lf 99517816152213)) (node (lf 132506252353741) (lf 1135039055815180400) (lf 132506252353741) (lf 132506252353741)) (node (lf 1958119) (lf 7674728318260832927758) (lf 1958119) (lf 1958119))) (node (node (lf 14832328853) (lf 12214902838) (lf 14832328853) (lf 14832328853)) (node (lf 1126004372998078634) (lf 8486484158687564480566) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 68725987057741) (lf 1022431474689376278) (lf 68725987057741) (lf 68725987057741)) (node (lf 8121147479) (lf 1153022669743390742) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1335443) (lf 3260687) (lf 7969822192339821985828) (lf 1335443)) (node (lf 12282306727) (lf 126452763508822) (lf 12282306727) (lf 12282306727)) (node (lf 7047028807) (lf 9298239989218691383372) (lf 7047028807) (lf 7047028807)) (node (lf 1892579) (lf 1022425979815510078) (lf 1892579) (lf 1892579))) (node (node (lf 11610988683) (lf 3178833) (lf 7969930293024530235454) (lf 11610988683)) (node (lf 16040468647) (lf 9298077842039919706156) (lf 16040468647) (lf 16040468647)) (node (lf 44535523106831) (lf 139653412798566) (lf 44535523106831) (lf 44535523106831)) (node (lf 811083) (lf 8117423153333391573004) (lf 811083) (lf 811083))) (node (node (lf 12282175639) (lf 3391869) (lf 12282175639) (lf 12282175639)) (node (lf 30239992635415) (lf 1144013269855027252) (lf 30239992635415) (lf 30239992635415)) (node (lf 14698569875) (lf 1022435872064864268) (lf 14698569875) (lf 14698569875)) (node (lf 132507057856721) (lf 1153042460416114702) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10805764239) (lf 981886982408585274) (lf 10805764239) (lf 10805764239)) (node (lf 4228341815) (lf 918836586618650682) (lf 4228341815) (lf 4228341815)) (node (lf 69825498701915) (lf 1022438072027676698) (lf 69825498701915) (lf 69825498701915)) (node (lf 1024123) (lf 1153049058022850582) (lf 1024123) (lf 1024123)))) (node (node (node (lf 581639) (lf 3244315) (lf 1153030367398641702) (lf 581639)) (node (lf 3825606697) (lf 1135030260460388448) (lf 3825606697) (lf 3825606697)) (node (lf 15638143177) (lf 1135020364117229646) (lf 15638143177) (lf 15638143177)) (node (lf 1892455) (lf 1022435875957178438) (lf 1892455) (lf 1892455))) (node (node (lf 2214731791) (lf 3359067) (lf 8191327254005001420868) (lf 2214731791)) (node (lf 3288702993) (lf 1144008871808516140) (lf 3288702993) (lf 3288702993)) (node (lf 131406606491791) (lf 126451891093590) (lf 131406606491791) (lf 131406606491791)) (node (lf 7584194661) (lf 7305586271203111387150) (lf 7584194661) (lf 7584194661))) (node (node (lf 12416393367) (lf 138547525812229) (lf 12416393367) (lf 12416393367)) (node (lf 105015642742935) (lf 1144013269855305780) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287348761) (lf 1022425976594284558) (lf 53332287348761) (lf 53332287348761)) (node (lf 974931) (lf 7969786154746709934100) (lf 974931) (lf 974931))) (node (node (lf 855771900466610318) (lf 112159246712908) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 516129) (lf 126456320278586) (lf 516129) (lf 516129)) (node (lf 140202699612367) (lf 1022408385884373028) (lf 140202699612367) (lf 140202699612367)) (node (lf 69826438225983) (lf 1153042461221421082) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 1187973) (lf 3244331) (lf 1153029268558086192) (lf 1187973)) (node (lf 1417387) (lf 1144052852743716988) (lf 1417387) (lf 1417387)) (node (lf 14698504331) (lf 1135020364117508174) (lf 14698504331) (lf 14698504331)) (node (lf 66528037642343) (lf 999917871176597592) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 14027071633) (lf 3424613) (lf 1153043563685855302) (lf 14027071633)) (node (lf 12550840499) (lf 8855256909476329340980) (lf 12550840499) (lf 12550840499)) (node (lf 62127843418129) (lf 1026943868396666976) (lf 62127843418129) (lf 62127843418129)) (node (lf 15906676909) (lf 1153012773601722382) (lf 15906676909) (lf 15906676909))) (node (node (lf 1269907) (lf 819754097288069172) (lf 1269907) (lf 1269907)) (node (lf 8120639529) (lf 113261912113206) (lf 8120639529) (lf 8120639529)) (node (lf 104576584816600607743361050) (lf 1022424877485293588) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1728691) (lf 1153009475603660822) (lf 1728691) (lf 1728691))) (node (node (lf 2617548835) (lf 1144027564110495822) (lf 2617548835) (lf 2617548835)) (node (lf 14161600707) (lf 9371927876426256826426) (lf 14161600707) (lf 14161600707)) (node (lf 12986944728738600517712) (lf 1022425978204897318) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141304359002337) (lf 7674674284960909033504) (lf 141304359002337) (lf 141304359002337))))) (node (node (node (node (lf 548883) (lf 3260681) (lf 8191327234213792120864) (lf 548883)) (node (lf 8412526037914533249156) (lf 1089656) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 98531217821732469624815622) (lf 139651667968076) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 123709622460577) (lf 140754334122032) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 10403045515) (lf 3227975) (lf 8191246182614638837816) (lf 10403045515)) (node (lf 130303739076749) (lf 7527109346167288709164) (lf 130303739076749) (lf 130303739076749)) (node (lf 121509793800333) (lf 131956428636256) (lf 121509793800333) (lf 121509793800333)) (node (lf 8855486620552901755048) (lf 6493947545257412608012) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1243006692703223812) (lf 3391859) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 828761849185206420) (lf 9298086853637220974644) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 132506252353681) (lf 1022399588180606988) (lf 132506252353681) (lf 132506252353681)) (node (lf 1974385) (lf 7969885230639977381902) (lf 1974385) (lf 1974385))) (node (node (lf 14832377997) (lf 1008906381149601846) (lf 14832377997) (lf 14832377997)) (node (lf 9224227823600260169882) (lf 8855446061760190873654) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101305051) (lf 1044959918186889238) (lf 15101305051) (lf 15101305051)) (node (lf 8523800631) (lf 7674737329858134196246) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 106501) (lf 3227925) (lf 1153040262869221412) (lf 106501)) (node (lf 15503515811) (lf 9060679766) (lf 15503515811) (lf 15503515811)) (node (lf 5973352521) (lf 119860592590926) (lf 5973352521) (lf 5973352521)) (node (lf 64328477483077) (lf 1022439173955239998) (lf 64328477483077) (lf 64328477483077))) (node (node (lf 7527046280383705464964) (lf 3342673) (lf 8191327250706466537534) (lf 7527046280383705464964)) (node (lf 11476983951) (lf 119858310889516) (lf 11476983951) (lf 11476983951)) (node (lf 100949364644900102929465358) (lf 16912449656) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1941731) (lf 1153029266142167052) (lf 1941731) (lf 1941731))) (node (node (lf 1677910037) (lf 3506557) (lf 1677910037) (lf 1677910037)) (node (lf 93696104730988573316399126) (lf 9298167918430513791028) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 48934106587159) (lf 140752723214348) (lf 48934106587159) (lf 48934106587159)) (node (lf 141303419314353) (lf 5903633724897170210836) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 14966595727) (lf 102263642062906) (lf 14966595727) (lf 14966595727)) (node (lf 12819325111) (lf 927843783591706682) (lf 12819325111) (lf 12819325111)) (node (lf 52232909938767) (lf 1022413883174158368) (lf 52232909938767) (lf 52232909938767)) (node (lf 2072827) (lf 7305703371390492999706) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1630343) (lf 3244321) (lf 7674674293757002055728) (lf 1630343)) (node (lf 11879653543) (lf 1080989263955099748) (lf 11879653543) (lf 11879653543)) (node (lf 6107537483) (lf 981897976518230094) (lf 6107537483) (lf 6107537483)) (node (lf 108203214782563297027211302) (lf 140750776721478) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 3288473613) (lf 3490139) (lf 1153042464039993412) (lf 3288473613)) (node (lf 11879686289) (lf 9371927868729675431980) (lf 11879686289) (lf 11879686289)) (node (lf 8781650092566125297806) (lf 139646433427542) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8389501029) (lf 1153003977508569102) (lf 8389501029) (lf 8389501029))) (node (node (lf 14563877013) (lf 927836090298646572) (lf 14563877013) (lf 14563877013)) (node (lf 9076653869361651925158) (lf 102266795671606) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12691900407449987383320) (lf 1022439170734014478) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 2023669) (lf 1153025968144105492) (lf 2023669) (lf 2023669))) (node (node (lf 999903581619536014) (lf 13825515598) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 466993) (lf 139650460008506) (lf 466993) (lf 466993)) (node (lf 1144037465621479630) (lf 1022424878559035428) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 14093884496544365527102) (lf 6789194540624220913696) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1253521) (lf 3178809) (lf 1153030368069730352) (lf 1253521)) (node (lf 1400995) (lf 7600869300864496861228) (lf 1400995) (lf 1400995)) (node (lf 51132727140427) (lf 15033172054) (lf 51132727140427) (lf 51132727140427)) (node (lf 66528037642341) (lf 140754334449752) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1543675923) (lf 3424615) (lf 8191345275000580702288) (lf 1543675923)) (node (lf 12282388643) (lf 102266661453876) (lf 12282388643) (lf 12282388643)) (node (lf 101553901350691461164236816) (lf 9372081019704308629600) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7584211047) (lf 7674638246268285353998) (lf 7584211047) (lf 7584211047))) (node (node (lf 12550627475) (lf 12080021511) (lf 12550627475) (lf 12550627475)) (node (lf 833265998702641304) (lf 123157516910646) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 122610379350171) (lf 1022438071625023508) (lf 122610379350171) (lf 122610379350171)) (node (lf 8121131109) (lf 1153012774138593302) (lf 8121131109) (lf 8121131109))) (node (node (lf 11476967587) (lf 14630821978) (lf 11476967587) (lf 11476967587)) (node (lf 55530505183301) (lf 1026922977675739194) (lf 55530505183301) (lf 55530505183301)) (node (lf 123710025212121) (lf 1022439172344627238) (lf 123710025212121) (lf 123710025212121)) (node (lf 141304291885280) (lf 1153022670414479392) (lf 141304291885280) (lf 141304291885280))))) (node (node (node (node (lf 1597573) (lf 3195149) (lf 1153042461624074272) (lf 1597573)) (node (lf 56628540153895) (lf 16912539772) (lf 56628540153895) (lf 56628540153895)) (node (lf 8486430125394151096454) (lf 9371927886321861476428) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9445746397716005191840) (lf 1022431476971077688) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 1155085) (lf 3375437) (lf 1153035866164822072) (lf 1155085)) (node (lf 1062946280693907596) (lf 8043618180232095678508) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8117504253868195217548) (lf 126459138850916) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 909421) (lf 1153011673955860492) (lf 909421) (lf 909421))) (node (node (lf 12147925139) (lf 3375481) (lf 12147925139) (lf 12147925139)) (node (lf 1098977826827436180) (lf 125356405981236) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8855446076609906966672) (lf 1022408384273760268) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 13577312605488510992432) (lf 1153030365788028942) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 120957017735316) (lf 100064618807350) (lf 120957017735316) (lf 120957017735316)) (node (lf 3959857197) (lf 8855473083357955145782) (lf 3959857197) (lf 3959857197)) (node (lf 139103322218701) (lf 1022407285701640218) (lf 139103322218701) (lf 139103322218701)) (node (lf 17114783927) (lf 7969930271034297679894) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1155205) (lf 3162391) (lf 7674638259462424887334) (lf 1155205)) (node (lf 1384489) (lf 1035947770123173978) (lf 1384489) (lf 1384489)) (node (lf 14027399367) (lf 131955220676686) (lf 14027399367) (lf 14027399367)) (node (lf 107598678076771388835266596) (lf 1022425980218163268) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1216014781417381894) (lf 3473751) (lf 1153042463637340222) (lf 1216014781417381894)) (node (lf 16040583311) (lf 131952938975276) (lf 16040583311) (lf 16040583311)) (node (lf 122609573945543) (lf 119854821228630) (lf 122609573945543) (lf 122609573945543)) (node (lf 1958115) (lf 1153040261258608652) (lf 1958115) (lf 1958115))) (node (node (lf 2214797333) (lf 3441023) (lf 2214797333) (lf 2214797333)) (node (lf 105015777091751) (lf 1026919679140855860) (lf 105015777091751) (lf 105015777091751)) (node (lf 48934106488855) (lf 1022401787338113038) (lf 48934106488855) (lf 48934106488855)) (node (lf 9445818464107210014896) (lf 6493974571253223391252) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 14966546583) (lf 13690830853) (lf 14966546583) (lf 14966546583)) (node (lf 17114325179) (lf 8855364999165921312826) (lf 17114325179) (lf 17114325179)) (node (lf 12913153249393756520526) (lf 1022425977802244128) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 2072701) (lf 1153018271965249562) (lf 2072701) (lf 2072701)))) (node (node (node (lf 598033) (lf 3195173) (lf 7305766433879904206896) (lf 598033)) (node (lf 12416524453) (lf 1080990363466727526) (lf 12416524453) (lf 12416524453)) (node (lf 13893214411) (lf 9371954909019137376334) (lf 13893214411) (lf 13893214411)) (node (lf 9076870068535266394310) (lf 1022438075651555408) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 5436219409) (lf 3318163) (lf 8560226107782356140102) (lf 5436219409)) (node (lf 132503030833321) (lf 8855473077860397006892) (lf 132503030833321) (lf 132503030833321)) (node (lf 44535523156041) (lf 8486529214475047567450) (lf 44535523156041) (lf 44535523156041)) (node (lf 8389500973) (lf 7674566188674247294990) (lf 8389500973) (lf 8389500973))) (node (node (lf 1269787) (lf 981879285827190828) (lf 1269787) (lf 1269787)) (node (lf 9076653868811560468630) (lf 8855274924974350483510) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564262040) (lf 1022399588717477908) (lf 14564262040) (lf 14564262040)) (node (lf 2007219) (lf 8191327227616722354196) (lf 2007219) (lf 2007219))) (node (node (lf 6509830161) (lf 981897977524863054) (lf 6509830161) (lf 6509830161)) (node (lf 1441185969377509408) (lf 1080966172667199546) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 53332690051105) (lf 1022438072698765348) (lf 53332690051105) (lf 53332690051105)) (node (lf 141304358953151) (lf 7674638256163890004000) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 1646745) (lf 3350935) (lf 8191327243009885143088) (lf 1646745)) (node (lf 12550758539) (lf 8855247897879028072492) (lf 12550758539) (lf 12550758539)) (node (lf 51132727140365) (lf 983126) (lf 51132727140365) (lf 51132727140365)) (node (lf 66528037642313) (lf 140752723869788) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10134659219) (lf 3342697) (lf 1153049061915164752) (lf 10134659219)) (node (lf 1482805) (lf 9297996781644673400884) (lf 1482805) (lf 1482805)) (node (lf 114912858316945) (lf 9371981942711529554020) (lf 114912858316945) (lf 114912858316945)) (node (lf 7449927759) (lf 7010591488410552565774) (lf 7449927759) (lf 7449927759))) (node (node (lf 12550627475) (lf 1008905281637974068) (lf 12550627475) (lf 12550627475)) (node (lf 101717040758936) (lf 12214796342) (lf 101717040758936) (lf 101717040758936)) (node (lf 9224371956933029675162) (lf 1022401787874983958) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 7852564533) (lf 7969786155846221561878) (lf 7852564533) (lf 7852564533))) (node (node (lf 55528357437477) (lf 15033491552) (lf 55528357437477) (lf 55528357437477)) (node (lf 125907840311491) (lf 9372080998813587701818) (lf 125907840311491) (lf 125907840311491)) (node (lf 141302345490649) (lf 1022418282294476848) (lf 141302345490649) (lf 141302345490649)) (node (lf 3187075) (lf 1153025968949411872) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 90119) (lf 3416479) (lf 8560181050895361425440) (lf 90119)) (node (lf 99517413499043) (lf 15435874309) (lf 99517413499043) (lf 99517413499043)) (node (lf 1026932878448541828) (lf 119860458373196) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 123709890961617) (lf 1022431476434206768) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 1812045835) (lf 3195205) (lf 7305766438277950718008) (lf 1812045835)) (node (lf 26941055082509) (lf 7527091331768779194412) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724082829) (lf 126458467762266) (lf 114912724082829) (lf 114912724082829)) (node (lf 132506789404901) (lf 5903597691702104670220) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 12013723795) (lf 3375473) (lf 1153049062720471132) (lf 12013723795)) (node (lf 93091568007182266614972436) (lf 8412634130898297126964) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 132505178595473) (lf 9298240003512342544486) (lf 132505178595473) (lf 132505178595473)) (node (lf 1974511) (lf 8117423154432903200782) (lf 1974511) (lf 1974511))) (node (node (lf 10805797005) (lf 1144013270459334708) (lf 10805797005) (lf 10805797005)) (node (lf 3959840795) (lf 1080963973643943990) (lf 3959840795) (lf 3959840795)) (node (lf 53332555817037) (lf 1022418280549646358) (lf 53332555817037) (lf 53332555817037)) (node (lf 2023543) (lf 7969822184643240591382) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1204363) (lf 3162383) (lf 6789194542823244169252) (lf 1204363)) (node (lf 10847144912192706764806) (lf 119855827861590) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 4899528773) (lf 8855464088253328293964) (lf 4899528773) (lf 4899528773)) (node (lf 827491) (lf 1044959920468590648) (lf 827491) (lf 827491))) (node (node (lf 9887797121270128132100) (lf 3440975) (lf 8117459209618201296958) (lf 9887797121270128132100)) (node (lf 11879669903) (lf 9371783753541599313964) (lf 11879669903) (lf 11879669903)) (node (lf 1695823) (lf 131956831289446) (lf 1695823) (lf 1695823)) (node (lf 1007727) (lf 7010591487311040937996) (lf 1007727) (lf 1007727))) (node (node (lf 10256777027746147745798) (lf 3187075) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 34638441930791) (lf 139650057355316) (lf 34638441930791) (lf 34638441930791)) (node (lf 6107586627) (lf 1022424876948422668) (lf 6107586627) (lf 6107586627)) (node (lf 132507192074449) (lf 8191327224318187470862) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10805797007) (lf 12483338298) (lf 10805797007) (lf 10805797007)) (node (lf 1024045) (lf 112162668904506) (lf 1024045) (lf 1024045)) (node (lf 1826911) (lf 1022425977399590938) (lf 1826911) (lf 1826911)) (node (lf 13872496543863466033208) (lf 1153042460952985622) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 122887) (lf 3326231) (lf 7674701309857208188966) (lf 122887)) (node (lf 3288670245) (lf 1026943869403299936) (lf 3288670245) (lf 3288670245)) (node (lf 15638012101) (lf 1008919572671807566) (lf 15638012101) (lf 15638012101)) (node (lf 8707908163813707907236) (lf 1044959921273897028) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 1695887) (lf 3277145) (lf 1153030369411907652) (lf 1695887)) (node (lf 1071961176731336846) (lf 1008900880974135340) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 113813078204559) (lf 1144037459110920278) (lf 113813078204559) (lf 113813078204559)) (node (lf 1663147) (lf 1153002877996924942) (lf 1663147) (lf 1663147))) (node (node (lf 5973155865) (lf 125353386082309) (lf 5973155865) (lf 5973155865)) (node (lf 135802102669463) (lf 9371981916323250487348) (lf 135802102669463) (lf 135802102669463)) (node (lf 103367511432038389123694614) (lf 1022418280012775438) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 974965) (lf 6493992585651732906004) (lf 974965) (lf 974965))) (node (node (lf 14966513807) (lf 1035940073541779532) (lf 14966513807) (lf 14966513807)) (node (lf 2089151) (lf 119859250413626) (lf 2089151) (lf 2089151)) (node (lf 140202833862863) (lf 1044959918857977888) (lf 140202833862863) (lf 140202833862863)) (node (lf 1153060609606910172) (lf 1153035864151556122) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 1253511) (lf 3211559) (lf 1153025970023153712) (lf 1253511)) (node (lf 1400875) (lf 1144046255808168048) (lf 1400875) (lf 1400875)) (node (lf 14698537163) (lf 9298194954321929224270) (lf 14698537163) (lf 14698537163)) (node (lf 1908841) (lf 140751448006736) (lf 1908841) (lf 1908841))) (node (node (lf 11879456909) (lf 3490145) (lf 8191345269503022563398) (lf 11879456909)) (node (lf 3959857203) (lf 100067638165556) (lf 3959857203) (lf 3959857203)) (node (lf 53331750412305) (lf 9372081016405773746266) (lf 53331750412305) (lf 53331750412305)) (node (lf 16175177901) (lf 6494001589552452780046) (lf 16175177901) (lf 16175177901))) (node (node (lf 1270064576834265106) (lf 1135001673158066220) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 66524279136297) (lf 8855355989767643299894) (lf 66524279136297) (lf 66524279136297)) (node (lf 104576584825608357357961290) (lf 1022413882368851988) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2056371) (lf 7674566193072293806102) (lf 2056371) (lf 2056371))) (node (node (lf 15100813465) (lf 1080977169327194190) (lf 15100813465) (lf 15100813465)) (node (lf 13624713411) (lf 8855419042361449857082) (lf 13624713411) (lf 13624713411)) (node (lf 53332555800609) (lf 1022418281623388198) (lf 53332555800609) (lf 53332555800609)) (node (lf 9445881521099197104318) (lf 1153018272367902752) (lf 9445881521099197104318) (lf 9445881521099197104318))))) (node (node (node (node (lf 286731) (lf 3178761) (lf 8191291205416773091360) (lf 286731)) (node (lf 125906229502117) (lf 16107217008) (lf 125906229502117) (lf 125906229502117)) (node (lf 56630687948871) (lf 131955086458956) (lf 56630687948871) (lf 56630687948871)) (node (lf 123709890896033) (lf 1022439173015715888) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 10403029131) (lf 3342661) (lf 1153025970560024632) (lf 10403029131)) (node (lf 95119232770189) (lf 8486322023603420708908) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724033677) (lf 139652607492186) (lf 114912724033677) (lf 114912724033677)) (node (lf 132506789388457) (lf 1153002877862707212) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 7748434236364146507923) (lf 3482023) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973625493) (lf 8486430114392524308532) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709085556881) (lf 9372081028500401651824) (lf 123709085556881) (lf 123709085556881)) (node (lf 17114718415) (lf 8191237152325639897102) (lf 17114718415) (lf 17114718415))) (node (node (lf 14832328845) (lf 12214919222) (lf 14832328845) (lf 14832328845)) (node (lf 1126004372998078618) (lf 8855419040162426601526) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1567320846489067610) (lf 1022435872735952918) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 8121147447) (lf 7674701301061115166742) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1597587) (lf 3326223) (lf 1153025969217847332) (lf 1597587)) (node (lf 15503532199) (lf 126452897726550) (lf 15503532199) (lf 15503532199)) (node (lf 5436416069) (lf 1135019264605880396) (lf 5436416069) (lf 5436416069)) (node (lf 1859779) (lf 1022431477373730878) (lf 1859779) (lf 1859779))) (node (node (lf 13758472331) (lf 3211601) (lf 8117504245614475083838) (lf 13758472331)) (node (lf 12819243151) (lf 8412643133699505373228) (lf 12819243151) (lf 12819243151)) (node (lf 52232238784527) (lf 16107110512) (lf 52232238784527) (lf 52232238784527)) (node (lf 614443) (lf 1153025967607234572) (lf 614443) (lf 614443))) (node (node (lf 12282159251) (lf 3416479) (lf 12282159251) (lf 12282159251)) (node (lf 34638307581975) (lf 8265123228703135580212) (lf 34638307581975) (lf 34638307581975)) (node (lf 119860928987282) (lf 1022438071088152588) (lf 119860928987282) (lf 119860928987282)) (node (lf 141303419347153) (lf 8560289127390813863950) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 12819112087) (lf 1008908580172857402) (lf 12819112087) (lf 12819112087)) (node (lf 8523341883) (lf 9298077849736501100602) (lf 8523341883) (lf 8523341883)) (node (lf 53332690001999) (lf 1044959918455324698) (lf 53332690001999) (lf 53332690001999)) (node (lf 1040507) (lf 6493974574551758274586) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1171591) (lf 3277083) (lf 8191291208715307974694) (lf 1171591)) (node (lf 7046832169) (lf 1144037459715145824) (lf 7046832169) (lf 7046832169)) (node (lf 8560262142083443769540) (lf 1144027563506188366) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 57731273252903) (lf 1022438074980466758) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 3288473615) (lf 3391835) (lf 8560262135479863541828) (lf 3288473615)) (node (lf 7583703085) (lf 8265123224305089069100) (lf 7583703085) (lf 7583703085)) (node (lf 8781650092566125297862) (lf 1135033558256894038) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8389533805) (lf 7674521152677973508110) (lf 8389533805) (lf 8389533805))) (node (node (lf 14563877015) (lf 810742499986800684) (lf 14563877015) (lf 14563877015)) (node (lf 135802505322647) (lf 9372080995515052818484) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526426882073) (lf 1022431474152505358) (lf 66526426882073) (lf 66526426882073)) (node (lf 811091) (lf 8191147083631627206676) (lf 811091) (lf 811091))) (node (node (lf 999887088542466190) (lf 1135019265344110668) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 4228325425) (lf 131953878499386) (lf 4228325425) (lf 4228325425)) (node (lf 14967070927) (lf 1022413883442593828) (lf 14967070927) (lf 14967070927)) (node (lf 14093884496544902529118) (lf 7305649331493499338784) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1253509) (lf 3309873) (lf 7674737344151785357360) (lf 1253509)) (node (lf 11611234467) (lf 1144052852877934716) (lf 11611234467) (lf 11611234467)) (node (lf 8043708269824413548682) (lf 1144027563506466894) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129454243913) (lf 1022439175700070488) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 14027202705) (lf 3457381) (lf 1153049061244076102) (lf 14027202705)) (node (lf 12148170915) (lf 819754096281436212) (lf 12148170915) (lf 12148170915)) (node (lf 101553310987325458780586000) (lf 8855473106447699329120) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16980484301) (lf 7010555459613533536270) (lf 16980484301) (lf 16980484301))) (node (node (lf 1269899) (lf 927840488345157684) (lf 1269899) (lf 1269899)) (node (lf 94300641405253634983526424) (lf 9371873831031705026614) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 104576584825607806998102042) (lf 1022425976996937748) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 9224480056518695862450) (lf 1153011674626949142) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 2885984291) (lf 704517) (lf 2885984291) (lf 2885984291)) (node (lf 14161633475) (lf 8855446063959214129210) (lf 14161633475) (lf 14161633475)) (node (lf 12986944728738600517664) (lf 1022431475763118118) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 141304358904033) (lf 7969822190140798730272) (lf 141304358904033) (lf 141304358904033))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293449) (lf 8560262115688654241824) (lf 77978150488493595035746308)) (node (lf 8412526040113556504708) (lf 983047) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127007486189767) (lf 1035940071327055948) (lf 127007486189767) (lf 127007486189767)) (node (lf 141302345441441) (lf 1022421581366280248) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 11476885643) (lf 3260743) (lf 1153030368606601272) (lf 11476885643)) (node (lf 792728653582860428) (lf 7600896322462261133356) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 130305886822541) (lf 15033368672) (lf 130305886822541) (lf 130305886822541)) (node (lf 1049465172316979368) (lf 6493974566855176880140) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10182836929063844724740) (lf 3424627) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1098979476296319140) (lf 12080300084) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 8855446076609906966728) (lf 1022401787203895308) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 62129856716849) (lf 8117459183229922230286) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14832279693) (lf 1026920779659116598) (lf 14832279693) (lf 14832279693)) (node (lf 483381) (lf 9298167919530025418806) (lf 483381) (lf 483381)) (node (lf 139103053766861) (lf 140752723296278) (lf 139103053766861) (lf 139103053766861)) (node (lf 7986798679) (lf 7969885235038023893014) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 172037) (lf 3277077) (lf 1153049058962374692) (lf 172037)) (node (lf 127005875298467) (lf 138547525812310) (lf 127005875298467) (lf 127005875298467)) (node (lf 7047094345) (lf 123159127523406) (lf 7047094345) (lf 7047094345)) (node (lf 57731139018789) (lf 1044959920871243838) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1171471) (lf 3359063) (lf 8560262132181328658494) (lf 1171471)) (node (lf 12819193999) (lf 123156845821996) (lf 12819193999) (lf 12819193999)) (node (lf 100949364644900102929432590) (lf 17046683768) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2056429) (lf 1153030365653811212) (lf 2056429) (lf 2056429))) (node (node (lf 2214797335) (lf 3359103) (lf 2214797335) (lf 2214797335)) (node (lf 105015777091763) (lf 9371954894725486215220) (lf 105015777091763) (lf 105015777091763)) (node (lf 52232775721031) (lf 140754333827084) (lf 52232775721031) (lf 52232775721031)) (node (lf 132506789224625) (lf 7969669061156398088212) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14966841505) (lf 1135009369739460666) (lf 14966841505) (lf 14966841505)) (node (lf 12819325111) (lf 8043708259921224646714) (lf 12819325111) (lf 12819325111)) (node (lf 69825364451415) (lf 1022418281220735008) (lf 69825364451415) (lf 69825364451415)) (node (lf 2089211) (lf 7674638252865355120666) (lf 2089211) (lf 2089211)))) (node (node (node (lf 139271) (lf 3277089) (lf 7969822198936891752496) (lf 139271)) (node (lf 12416524455) (lf 125353386246244) (lf 12416524455) (lf 12416524455)) (node (lf 6107553867) (lf 9298140911126400680014) (lf 6107553867) (lf 6107553867)) (node (lf 128108608413863) (lf 140752723689542) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 5435957261) (lf 3342685) (lf 7969930297422576746566) (lf 5435957261)) (node (lf 16174686381) (lf 9298167914032467279916) (lf 16174686381) (lf 16174686381)) (node (lf 8781650092566125265038) (lf 8412724223781565628506) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7315693645) (lf 1153006176531857422) (lf 7315693645) (lf 7315693645))) (node (node (lf 12416458905) (lf 11543814188) (lf 12416458905) (lf 12416458905)) (node (lf 9076653869361651925142) (lf 837769592020877366) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15034163400) (lf 1044959917650018318) (lf 15034163400) (lf 15034163400)) (node (lf 2056437) (lf 8191246162823429537812) (lf 2056437) (lf 2056437))) (node (node (lf 999903581216882830) (lf 13825531982) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 466977) (lf 981886979388653626) (lf 466977) (lf 466977)) (node (lf 1843297) (lf 1022425978070679588) (lf 1843297) (lf 1843297)) (node (lf 115457101795695841518534718) (lf 7010555469509138186272) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1384593) (lf 3391803) (lf 7969930285327948841008) (lf 1384593)) (node (lf 1532075) (lf 98967589650476) (lf 1532075) (lf 1532075)) (node (lf 51132727140421) (lf 15301640278) (lf 51132727140421) (lf 51132727140421)) (node (lf 62129454227529) (lf 1022439175968505948) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1812111379) (lf 3457383) (lf 1153042464845299792) (lf 1812111379)) (node (lf 12282388627) (lf 8264979113515059462196) (lf 12282388627) (lf 12282388627)) (node (lf 114912858317001) (lf 8855473108646722584676) (lf 114912858317001) (lf 114912858317001)) (node (lf 8523751535) (lf 7969786151448175050766) (lf 8523751535) (lf 8523751535))) (node (node (lf 14698111123) (lf 12080701492) (lf 14698111123) (lf 14698111123)) (node (lf 101717040857256) (lf 125356540198966) (lf 101717040857256) (lf 101717040857256)) (node (lf 122610245066955) (lf 1022439171136667668) (lf 122610245066955) (lf 122610245066955)) (node (lf 8121131061) (lf 7231916392896497319958) (lf 8121131061) (lf 8121131061))) (node (node (lf 12013854883) (lf 14630838362) (lf 12013854883) (lf 12013854883)) (node (lf 11953832472922519257092) (lf 9298185936127558189114) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 123710025212113) (lf 1044959919260631078) (lf 123710025212113) (lf 123710025212113)) (node (lf 1157564759124345056) (lf 7674701306558673305632) (lf 1157564759124345056) (lf 1157564759124345056))))) (node (node (node (node (lf 1138823) (lf 3244301) (lf 8560289137286418513952) (lf 1138823)) (node (lf 56628540137507) (lf 17046683653) (lf 56628540137507) (lf 56628540137507)) (node (lf 1035937878814244998) (lf 8412724216084984234060) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9445746397716005126304) (lf 972878681226281016) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 42334217707533) (lf 3391821) (lf 8191327247407931654200) (lf 42334217707533)) (node (lf 1062944631225090188) (lf 8264979109117012951084) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8707800064226900869260) (lf 131956697071716) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 893027) (lf 7010555458514021908492) (lf 893027) (lf 893027))) (node (node (lf 12147957909) (lf 3408249) (lf 12147957909) (lf 12147957909)) (node (lf 1098979476296204436) (lf 126455917625396) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 8855446076609906933904) (lf 1022413881831981068) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 13577312605488510795824) (lf 7969930266636251168782) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 120957017735308) (lf 1135007170716205110) (lf 120957017735308) (lf 120957017735308)) (node (lf 8389091381) (lf 1035927977907241014) (lf 8389091381) (lf 8389091381)) (node (lf 15101305037) (lf 1022408385213284378) (lf 15101305037) (lf 15101305037)) (node (lf 16577781943) (lf 8191291199919214952470) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1220741) (lf 3211543) (lf 8560081975002093977638) (lf 1220741)) (node (lf 2751782949) (lf 1080983766396960858) (lf 2751782949) (lf 2751782949)) (node (lf 14564270279) (lf 13825409102) (lf 14564270279) (lf 14564270279)) (node (lf 134705812644005) (lf 1022431477776384068) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 1216014781350232070) (lf 3490135) (lf 1153043563148984382) (lf 1216014781350232070)) (node (lf 855780697633505422) (lf 11543707692) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 114912858267791) (lf 1135026961187029078) (lf 114912858267791) (lf 114912858267791)) (node (lf 1958091) (lf 1153042460281896972) (lf 1958091) (lf 1958091))) (node (node (lf 3825410069) (lf 3473791) (lf 3825410069) (lf 3825410069)) (node (lf 105015777091735) (lf 9298185932829023305780) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232641372183) (lf 1022405085873045518) (lf 52232641372183) (lf 52232641372183)) (node (lf 8892402629997261095088) (lf 7305631310497920057364) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12819062927) (lf 13690830855) (lf 12819062927) (lf 12819062927)) (node (lf 17114325179) (lf 927843785873408058) (lf 17114325179) (lf 17114325179)) (node (lf 12913288357932669026382) (lf 1022431475360464928) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 14020088513050675347548) (lf 8191183115727181119514) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 335897) (lf 3227941) (lf 7674701315354766327856) (lf 335897)) (node (lf 15637749925) (lf 126452897874022) (lf 15637749925) (lf 15637749925)) (node (lf 13758980291) (lf 8486529207877977800782) (lf 13758980291) (lf 13758980291)) (node (lf 9076870068535266394278) (lf 1022439175163199568) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 9731956877) (lf 3375457) (lf 1153035867104346182) (lf 9731956877)) (node (lf 132503030833297) (lf 9298194935630231552044) (lf 132503030833297) (lf 132503030833297)) (node (lf 53331750412365) (lf 9298194960918998990938) (lf 53331750412365) (lf 53331750412365)) (node (lf 7315497005) (lf 8191075022739054264334) (lf 7315497005) (lf 7315497005))) (node (node (lf 50031738707987) (lf 1008900883591462956) (lf 50031738707987) (lf 50031738707987)) (node (lf 1515577) (lf 837769594302578742) (lf 1515577) (lf 1515577)) (node (lf 123159866572952) (lf 1022401787740766228) (lf 123159866572952) (lf 123159866572952)) (node (lf 2023651) (lf 1153040261795479572) (lf 2023651) (lf 2023651))) (node (node (lf 1297089471455625232) (lf 1008919575289135182) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1597507) (lf 102262635151418) (lf 1597507) (lf 1597507)) (node (lf 53332690018385) (lf 1022439172210409508) (lf 53332690018385) (lf 53332690018385)) (node (lf 141304358756543) (lf 7969786161343779700768) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1646761) (lf 3408193) (lf 1153040263674527792) (lf 1646761)) (node (lf 1417261) (lf 810742498980167724) (lf 1417261) (lf 1417261)) (node (lf 51132458639373) (lf 16912449622) (lf 51132458639373) (lf 51132458639373)) (node (lf 66528037642281) (lf 1044959923018727518) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10403094675) (lf 3359083) (lf 8191345279398627213400) (lf 10403094675)) (node (lf 3825639461) (lf 9371783757939645825076) (lf 3825639461) (lf 3825639461)) (node (lf 123709085573321) (lf 9298240002412830916708) (lf 123709085573321) (lf 123709085573321)) (node (lf 8523735119) (lf 7305739393590442262542) (lf 8523735119) (lf 8523735119))) (node (node (lf 14698111123) (lf 1035926879402246196) (lf 14698111123) (lf 14698111123)) (node (lf 101716906541208) (lf 138550679928886) (lf 101716906541208) (lf 101716906541208)) (node (lf 9224371956933029609626) (lf 1022405086409916438) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980549861) (lf 8191147084731138834454) (lf 16980549861) (lf 16980549861))) (node (node (lf 55528894341157) (lf 15301640197) (lf 55528894341157) (lf 55528894341157)) (node (lf 125907840344261) (lf 113263388508236) (lf 125907840344261) (lf 125907840344261)) (node (lf 123710025179297) (lf 1022421580829409328) (lf 123710025179297) (lf 123710025179297)) (node (lf 3195139) (lf 1153029267484344352) (lf 3195139) (lf 3195139)))))) (node (node (node (node (node (lf 155655) (lf 3514795) (lf 1153030366995988512) (lf 155655)) (node (lf 125905692565667) (lf 15436128358) (lf 125905692565667) (lf 125905692565667)) (node (lf 1026932878649892996) (lf 123158993305676) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 141302345474265) (lf 1130517867491098672) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 1812062219) (lf 3227973) (lf 7674701319752812838968) (lf 1812062219)) (node (lf 3288702989) (lf 100067101294636) (lf 3288702989) (lf 3288702989)) (node (lf 112713566560397) (lf 131956025983066) (lf 112713566560397) (lf 112713566560397)) (node (lf 132506789404873) (lf 7674485122781442850828) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 14161207443) (lf 3408241) (lf 14161207443) (lf 14161207443)) (node (lf 101716973740197) (lf 9298077846437966217268) (lf 101716973740197) (lf 101716973740197)) (node (lf 123709085556937) (lf 1135033558257041510) (lf 123709085556937) (lf 123709085556937)) (node (lf 17114718439) (lf 1153025967741452302) (lf 17114718439) (lf 17114718439))) (node (node (lf 14832378011) (lf 837769595309211702) (lf 14832378011) (lf 14832378011)) (node (lf 3959775259) (lf 100063611895862) (lf 3959775259) (lf 3959775259)) (node (lf 68725987057755) (lf 1022424877619511318) (lf 68725987057755) (lf 68725987057755)) (node (lf 8523817079) (lf 8191183113528157863958) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1335435) (lf 3211535) (lf 7674638258362913259556) (lf 1335435)) (node (lf 10847144912192639614982) (lf 123154362794070) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5436416071) (lf 1026932873280389196) (lf 5436416071) (lf 5436416071)) (node (lf 843875) (lf 140752723574840) (lf 843875) (lf 843875))) (node (node (lf 9887797121270329483268) (lf 3457359) (lf 8191246185913173721150) (lf 9887797121270329483268)) (node (lf 12819243175) (lf 112161729380396) (lf 12819243175) (lf 12819243175)) (node (lf 44535523139599) (lf 15436021862) (lf 44535523139599) (lf 44535523139599)) (node (lf 909387) (lf 7231952416195958210572) (lf 909387) (lf 909387))) (node (node (lf 84023517546404981246148614) (lf 3219847) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 34638441930775) (lf 981883680853770292) (lf 34638441930775) (lf 34638441930775)) (node (lf 6107586579) (lf 1022425976460066828) (lf 6107586579) (lf 6107586579)) (node (lf 141303419363537) (lf 1153040261392826382) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 12819112091) (lf 12483354682) (lf 12819112091) (lf 12819112091)) (node (lf 1423205655862738988) (lf 8265060181606887161914) (lf 1423205655862738988) (lf 1423205655862738988)) (node (lf 53332690034775) (lf 1022431474957811738) (lf 53332690034775) (lf 53332690034775)) (node (lf 13872496543862660726840) (lf 8560289131788860375062) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 188423) (lf 3162395) (lf 1153025969352065062) (lf 188423)) (node (lf 3825541157) (lf 1035951068658057312) (lf 3825541157) (lf 3825541157)) (node (lf 14564335817) (lf 1026933971449725006) (lf 14564335817) (lf 14564335817)) (node (lf 9003056068993060733092) (lf 140752723673156) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1187857) (lf 3293529) (lf 8191291225207982391364) (lf 1187857)) (node (lf 1071961176328683662) (lf 1080958476085805100) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 122609439694991) (lf 1035953265466703958) (lf 122609439694991) (lf 122609439694991)) (node (lf 9224444023323630321834) (lf 5903633721598635327502) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10268893333) (lf 131950455947269) (lf 10268893333) (lf 10268893333)) (node (lf 105015642841239) (lf 1080962874669400116) (lf 105015642841239) (lf 105015642841239)) (node (lf 1777753) (lf 1022421578547707918) (lf 1777753) (lf 1777753)) (node (lf 958547) (lf 6789194534027151147028) (lf 958547) (lf 958547))) (node (node (lf 14966841495) (lf 1080976069815566412) (lf 14966841495) (lf 14966841495)) (node (lf 516153) (lf 123157785346106) (lf 516153) (lf 516153)) (node (lf 15101321423) (lf 140752723378208) (lf 15101321423) (lf 15101321423)) (node (lf 1139548161054703836) (lf 8191327230915257237530) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1384583) (lf 3227943) (lf 7969876242132420296752) (lf 1384583)) (node (lf 3959791659) (lf 138547525812344) (lf 3959791659) (lf 3959791659)) (node (lf 13893197963) (lf 9371981930616901648462) (lf 13893197963) (lf 13893197963)) (node (lf 62129454243941) (lf 140754334384208) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 14026940557) (lf 3514795) (lf 1153042464174211142) (lf 14026940557)) (node (lf 3959873587) (lf 8264961099116549947444) (lf 3959873587) (lf 3959873587)) (node (lf 62128917192781) (lf 8486529217773582450784) (lf 62128917192781) (lf 62128917192781)) (node (lf 16980484325) (lf 7674593210272011567118) (lf 16980484325) (lf 16980484325))) (node (node (lf 1270064576834265098) (lf 1144008872278605868) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 66524279136281) (lf 918834387595395126) (lf 66524279136281) (lf 66524279136281)) (node (lf 104576584825608357357961242) (lf 1022418280415428628) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1859795) (lf 7969714098252183502870) (lf 1859795) (lf 1859795))) (node (node (lf 15100813457) (lf 113258758340686) (lf 15100813457) (lf 15100813457)) (node (lf 14161584323) (lf 981886981401952314) (lf 14161584323) (lf 14161584323)) (node (lf 53332555735073) (lf 1022421580158320678) (lf 53332555735073) (lf 53332555735073)) (node (lf 9408965512754617893054) (lf 7010591498306157215776) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 548875) (lf 3211529) (lf 8560226086891635212320) (lf 548875)) (node (lf 6641602578041397330052) (lf 16107233392) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 98530627489893313900199942) (lf 13691191372) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 141302345474209) (lf 1044959919931719728) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 11476770955) (lf 3162439) (lf 7674737348549831868472) (lf 11476770955)) (node (lf 97318390243469) (lf 8855256905078282829868) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510062301325) (lf 125359358771296) (lf 121510062301325) (lf 121510062301325)) (node (lf 1080992019110461640) (lf 6493929530858903093260) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1220629) (lf 3506545) (lf 1220629) (lf 1220629)) (node (lf 134702591025317) (lf 8855364995867386429492) (lf 134702591025317) (lf 134702591025317)) (node (lf 132505178579089) (lf 1022395190134030348) (lf 132505178579089) (lf 132505178579089)) (node (lf 2089199) (lf 1153029266276384782) (lf 2089199) (lf 2089199))) (node (node (lf 10805747853) (lf 100064618528822) (lf 10805747853) (lf 10805747853)) (node (lf 1126004372998013082) (lf 981884782378696758) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 123709890977997) (lf 1022438071759241238) (lf 123709890977997) (lf 123709890977997)) (node (lf 8523800679) (lf 8117423158830949711894) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1597603) (lf 3178773) (lf 1153030367264423972) (lf 1597603)) (node (lf 127005875314855) (lf 131950321729622) (lf 127005875314855) (lf 127005875314855)) (node (lf 5973286981) (lf 9372081008709192351820) (lf 5973286981) (lf 5973286981)) (node (lf 1859747) (lf 972881979761164350) (lf 1859747) (lf 1859747))) (node (node (lf 11611021453) (lf 3244369) (lf 8560226103384309628990) (lf 11611021453)) (node (lf 16040583345) (lf 8486430109994477797420) (lf 16040583345) (lf 16040583345)) (node (lf 52232104501263) (lf 138554572243056) (lf 52232104501263) (lf 52232104501263)) (node (lf 109412288176133264657432618) (lf 7969876222341210996748) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 819738705199775878) (lf 3441021) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 93696104730989123407855654) (lf 9298140896832749518900) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 52232775721043) (lf 1022439170599796748) (lf 52232775721043) (lf 52232775721043)) (node (lf 132507057660081) (lf 1153043559927758862) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14966595735) (lf 1026922978682372154) (lf 14966595735) (lf 14966595735)) (node (lf 8523341879) (lf 9371864826031473524794) (lf 8523341879) (lf 8523341879)) (node (lf 69825498701911) (lf 1022407286104293408) (lf 69825498701911) (lf 69825498701911)) (node (lf 1007707) (lf 1153009475872096282) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1237127) (lf 3178785) (lf 1153035864956862502) (lf 1237127)) (node (lf 7046897705) (lf 1035953267547095140) (lf 7046897705) (lf 7046897705)) (node (lf 1663051) (lf 8265123242996786741326) (lf 1663051) (lf 1663051)) (node (lf 108203214782563847118798918) (lf 1022439174492110918) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 5435957263) (lf 3440987) (lf 1153040265016705092) (lf 5435957263)) (node (lf 11216124826914660876304) (lf 8855419034664868462636) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 8191291231262545068174) (lf 131949449314390) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7584194637) (lf 7969669057857863204878) (lf 7584194637) (lf 7584194637))) (node (node (lf 10805780629) (lf 819749699241558060) (lf 10805780629) (lf 10805780629)) (node (lf 135801968320663) (lf 7527109351664846848054) (lf 135801968320663) (lf 135801968320663)) (node (lf 12691792317210438467608) (lf 1022435872199081998) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 679987) (lf 1153018271562596372) (lf 679987) (lf 679987))) (node (node (lf 999903581619568790) (lf 1144026464598868044) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 4228325409) (lf 12483231802) (lf 4228325409) (lf 4228325409)) (node (lf 17114587355) (lf 1022418281489170468) (lf 17114587355) (lf 17114587355)) (node (lf 14093884496544902529086) (lf 1153011675298037792) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1384581) (lf 3424565) (lf 7969885249331675054128) (lf 1384581)) (node (lf 12550774955) (lf 6715425585324827770924) (lf 12550774955) (lf 12550774955)) (node (lf 1679437) (lf 9372081009808703979598) (lf 1679437) (lf 1679437)) (node (lf 66527500755017) (lf 1044959922616074328) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 7674638256168252850316) (lf 3359079) (lf 8191327260602071187536) (lf 7674638256168252850316)) (node (lf 12148170899) (lf 9297978767246163886132) (lf 12148170899) (lf 12148170899)) (node (lf 101553901283135817486237712) (lf 9298194964217533874272) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16980484269) (lf 7231916388498450808846) (lf 16980484269) (lf 16980484269))) (node (node (lf 1532059) (lf 12080021509) (lf 1532059) (lf 1532059)) (node (lf 101717107974313) (lf 12214517814) (lf 101717107974313) (lf 101717107974313)) (node (lf 122610379350227) (lf 1022431474555158548) (lf 122610379350227) (lf 122610379350227)) (node (lf 2007157) (lf 7674593214670058078230) (lf 2007157) (lf 2007157))) (node (node (lf 2886000675) (lf 1089622) (lf 2886000675) (lf 2886000675)) (node (lf 1613893) (lf 9298167921729048674362) (lf 1613893) (lf 1613893)) (node (lf 12986944728738600452128) (lf 1022435873809694758) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 141304224686305) (lf 8191183119025716002848) (lf 141304224686305) (lf 141304224686305))))) (node (node (node (node (lf 1138821) (lf 3326217) (lf 1153040262600785952) (lf 1138821)) (node (lf 8412526040113757855876) (lf 1106040) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 127007486173379) (lf 1135019264605601868) (lf 127007486173379) (lf 127007486173379)) (node (lf 141302345375905) (lf 1022424879901212728) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 13624369291) (lf 3293511) (lf 7969930289725995352120) (lf 13624369291)) (node (lf 1062946280693907620) (lf 102266124582956) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 130306960629901) (lf 138553498501216) (lf 130306960629901) (lf 130306960629901)) (node (lf 1080992019110232232) (lf 7674566187574735667212) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 1243022086067363844) (lf 3506547) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 1098979476296319124) (lf 119858847760436) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 8265082710607389065360) (lf 1022405085738827788) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 62129454063665) (lf 8191246159524894654478) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 87971266199692) (lf 1035927978913873974) (lf 87971266199692) (lf 87971266199692)) (node (lf 483373) (lf 8486529194683838267446) (lf 483373) (lf 483373)) (node (lf 14832853197) (lf 140754333909014) (lf 14832853197) (lf 14832853197)) (node (lf 7986667575) (lf 8191246163922941165590) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 303109) (lf 3293461) (lf 6789194543922755797030) (lf 303109)) (node (lf 15503646887) (lf 139647037456470) (lf 15503646887) (lf 15503646887)) (node (lf 7047159881) (lf 125358150811726) (lf 7047159881) (lf 7047159881)) (node (lf 107598678076773038304280644) (lf 140752723623998) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1215980696489771014) (lf 3408215) (lf 1153040264614051902) (lf 1215980696489771014)) (node (lf 12819161231) (lf 125355869110316) (lf 12819161231) (lf 12819161231)) (node (lf 100949364644899552838074382) (lf 139654889193596) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1941707) (lf 7969930265536739541004) (lf 1941707) (lf 1941707))) (node (node (lf 3825410071) (lf 3383707) (lf 3825410071) (lf 3825410071)) (node (lf 101717107957927) (lf 8486529193584326639668) (lf 101717107957927) (lf 101717107957927)) (node (lf 65427317923927) (lf 1022398488803180558) (lf 65427317923927) (lf 65427317923927)) (node (lf 141303419117745) (lf 1153003977911222292) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10403111055) (lf 1144016568994218042) (lf 10403111055) (lf 10403111055)) (node (lf 140200551866551) (lf 8265069188806141919290) (lf 140200551866551) (lf 140200551866551)) (node (lf 69825364451407) (lf 1022421579755667488) (lf 69825364451407) (lf 69825364451407)) (node (lf 2056411) (lf 7969786158045244817434) (lf 2056411) (lf 2056411)))) (node (node (node (lf 204817) (lf 3326241) (lf 8560118009296671146032) (lf 204817)) (node (lf 15637749927) (lf 1135032459483644004) (lf 15637749927) (lf 15637749927)) (node (lf 6107521091) (lf 9371927887421373104206) (lf 6107521091) (lf 6107521091)) (node (lf 131407143297191) (lf 140754334302278) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 3288604689) (lf 3244383) (lf 8117504250012521594950) (lf 3288604689)) (node (lf 16174686377) (lf 9371954890327439704108) (lf 16174686377) (lf 16174686377)) (node (lf 8781650092016033906830) (lf 9298167939321234718810) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7315693613) (lf 6493974567954688507918) (lf 7315693613) (lf 7315693613))) (node (node (lf 14563942553) (lf 11543830572) (lf 14563942553) (lf 14563942553)) (node (lf 9076626847213796245654) (lf 8043618185729653817398) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123159866572952) (lf 140752723230734) (lf 123159866572952) (lf 123159866572952)) (node (lf 2007267) (lf 1153030366190682132) (lf 2007267) (lf 2007267))) (node (node (lf 1318945) (lf 113258623844430) (lf 1318945) (lf 1318945)) (node (lf 401441) (lf 1008908577555529786) (lf 401441) (lf 401441)) (node (lf 53332690051161) (lf 1022431475628900388) (lf 53332690051161) (lf 53332690051161)) (node (lf 141304358953199) (lf 7231916398394055458848) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 1646737) (lf 3440955) (lf 8191291214212866113584) (lf 1646737)) (node (lf 1400971) (lf 8043591158634331406380) (lf 1400971) (lf 1400971)) (node (lf 44535388872717) (lf 15435874390) (lf 44535388872717) (lf 44535388872717)) (node (lf 66527500738633) (lf 1044959922884509788) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 3422724115) (lf 3260777) (lf 8560289163674697580624) (lf 3422724115)) (node (lf 12550824099) (lf 8412553066105004310580) (lf 12550824099) (lf 12550824099)) (node (lf 123709085573325) (lf 1035953266674679908) (lf 123709085573325) (lf 123709085573325)) (node (lf 7584211023) (lf 8191147080333092323342) (lf 7584211023) (lf 7584211023))) (node (node (lf 12550627467) (lf 98965106901044) (lf 12550627467) (lf 12550627467)) (node (lf 101717040857240) (lf 126456051843126) (lf 101717040857240) (lf 101717040857240)) (node (lf 122610245066907) (lf 1044959918052671508) (lf 122610245066907) (lf 122610245066907)) (node (lf 8389566565) (lf 7305703369191469744150) (lf 8389566565) (lf 8389566565))) (node (node (lf 8338730055520019054755) (lf 15033475168) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 97926681079912863791333380) (lf 9372026955618059157562) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 141302345490653) (lf 140752723427366) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304291786976) (lf 7969849211738563002400) (lf 141304291786976) (lf 141304291786976))))) (node (node (node (node (lf 1204359) (lf 3260685) (lf 1153043561135718432) (lf 1204359)) (node (lf 10846928731713944436742) (lf 17046741118) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 1035941177416278150) (lf 9298167931624653324364) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 9445746397715736690848) (lf 1022435875017654328) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 9887652990688889487364) (lf 3457357) (lf 1153040264211398712) (lf 9887652990688889487364)) (node (lf 1062946280693858444) (lf 8855274919476792344620) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8707854109071898132620) (lf 15301804132) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1007725) (lf 7674638245168773726220) (lf 1007725) (lf 1007725))) (node (node (lf 810731505810817156) (lf 3424633) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1499191) (lf 131953475846196) (lf 1499191) (lf 1499191)) (node (lf 8855446076609772716176) (lf 1130500272888872972) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 13577312605488242360368) (lf 8117504219226196017166) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 120956615032972) (lf 1144014369970962486) (lf 120956615032972) (lf 120956615032972)) (node (lf 8389091373) (lf 1135007169977974838) (lf 8389091373) (lf 8389091373)) (node (lf 16980386013) (lf 1022413882771505178) (lf 16980386013) (lf 16980386013)) (node (lf 66527500640313) (lf 1153035863883120662) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1351813) (lf 3227927) (lf 1153018272770555942) (lf 1351813)) (node (lf 3288670247) (lf 119855828107354) (lf 3288670247) (lf 3288670247)) (node (lf 15638012103) (lf 138552290541646) (lf 15638012103) (lf 15638012103)) (node (lf 128108474179749) (lf 1022435875822960708) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1171595) (lf 3178841) (lf 7674737355146901635140) (lf 1171595)) (node (lf 1071961176731369638) (lf 138550008840236) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 131406606508239) (lf 1144034160575987798) (lf 131406606508239) (lf 131406606508239)) (node (lf 1958059) (lf 5903624714399380570126) (lf 1958059) (lf 1958059))) (node (node (lf 5972893717) (lf 3506559) (lf 5972893717) (lf 5972893717)) (node (lf 135802505339063) (lf 9371972909123995729972) (lf 135802505339063) (lf 135802505339063)) (node (lf 103367511432038939215151174) (lf 1022407284896333838) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9445818464107209818288) (lf 7674566191972782178324) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 14966546575) (lf 13691314252) (lf 14966546575) (lf 14966546575)) (node (lf 1564855) (lf 9298086856935755857978) (lf 1564855) (lf 1564855)) (node (lf 123710025195727) (lf 1022435873407041568) (lf 123710025195727) (lf 123710025195727)) (node (lf 9445872513900345131228) (lf 1153022670011826202) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 598057) (lf 3260709) (lf 7969849220534656024624) (lf 598057)) (node (lf 12416589993) (lf 1135033558995271782) (lf 12416589993) (lf 12416589993)) (node (lf 14698520779) (lf 8855464089352839921742) (lf 14698520779) (lf 14698520779)) (node (lf 8781695141208057757862) (lf 1044959922079203408) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 10805715087) (lf 3408225) (lf 8191327255104513048646) (lf 10805715087)) (node (lf 1080961228892078224) (lf 1135001672419835948) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 62127843434573) (lf 9298239996915272777818) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175177957) (lf 1153009475066789902) (lf 16175177957) (lf 16175177957))) (node (node (lf 50031738707979) (lf 1035922481355735084) (lf 50031738707979) (lf 50031738707979)) (node (lf 3825655861) (lf 9297996782744185028662) (lf 3825655861) (lf 3825655861)) (node (lf 123159866572952) (lf 1022405086275698708) (lf 123159866572952) (lf 123159866572952)) (node (lf 2023635) (lf 1153006177068728342) (lf 2023635) (lf 2023635))) (node (node (lf 1319065) (lf 1026933973798649934) (lf 1319065) (lf 1319065)) (node (lf 4765294659) (lf 1135009369000951866) (lf 4765294659) (lf 4765294659)) (node (lf 53332690018337) (lf 1044959919126413348) (lf 53332690018337) (lf 53332690018337)) (node (lf 9445881521099734106334) (lf 8117360113933724549152) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 7379454317793767374980) (lf 3440961) (lf 1153042462697816112) (lf 7379454317793767374980)) (node (lf 26941055131685) (lf 9297969755648862617644) (lf 26941055131685) (lf 26941055131685)) (node (lf 100344237589254090412032012) (lf 17046683734) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 108807456308923179341512744) (lf 140752723886174) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 12013707411) (lf 3391851) (lf 1153042465382170712) (lf 12013707411)) (node (lf 3825639445) (lf 112162266251316) (lf 3825639445) (lf 3825639445)) (node (lf 132505178595529) (lf 9372026978707803340900) (lf 132505178595529) (lf 132505178595529)) (node (lf 16175194343) (lf 7674674275065304383502) (lf 16175194343) (lf 16175194343))) (node (node (lf 14698111115) (lf 1080962875676033076) (lf 14698111115) (lf 14698111115)) (node (lf 1531963) (lf 139650191573046) (lf 1531963) (lf 1531963)) (node (lf 9224362949183415074970) (lf 1022407285433204758) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 16980549813) (lf 1153018271696814102) (lf 16980549813) (lf 16980549813))) (node (node (lf 88253503491431971867082756) (lf 15301910628) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 918844288368394372) (lf 8043708269816829296716) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 141302345490641) (lf 1022424879364341808) (lf 141302345490641) (lf 141302345490641)) (node (lf 3227907) (lf 7674737335355692335136) (lf 3227907) (lf 3227907)))))))
set_option maxRecDepth 524288 in
private def p38793 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x492c41f525d918220c64938830984316246104cc5885e154a65fce83101d316e2c38c5a997316242c389c298b716246034c4d81e60492622cc450b4e16a42d58c4c988b311462d85b3198931162da85b71889313e62785b91971315e65f85ad18ad310e2d785b11885206e6458c970b0a30420b3c1671035496e20e84d6a4b3144c03f5257809a01441605255866224ec438c92110e1494e3bd92519242245648a875091872464461524f909e20964928824a49b230c925c91910a548be925922f1979492e2da85b918a92d7e1d683af16bd22ee3ca853f1176193a924c8ad1d07249c40d4e5781d201fa6fcce831bf2193472b5247872e0e544b2820d13014916075807ea48702bc14d52419036249c41e523f8b0e320a623c5b50b6e311a91ec061040248ee42d880e9027204c08989031069460e0309183118948e64088919115d48de16e807ea46b0134163485d92322172919c0e300fd48c60ac807ea45f16dc625522d85aa48ae38282c2a4530fac20c52278f6e1c3423287e70ebe15e290bc7b70afa15ec35e9216a44b482c2bf86c70a5614a4138826d0061488e0b7911aa4430be417b91b4a43f1ed43cc87070fc148763d883b111c91f4e3d785ab0fa522e649088b89153239c454521b81da01fa47ac90d11e91f4e1d687d2a4331c6c16482bea42f1d7c3f346b58d6a1ac41e19108a42b148c2d38564a42703b428f921180fa0b7a907c92d11bd228e49b88a2a32f189c8cb520d8f1e1be43e6520b8d821d9c2bf51af881a193a405c80b235d48260b782750f720ee41c752078d22481612f837ca40713e4268520188b612628ffc44500fd0e463dc91110722444c17b82f9237147f637087f6a3f7213c423c925108d47e68c18060a2231ee4362827904f644428fbc5230a8147d632a8694a3e71b8c39c49018dea1f32357c9010d5d47c638087dea3df1c1415f51ed8b221f0c3ac8578a36f1ee43b582f705f246dc2c051e98f7247a42bd51eb8f72164c0bc857d0af61b148f4c76b07252016402892aa3cf137c38e51a38f5e114c36c91a2a3cb09d436351e388b6478606284d2a3bf1eec3f851dd82de15621c5c7b904ea0eec387838b0ec21f9a8edc27523b31bc4058829aa3af24dc46551af8f5e15a42b386a7235d47563d687d2a3a71bf43e9512f8f7244ba49ac7010fc923963c987d090171eac49a89391016201449488cd23a5201e40388e4a3a715a42b386a10e8e1ef22acc7b905e20ed41c645558aaa01ec2ac51d18f720ef43f351cf8f720ee41c951cd8e061b1a8e5c46708c600c28e4c7ad0f7a462c3e7c7ad0f1e1be43e746538c4e194a8e3c7e90fc147161e087e091fb202c47e86aea3871b9416a829691a7201c46951c18db216248dfc5b70f5a46f43de89291016232c49a9128a37b16dc22a86fd0f5a1d143a387cd0a3615928ddc92d119946e623591b788d200c28dac46108ba00c228dc51b119946ce166871aa363466449d51af8e961f328d6c62d0c5e00c28d5c7910b721f328d4c931113f243444f51a78b361bb43e247fb8ff6209405c51a5a22a24128d1c939100a233449a880b125216243de87470ac9468637a919f8f5a1f3a8cec2cd0e39463e3dc918ea33718a43759166a317462c49a5199924223ca1bbc3770d5d465e2068652917723d448688baa32b1abc468890d1201464e058829c8f9b1eb43e6519189b21c6244dc5650902232c49b889aa31f05bc1c9518d9196462e49b8928a3131c2c11c518781f6047a8c2c70b229d460e4818812a3030bd43b6810706a945fe1f1841aa2fb00fc12881f1042545ee19e8372863b00e409f811686270c4c3ad831ca2f320c40b3c92710a105960b3800b02c903fe08080ff0ed945de175838aa2eb0ba41aa510d8f3a4432804d093048241227ffcfff2002109c8044fff885210cc7ff5173807a054403f515d8caa10fc8ae51718c56195c363516f83e208428b6c05307d2116c20c516b84a6094414b44c389860fa420c5169887210ec24c51678f7209bc363515984d645628b2c03b05261244059515d80a245728b1c05104aa01fa8b0c26b0de2457e22f86c6a2bb08e4017841ca2b710ec25d851ca2b31c2c160515780a610fc03f51558e2e40428a9c183063545460c7831a90b7249c42d514f84a201440f88238a29b003c002800100c2103c406888f924a223a8a5c50700fd45260f185c90c35451e137829d031a0e428a2c7b30dce1df43e05143889201fa892c7b70b7e44928a0c0730aad44fe38884d6a27b05f40bf8030a2771eb417387930712448c3e75139a24e17aa28dc8051271145628a80770a3544de26e84510901443e8878580a26b13742f7513385d60c6a898c1cf055a0732320c6290c8144be1c6838f0eb61ae43e3512d907e2464414512b8f6e117c2bf51298f5a1bf422a87cd0e961592440c7b30dda117c3e387590afd20264048880a24f445446e512588ca15e2891c93910eb24b443a512189ba17aa88fc4450d2d44763d688cb119a202c402892912721ef434d87cca23709bc1c748ff8d5e24e41bbc92d11fd0dd61bb807906e944662a4878b222f1dd41b487a4a22b24dc49a51138afe1dac1c851118afe443e294852b00614436315870b046e198a885c3e9084144263cd87e6a20f16b4228840d09611a46039807905bd1a3e347807d0d21) (ReplayFast.packedGroup 6 0x4b8e3838799087a112c32d52e18e0e1e64331865b04ae1a620f3c1e70c414b7e808900709563b7a96ec89110c60fda96dd1bb0ac94b661fa888d00c14b5e373877d0f7d4b5688387a125a723bc48d52d1a02e401c29d8f6a87fb1ba41fe8640a59f0d7418a52cd91a61d42953c6e7254d4b2e402891ca59305642af52c784c61a4a962c7730cd21e8a961c26f239d4b061318696a57f1afc1c752bd901e4aee434821ea5730b0c162827304714ade29f92b59172233a80ac275231d3f467e8864d20294ace81090170f3e3fca958c20d06294abe7c8853b216d4ab62ce8620a557093c1208920a5531ff441352a78efa1902952c6ed0f7d4a8e2c2845312054a862c291eca53f1c3c3f2529d89ba4362946c58b24ff1b643de492589ba249293bc771242b1b642c49215231a1ef2935c8a711a1491e2d086ed0f89489640385eaa42b148c2c491ed88a615928e3c70d0b8a1f7a8e2c2610d2546be22a8564a32715243d0517b84c21a5a452c8a5117214fa267c6bd099d451e1f1841c997f00cc65f513b8f6e489244dc7af113544a612d8378a2271ee48a34f59803a3d6245dc6271175443e3db910ea20f1e548d74e578f6e47b2626c399248d24de3dc9112925b16dc8944927876244ea492c6fb220d2486313928c923f1ed48e249198f7249da48bc04718992446313926a921b097c72b490b8f5a49fa481c7af242923ee0a5917a91f31bc48c948f78f6a471a472c7ad11c918de31286368c9f189c3274201806e0802101c037040507fe01b81fe87ef00e41fb43f580720fd21fcc03907f1028e01980a2814b00cc052409f8066027a050c0330141029e01980a6824f011c0934125808e0492094c0470251048e0238122822b00d408a40b7808a02da05cc045017102f602280bc8443012411042238092088a10fc049043d089e0248226822f00d408b422580920892089c0350225104602584108827012c209440f8096103a3e8c7ad0fa119463138650913b24b444e48e9925a23a240ac937102923be49b88ee916b24dc45a401592060052444c9031111217e481885e903f240c40f48e7920623da415c903105522c648188b0912b240c44a47ff92321ffa443c919110d219e48c8866907f246441f4833923220ca449c919112522f647388bc9143239c45046af921a1aba475c90d1215236e490891e90df248443748d5924223aa43dc87b11a9223643d888c919321ec47d48b390f6232244cc87b1165221643d889890f3236c47c486d91b621e2435c8db10d921a646d886890c3236c43047fd924e1ff2431c927110921264938848902f24944314751922e1d4240ac9110ea109a6435826880c3205c030480f902a0182406c80f00c120064068060802b200400a4803900600523ffc7ff00291ff63fe8014a4e307e431d48cd927224b4466856ca3a71eb48e943898f620e223dec7ab0f791f563d687d48ad31ebc2b4456d8f5e15b22b2c7af0ac9159e3d785668ad71ebc2b546398c4a18e231dc6250c7549be3da9270a45b18ac937520f8dc6483a914c0532451446e3dc911aa4471ee4911522784d648b249ac7b5126947c63da91f0a357172c913518980a246228c3c03d230d45fe029917ea34f1ecc8d351778dfa46aa8b7c7b922ed130e02984c2a2cb09448b7515d84ae4572885c0e722c908e60288238883b014c20e442180a6108220dc053083510660298418883f014c20f510980a6442a3f1c7b50fc51f863da87e08fcb1ed43f247df8f6a1f7a3f3c7b50fcd22063da9108842300fc108457d8f6e15f22bdc7b70af50e4e3dc83928b031edc2c045798f6e15e22bfc7b70afd16562ca88808f871ecc3e141f78c5e07da331c62b0cc504be027812e816700ec059411f807a047a321c6290c85191e31486468cc318ac330465f8c56197a32ec62b0cb9196e315865a841f00fc1074217807e085a109c03f0425085601f82148803010420043ff80820ffa202c0410809100e0208402880f0104203438d8f720e321c7c7b9071d191631486448c9318a432447c78f661f1a3e2c7b30f891f063d987c08f7f1ecc3df528b8f564a2a7aac03f1ea949ee372927aa4171edc9054e9b850e0a0c74d529b8bfa155a088c061022220c44075299883a18b41f5876ca52f1db408692958d861b0404c91aca5270d4c0e38356a5230fb423680250a594a3e0d0819b011a02ca946c6f90ca14a2e3d787b117d14a26312862719f14a1e22884dd0965496e92d85b10b5e312a92dcc590b72330a7acc02908ce496a79fc4670182026279ec15906e53afe79f8ebf09563cf27aac0670042084a760cf591d8212ac7aa5285809e01441ad520f8e0613e439f492ba41e24aa941c84702c14a0637f873aa4ff148c2da8566914f2434453527d8b6a1f3293dc03b007e0b541358298922b24842908914a4f308f46fa5277854a0ab41c94cbf80c232fc05352758e06140439c52738e0a09d41d982c6a4e31c043f0526f8dfe1972465c8cb126e23742f548f391e6248445248ed921a23b2936c5c70c3d1fee02287fa8177011405d526b8df2193a408c9191022018291cd23900c148ee030923b03fd49a64758921125d499e0a5807e917f22fc41dc9251075499647a88d09caf055472b432b8656244e49689130ea1498e2c391bea4c314ec4ec48139026018292fc1dd2497)) (q (ReplayFast.packedGroup 6 0x234c49f9176a91f148ca47511d879e1e923a1c58722391d063a186b10e815246371850b0e71441e31391068aef1dac2b7857722220e4aa47c587231b1ef48c691aea91b1c342e891d0a9171e2c2c3854929131ef496587a0a90f0f2c83054859fb63fd41e68feaa90710ec20f52d58dee189c33592d491df23bc4945481926223ac38c51b78b0211ac8db527d8f2249f2a3fc6730f4151f68cc893b078e467aa3dc7e90f81514636b836903fa5142a3cc3af233d51de33386f3236551d6a2687a0a8e71e84969864ea8e30bbc07f831aa8df1e8ca36c8db121151ae178918ea3671b448d954698d0a1bfc39c546786d20b94489891d0f455196203906aa8c717043ef481585c62052a30c7ef2549517e20691770b7224f445384b0a8bb1ed43cd945b85d21db2a2cc6f50f0e19cca20919ea59f24f449d88ed11b618e43d181f9259d515e3b08314a88f511c49e5455841a1bac14b48e991d2241a9c6d38d1275514e33994518c7251343d1544f8ce618daa26c8e912394bc69788922a6b323b49ac544b85de046c18b5449853e0a6c10282710061511e475871aa63f09bc98f5445a22a1f32a21d1a50f9949c61f79270a66f1bac99b5441a34a1c62a1fcab51566161c55f543d860207fa082c12f020e04143b6543b88b61c44a05482d910a20b2251d42f1001126e0798114892f128c35b849a8913125c24486c6a8730bdc13c91cea86f10941ef811328120fd2a1ac64d044150ce06c885303b950c60a5825506820de2a17c83b024550b60688033008e03cc409542b8d721b1424f47258e561c943635429861a047aa13c7810c9150964428844a8470f7c1fa44d5821e0c0418c8b1a899f133c26a486b8e0e1f9a167c80f10d60b3a33ac5e9220119b61218049006e07ac3368221102e21644008675040150861fa941f911a208aa0ec07d2709506e076851ea833123c28f541781ce1472a0ac1232827004410f53178b2e4c5aa08c43f083d503e35886bd093d503655e85491561502e3789348a813223441c540782ae157294fd07f03223d3a665c667199548f61e2929e8cdb00dc33686672479501603e80750a391fee04387faa80710ac40854018f3a1c2c11b865ca7ff1adc3628296a7fb1bbc9fdc77f0f8d0d6624284910d8d0d461ac876106a14fe609f80f30a76049a9fbc71109a54ef606e93bc821304243b653f581e6044a9f9c1150016027a9f8c02d08394fbe1a283390ed94fb64308820a7d718fc20153e981ea044a46cc82b11b14f9e25d8418a7cb20f49f1c83102254f8600580a0a7bf03cc089882f1076245a9eec81710b14f6e4308836a7b30ca40f58222a7a3020c9e853d79d06209a9eac6eb0d8e0a34321536f822a4dbc09253d181724f4441353d381f2058c092883f10954f4674180a0a79f021404f8163108e20629e6c7690eba0d5a9e5c4650b9a16029e4c26f25860bac17b829b053a4f1e12c8212a78b0c5c18d93c384b608429e0c135274a03e49dfc829107e04928ffc04123fd2bee31f840695471ee49bb87b90f662a8c57d839714fd2a8e3dc87b307420e5455153bd811602ca9ddc45b2773167497d53b79922161c642538d91b61e8a983c5b5260d4e2e9c5938ca76b148c64553b3953a0e945f753b18f1615242d3853ea75f0e9454c53ad8f1a1e2c5c453ab902a246a9d4c0f902454e9e06680cb1fb54e9604380b8a74703640678ed6a74310cc2169066a73f20fc091539d8866397a9cdc15106354e660e484cca72f392c6f7864d1cdd4e5640788790d054e4e2918c8ca7230cf40a5837aa71f4e2c56f938d87322a829c5c3a5072e2fe29c4c78f0f9e46c448853878b3a12629c2c07b06f5451e21c9146a707236c49d538183d607fa9bfc0b9010e35ea9bec28f04214dee6bb93798606377a9bbc3a507320e8c53853758c5a10729b9c75b239d4dc608a936f906220f29b6c2f106a94dae13a916ea6d30fac2965365a3f24d929b3c7870fa14d964628550a6c731e42a48caca6c31e443e8535f846e0d6a9aec93f126647543e8869b0e8a1ef25d4cbbb09ba2ea29adc78726794d660fc8638a6af07f43bd8638a6ab1ab41c453538efe1f0248fc79b0e1e247a9a8c78924a14d3e135829aa69b09ac161534b8f021db29a4c26b0d8d4d1e06880a6a68b083418d534385d64c2a9a0c3630f494cfe8e586c6a5631e04958533d8f7a462c3e8533b8f021902355c6ab0ac94ce60458030a66f083432152b5a56a4a8a99ac27b071d4ad695a8540a667236c3d25331902a24a2997c54106461e92996c81110514cae03e80790abd4ca63b8928ca64f1b1414d53258a4631e2991d18d0ad14c860aa837aa63f083447c531d80e6147a95fd2bf0fcd4c6e418880ca63308343758648872305e41c8531788be4bea98ac6ef0f8d4c4e0bc912ea62309bc8c7530f88be165c2bf530d85d61db2985c275239d48e621a824f247213ba984c8d3127e1f42983c7870ee24472982c6d30eee1ef2981c5a10f8d4c06137916ea5ff081414b52fd8f321c1c3ef52fb8de202c424f511da23a159435086a70f7a462c3e652f984ca0e2297bc5490bd94bd644988aea5e744542b286a70f994bc64768636a5df1994204865aa5db234c2b352eba12a14ec7c552e98e16196a973c3e3083148962c5928d09ba489449952e5917a1d42952c59b2549) (q (ReplayFast.packedGroup 6 0x2cee31586290dde1d5c3e095552aba1f1c2d0862d080a1b0caa98769031a02ac0ca828f0636551cab1956107aa2cea59cc6290c562ce259dc6290c5638946e794d106062ce659b8b3b0cd62ce2ab1c7570ed20c6cab083d51acd55863b3876904be0df4032814b021a46b2aa3d555051e1b0c8e15543aa8639142168e5ea4f3551c93c8ddeaabf0c0c9c0555d8e661a3aaaac6290dde1d5c3e385a10c5a10142cf86c32aa61aec3b387690c560a6c14b818d01560654aac955529e2097418b869500d201ec8d6837b021a0cf415f555b828604ec6b8555587aa54bcaae95551c4a35dc12d955aaabb050c09d85551ae15556aaa83d71ac95556a9c955b00ce096c8d68dfb1c2e37940789554aab71d9c3b486290c5e1d5c10982fb062e556c08691ad00ca557407a80f31af5557608a882f10760f5c1bd8d83063e048aaadc3d707964e446fe55598d86554c3b387690c5218ac317875700a245ac11c917d235a0c5c1a0810caaaf0d0411c555581ae10c40248812aaa700fc01d829caaa30344aa7c085013d5536314862f278d333e06d80cd1a99332e314862b199e332c6644b4783660b1a5a1cb471685552e1818b1aaa930bfc17e8d60a7370dd49cd837aaa8f09241218dcaaa8b00e401b8dd2aa8710d42188e3ca47707ac91d5541aa7a2032a9fc0d101b234a29f9c83127e554f64188116aa77124c20254f9a9f231eaa9cc035007235aaa9bc0350221546635d86c1099a36f46dd8dbf2a32370aa9ac30d299554ce72f85e91cdd54c602480451a810b3e38b82ceaa5f54bc707823f1be954be12682431bc554b621e9374aa5739b46df8dc30bba36f2736ce6d1cb2177c72e4e6d8bd2178473655299ae217a46b75527887a157aa92c8410249548e39a92c6aa4335b429d8d5aaa3f01d4039837caa3b01ec03e837caa37013c08191aca8b31b2ca2c5519895214d461855178c5218ac6569515993e199c6535513981e302c3348c08aa230494a87c8bf0a9d2d1e3338b46aa1b03248fc550b81a20214a84c09f02cf059c0ee4ae786c62b9aa83c6290c56098c34a807b06f9532e314862f29955416710879f1cd133b6a828ce70ce633b2a82c6690cd633a2a81c4771a65540631a8db8a9ff04d409254fd91122102a7dc04b008e3622a7cc6290c5631dc3348c74a9ef3a04738879f1c4d53d63ee87f6a9c353cc6e094e11b7d53cea7985e90bce39a2a79ce5b0bca3962a78c6290c5e097410954ef8b4e53b62918566a9d718a43168402a6eb18ac9ba54e99ce2398c2f48dc6a9cf122ca72c44108010b6e16d82630e75538e1948d7ca9c3178c6de54c3807a530aa6fc75d0ed20efc1aa54dd8c6a327aa6dcddf1aee0c0471254d98882039c246851ea9af18a43158ca3196253563338caaa9a738941ec8e0ea9a3373c31a8e16a99f370471083d91c1550660739418a99b039c28b417f902e20020bec17f02fa46b2a65c25b0425313e3e48c45189d53266da8daf0602357aa63cdc71c4e0f647084d919c9e39b429d8d90a98b0b5439d54c381fa02348d654c18fd247c2a5fc4490e6a03b428e54bd8efa1f1aa5dc70d0ba22202a5cc6f50f0e467a99bc781266d2f5e2da85ab17ad52ce5ea85af17c547d621f91f4805b011c0168ed2a307460c2a753e78d621ae41614659912a231231ec6eb0c8104160a6812e805b0124775804b1e36041401683411e0618f432c8f27296610fc9f354b38f020124775804b1e3647d49f3463d80963c6c31e86591e4d18f68c38ec500923bac01683411e0604140248eeb12e60c04771917d0c7a4f9e9f38f30a3eb095c8fa518187c6100a8aec889118900b60248eeb00963c6c8ae8f3123023c9c016807b00fa28543cf837b1e0500b68c08f2700963c6c0248eeb22ba3cc4016812f029652ca016c105005a52e43c084031e1e2854500879f0c6a3c0c1878ee2a9730124775943129673c0c9f3c79f1429460602586591e3504160258f1b020a19660a68655887a156a155c46509a5041632a8edf02920124775804b1e3635646ab82ab23021964082518180923bac0258f1b069200b4015823900fa10721a4c149025d0aae32a8edf00923bac0258f1b009e35646ab834b069e0d241a08f0723021db478183eb0a5a0f340d78ef927ce4a64210843b08ca0aac26953e7809208dc77546559e4e012477581d70caa27e49f394b306960d0478383cf1e0552ce0258f1b1aae35640248eeb0cb252cc78183d9079e3be41538f06a96f2144a5ac831022952ce0a59431025e0bbc083876ca7cf0124775804b1e3635646ab91471e1e4f9c8a7915d1dc6191c798863514014f9e027834f06921db494c83eb087649b4210465784aa08e232ac0491dd6012c78d8d591aae17542f485df1e463cbc21d84bb27ce130c20f802d07d6195432b86590eda0d24097807322b6145c371873b0542529a8c3c147230d4ec629193b0a9630bdc13c918ea95f192412e8640a95b1ba41fd8648a9571bc414e544f8ee6513aa54c0e501da1272a53c72f0e521b1aa52c04f009a0752a51c181236e528a2c7c45f0b1e15f2a51c18129420e4a8dbc76b236d5286362827904f6443aa4fc15b293b148c2b65333875e23941b193331275526e3c9919ea88b511448d549984b6085aa4bc82b1099525697b878b0a920f543d247438f22148c3a154938ada) (ReplayFast.packedGroup 6 0x17642b180b911b216f2af1c84702c5578606a84770141577e12b8352abbb021405055cd82765732ae0c8af115a224c74195c1084e103aaedc13524be0492aaac26300fd4f9609993e52aa957660648477095a4f42aebc0832bab032405c55d38dbe1ceaae8c15906f5573e21e8418ab9b03ccac455cb88ea0fd2ae4c53d081d571e19f83350ed9570e74188632b851f9638687e4ab8b111c309855cab8711f41fa95c1801e0282a01c04b2805005e00b801d00fd0c3e18783070ed956fe21384a909d94fce74193f2ab7b11f405055bb888e03ac28b4653922623c432955b980960f7c96c55b784c61a52adac11f06120c443b653e982764fa2048c08f01221b1aad9c447029a155aad8c63f080156be25680b8a7d711149f555ad895602e2409c035102556ae01a813f0866204aad4c3df0c9a1042ad3c4470c22147aad2c84d103e028262dc70d0fcd206e62d881b1902162c6024c5b98b6206aad1c5cd0af10a9615282b10d8d568607a9436ab3f14ec09253ed81ce121404880b2814b02949f69380ab3b03d4180811481470a14051524d83ba49342a7559b90d2088aaccc13501f2497c0915597827e4976089925d0a9d565603b9140ab2708f40f58202ab23098c12d8642ab1f04cc9ef558d8a3a145cac5c6e3094156260ee91790225561e21c84c925cd450e0769142ab0b00e421791f8ab07021c05b55818efe1df41094ea587aa0f2c752557f8a76364aabed16b054e0d5411c557b9a5217a4695557987aa0f5c6fd557787aa0f2c70a55759cde177c73e5573812646b29e0c0cb278155be6d485e91b4d332e3618ccaaadb013c02893ccaacb02fc04c55498bd2387aa9bd5491b9e0c0c6b3551b81963532674d1150fa1332e14e954d05352cee38b8dbc9043357c09f8dbe863b1bbc3ab87c10f8e1b0c314862b0c5a09f42d0859f080a2cec4108ce91b720c740c581951b320a7414d8d172aba553404288371b8a0c3404f8dbd1b6a032439b941b0a2a34f4223843b098236fc6dd8dc30f3e14d4665431d967633a441086ef0eae1f1c2d087c11abe546c18e82fb06060bfc6d794cb1b69546e314862d080a36e4361862b04fa063414d8d172aba371441b8dbd0e6e5592436c66b193520de23b80d5014d0c7659d8ce91abe18a437787570f8e168431684051b721f04361862b1b32065c07a80ab063a371434787312aba36f414b8db3085a556412e80db1b621a54024823f089636fc09f9536863b33a40cb80ab167618a437787570f8e168431684050b3e1b0caa987bb0aaa0c721d3c06900ca157a18ecd991abe36e43b387690c521d5c13e8dbf063a20dc43683a7070636dc94291ad021a546c6d7831b2ad718d458d551b851e36cc1e98db504b64e42942c6290c56285c5018669141533a637787570f8e167c36195530f821d7435d87670ed21ecc0c3819303220a7414d82592a9a4a1418b482196761bbc3ab87c70b3e1b0caa987c10eba1aec3b387690f66207441988212ad60a7414d82592a9a546c0c38191250a33a2a8dc2fb1b32062c6af816d2ada0454099951b1af955b607880f3235a013c6be556b831a064c6cc4821903a20cc59d86ef0eae1f1c3dd956b032602ac0ca8d5f01ea20846da956185fe04f408a482182b61b0caa988212996558414b48219abe03d4410886d103a20cc3b4875704fa0bec18d820b074e04541c181331b6e4e446be556baad6056c59d86ef0eae1f1c2cf86c32aa61f043ae86bb0ece1da43d9829d0536345c674825903224a12ab5c15b0dde1d5c3e3859f0d86554c3e0875d0d761d9c3b487b301360a7414d82592a9a33a41868197250b4c8416a83bf0fee4a143f381af03664a5aab4c1332aab03cc09155178eba1da41ad9285025a4a5267ac75d0ed206c40d5835a99d31bbc361829b053a553431586290eae1f04aae876916761f1caa98317289606446da8dc5078e36dc314862b05aa0ab4aa3929514a229543358a5296771bbc3618b3b053a5554aa687570f821f1c2d0859f04b233d418686290c5a10146748d6987aa385a674c3cb04fa555431586290dde1d5c3e0955d0d862cec14e82592a9a1f1c2d0859f19ea062c1868ceb05aa33a2691c81d03b22042675c3d51c4933a601c86290c56551c21883d51a42368470a80d1010a0a9c04f8de5103a0124121881103b233a4673866b19d533d617d862b0c5255740eb862d080a1da43ab827d032e54e418b82d50fee55ac67a8d2508620f2c69182a72ad2032c1568d0e99eb1fdc314862d080a54e467a8d6b2a2e0f2c6b45517886203443fb9391054e1f746ad8d631aea011c09a8243102232fc429847703ba35bc2ef941b088e35c267ac0d10c5218b4202862b027655b440e8e831066045400380f3079655bcaa384312a2e33d4406556f9c524e446c3556d82760344314862d080a027c002800b0106045441a83cb2ada55bcab8c2ad1a9155be314862b2a8e10c4a8b91f919eb19c433e8cf4aadb1d7435d87e7037e351aab5c75d0d7634c47228d7701a255ac053809f08ee020c72f8d550a2a130415687e6aad704ec40e8833022a03cc1e58d93272238d2ab4cd111a3604ec024824323f220d408a83cb01e6348c9c88d12aacf18a43159565aa8e545c64d86292a8e19ac64e5563888e157aaa3c62b2a8e545a614c6671851551e33986691949)))) (q (q (ReplayFast.packedGroup 6 0x1e1c1e996b98ce65ade9c694b8ad6b1dcc3bb8cb2ad671b8447b96b18ea61f02b57c2630d31511e37a86cb297219cca2356ad8dc21bbc55d56ab8e0a09ac16a86e5057e45f414b56a984de51aab53c26b0dca1b1ab51d10d2802106621f8418a77713dc9dd53c78de252ac9e3829a9caf1f1435b8e56a8df51bc38d52598a224962436c67310d957d61b0878d0f45194e313865291ff1eb447f515d885e4572ae0c0d52b8156e609f95f4ab6b1094adc40a5847a0292ac4c1512b694cce3c39332aab31accaac54518276562296ac79525a91dee3bd9450a7ab18a49ea529980a64a6244dc4531135596e21b965aaca30324b2855db81f2576a2dec0870b794fe621493f8ac2703e4b0955c381a2570ab50c5db2b9952ce09a81dc97af2f5ca59542d826a50b2a2fc6fd28bd4e2e3dd938aa9371bd4a4d568d829a59d2b35c4292cd5594e09e9652ac9b1104b265245809e4912acec13d2b3956b606795ac8147034c05155af819e56baad4c4312b514d2e314934aab3f04e4acf555f847a557a16dc6e505b559f609d8112acbf03249e854238852508ab25c139093550d61219434a87b091ca1e52c58f124b12af9c0e52cf956ee12e95f2ab630974b2f517b889245eaad1c5f92b6552f622295b0a977184cadd546988ca568a9c0c23d2701513e365944e99971acc665542982a250a2883c6fb220d4f2636f9468a6fb09649be53a7819e4e9a9d1c0db27454aae3c792aa92431e3c49049178266245a488c78f122123de38088f6805b011401651818872460298fc3c329754c6622194ea90d71e6443552e78f024c6292ec43925cd45fe21c917ea2cb00fc8b2518f8e22031416348ff8c4e23fc3e7511385de592a23fd1b5244205cc8e743058d920c1464986cb0d9e1b346478c0708fe325a437c3630f451a7ea058487053111fe2d094bc860b5a34b518bc708fe0c1458c931f22265a849fe8c9688ff5a34b518bc70d92323c36a8c07016205bc9e44305ad1a5a8c5e3826f0f721b244fd89f70c520c1464c87010d8e11fc64b86d9180e23e49108207258605cc8da447f8fd24512182cc950eea0da4b4696a3178e09bc350869b0d9227e43c3918f233e24f449d89391282227c46d91bb10121e8c3d28665086e0e8c64b963b0efa5a2c2c185990c8619046038c8103f20fbc23f83db02860c143a782e10ad6056c961430590de1a7c34e9251060a148c293925c88ff160c437826f0d421a7c34e86c90592093414d809b031a11fc96180db05c2494418285272b555a9616a934ead475a74b4686c92d42325cb1f877f180e1f0436a8c8f266e083439995faad435a344fd89f70da61b6464794ad180d5a7e2918c72ad3b0e5458c569b8732325ab4cc1e103be01faa56c781041a23e4a56827104da00c4177969782360c6ab4ac5b518e55a4e2cc963aad23117c2cb857ca2270bac3648c0722261b541068c8ead1f579c32d518f87520ebc8c782f116e55a3655a86db0dba1b5c64b8c07191e5a2e2d0963aad1315a4b43c51b0fa95a163ce8662ad07112c2af523184be48c2b40c70b0cbd59fe2008029016559f612c828f05bd59ee12c820eacf3112439a967784c21a62b3ac341025d59ce223855aace31bb43e3566f887612ec20f55f3888a57cab36c5350bba59ac32cc6590a9d59ae29a84a9081d59a6023813910214cee107933b0421599e1218635040307ac100541f80be0164053941f07ed5996207800f0171598e35b84d2acc31c442684afb888a2beab2fc63f0425597607a813f0225596e1279659828a2042b2bc6e50e79002601c8887102200241fa56558d7e1b1426b56538602045ab28c47d27a1593e01183feac9b0104073848d00fe008c200410b81ce042a8a1c2612285025604b80950d8d45ee39a917aac970bb40185649805e0842b23c4c12c8b038c28b56438e06116c37186c6a48b0524922515da2ba0fd2986c7b92619590638783c50fc158fe2d093faa2cf4b0c8b3963d82ee05cc8d654fd8876106a684d3a501f253f2162c825107602e40058122857b0b1435f82bc97432e848868d08ac771b9ca5e5639a6221bbc3ad87c6ac6f45bc3bf96358d721f1ab19c93111da18ea86fc27101313c9679290ef0956437ab18c6ff0cb558be2bf81a90af158b688a9176ac57058c423882ea7cb03cc9f255c9885a0f7c25495c8a7eb04cc9fa55c1ab7e12a4ae0562987fe579c1f284ccac4f3a0caee56258f3e0c0459056238c6a31d2085c48d016504260858108ac4311ecb0fc0830192028295dd2bb108516ee2ec85630b7558760f5821eac3700e421691f8ac330f7c21283f48033007c00c8153088e01fab0bc43d00fd58562f481dcab5b021cad65613810a00cc06c8135008e200440688471d0605841cb9550ac230d041bd560f82ce0282b06c85103b9582e220848d07fd582623780a0ac0f47e4b02c85503b9580e3898514ac031934112529b887a055c94d55ff88de0ffaa10c47728425782afec5fb0aa957ee1358296853f1824a034295852a1ae414f55f9824e57dea128412a9fb44b409153f987be4fe4a7e83f8abeb15449f188c0abe718fc34a515da2ba153aa5bd4b703b957c624c881aabdf111420155ed887e1072af5c49b285e20baaf4c083016d4d2e174934aabcf0f8c21c83feabcb123428b48d98886155a2dec0cf095a) (q (ReplayFast.packedGroup 6 0x1114a7556a78e0a5a9abebd01b21420f6483f57d581620672be9c39915ab0e5c56a57d18ff2247abe7c5cf2e411f863cd87e0a4df1e6c1e1926e892b173c1de818109295f36342873caf97173cb48c1712d215d7e22f8597261e482c294852b2ebe1b1ab8fc6e309f25c7a8f1c7010ba213e48f157c989f25f1e22d849caf8b0b54b9a5175824245d2be1c4f908b64beabe0c2eb04de459c47c820508fd4b2e9659340a2eb0d748ba55eb81e604ccaf557bf878a5ef62e88c5a95b32b643348adaaf6f5edc9a057bb83f25ee613588f8af6f246c40ac78d10294eae3d882e70f1a4eac9a0437185d204741b88316af6b1c1c32d53498dde0c749a444078886101abd9c4d9099d5ec647588e2addf1bcc33587892ddd5ebe1e297ad8ba221aabd5c041007e1922104c209284d5ea61de9014af4f0ef49b555a783ae065a8a0d5a7088e4502573c36915cd5d8e3879762af4b0a540ca8312a6831e349a057a380c600c29dcc50b27715d662c985c30af61d7c3b581e32f120efca52975906a55e8617492b0af3f054408f579d82f24d0a9dcc45f27714d463139350af3720cc457579982964812bcbd3370e665642283c49f0a0e1282bcac6c10ed95e4e1d4901485df0bb4177570f8b8e5c3abc8d1130ed95e3e0a1950aaf1b11942be45378a6e4942bc5c63507ed5e2601d803d03315e1e17591ceaf0b10d4408578385e20ecc988570f89ee5c3abc0c3b92dd91fee3fd88aaaeff05c490b577d83f20b241328296aef7014402986629a171bcc685577990920582bbbc6d908a61202bbac5c92e495dce379866b0f121942bb8c6eb0c895dbe3538480aedb02e4bb5d24f03b9583e04280d12c1d5da63748640aecf03d408a54b781ea04eca5b5179a2f20772bb2c66b0f121e8abb1c3c50fcd5b5e17996d6aec311942df857caebf09dc1398030aebb11948f0575b88d611a48898031040a0c52bacc2312da15d5e1df935eaeab171c8f051b582d646d2ba9c1710b8615eaba8c6270df61ababa7c6fb11f95d360f18618ab231e049739337041a4d149589591088a0a54057917285eb0bd401856efadde46cab61c71108ca16fcb6682732d855d2e3ce8660ae931bdcb9b57478e22119436357458806125aba1c23706a55d060ad857cadcf5004b73910cae7f1bb4b1f573d877e0b1ab9dc0d92bb55ce636586730e315cde26f871891d323a438c573584d64762b99c3bf2dd9163e2e181710b1d1a463489704adeb0f1443556f38de619acb7952198de619cc36592c52dea248c10c88eb2431577e1748781041a577ab94c21906ba0d4aa55c1712e51503e2ce80b12956503ab6dc59d2db5200e4308802ae63199499b56c585da5b12b97c7070f321972b96c0fd023d5c36a56970ca957079408e94a0a81f1bc435f940f2956554c105850cad8b09b4b62572b8d6e1b1414e57298b82164c90b572787ce5c8a34fc26b2e1a1bc4135862925ce083434f570d8c521bac973970d2e455c96387972187822202a13d4272e42190a9a5d2e7266e4d2c1f397208a0f141c2015723a5ce4cdcb90c44507fd5c7e22d849ea68b1e049a2571d8d6e1cf28afc6e322bd5c6e2569060ae33039405957178776488aa50c59d016206828f3c6f723cd46de03a807306f5342e335871a95df2bbc5a4835f173d2bbe1b18aee9a0b52848db91ce99fb342c67e86691a095c563398d06892b0e4c35f86c50fce1d7c2c04487890e1254363571387760e32a29c6cb28a558e62cf83b92c714146041809f27ae575a7f3d05107ae3f9ab88d3ab23715c3e22d91e0ae1b0f94363570b8d625c2635e8498ae0f0f94202570584be0dea104c20900615c0e1f283feae030ee49b556ff82a6047ab7ec07d0ab551de35e85808ca7459415f82c704b2194a9abc6cb0cce51dc4749356adf7098416f535f8f3a4d7a82ad055079a0f3c7ee56c3ad8615e2848d09d1f0a14f48484cfb8cd633ea908c0772421415682a83d11fd95be6027804d03a547a607682de99c70fb42964cd3a3d21b142be4c6d99c631b42d98cd2adef014491a54afa95e1a5c320438f82de0e3ab7ac7890de619ac32892d30f455bce8d9946d10dd2bbe1b48aeeade3190c88f8648abbf190c3248445223e4b04aef56efa8da1e823cbc37b0631194e07082de8a8b1e5c313840d0ca61d4419688bd0a895bb62e380c503a15bae32494af041d5ba63c3879118f5478638891e0a9370ebca4d52dba4fa148c2da92db127159c62cd9670a6b319cc3b986cb288e52e4164893d26b20a5ab73c263087e1a62b72c6e50e7d5b8e81682891d59515e3a99456a5ff09b497f56e185d20814b6b56df846e1e74a0083530cca0d743d156ddadba0eb41d58b7eadbb2f4c1d78b52adb702c40f1819cadb31c1416a86e50e760a5c33281f92da55b5e139823103ed130e91484c30afd5b563c3879316f55b4e36987770c7146e6339886e85df1dac17791b90b015b462e196cf8b265b328dac6e50b3a142c05888f9093e08148da56cdad9644f42bd857d0a5611ac01856cb8a5211a42bc56c988be02c437884a090df1e34437532388a616249919304ad8f4e6c18a56c5840a07dab61c7670d8d5b060b7927185d64b0a8a5c50b016250ac24b927111f11436286914aad7f1b2c33988ed11d6513c23a8718ad7b11a4235913d0062046c0cd56bba88e) (ReplayFast.packedGroup 6 0x46ec3e48367300a4ff49a9963f0b3e1fdc19987470ee613a46478c0930ca320a274d3370e665152199c78d1276236c1b3820727fa1bbc9a987c90b3e1fdc31d980505ce1ec49a086410666323c312969f24a10cce49d88db040e0d9cc0293fd0b3e1f2437793530fee1e3431d893d2c7e160c1b1934110de21c41d882e7065e19041218331027210dc38982fb04fa0ccc49f8807127221d447687b10b561524c1c86ad0a4a149c0af8125108620f4420886110f24e044b784e9180525be12189fd12dd1906640854918e118ee99b86650e661e8c1ae984c86cf081c377893923760d9c3b787470eea4c0c3e38aff0b32167c58b986516310d9e320893b11b64d0459e820706ce167c1ca8b190a922c521b3c93b10e20ec4173878d06c60cbc10c82070dde236c3e287c70ea618ec2ea87ef072a0d9c58f46419276236c437866510e20ec4173878d06c60cbc59e831f06ea081c37787c90efa4514b1d968b0c82167caf387f7072a199410c985707622c6458e85ab0c9a4214849826b0e0a0b540e482c0967b2cf4891c395162d2cf649d887107620b9c3c68363065e086446d82070dde1664b1d87c50f8e1d4c3ac97530c7721bc33287c90fee48b41b1863b258a0e5458e463b872a2c6a274c6d50c7656140ed84e892df448c33f4207873224e48dd893b11b621c41d887c90f1a0b9c103935506c60e5c198812118fa148c2da8b3d14362afc0ad896f192e078cb6d8c1108a615942c1819b033a047405797890ee6328499b92e70cca47fcaf387a704c61a343f892eaaf13236c3c682e70f6221bc92886650c4a4cdc650496f9276236c2a4896f26814d561ca8b22a2630f8c2004b3d90ea46ec9aa496f9436286449c91bb0e8e1dcc950896f1941081e645987f127621c41d8878d05ce325c1b18331040e04842c981712ea6163c0f185c32f1206742958529226215f40e686b708d601349de92ff0061081e3e483b130ba1fc443882e70f1a0d8c1978219066204843d887050b2605c4ba9858f03c6170cbff9789033a14843af852b0a52066c898857d039a047c35b86c508d601349de807b052e00c491482070cc64a2492887730eea2cf2c2ec1e330b961fec40839730fd620649d88db0ee64d042a48c7cb0ff1f242ea87f31276236c3c6831f194215541b18abf18fa15243d3909f0cca4cdc1ba4b47836a2d1aa62c6e50e0a5312c3ec70309a161ee3a692a0b0a31d1c95057cd89c61c72afac4e70d9e1c72a88c6f50e3144d62d8913489d313a42f7544f8dfe5f3299fc703267d4d6609c951092df52b46084803806e200cac943338092011c1994367963625bc4b983b1297224ec46d893d11da1e3417387b10c4a1dcca2396b928b2513ca3f925101b60d9c1b2842f0a46460a9aad3550ad9448e10e87fc924f1af425047c38efe1f0a48ac7752be921de9ac8b1a87130ec417387b10712249c89188770d462452a3fc77328fd5f7e3d99850ad131b8c285844b08865c24a4847d58faa16dcbef46ad87121aa43569688b0f31dcc36a8638b0ef1bbc9a94e578b22395ac3ac5af18f961ce388934cb0e315242f5586f886e2042c36c363066161ae135870505aa0afac34c6a70ad9619e36282c0b0cb16ac95058638cd6441a890c5b122411f5637e85b70fa9618637e85b90fa961762c9985cb0bf09ac160585d8b8605c4b39861b30b7054c0cd56738c3659cc30e585981fa5bfac2bc6ff0cbd61562ce850b0c3911860568461093d614e0a3812e84131e0410458518e224d22c20d8410f7d611e00f9846b09f1b9439d58218dfe6082c26c20d2f49612e0ca8294afab165cbea58498d9a1ef2c23c065023d611612f9172a6071bb498153318c4a4cc49825843809e01340e558418eb215e2891c3b105ce15e42bf85a502b6448c3e848f78ea623da977c4510e324bbc25846ab925e24a492891d70d55151637d8544b07f052c09758218dbe6082c1ec4490a2d60ee8a782bea8ab09aca2a5839a43a5f9c49d86a324a151d63399475289d60de13a838ea247448c1c458358cd6193ac19c787120160c6485851b8a3649f2c17c6f524f95f9e3d787cd12765f9c49c582d8c561a3c740582ba3021262c14d251119e1592c13c0c50e224784c12c6c50585608e05a82c6aeff16642e7977eb0431a1439d581f8e0a1edc371975eb03b03140e9581b8d7e0a6ac0cc6df0c81605e3348920ae9f189cba75815a30e065ab64c5972d91604e3cd87e2b0231b2c357580f8ff2487ac06cc1f18b2137c678580b82f24b0a17ac0cd2b050bce17982f4b013032c0ee56d984d65b62c03c6c508d211acaa98030b00b16649fe58038b9e48f2bffc4652ffd600637087e90f7d5ffe2e6857caffb0ee484657f5a0aa4222104d7ab04111f8e3f197f50fcd5fee362857eaff300fc01e831aafef1dfc2cc91fcafeb1c043fc57f38b9e5c92bf8c6f911fd5fbe499927eafdb05bc1dc911aad1f1bfcb4751fd8f8647f43e3568f8d0a5a3c32057eb818a0af2b55c73305792cce1df96aa95eb2ccc57a83a317dd5f4e12f9320a7675f4c9d957e983024c2abf3d25123761aaa8cec6d1233933a6674891aa61316d4984890aafcb0efcb6f57e38f3a48b28b0c7b70e0a4582bf0c7f7248d07f60fe86d70c755f7e28d91aeafbb19a496292d312412cce1cc839516655f6e38291e4afb3))) (q (ReplayFast.packedGroup 6 0x1b4c3c3877f0ede0ebc1b1933d0fa25ae42c1881b127605bcbc381e311b649c40ce86b90d7e09ecc0b886f01665c6433285130e7963beb6098eb0d3a1b4c103831f0f0e1d6cbf487c90ede1d645d296dd267a162cc76d753178d63aeb6082070f0e1a743bf876f0eb61d4c5e883af06c64d9cb5c893b127232bc43888db237621bc9628665195248b410c832f0e9e5fa41038bd11822322c22998e9986e15b2c73c75b2fd163961d7933cb1c7081c5b756bfad7e4b6ac0bd6c10f0e1a74c0b8c0d190e468c8e093230fa230ec0ad83a92dd9605e3bf8caeae534834b94893aaff7164c0bcc1792ff65e1ab94c8db23325b0434e875b0ea6605cb9492c4b1c3086411b98171951634613788f9229600fc507940e82ff05fc11248e5875e2392b60d8d1074a6384b608abcb1c36344c6fc399179d637636284c5058d636e16482c2b1b3173cbb158d78ea65efab6dc5871929452e2ce914aa38f1fb48e352ad8a164ab2a15c7ed0b9247c2987c171261d46d6058850b2db61674a1591b4a6e303cc0999370b1ab171c26758d38b6e474a65dc5b9197563463bf8cb2a3ab1bd48ea58cf8a464632ba1c667220d58fe333963eadcf1e041df96e72e855a1e2e49762a65f1b4c8c64c3782b64c2a34ec7810d3a327a328c92f11b624c447a87890ede1d6c3a986512e521e8a34ed6870f021a741cc8bc88d3b47743c08b750d3a320c61b8ca3040e5e745e44c378f025a1c1cc97a717911d461e282be8d3b1e34b4387ab0f021dbc3a998cf19461c3c1e287e718ea16942e485d10a46323c61b85870a9246bc8c688cf11a61a7445c88db265e1d42c67c2072e022f22a07c6f1281d5f0621f825d0d315d0e3ad87532e85503ea0797c0b19b0f4c38d58cba50620bac64c555216d52263c486cd0cd65222477c6cd2ee623bc3de56878f021dfc65051758ede1d4c45c88db0a8245d43d2490b8b6a5a1c48558b588aa62d2c63c7592ea563168c084d0ac5b58b448d538d8f0e4e34c1958c38e261fc2a8ac86d2a2963066578cb30ce63282c5fc66b0cce3402c5ec70d099962ee21e841ca6bb16148d1935d0fa2234c3a59864a4871b9492140e981d20b7ac5cc4ab1f3d55562249554b16f0da43ba87a2b16b1bf496d58b388ca5f52bd9c5eb08125ecac58c549222d62be16691e6b15b05c489558ab8ebe4f2e0b893cab0270f0cc0958a98b664852c53c5b5242962963c387ccb147161c98254798f2651e2c50c73d0e821b843f9523b847a48eaa0ac83f10ce5052925c1dd249655a2c4fc443008201340709230a49f032ca59924f2b054bc6962866925e162761e8908c822304fc07a8110b137039416f58998dc61cf439d850b0fe516560b88594b12f116c27c8498a59b1ebc9518523259959b6214966c802b00544268160a3e713e438191f2aedf5dbc38c57ef91a65fbac4ac5230b6646ba934d6d324d24c12c45c1b10581621607988128d3f0e6434f586188a61aba34fc69f040e518a34fd861040e622cc308207196e31fc3bf98850dc21fbc3e38c990b3215249c993ab0c4a1a7ac45c7730d3f32dc65187b30d3e6102c30c399040e32dcc459884b05b167c3fb57db8c5260b2be4c7b92fb55e2e218978aae8f1edcba3515f8f6e457a3a1c5ab0e85513e36f944eaea7164cba957898f226182baec6e32f914d263d99348ad671734bae568d8fd25aca083c1072d1916463f58590926f16640bc91cf0eb65e2449b58938092128a26ac35d09a94b3e3b992ceb12301d428f5885840e6214c3b9462b11f01d434c588d88a6161424045258cd21494962588b840e1fdcc42859f31134ff4a3158878dc61ceaa26d44d258962161039841872e2b02a31c395164916462e08591310a1efcc2087530d7a518ac42c5c10d621adca31875f0af11a7e38282d50d3d620e2238516b1031bbc3e257b58f325ed2c3fc4f9099961560f185c930a95ce603d9738b0eb167c96b585d8b3e1f0ac26d1bb120560e602580470a855eae37397aaafab031489f57898d6e1f1aba0c67328fe51b4b56573980e61462b56c6f709c61c62b1fc6f30e31561604393d2a8ab02c414a536f82664872975c171039949461e28934a43b03cc9b751ff8b9248f28f3c6cf23cd1ab60b897d48c771bdc2719738876309ac1c4c2d50581081e1c4863b0762081c90e94b90d5a25bc72bc6e10fde167c3e2496f990e16d463c46ad8712081c90e86ad2d2a3202356c5ab0d5316bc63843898c76081c90e85a507621e348cf86a929721ab4232896f0b22395cb1d83890fde1dcc64e496f8d5a119431d85990c76081c90e85a507621e348cf86a90f9247f43b783888d5b18ec103921d0b4a0ec43c6919f0dfa52e43568e570fde30ea356c207243a0ec43c6919f0dfa30d42d78c3087135d041c4463b873225bc1cc86ad0b26081c31d921c8d5b0e64356896f840e149c90e46ad8d5a25bc59ec1712ec125be1cc820707621e348cf86fd187d1ab6103921d073218eec3a8c968a4f322c2da8c7c8a4b5134c3c433385aa595a103c3970666081c293859f2c7614943b98ab68a4b149410385270b3e1f1cb1d893b072e0ccc46d8ab723725ab2293c2070a4a4c0c49c8397066646ec3e491fd0b322acc55a8aa725462ac2292c3970666081c3bf839514e913a637087ef0f890d9e64191b9190d0cce10386ef1272) (q (ReplayFast.packedGroup 6 0x4434a008237082a59dc81f41ed84f61a74b60877f196e1b4c47582a10ede23b431b83f330f21eac5108a1d0c4a0bec38d871901b6091423886af03da216c4068c7f0a9b1e2c2a687a086cf1bdc1b3448384f61dfc65b96c119621a74369876f0eb2120c62086f706ce241c402927f0b123234bfd8310890709ec3bf8cb72d8232c4150869d0f021dbc3ac9125191a1624982892f11b61fc488291b90d1e5b9c5bf4385887e106a13fc6e52d4907b6122827f03da07fa150d6c10d3a19cc13d8cb10d3a0a843b796c104f630dc241892b16f21624982892923ae114c2b087ab0eb631fc3c59393266215ac0ad930b070a2f4a495c6691955120e34e96c10cd209ec65584830cca09ecb608759191a5feca39448384f61dfc64687f32d8230dc13d8c990f021d4c37f86650cb64604916869d0eb631fc2aa8549219e18d4819916530160c461cc8bd2854309ec8a58c8d06221b8c34e96c10cd2199413d87810ea632ac37f922d0cb64604150850b0e7a24ac2418c4108b64e1a495c58309321b14a0082a716fe45bc34f8bd289071a7413d8c37260a24a48eb989518fd0a8634e96c104f6199461b82a1062219a465586ff09061b8ca4891f30e72326462084d90b0e16a449585ee89071dfc3f943118d3a5b04339827b19610a8634e96c10ce609ec658869d2d8219a413d8cab2d8209ec61b914b22be47d464683630cca1dfc3f986e303ae1d5c3aa87530dfe48b4c4c873905421b1c1ac84831932161c8508311034147d634e96c10cd209ec655866504f647d28afc69d2d8219cc13d915f196151f683586352051457e8af827b0dfe1d4cbbd8c37143e0e948da8ac0a8e72f4c34f91f5a8022dfa8afc69d2d8219a413d8caaa2971d649874c3784f61dfc65b4b7984f6304c34e877f0ede1d4c5bc86d3078a21acbde85a50b92173c6018bfd1036633c6024b798efe30422a1c5430cca1024bda492b92564c125b5c669122125be8c891e0901719a4a394527978e081c5b943678ce65cda13dc27b06ce149c3bf8c972f3a1f2e1cc8bc684f71f2c13d85b10a4e1d6cbf48b6b186e149a3e5c27b0b62149c3bf8759279630fa293c36704f6149c2d596948a4f0d9c13d86a919010d9e29396c104f61f2434e87810ede1d6c3ac836710160ea43e583ad12de5fa4a3496b32dba160c28096e7260a2f345e586730ca125be1d787cb07521b4c3c38b7909b214044b786730e32242446d83c70f452de638880c50b4a1e1c8f098d50812637410c91f516f2452c334891128fa5f728a5cc850b6a31da5bcd40116f1202e293839910152de65b885b516dd202e1b396c10d3a1d6c40597e92d66136428094591799202e13d9701178a16d45e14367b18e0d9a293c27b0efe149c61f85b918f9149e3bf96c104f61a743ad85272fd25acc5e884d90a020eb4a2c8cae86cf09ec1b385b70b7231c21b3cc330b6a30c213dd6c104f6457c1b383990f0e0e9440587d1075e5c3cb8098ea9017457c1d2876f0d3a09ec1b3880b07321b4c49e88ed22965c0454b480b84f60d9c34e915f2d821dbc40583990f0e1f3449e88ed0da60e945bc86732d760f1c9c64b79979a634455d480b8dea1bf4b878c3a86cf5b048af869d0f0e0d9c37e87cd12722014982827b0eb25c041cc8583315a2de21b3d6c122be1a7436987870ede202cc7285832d82202c103915f2dbe161c40596c104f61f243c0877f0ede1d641d793330fe64d9c2a4893b11b60d9ca348c3086cf21bc3328c3323e60d9ab6fd701178d202eb60915f0d3a1b4c3b7880b30661bd4339893d271a590e47598cc96f32f142c38bc69017457c34e880b260a160c13d87810efe1d643ab87552e022de4a1d94692c8650fc1cf8bcc96f3457cb808b6b87322ec2405d6c104f61e1c3c0876f0eb624bc49488db222a1f4490683a91016160c5bc964316d65b7c61c56438dc6116c06284f930565982405d15f073224a488a920d23ae24bc46d827b0eb61d5c3aa98c131ce4c2c13a815b10162de4b218c3296f32de4b738ca4b18363bc5a946798cf25f9612396d2ae530e645da53238ede1d6cbf2515fad821e1c3bf915f0fa20eb41d7972917a1457e13d98c10dc65b043c387c90d3a1dfc3ad87570eaa1d4c49d893910e246ec99186650cd232a437f922d31320864a008b7d0542081c1d7836322be1b1c5e8832f1916113c3a798e8a64724ec46d893d11ea5b043c3877f0ede21bc3d18b7d06ba5b0434e877f0eb61d4c99158c1ad821a743c0877f0ede1d6c3a998c1195e60cc9c6893d06ba0d8c47a8b7d26470efcc708352a5e7475c9794c378eb24f2a13dd323186e09ec3bf9729a3ba2df2991d6c1186e09ec3c3877f0ede1d6c5be8bd1075a1f4449d88db077e5ca4b6f8ca8986f5b043ac8c370732639c9918ba5265263b2c77d6c10f0e1dbc3ad83bf2e525b7c5e558eb8f0e60cc90687cd0fa22f2c37e83a9152a2d445dd9817846e61aa991c27b186e639cb6083990f0e1d64497892911b6445490687cd0fa22f2c1d493cb0dfa1e1c3b7875b2dbe2d4261bc27b0d3a1d6cc0b98eb31de2d8461b9322b1df4774c0b58ebb02e09ec8ee8b70b02f1a74b6083990da61dbc5e28ba50f0e162493b933d2f0f0eb45e1427bad821e1c3e4869d0ede0c7c10398eb0da663bc13d8ba5178a5b742c4933c84f763bcb6098eb0d3a) (ReplayFast.packedGroup 6 0x319a128c629194632d465894d50fe20c74681825106ba18ac3658773167e32ac379878928dd5f76359875703261f1abeac07100d21d743b387690ec61d5c0c88187252d5ef60c9849884a318a4315868f04a15eee6f08e27060235e2bcac75d0ece1da43b18757035a069c94b57918c5218ac03b80750d250e16315862d07090946658825129ab5f6c681c62b29a92cfe1668ac084a332c459f82511a061fdc2cf86b31962094459f8d032edf1d5c3e356a5a27a482aab6c62b1d025356a6a8cfb8c5218ac67d4d038c5218ac3f88e811bc255b4723863519f733ec681556da9d6110403b807d1cc60b7c38b8e10974331fc62085b319192cfe18e87f104a22cfc71396c1035a0f1c71b4b3f8eba1b0c3b486b306aa4f34153829684a30c7c3ae87690ec618a4315862f0eae0944109917d042a01f418e92990fe23a047138df71caa2cfc1b4864d1741094601f956d0ed218a43178757062e094412c937d04220c74b5280fb2eda4a540c187f12d815a963ae86c30ed21acc315862f2d495db63ae8769055a0aa41a9576181f64a52128c7690eae0c5c36186290d6618bc12882112eab0a6c0c7973684a31da43ae825106a60d5c0d69737aaf236d41e98db2adcf096410856df8d761b0c1df94df03560b0a59dcdc5167636cab60ce2707aa371ab55d82d0f8d5a96abe93ccad2b0da4656567d9bb618d472056638d8218a4359862d0882590e24f8404aae7002cb3e4b4b820655ca5a2c44914392cfe5a58b3f0cd22d12919c447246558a636691beac2f406c87a85e12205564680d90ff0bd243d2a48c6b12cc552262f385e521e15206222962891e724944799106a60f148c98350e58db21dc4335948124fd3ca68798f2909564392a3bcf23095e4372a39c771291149463f69250a7ef43e487584ab1e5d4e4e86c904d0c9a1a5c87b53878e1a116c26b52038e06014c026845b240547ae37e98a4a20b1c1c3cc977a97ef0194034855a967b1c0c35b84b90e71298e8f091052fa929263b886cd0dea1e1c52483c7079251ba524c7710d9a1bd43c394b92d6e590c49e4a2f8e1608dc32e934893c727944f18030892b2cf424a85a5145e0ee45314a2f967a06042d28bf7294a528c51785a503025294a5185af23d629225fbc3b9167b12545fb8b3d17da16bc5ed4b3d8b2612545fb8b3d26e72eec2dc8bda892b0f1424a535f8b265d8224ac5a5179a120e0c084950ec21dac2414a6397ee299453194a29f5314d429d8fa8a663020cbb6532388f612b4b2f526580a6585a916c5d5094a16b426e851521dd47d61d590b2a3e30864c1151b988aa240c932877ea32f1fdcc4046dd8df2099c36e88fea3270dd484651758dde09bc9b987c6a2df1154c4a926b096d15162918544a2bf116c9fb514b8f9e46c4490510588761072867c665220d1dfe3ca877ea06705e43db86c108d65e4262bc7b72f2a16022a6c5290a561adc2a64c378c4a60425bcc5d12479288605684a0943b18ac314869492570b248f3465d8cc619741f4841885ef0974108427985ee09e41c9480b82f20c6c18b825b26411f8e0bc91fc8f2f44548eb85230b6a61a493e477f8df6465a38ac08d00611abe38987f68d3b1ccc99d467982f200fc01e83188c6f311462b456b82f201bc01f803d00da1e5a2a6c46b08be08222a1c6eb2b2111c63f691f086471e2c3d287a10646150a1f9c5a70b5a3152150c45b30fd07b6024923a82f305e4b60869d0efe1dbc3a982a10da60fcc2a686370b0e4c1449788db03da4c7c1e187e30b4a11c4618918d0e964c8c2b544718efe05e41f9875303da0f0c3f185a505421a74b6086370a9a161c982892f0f161524291917483db0a8434e96c10c6e15342c39305125e236c0f6876f08e22d4c9a086518a922f0a31bc3f3054207b43e5456b98ee19a437d86508a9b07b40bc875308e263645e24483a8ee1f9a238c39905410fce0bc87532d0d0a863a981792d0e1d4c150976302f10a860bc85d10efe5b0434e8625192e31f42a481ed17a21dbc15093b527562df40bc875b187e0f0c13d8ca9243e1fe49af9401046e0714b5542a18b9e05e213dc78b081a1bec40541edaf4e05e613d81ed18261a743bf8cb705421d641f9817908e224c20bcca23143e4c142c1839917a605e4a078c8d0b0e3262238c8ed2f765b4a1f9c27b15821dfc13d83a5196d07b60f6891d100a0fca0f6d6c105421dbc13d8c7f08e207b434e886f07e62dfc49888ed11ea61e40fc96d72d820a843b7878b0f460d7413d8a23143e1d6c3a99323077e32ac1aa8353220e04b4095822b1882472c92c975487e709ec3bf8cb70ede1d6c93f83a50b120e6456083f3191911c613d877f196e0a84b60876f19324a3449788db18fe10563c5919287e7602c5e941ed8d3a09ec3bf8cb70da60a84b60876f196207b464c928d0b16139c49888ed113e23acc3c87212ede07e41f941ed84f61dfc65b8cb10d3a1b4c15084830b064c14498889f11d607b4275872101a65dba0f6c69d2d8209ec3bf8cb71962120c2c19305126223b415086d311d661e40fc889f03da1c84bb783f38592026c1428295158107b634e827b0efe32dc36982a10ede5b0465884830b064c1449888ed0c6e0fcc510892f11b623ac1b38c4103da1bcc6558c7f0f161e8c33c8a1d0a9a200440b87810e2a1fc48dc8b7f044a))))) (q (q (q (ReplayFast.packedGroup 6 0xf4c6ff98f3059636e440b98f7043d0b2e42c82cb10e64f32c7bc329064a361c0d68e28a79b63cc6dc98f51ba6015c12082fd078e0db47148329035a361a1a9c2ad078e38a2165d8f51ba608641b48363270a4f349c08d87059637fc1a98db931e70f3c06595711c510d4e1ae875d0ed206ac6a480cf1c7a63cc0d68352b1eb63d41e98dfeb1eb18a4317937d1a4a0f541e380c91b7238a40d88d48a79b0d7410c8121279a0d8c1b48dd3270a4e0413e82cb1bfe0f546dc98f31c7a035469297bd019e3522bdec6c10d665ef49de58f38c5218acb3c8e450cd219cc723873717351a4e13087330d2563c609d8114b1df4dec57e8e1731db0f646ff55d5810618ac31695af2baa38f425284af29fa38eac70c04f25295e461449380aec3032c06b8d42aeab1b0c3599754ad4b00f4b524adb8dea1be456d56fb84ae2d12ab6c6690cce32b2ab2c6bb0d865bdaa71c0bf235948d61968d84995738941928df4969b359c1ec8d6493071ccc4c14afd8c5618bc129823894d760440288a6a954b538c6da4a6b8d761b0c1dc92353021261601e862f0c5a024c07e803093075e44b7d4967832a4a52128c7690c5218bc3ab8679062a0c5c9be9760815302a4314825112ce007c0328f55130a047ca9b496784a229ac18e896713062a041cb981115f9259e1d0839512ce60445524a6b995629ac5a6839530222fea655c3a319552b866c08d930c9a3622128c2510c561d5c0548769062a453c35d86c30c5218bc570806900ce013410882c1063a0b548e28a650fe255b2570c7690d8663848e783110ed21b0cc7091cf04a218ac3ab80a9062a453c35d8ae117f60c74a359737058206c415f4ae1b1c202a43b48757062e0c54359839715c20c743e3946b03225cda570c0a90ed219e43ab944b235a1b043618ae101565592a71d4e31b61638605487690cf21d5c18b80fd314b05b48d6588b8c5218b4b9f8404b047608c72456abad5636ea054c0a904a25074a75539da73a10dc21a8e58a73b4e7473754e78c5218b4a7358239cbe19346f657a38c5218b42cb8404ad5736c43268dc4ac6711bc202555380d253aa1c4c3891d01535e36987772c664c129c2cdd32b2637a29bdc62b0c5e195a67dce3b0c6a3752655c983074a0e6465540a9b04602a21c4cdf70c9a3952054c25107124e140544389b1da1aec361825f04aa383c1eb83c91b8a622c71a40a999f6535c054862b04a218bc11c83890d861accaa98cb730220c421c4c6bb0d8601341c451678d661b0caa986bb00fe0b74b2b98a5052d02a6a6b98ed04a24dec0a88373007a18bc3148211015201fc8b38a6c815300f4031981102365e8c05498e0a6f763b4317862904224deaa6bc2510ed218a43178757063a08449cd4b7f97a62dfc34f8cb499f718bc3148cfb04b6084418e98ed29ae1fc47404cfb99f61acc3ab96ab0fe233ea9bdc7690eae0c6c9bd8b24b1cb097c8f458cd9d02391c31a8de099ff54046e24cfbb1da18a47408e471bc218d467d8cfea2cf1b0c35983a5073263344db98e522ce0a72c66c6c30ed21acc8e781893199604636187693021548e314862b0892548ac76c62b04a2098c31493850d2963aec768ac0aedf1accbb7425184a263ac8ee98ed872e2f4ac75c31d158163a622596e6b1cf1aec359873b0e7e531ea6397e984c62d12b73c261143951ae314862f2dcd5136692847b1c794d1e1418db299473a0c9a34251996e5fa4a35982304a2513465158cf87460e6457e544d8c5218aca2682632a0e1a540349166a89b1d7435d87670ed21acc3ab944d00ce097ca61873d0e761fcc28085ff18ae2e8473e544d82a21b0c3b4837d0732459c4db8189239d459e01d86c30ed2530c8e798e50156046c8d64ca399465fa401d982304a21aec3b486290d6618bc3ab83a307320e94655831b26fa1cec39e8e0f0fe6185c1eb8dc499571aec36087690d662bf44c291671501328ea35982306ba1da4314862b0eae541c18d81f9194632aca268cb4afd318bc314946b23ba5fa41b798cf042209fc12858cfa3ba6354c6798e587320e9455258e19a62377c1448ae107322a92c6ec6290c5a53ac202859d2cc5635636186b305395fa6a3586c30d66532c14e97e8ada7306c679544da89a5b4ac68cd171b660a146d757a38c5e18b403597a2b19b0a744b489672c795b7e14d8210a8d751acb9b946b30465b7c128575581560a72b6fd6df1b8a1ccc6e356df87aa38943998e26a8d70944b6f98cd05aa0a9cbaa86c30ed21d5c18a946b2fd34ddc57097e91699633e570839717f563363ae876906a606b41ab58c19c16376c1428d2cb15b091c1258dccafd30e6c5fd5755b0460944baa954d29e21aec35998acaeab0944314862f2fd21da43ab831730461b0c31486b30c5e6304baa82f6b18338941e98e0eb15b1cec3f994d31b8a1aec359873b0c2e1cf2c52c03f0d861acc14d820b01ce01fac4cc48d080148de314862f007e096491b8210b0ff372c31a8de8b0f3162c6095869888253aac15c75d0ed21d8c315875708764a62c11c629194618ac655866919696046b1e91ceaff71d743b48355054e4f32a80d5011b5d5fa612c82d504215a960c78183252953562c28ce4984313248bf4c1b9836161c6104c1b99b2162c60d4a218d821acc5104d038c5e18b4b524c678602376259fc6f30dee) (q (ReplayFast.packedGroup 6 0x260e0659582859735a46d180f5044a385c09e9153022a20bc42386bb0d8218ac3169245059637a457e97fb13065db46a481af2e42021c0b18e4314c63112922cdff044a0f4c70b523b810a034c04f5153844a0bfc70b4d69844a385c17f8225021e1da43ab8d691a4a454c6e9831919960a2453a51539ad2089408786c30c521acc317867722a60a6c10a5153844a1da40878757062d35a66b481851b7135a61128d6891f724743d0422591f608946dc83d71bfd0e1641893f486db020c04f422591f637fc1c2836d044a3a0c36087670d661d5c0c281871a4a128472087c7050e034c04f80831a9206fc2bc881b1307185c72348fb870a089441886290c5e23ec692803b011a4df46e98303030a36e409d811501e203cc8d6804f1b0d23ee1b682251d0648ec4c18d49010623ec04f4983a476260c1c2822510624a648a98db90276045407981b71b0d454e3b4875702aa454c902523b870a03440648db9034a352247dc27d24750e1647d92451b7208947418da3070a349407a836d10621aec360811500ae04fc09995dd1c7e361cad1846f088e52ec9ba80c509ad23ee1128e831b460e1469288fb265a37fa47dc0d311f6553a996d2451b720bec0aa9204a48b368c1c28d2506da0894741955104fa23ec6ff923b84be03b416f87371c8d0e166d1932d070a37fc92280f5044a20c491d524582aa0db4073803b044a216c09f81331c7e361c2239163248a37a412d8dd30506557a1c2c36d007603d4112883104be0e1408a813f026638fc6c3844724890e16317862926fa0e12996cda301ea08944188db9027648ee08a898385f6532c1c2c3031ba50db61c28dff06da0f5c6dc436d870a37fc112885b06da37a443988311d061b0435989831a4a06146d197dd0326390424c920b2cba63d440d4983813623ecaa780a71b4651340c38e4091f718a4317827d050a4f0c6e94385844a216c1b68de910e63a0c1c28d4911f63494041809f04fa51ac91d8dd291f718bc314937d1ba60e1412f836d1bd2089442d8831021e1aec36187690eae0c6c181955f04fa260c0468da301ea04540998d8711f60b1a4c1c6c10d665c6424c818d0326368c6dc80f531e113261818114870b0db46f4822510b621cc94c8385099236e409d8dd3047a0ab47148983063e0cb46c3814b2e094a66026825f044a3a0c314862f007e532c108937d05f609f469293f32a9e04cc6d18b4b1b0d1326112885b06da37a46e984c91a4a48ee144955e89931324bde48739c7a18a431780db019e035406c8dff1a9234946dc937d2f7a374c264c27d2abd0db61c28e3d06da036c0678dff055235221c2c42310e50db61c2937b0682361c099836d063e00d48fc88412ad10e16314862f09922104415923b1bfe0aa46a495e90176349425284ab26fa38ec6e983850492391291dd37b06760f247144225907a0894264d23b26f5089601a8de9009208942648d87026654e4996880d253255c471e52998992361c0799299107a111c21d96011c7d55c606d80d91bfe5f4c6dc52998992361c41e80f30eba1da43b1862b0eae55c471f92992c03567c71d55718992361c41e8159122e4af472195458bf2155a996c62b0c5a108c43997e91c8a10ac8b3c41d1c7521ce314862b22cd132643984c91bfd4a6e06495e890e721cc71486bb0d860b240e182c0a2cf56dcaa1487387521aec36182bf0993052cb8282259bd2012443280350eba1aec31486b30c5e0c7c439804f067a052c26487e71c8e4a6c72298f9048608943268e3b043e07ac6e9803f2996096c108831d0fe21fcc8b39259087a38f439e8e3f26fa04fc69280d510194b1e06c81dca5371aec72386c30c5218acaae82be89930c7c43286290c56132402e813b027e36e471f929b1c765804722844b2b6d132619e8e29063e219401a86290c5e54e49638e4531f21a4c10f81eb1ba600fca65825b04224c042648d49019a0324aa244c9809e18ac3168b4b1b460e0c5e5864d1c76132421052c7a58e052c027831f0092219499682630c5218bc01f807f168a108c71e880d01aa036caa2cd2526fa37faa9cc23f048637fcc798e44a58f052c02786290c5601dca9c823d047e090c6e98dff1c8a48dc9635539818e01dc02486290c562034c7c95b71c894cb6b0e8dd290e70c7c41e8872a57b18ac31685390a7a38fcc5d8e3aa4770d0418f8873aad2361a349c049048620321b6c049008e37a41a08d8685970db41658141026e36e46c3804f01f606acb5242cb859621cc3498241009218a4317898328d64df413e8d25006620344008e83102e087c006809e930701246e9954503d64af2439c69306da00f412080490d821b0c314862f06520c946c38e29009e03ec8d698f7038606e404c8db91a92368c9be814110e6560caa2932c8d271a4c7234873819655c21b6c8731b720d7433b836d1ad6374c18081eb027a54e4120804905960d8c72386931002018491d8817116609f411089831c8a193471d9375087610f471e8e3f0bd2154a349c6290c56108cc7c86931c8963e6211842b270b4dd471d487386ba19dcc7b836c8cef1da43ab83172a990db66b5813d2a72090410c80491ba607ac180821f10ca205c42d8873270a0db416598f3100219dc72258f59c7e185472358f38c5218acaae8e46a79b108cb73954285970904c7a8dd303d6) (ReplayFast.packedGroup 6 0x15fc6218d250b0e30ca692c5830d82102435d80b509b21344bb78c3e98a318a43168404988718a43169633084e033c27688ab104a56b25ffcd2b1a5234bc2ee8c4e930b18a48c049678652263a47fc6290c5a1104c4c45bd9886313a23cce5d0956393a239ce631cfe177473842259b22089429a85391b110896725853d1b19059e02781030e29046625684af1c91001e0038d6b0232368c0b381831b71059e0b38e430232368c4b38d49000e35ac06581891a4a089404195d503ff4f5c04f4167800e35ac08c8da30312361a08cc11903fe261408c81ff02ce3914720932d12ce352472185630ece1b040ad857f010e1aec359862b1c7a126426995af095a16f44138bff18a21be442481d108f211cc0b283a9070e23fa6c3cd2512ce352408c8e451c8207fc2fc952d1c7a513471d84ab2cbd259e0ff811912ce390c4c2c5fb1c8d259e4b38e3d130a036470b49859bfe361c95e804d000e35ac4c28da303fe1754aed8e17a65a36e26ffc9671c7a01340038d6b0232391472081ff0baa00f407d81c5235a390c040808b1a4a513406a80a110462264adf952d1c75259e08c81ff02cf18447234119800e35ac01e862f0c5a4cb46dc938502ce361c94c80d7019637fc6a4804d011600c41ea81190236481470b4167800e35ac9c281ff02ce00f402780fb235a022c6a49339265a36e406593751b4607fc2ea8e3f028607744278825274a059c72184af12cd4e169ba932d1b72001c6b5803d1a4a034494c8d8701f663840038d6b265a36e469280d12532361c07d803d009a538a94cd3751b46059c9968db91c7e07fc2ea92992bb54dd671f932d1b72050c0ff85d5000e35ac6b481891a92349406582250106542299cc5ff1c8d059e71f932d1b72050c7228e4103fe17540038d6b1c7a036499c8da31ad206246a48d25289a059cb0f5339a65a36e471e80d903fe391430c8e3f02861754315862d03ba213c41285c7084238ecad68d49038a361c29d95daa65b078c0ff52998a76259a722c1ff000e35ac0c88db91c8a050c71f86071c8d39160038d6b032236e40ca8d250316368c11295511d06214406881ff0baa0772714c0d12bb537a607c81249ba7019c0348a1c859f1b043598757059d2e069db8ca89033454c64a42cf831e0b3a0ffc1ff103206bc0e38db9079638a240cc0071ad618ac317862d1b0e39146d18dd300f601e40a8814f02a6107470b94df1b7238fc71d8239103214ec6f48e41065217945c04e4583fe001c6b5803d01fa05b40e095652359374e94c80071ad61b0435987571ba606440c782cf1c81374e0ad929903fe1b0436187690d661d5c6dc88191c82473c3e38e451ba657c28a1c04d2671374e40c8e4103fe001c6b5862b2cde38ec8a195db0a76374a8a1c0071ad617946e94e45800e35ac01e862b01b2035c0658e3d1bfe3524b37804d039238ec8a18e29055239141c18de90c9a2f2a6e9c3531c7d206609a80f9000e35ac0ca8d25010a0894aa8881d103220fc42e88470246058418f839507aa63bc70b8de92a6a4e046e95299800e35ac2b081711b46482c07c8191032a36e469280d1044a4f3a8b3cbcb17ba10345de51538c5218ac6764be381f646b2439c7310d1d07fe0ff86b30eae1f1c36086b303fe21cc2508e410ece15e440d48739c8607fc72088731b46158c36087670af2001c6b586c30ed21acc3ab818f1b72473c3e385db17c60e6466b4873800e35ac43981891a4921ce360876703fe15e472086b30eae026c167c4a10f8e206a165c5db296507fe0ff80071ad60d4c1658e43000e35ac71f85df059d0b2e0038d6b10e638fc0c58191032a368c6dc8d2502860b2a6b4c04d1309259ec158e3a90e707fc0038d6b06a7054cab141ff9c8638f41a988731b7203640ff8da312ce361c95e95da92cf21cc6dc896707ae0f2c94c8dfe92cf001c6b580fb007a013c0ff896690e7001c0c88d6a86a738f472180071ad61784167c1911b710b2ea85822584fa0a241438dd328d637fa0ffc007031635aa003c007044a385c087824b048e37fc33b8dd2800f0b2c71e82251c2e04f40038d8701e6454c08a883503fe217c06d88731bfe37a4bfd8afc83ff011c71e82251c2e04f401a862b0c5a20d48fc8423084e459a003c2cb1c7a089470b813d006a013c6b4932d106a0d4c0038d49008a203442d82cf1ba60c04ace81151b4603c400881ff0e2a0a2469247158c5e18b401d8714859f0b2c71e83531ad208940038d49021e1da43ab8317044a043c33b8dff008a385c09e80350c5218bca7882151c8a09f41674007a65a20d402782251c2e04f40038dd3007e2d2c6d180f505fe0452003d32d106a4dd46ff82cb1c7a0d4c6b4804f044a385c09e80350602567408a8da3000e00445a5880d0076216c692828503fd4dd61128e17021e19dc6e9959d036e368a1a9c2251c2e036c0678dff06a63522996c2cb1c7a217c99680db019e21cc6ff8d49055237a2996c2cb1c7a35a41128e17027a00d435d86b323f2012c02480451c7637a46a4932d087a10fc71f8e4505521e7c6ff873d0e2e32b2996c035059638f46b482251c2e04f48fc804b270935a6211842727090b2e1128e17059636e4c7682cb1b72089470b932d1ad23522996c3cf25330ab47144d69859636e46b48da301ea089470b813d22a60454922c82f104a))) (q (ReplayFast.packedGroup 6 0x134020862f0c5a1fec05f80308233024c2398119000e1d7435d86c10d861da42a994e70c1e35340c3819308f253ac4c28d3b239e5f546a584d1035a06bc6a38d530fce0e0c6228b3a8aa7154c58686292302554c0208aad1a76352c6a88c5100821aec36087670d861da48e7819f11fe02b46a684d1235a04340d681af1a8e354c1c18563167712a45da4b0d8d821d9cb174553b0d22c32051c0f926b1024e08c80070c5218b469e95ef30d237146328daf049200dc02680410c5618bc6de843501264c646df85531b662cec69280db01462174b348d7d01f646b404598d118420954aab4c219b624e0417d91868147036c6b48d99103a22bc0518c211b81028e314862d2a76101468b846f010a028a610d3191b7e18a431685e32c6613ca2a9c093263236fc6de8dc5009a0104314862b0c5e18b41548db10aa6035468b953b0116370401885e301f635f46608db52ff61e7c1948c95173a186461096aa9983024c026862d0c5e01046de855301aa345c045803101f635f498c8dbf0c5254ec6e085e3055203846b486c30ed218ac12f9173087236ecb55853b198218642e481c9015236dc1c98d6b875a2f2a2a9cc651b5e0aa46d88093263236fc6b48dc51b7a10d41248037009a0104317862d0aa6345c045803101e203ec6be81391ad5154e6d880491b3237146de84351b5e092401b86290c5a02142a9880d1d062316b0484048aa736640428db1263236fc09c8d7d18a211bc8c382fb027b0a2405240939b8a36f421a8d5f0aa6345c06a88c5012604f409f8db5313e36fa049cc651b5e0aa46d880491b8a092401b80410c5218b44068e8301263664b1995dc81270aa46d8804d0c5e18b40498b4b006235f40788d6bb1262abe1968961855a36da462cdbd0aa6345c06a8d5f1b8a10d46328daf049200dc02680410d761b0c3598b3b0e7a634414c8961118a2d2c6be81330c5218b4b198cbe918b258468b8d5f1b32553c40e88c51021154e6af8553118b04fc6b54553809a18b43178041011600c40788d5f1b7a37146328daf0c52154c06d8db3055236c40f582ad0992231408a882f102e50d455748c585f65e64a6444c99b6e36bc1548db101e2357c6be832d285e20bc26445538c5a18a42028dc518ca36bc12480371b7a10d46dc91f9118a2044457846f09264c646e084350c5218ac6df85e309e621b42a94db98c52012c5574d6ba63236fa692cdb51b8a1e7c6924c659b8a31946da824f30d236f421a86290c5e18b498c8dbf028a1e7c692937d28d6345c13e8405230203542378dbb009632fa692c6bb0d662cec39e8cac98cb3714c348dbd0c5218bc316825b299654d410882fb1abe4c646df813f18c654ec01a827d086a1b0c3598d17053603549f98693055236c2631c6c125f63142239c11908e6371a627c62f0c5a01340458c4e88e7001c98c8472989f00c43b387690356069408647fb809a1d9c3b48aad03560432239c0072fb21fec6ab81b308e52d0e3158b43167111ce0f186b30d761ce4740847310311feec3480068e2b1aec31486b30c561a3cb73873e88f35e8c9054119800e1c543fd800729d6110431584a522fe046423c862d0c5201a420280b5000e2c34020875d0ece1da43b18757155a06bc94b810d015a46b25ffce5f09563942588c4a50b62313a3fdc62b094a45fc6dd84ab1ad51c5600386290e2a1fec557d1811b751fee00398690ff52ab60b598a48ff7001c314862d2bde2c2c05a86bb0d821b0c3b486290c5626142688e5116223144237818501625f746d291cf155a1fec6328bcb073e2aba556cc63155a0e7c5dc47fb886a033c33387fb09dd2c464c28c510d821aec05a84d117fd2c2e31491811c911c5600387151ad661a45858b0d831e06446924b0bafb261a472f842b08121aec05a86c31ade36e45858b0d058e2bf418f834127ca362a586c0b50d761b0c1614b0b9c5a1b0420486bb016a134470d8b0b079a3812585ce1b1ade397c3b486290c561d5c33b8dd706320c045868b0b0cd22c426dccd6f0d821aec05a84d11b720a9cc11862b187136e672f8045016a3814667824d1b4606b46c54da3826662126c8c5630a7a4f4a6a4c6290c5635226c3c4292cb135aec348dbc9a931cd48e24b1386824dea38ac0070e2a2c4c6e080cf0c5218b4202846f09264f4468b4b138e2a2c4c0034c439cd214ec6c74b138d82102435d80b509b21344314862d162610145ffc0b51a4a5e8c98c859d29d65f54237875d0d7606b40d787e72cbe2ffc0544b138d821b0c3b486290c5e1d5c0c281932fba063c8e78d7318a24bec9e286290c5e08545898dda8e2b1b0420484d9084e033c02280070d66160c62187151a4a06140c78d5d18a2118497d844529d52c4e1818af195e22c4c1cf8a72888b0104314862f0c5a01a403e8445088600c41088dad1b5203c46cd813f0492204a692c6c10c521acc31696428e2b366438a8583019e136436086290d6618b424f8d170802020c23d80a10886208c6df88990bc613b238ac5830d821aec05a84d909a2010435987570f8e34944f4816b0e2934960b38d7d0312357c36086bb016a136426880cf0c5e18b46a4913d1a4a16242c393f52f3613b26a4c6c10d7602d426886290c5601a4033805113c21a54b554d2593b658f4b944c438b061b0420486bb016a1364268876702b6) (q (ReplayFast.packedGroup 6 0x314600386292302024c00381fd29ce397c06c953302864e74728804b188634c401996069887001c0fe89858c5218b4a9d4251800e07f4314862d04a22614621953b1a61310e00381fd04a2261404994e70c5218b420284931a5634a4690879f0bd2167464a42518eba1b0c3b486290d6618ac317823b188609341278249048637ec6e78de50426084433b805105520944abe4c43847618a4315862f1c4a092c12082471c1e37d46ef805104720aa410986772ff609460c58250930b31440498d47000e07f4a73939d130a39bc72f8e250126034401980070c5218b4a758405230201dc03e846f1ca2012c6c38cbf115e534c13e84f30e260b7a4c2c00703fa539c6218e1b18a2024c06880331a8e4e744c28e190096500c45786290c5a53ac202807700fa11bc65f84f304fa0b3438982df1bf5310e628809301a200cc6a3800703fa18a43168c6318ca35c4202918108de392ca01881d1885319e6b7818b1b4d31963cf8c95000e18a4316859d0809318e62880930136351c00381fd29ce4e744c28c630f3e637464a4c6398ca392a628c0931a8e001c0fe94e7273a18a4a998c512a52318c70f8c652302392a632c24f0126034401980070096500c40e8033101a20c4314862f0c5a53ac202807d08de028465f800b04fa04541088c6698c7024c00381fd29ce54cc62895291cda03440198d47273a17a470d824f118a2c2c724804b101a20c49fa81bb1b152c2e4c28006918b024c00381fd29ce0344ab78b0b010a00cc314862d280620744624c51812603440198d47000e07f4a7386290c5a10148c0846f031655bc04280a1103a3144a018e4b0bd23922628cb3b049e5522621c0a12c3e02146a78d691b512f8e315862f2a6a49e46ea82390a760d046bf4b439a3254d46904b3b849e092470d95351bad2aee314862b0ce619ac5284ab9809e2f8a0fec0070c5218b4af7800730d207f2504c0d701a23472230c143026a36320fec093000e53cc9ce8e171bfe07f46108ab908c2353c69f8db9028600dc12480611132353470b8c630c5218b4a7580770872101423784f309da1c4c16f8a0888c3024c00380410c521acc317862d1576050caad81351b1a03ec027803108c2101255dcab90126001c70b8dff03fa30849ce94f300822d0c55d9279049201445568d9a9577001c70b8dff1576011404994f32c0d2aee01b8b3b18ca06246cd4ab9812607f4610800729e63554737814303ba213c41294eb017610e45ff4a098e2e350c2558e0293fb012c0248dea8daf114c1d686dc83fb1b5c04994f303fa3252436cc431c9907f604981d70c3207f4222c5c9015107f636b81fd0c56329a0fec9fd088a07f23fdc7690eae5a5c9bb4445800e013470b8dff00821da431486b30c5a1d5cc0893770636101408d8461235907f604981d70c3216942228007241a24f44fe88ed1c2e0134a75807b10da1b5c0208dff0ed21acc317862d0eae1fec500846100625a5c56f96b503fa2d22500cc51000d27f663180068ff7001c70b94eb00f621b43148d008daf024c2228007130a1feca75807b1c2e37fca7986c10c5218b420292fb0dad21b6c45837c8daf0d7471d862d000e18a420280930d761acc31587570dae28245028ab9193627f44368ca50e7a518465482ad06fa4dac1cc8bca93fb4e747378e5f1bbe050c06c943303f6204236bc62d000e18a4202835d273a024c31586d7140227f455b8abb193a21b47378e5f02860364a1988c31022153c93c8b1308e52aee314875728c20e9465046d78ee64bc436b86d30d962afc3f78aba9c7718a431583051922323c3b992f08ff753cc0eb86bb0d66188464a873922a63a02222c0071c2e37fc3fd84449c2f01f4a754dff8d8218a4317862d04224bec2024445812630846a3939d29e6001c2228d551a8a34fc12780372c0e36e602589851a95111604984451a8f050c578c1411c3d1116222809318424e74a7980070d8218a4359862d16862bc40c4964298cb00dc0198d18968734940494af1808a36b46d08d9b049e00dcb034445812630849ce94f3000e1b0431486b30c5e3144aad92fb08c253ac8c0806900fa084463280451a4a54dc57884451ab92bc659d87690eae0c64359800718a2118402091ad01e21b0497d8093184258f43e38b43296a2bc2692d76b2b0531963b48757063235546a78d451a6e589469f4c2181b2546a5a1c80d24f255dc153957895e31b0435d84d11a6e35b46b784ab15e12cee01a80371ac11fee049800700821b04314862f009a2614a75807d0ff6314497d821116762d2c5a181d729e618a43158c65184233066488669191d319664a8c21838a18625a1d39d1cde38946d68e511cbe35dc6ef94db0096036401a824702212cee026800700821acc6288461235a03c43b487570c5e18a4a75807d0d824bec1088319130a4e7404994f32a6e2cec23c8e6f1aee11ccacb4b3b81261aec359873d16730ab4abb47fb800e261404994f303ae1aec36086290d6618b46b4840525f61fec8c385532aee0ab439e81c90c3220622a9cdad1cbe364cb9d84739cde55fc72841199bca48d470a4093800e024c08c847329d6154c0c79662961b185c47fc7370ff11fee3b486290c5e1d5c18a94eb00fa08422a9c04129d6313cb3144738126001c08c819108e511e63158b39168655b43398b4088e7) (ReplayFast.packedGroup 6 0x56a432688911796216cac9839b2ccd314606580191a9e001c4398a091aaa18bc314937d1a7e18d43b487571a8a206426a85e51a6e06546a84919894a032c6a5800710e628246aa863503ae18a43158d39123201a42238d4f0a76331c3268d41054e2ab40e54919819634e400383df10e628246aa863500b624646a7853b081e2f8e448886307f124660658d39000e18d44398059018e18a431588c51a8256a4326889714a221a491893d91a8923160288afd24625fea432c05700b623123fec4bd1885006600c804d0076022c0b591ac822b001c1f78cfb0c9a61fa00cc04d0076022c8d6887305522824317862926fa01543ae87690c56006406282ad12322f8c62187fd038a0454bb18dcb1baa3744054864d1ad51ff607880070d821d9c3b4862b1af604346bf8d811b122b840ca81eb07be50d45e5857f0ffa2192621c62b0c5a53f208ac00717c618d404580c510e600ec154875d0ece1da4314862b0eae2ae40e28c572ec660ac05481151aea358c6218d6c822b022c3ae97630152001c31a804d007646b407882a906060452621cc470c9a336a08ac05700b218a408a882f106a211c42f9593040636746f9800d188e058a5f1c87301160ab400c804d007646b407882a9141218bc314937d00ae01646c98df51bbe38d455c8d771d021cdc5f18115105e20d440b885f2c3a4e04655827d31c92f8e6bb862f0c524df49bc4b0b90d250d23fec007007218a431581eb0c6a1ff40af8cda941311246a448c5918a0492500c3df081d0066439808b009a00ec8d687670ed2048408682ad140203c443982a9009a015c06381233056006419683291c563854acf825f02a248cc718401981e2379c6f583272b3e37946f7825f0031280643982ad009a0aa4317862926fa01644218869140228241e58de6941318bc314937d00760164063832d0652374470a81eb04be548c0a8822100fe38d421d864d1c55280643483cb1ba258746f34985a576048a462c841112a103a439c0d70ece1da4bb08a09009a022c01d91ad10e604844628e0b031a065408648c581ae5d8450488730b060484026803b011646b436087670ed21acc3ab83cb1bfa06f40e48d9f021a15fc706856302361f1c58b83a3191521ce6c183cb038637f2336c23b049a092450045538c5218ac43942138c5218bc11d82450426376a202ce83106255cc05043418e6214720fec0f528a1024e21391f880bb10ac8fc4007800e4c6400397d9000e07f4a73809303ae18a4317840504760174737866d049a0844704831d26fa231413f85d50ff253a202ec00703fa18a4316953b00b90946314862f2a5e4df493c405d880a0d04121855304a2001c0fe94e7012626146f685e900b926160498553080a0d041248251047609345008059000e07f4a7381d70c5218bc58989850baa53a42f48dd704220c7413f87f894031b0c31486b30c5e5b7c6e64985a6f60c7c00382a9118a358468c8d7f1a7e57a48969568918b18a4317821104fe637440c405d80ba016411d86290c5e358c68d92792996084417d827d13090d062a9840500ba016411d8251000e07f4a7380930c5218bca998d770682532c10882fb04fa23146988985a7e65832462c5531aee024c0fe8251080a001ca739533068218a4317937d07ae383a1a0c05d00b2024c93c937b063e0d049258d928aa71014128800703fa539c04986292a6a460493c818b26f60d0433688c52a66154a462d53524f24dec1a080590476092459d8be31afe366c2f495da8cdb39bc1248dd8880b094400381fd29ce4e7404980410c5218b43368e591cde036446289852a7654d4a7584051a56062c03b807d08de36a4b0995dd1b1a208c55c88992eaa13cc389871705be38224c2c66d1616392c4628093000e07f4a738e5901b239bcaad8d71006a500c6a348c5800e18a48c0825106ba310c652866d1a56024c00381fd29ce396406c939d18ca280423794eb118a36a469195dc918b001c0fe94e7273a19b46218d2b04a20d746528c65140211bc0498e5901b218a4317807d0316556c4068e83014e09f410882891bb119b6049866d03b6024c3368251000e07f4a73939d1616319462881430c5218b44c28035101a3a0c202800703fa539c04985e91cda050c23784931a522314b0f81bf1a992616049866d0bd2094400381fd29ce4e745858c6502860d74314862d2a7610146338ca51a5211bc464d627101919b600386290c5a58cc00381fd29ce024c314862d18c607f400394e7273a09446288b0b1a023194049814306ba36e44c28ca5119220340308e83113257743368d6d03163692336d4e71aba54d4a758c67031601dc03e84f30956366c69d87130e2e367c16f82a904fa19b46ce4d5d9ade357425584a91a6e06fc6ba48c998ca024c0a1835d194a018444c88b31192361a4c2c985000d36e60fe800729ce4e741288b0b18ca024c0a180351022351e4298d469b0f024c0a1800729ce160c3158d291a4e13ccadf84ab0e261c5c6978d0f1a6634742fb80e104be0b7c154854f22a609f418e8d1b081a19b434094d719dd351e0ee80929a033194049814306ba001ca7380410c5218b4a75840500d2124ca9f8ca5101a0184741889909da392469495dd1b4e0284b0f914d1a9a14ec5a58d8a994b00d401b803316863442632c9fd162653ea631d53b2a7d)))) (q (q (ReplayFast.packedGroup 6 0x34fc14e87c70ff60a2455f4011822a196450484d5305617f40a780c90032015c02d8059000e04640aa8dbf1b625aac6dd83df0a76104cafc88970022566a0aac1550d025c1467a8d568d031d7435d86c30e6e639418e8b472ec61fd208cc65914121354c15814f019200643ae87690c5635f469c8ae103620d6c0d982251705045632c8a0909aa60ac0a780c9003218acbfd8afd02321a0408a8d8d1b26361457089188d0328ac6da4115aff62bf4504875730561acc34089d7022a53dc58681910f8d0456314862b17322e745c3811508e528ae3158dbf1b8a5aac48cc79f17391a06a35831d2ff62bf4504982b0c562c34a7b8b9d170e4e5c29d82250366352a08cd7fb15fa2824c158aa502321a04a35831d161a36541948df68d0318a43158a2b1b1a364c57089190d0128ae55c8a2a82335fec57e8d450362046255cc00707de18a41948deb1bea61fc29d879f199128ae70f83291bdd275e3b48757063218a43158b7516ee2b9408a94da8cb313540a780d30192035400c8dbd1a9a38141548ded1cb2362c3ae86bb0d861da40d88e2d06b606cc0d2832d1cba1f9c1c9853916aa0eb405444d5aa5a19640a780c901aa13546a680191b7a1aec36081b30999196626a814f01aa034c70280c91a9a0aa400c8dbd0bfa031c3ae87690cb201f4225843d3046275c0d8835b2ba1275e0a780d501a638140648d4d055237b46c5862b1c365fec1948b768cb30aa46f6804d02ae362c00386290c5618b420d8659246201fc70d97fb04b209841948dd71cbe608c31a8b968cb339246c5875d0d761d9c36187690eae2d1cbb181a51cba02a462b853d1622275a26ac5fd09aa196248cc00707de18d4c3f94d1065235fa32cc4470bfa053c06980c90032031c69e8db30cb2130428e87371b8d19663fe801914120aa4b558dc51b7601346be8447018e001c1f786290c56370c29e8cc71456540491882590cee054c91945fd829e034c0648019000e0fbc36086b30c5617f432c8613305618142fc8d7d1a7a36cc6dd8dc11b862824154853d08fa5aac2508c148cb3035400c8dbd0c2a398a2fec14f01a6032400c8007123217f455c8b430cb235f4300860d044a293c6c74b43800e18ac6df8d4f1c1218043068a0905520894734939708fa305255cc00707de1b0435984a10c1a182c6e346598baa034c064801900ae016c0038ab91a7a36cc6dd8a0905520f7c29d96ab0cb2104a55cc0070c02185c3068225149e39ea2fec14f01aa00642fe4a4f88fa300a48cc14f01aa0064c1585fd83c636f20a7c14f1a4e006468b85fd0366343c067982b1a5117f60a785fd1a4d21ce04380bc8bfb1b04315862d30564784210414f9a26053c2fe853d2b1e34422fec0191a2e34bc2fe81b31a1d17f60a78d130bfa033468e8d1100ae487417d83032a9a34622fec0cf1a5234bc00c8d170c0214ec69584d582ae558a0a7cd130032345c0a784d50a7a14ec6978d2b0bfa21cc68780cf2ac634a226ac00707be344c26a8d29019e343c6b48d1501f2246469784a910c924660678d0f10e700640d98d1689ab006468b800707be344c02b805b09aa343c0668d1d141234c40c18d1501f2049441e884110c62254209864d1a362bf4bfd835d168618d41fc44d58032345c3ae87670ed21d5c6b48d15036634bc62b81911a5a158c638401980b6001c06880cb10e60064a9f8d0f14120aa46988d1b0ffa349c1ef864d09aa344c55c8d1501f224645278413284a53fa527c7fd1a4e14f429d8d2f1a5617e41a949198032034426a8d1300b654fc0658d0f10e60aa468d8a091a621ff4693864d1232001c1ef804d018e1da431587571a22293c29d8d2b088e48c433b8d2106325fec68c830106522ba255cc0070ffa349c1ef8d69037e3444697853d149f57dc48b44d581a20064439953f141234c40658d0f0552346c3fe8d270c9a24640268b4b09a9246600386290c5600fc52786351a31135626a803d1572006406880cb017e343a26ad5a70033036400c887318420ab41e58e2c88e314e409240198c5e21cc314937d0196001c50480191aaa34fc31a982b1a9613542388d4f17c6014457e82a7063e31445898d4512321e7c630840d199131466a78d4b03ae001c69c93f91a6e530c0e54be381960064238982b1a96001c4398a091aaa18bc314937d1a7e18d46a0864d1232097c317862926fa1aec36187690eae355c39b98e527360c7416383c10fe124666a78d550c5218ac6a286818f3e33da238c0cb003260ac6a5800710e628246aa862f0c524df469f86350076031c315844708e234e44628d410c9a294491897fb1a8a0ca45cb4471888e135400380cb003260ac6a583df10e628246aa862f0c524df469f86350076016c063875d0c56013c0a6923100fe35141298d410c9a3174340888b2f1611bca6685192b4611c444b8d53015216e4209468183d6016c02c886910c221e4111959306c21a0226ac0cb003260ac439862f0c524df469f803b0d761b0426b89192b4600ec00c862f10e618a49be80cb1a7e60ac48c804f094a352c0038a091aaa18d402d80c70ed21d5c6288be31a82094c589807f1a8a051c26a8d3697c7001c1ef863517c656a2628c03b003218bc439862926fa032c69f982b1232059c2528d4b000e28246aa86350d861da431584fd09fe31445898d41239e) (q (ReplayFast.packedGroup 6 0x1060238da2807f1ddc946401b89aa0e9450984d5003600fc020895524f6283452486650ce65dc44ff44d5943213542fe801b2daa284c4ff898b0ee6081c4d2856b12e20d841d796b9141a49ec1d0895489ab477426a89a5072a25c21aac355054e0d5a401c4530b124b6a2b5c2eb0ad51ff6890912723d519e62d891ea8c931b7c32440718c4a494a036c275126d006e00d8a1e80d70314b2a918e803701b400d807100d6284c8ff855f13ee0f1491e89ef243e17442a48a07083a19e44e947fb8f32590233cc40d21c501be27190f080d71fec1e289a514261c3c03780710ffa262c33c806b0fd217f450689ff0d321dcc33986cb2802281c3c486f3243251bc13582cd12a901ae4d287fd00d6262a33cc35d06d219e44b8406b942628643b8806f00da01ac038814f2e4a17242e885cf0ff227dc4f789d313e649eca4786db12a919e617486788ffb284c036806f063e0d8c1d5837b0ffa0e6450c47fd942601bc03887e90bfa28344ff86990ce6422a3fdca1f07770eecc1b47bd8ee2522a32cc44f2fbd07fe04180c903fe57a20a7c5a52e4a053c03f8a1f0f7a053c03f865913e616d44f74659818a0efc00d85a52d6662cc20e9401046e19648c747bd8f7a053c03f89d30b7227ba3dec14f00fe1694b928a1e8d0309ac16f4659857a09ac39a82de8bfb1df4bd544d582f20ba4bfc414f8b4a5c940268053029e13544f5913f077e132226ac5a52e4a053c026804f077e074c51b85ad03c629321adc051009e1dac3af835a8993014402686c50d7a0b1a0a7c04d009e16940a783bf03a6529426489d90b6a05c44ed44c98b6216e40f18a26829f014c028804d0b4a1c44b2a973c81c7038c0a7439d887244c20aac17b05f24c2a0a7c43b097a146208cc033008a543208ad43d27b6567202dc0cf2c3500ee01d90c70956430201dc4af095a42fa008c019000e1d9c3b486290c5e1d5c008803b1afa063c0c28d5b021a027469c80cd00b6360c6c9937d1afe45440ba405b8076033c0668d8b1412360a02cce0b019a354201ec4bb188500ee0088019000e0fbc36086c30ed21acc3ab803d031e06240ca8d991b821f1c8e78059007636f424c80cf08ea34f404e811b00aa2eb41c1896080ab0e8c57f403b8032004401e818f0c5e18a402c937d1b5e06246cc80f90ed21b0c8e786b30eae06543e38055000e0fbc3158a0919fe016c69e8087305636ec1ef8119022a371c01d8db12d5607ac5e5839d100500ee39b803b0c5e18b40288afd00625fec05598e4823318a43158cf903960a9cb554115802200f40c78019032a37046e381891b32016402d8d3d010e18bc314937d0ed21b0c8e787670d8215fc35987570f8e015c6dd8d911b8617fc40d80b10ff5016e317862926fa001c1f7818f141233fc3b481890d86473c3598757032a1f1c31582a9013a1ff4b55811b17962cdc1ce8cf880b3004401e81890032063c3b486c3239e065435987570f8e36cc06680db1a7a36f404e87fd02361b0c3598059052e36bc9a38a75157e0e7454b40598eba1da4314862b2a6a45f4a788357154a5aac5bb403d802200ec00c803d030a01646d980cd1a7a013455640598032357c008800707de1da4314862f0eae4df402d8114807b00f40088019000e0fbc3b387690c5218bc086809d00b234f406780cd1b7a36cc223937d141233fc06380110076231400c8d5f0c52280c9f29231154901663b38769021a00f4008815703265f7402c80cf2b8a055202cc7690d86473c3b386c1032615fc0ab809d0c5218bc69b805926fa350cae28cce80b302740c98d512fba00ec3b4862f0c5a1d5c8a884c8807b004401d86c10ece1b0c3b486290c5e18b43ab803d26fa016c08c810d029e064cbee91510afe473c02c8d371aa2132669f830312ea2bcc58b8b2300620e7c2c480ab015a2a9a02cc769002200f402d8119029e1d9c36081930afe1d5c317862926fa4544bee8007019e055450480591cde35c46ec81758c6a552a0aac7670d8215fc00383ef0d66126472d81e31035016631780110c524df4003809b3056282402c8d612a42588c6bb4059800e0fbc31480591ca2375467d954a80b303cc29d8058829f006402b8dbf1abe34f407980cf022636f4417982b1076567c6dd41198c5e18a49be800707de1d5c00c8769030a357c08acdaf1a7a0c6c18180cf163636f45048cfe80b718bc008862926fa006402b87670ed202740868185055a132201ec7670eae004404d80190ed21acc01e8db31b7e357c06680db01e634f46de87fd013a36ec08681750a7606343e38058807b004436087670ed2064c0c297dd0afe043404e803d00b6353c29d811880b7033c0668e051c1260ac29d8e02807b016c08a8119019a00f208ccd431a9660ac66741158022026c02d803d019a34dc0798d4f01b6016204ec03b0c5e18b48a1405980ae016c0038629286e31d4acb95b918fa31c42c286d50ee61ef48d49776807b38246b28e0b01e6565c63e858718e1004600c8057000e1b0c359814f01a6135432c982b0022380c6d98d831c1214ec01e81911aca0a6c0799437013a2ac201ec00707de1b0435984a1149e382a008c6590bfa053c0648019022a004418f8afd02aa35f469e8aaf1b61004608a814f0192006436186b30eae004402882a91a7a34e49f28d37007a54d40c896a514d6) (ReplayFast.packedGroup 6 0x2f860e581cf018a174a5d4cbe10b4e2faa5d3c45b0e12134259ac04f00a20d42598c8dd0bd92cb6028825700fd2b1606292b88a0716d456244fd8a0613f403f4b298d6e1ac4026805309ad2c9e59485ab0b5e2c9a594cb2d0b6a2ca2595cb351662169c59546758cea43e25d1c2890c6a2ada4f9c9f317522fb24f9c9f3174e138c5d14b59818a4f9a5a7cb5516a22d644798b4e95832c94560839b17a531162f085df21e118de35c86b12ded16f662285bd0c6e33628b1c6f925b50aae38182aaa26b24fc4039134a2af0bb410848bb8e8e22ea8a9c549096138b62348e2c8a631e2c8cc88db26a2193c29887a082f70be40bd838ca2a31dcc46a88db0c721e8c0fc835d062929964e78a6509ce29328a6c6cf09ce1c828a1c07b26390d260e8834903a944fe53183bf0d8a3624118918ea27b5dec52e407185ca01c289dc685303144ce66b91ed183d0bce11b82f2a26312ec2e9512d87ce100a080c57f0202047a893c08502c1448612f825b0529444e37087010fd21ce2888c0c92a9d443e01980d323f1438e09c84290a76153a3fec5b10ff9431e8e794390ed20be470b50c38b324c52860c4530dea49f4b5f893c98cb03643d287a118ca48e2351c6a70d4660a2819c0f902c5408e78685ab25d9403612797e4930b0ba418a400d847e505441480b7001600344c24fe9864e04a2238c0f908e1105e064976b25350bce3849685082e03141df82c704ee09cc1798031025a5d5a7b1c25906293cfe21d84bd2c893c3678685ab127e4d9c63d4f0d8b5624fc9b04f0baef2209a784c19103993b763d986ff0dc21b1a048c091016508be11786892fc53b6613880ab02da3cfa758c4490a3d3abe22d94a901c2451c2684ea78f5e61821fec0ed297e0ff428e479f806600e47588ea70f3e3aba763c45325b539b681a902f0c9a408a727c0e70a31391e7488ebb0a763ad20f3c51303cd391638287389c87441c8d891769c83619cb304e3f81fe5bfa71ec0f902c12ab619495ea914b557c181885f106a126a258c795081a1bec2d984550a462294258401b80362ab271dc01b24652d2e00d8b4a94d7006c5354e3580365e52718c01b3021340e00d8d02989f006c6274e2d803640ca715c01b2d31387e00d92648723006c1c84e1b803646d270cc01b281d385e00d933e9c2b006ca514d0580363412179c01b05e5381600d981e9c07006cbaf4dff80365b3a6f9c01b2eb537be00d96c29bdb006cb864deb80365b32177c01b05dd379e00d96d09bab006cb5e4dd18036496223fc01b08fd372e00d94ac9b73006c8894da9803648c20bec01b02f9369600d95168aef006c2bb4da3803651226cfc01b251d367600d92969b37006c94a490d803624326c6c01b2221362e00d913a9b13006c8e54d87803646b26c1c01b221d35fe00d9162922b006c8ab4031803600c203fc01b00fd205648a8815123535eeac087c09aeb006c223921a9ae304dc0914d6f88de48b26b6c5a7291d024e0258092917f10cc45f440581a21012165c0d1059535ae2d9916e83db00dc0f643678d960d9a31bc5d50c6d09ee3b9827a92171e444854d698b564d726b2c78d30d9284e26f8a12941b1614506405b808a016a32ec6bd0cb923be3b888ee9a271dcc689449b8266126a6b1c0f52ac128062128a009ac305e489949d3887a274a6aec23d2c39356e2e698b289070ef4241437182f20dc26abc179261935260bc944a9a8f05e4a2e431582f20c5218dc17906351e0e0bc87828eab1d543ab87590ea656226a2c179259d35063ba97b68dd71bacaef46ab8f5e1aaa69fc6df2f2d0c5e0bc83169a7705e48a84d398ee651d2695c6b7300d349e36f968e9a4b05c4bac48158eea2052691c77328a51e063c094269a371dccb5d4d158f0e5ada689c7872d71343e01c95b49a0305e4a38498b8fda6152004d5af0bc25daa002c477001220740508005001e262a049c0d90125023e073971927da0b7c04794a699f711dc5524cf7826603cc29e8b372a4922fe2ee88be87830f04387934c99b71194b304ccf93ea161c50d4cc988b65982663c6b10d6e1342655c053009a013c76384ab1ec532960798133286d319e37393fa98cb050c0a087a498c73e5c2558f9c98c3014c026900d1dba12ac8014c5da54649ac4924c51829a549a08ac1eb0229132e26584c70d8d0c660bc8318984305e48c34c158d124a025f1c28724752e5e00d955496ef14f4aed48c9806623220fec0cb03f92d0e0658d24966f20ac44a966496230f7c21283f8861309540a8830906e5088e0f595930cd2088a570c3df2b9523660a988d8957310349d84aaf8ee23222552c0d12bb9293e2168435218528be365878b0a925d02515c78b0a9251fa50fc6f711d6229c26f92ee94330f04c0b4a1388a21bdc2584a0d89ce4a8c2d391d711ba61c23b2c01b0eca48848f24a07846e463c5174a0394063fec1e68ff294070f64c4e49ff885e0fd24fbc139024927ce27384df176d143600d850d25f527be7f58ed909563fa245fc13f0a72153c45f891693af006c027926693a74fc408249a5864e55a24c5c03908ee10b496c49718b921fe24b0c4af20d92556362849c8ef31de4c2449378a92427a48ccea3051240a201dc03b1e163c342548f08918b1e442d787cc912f0b8c03845fd927a23aca88456b8dea1c6a26ac6f52365))) (q (ReplayFast.packedGroup 6 0x4c9c389938505be2fdc30a86110c0e57f43da906325121c3c0de801b2e425d8c435900b0ea61d8497781a1011a0c5c24395151fc5121e37486432ed207cc24352898aaa1854afe92eca0c715543f586150e26418a006c1370019023604680b292ab1ae44aa45738ae6168a918d157032a494a0fad14f03ea0c624b0c9611de5455e35986c109313e2635986c1094111ee23d831682f752c40bd923088f7455c189440788f602c4203410d8ed21d9c0864ea584da360a203c40708f606242aa85fb0c2a3e2474bc1cf2e4a3a1e07d9852880f1554389936d080d20563ed9762880f155475285550fd6101c2fd86150e263a1c23d886b2a2a3a5c7f195f32e4a0c4c1c594ab25164094868928916462df463e93b5102943461d1904187322bca812cbcf1fe30e545904fe39ed241047f88fe2880f101c7c4c5551d4b1f6cb4344078aaa17ec23d870f080d3a5e2aa85fb278518f63c5878d0f122e0a203c7b50fce1d4c203863c8cab0c0c17f9024880f101c9cb93d488f7155438786150c22181c2ea95fd274e054c32a855b0896110c97193b701fa422c08f93372a2a3a5c9e18f89078a09f48138ea501b207744288e83106e029c23d90d0a7875c9480553b78c2a181c0ce53a78aaa185430381a0801b0ca4006536da6da4bba829c70f2115293e52790532c0d4e5e2219702a70b01f48a0536d8f325a1a993c07700e6156a977c44b0d2e450603c855aa0170564b7e95d08e2f1c5c8054f8da72e4e12148d0271f19094e12981f485170a2c14886c6a03b16cc93b5019869608e2802d51f1a8e46da74cc6b7264d3a5e80e8e99201e406474b9004a17f1ac4c0d48fb8eea244c47d508bae42040a611c6730cd6308a843c43d083d415e435870f2e4a60ea3d4c6f1093d1e9e3d387450f512cfe37a8b3e960f397c6eb8ba31a512c0e38792b896032c1c580858716050ede1db936c94fb0b3453e836314dd414e218842b217d4116bd8871ca04f0f541e590869ed3521497783d907a2421a180cf4920a60c048134cf9b17e5c5467c4e979ed211ec74b4e878c224502707ce871c1d3e2609a81411f11410682b83d107b2422a7fad40523d13e367fa83c71fd53a5e29e95c09d0f035c7434e0f9d0e036c0698e969b9b33fcc688ab69a3b001c14a8d1d1c1e2e8c6e64ae795ce32527b7cf6f210e3e3419490449edf41047c183251edd4106193832d208104360868d86a7470f2c82e539d81b2011c09a961b2c091c5e7ef87172031418e3fc90632d0d3fc61e98ff0a72f0f541eb9052a70b3f6c1e98feaa6f71c3420ec4d3099e118c20e4a4f81b2077442988551022024c527508f895e423a38fc0d70e3d4de6435870f2e4a4ae29bac0cd0e3d4d8606c80cb1dfd033606d80cca6bb0a0c55b4ff19fa61c5c7f85351809232fa9a3c1770061307623a8c1ca67f3dd423b8f78988b139c27189b88ceb311433a53398d7209cc135933aa15f0f2c857533581aa0324791532d806a5502390c0d90e414c767098e110ed92ab65568f4886db3ae41b68f22a63320dc04f80831e1d4c360638e85009a01fa985cfbb1d4633ec8354017802e02ca978c05100fd43b67f283d520b140ee84085391efd2ab68298f79155a40ea76dcedb21f610ac86e4edb886a109c8764e9f84b2097c1894e879d0e034406c8e9e9d0f3a5406a8fda9d0b3a1c76d80d5019e3a1276dce9701923b6a743c0d101b2032c74352efa0a60f3c82e50638fe21f6c3ec81cea0af415c1e79062a5db0f140e952d9809a037403f472181963c8a38fd3a727463bca085c44102151a6e390869b0e3d4b3e2f39078a57b41647f283cf20c94aee77c8fe51e9e07f47dd410b81ce042a95bc3d720214a660298065221a0dea94bc70b2ef54a561eb83d31fe53d9e09d8f66819b033476d528f8d2e441403f528183ea453c18d527d84b60c6a93dc14b2ce9499e0289266a4f30094059526b81e6049a8bcc13b22f2045a097c9d706de04ba933cdb9006207c418d4f67827e04cc7b34f35826a050c79a410b802e042a02ec04b00b9040e081812e96571b8cc4b4b27964e2caa932c53b145949663ee87f2a4a71acc360849ca4970d34082482d895656b44168a00a0870a1c0ff430b82f20c2c3b6503d851e5c6281bd03d206e093411f9042a06f40f481b824320ad40f6120824f049640f291dc33d307d48e60419420a46b50245885233849e5e12918d335006148b64f8983113e94886313866b102946ce88696a324ba00bcb754cf7884e12a467b50d3895e46ca759d22121a63af423a8eb2a1a711dc23d90d2a443432475c847d21e9487677c84ab20e5486e9fb84ad09523c6a7abce8b09563ad274dcec509563d5a002c42d0009246674d8918a43313742d485eb11c2237c46d91bb30a21e92465c5a90a92232cc4a51e58882147a89ac523256e625233cd1350cf135062a48d40a39705e4315879d28b51d963b48764a38b1c2c9a451b58f5e139c229871d120e46ecc3d83769c77013471d51b3819233da0f9c28d03e6083a8d8c433014546b636086bb09a146a631f96492979000602382c501720004400516f81ce1104af2434188920d0266cc14324992b4e2f4978e959b03cca7f4acb8ae6072a562c711158907d60fa82388f7f1acc3df45038f922b0c2818acc95872b2c2d585af15852b2e56985a71595) (q (ReplayFast.packedGroup 6 0x1ab460f851523ce137c95b4575811e1fd45a4872f19ca1edc6ea85cd02e214547fa819d033644ac22f8aad092214ac2ba94291c063f3ca10501b957e0e5c5e84dd5811e1fd45a4872f1baa33922bad01b0aea0f5c151907e9c0750f41eb82a3284137562e686ad0a292d26a1995908e5f2d246ea408f99ca0e4404787cb011e325a394c1712f1904068a782bc811f415c04787f32b21023e82b810119ca1edc3f9901b07ae0f5483f90a10e5e1ca412f81711c06023c0ce5057a0ae503a287c50f0a1201fa82bc7f32866040467287b70b9a05c40ce819b27da15fc3ac8e05286645bca66807d0892023cc0c8aad28424a241eb8fcf9f9e405c141940c9ffb525c6294d8b8e4e509a080c10119ca15843f985751baa07040e381c90b9a362c22f9591033a533421d901b21fe3f2c7d28f2b21ce07647fe4d8b9b1637527fec53b2b09362e2e686e50f6e05c40ce86ad0afe362c055852b0a521afc018901b21fe17a487a94a7299a4bfca8e97d684db09b40184dd5a03643fc2ef91028aeb406c1e590ba868742dc2f28ffa820350bca0787f319ca05c40cd94330b9a0674a66807b0202112403e916f0685040637286bf0d7a1ca40808aad061a0a5a1a1c19d0dca362c39d8575051e415c7fe920506f6375471683432d893ff6a2192b320423ff4a6e8fcea88717941ea909e9fa7510c1e483c71fa5510e7f383d31fa950f62f29435879642daa19d489202e178c808542f8d5a3392a07c7f316932d24a074f0b81f23c2aa13c72d237b039c0484743a37a1d0a672d20919c950867f285e520f9505693881c12601503e80f85e522014f06227856ca2634a8c4698f0c99cb4fe4580d13127822f449fc93c118fa1fcc5808b498bae176c80b4b018fe62c046728ce1075a1a7c2a49101202e42dc2e981d903b607040e381c9094a3f247d18d091e4d2c063f98cb70b0a0e5c1d687910fa224ec46d8b01169232cc40d943f0a925f0c2e9910096930e5c659881b287e32bc5158dcb19412c061cb839516922c0453f85490162440485b81c103394f069fc940f22631fcc80d90ff079617a42ef90bb21ea440c89885d321ce07040e381c9094a3e9429d93c0a81f161ca02c39917894fe63e58c96a7ef2efc26e8baca39b1b948e653f590325f6a9f9c00707de37846fb97bb319a564a694c00708fa11d469453f19912161460747158d761acc38a8738a7cf001c1f780b11f110d461df83509f5705649024f739f323eac3268f7284530af4382823304524ae29f0c007086210947284c6598ca17aa9edc77516454f662cc8d028dbb013402984ce85b3114c36e42d785ae0b6403f53d7a17a3fec2f090b0a7ab1c0cb8e84cca7a71c14c4353d18da62ada24fc6cb28dd117622e849ea79f587c9eb929aa7833cac7d28fcb2782406a1dbc70f076e09d412982c688bb1174ba245d9ac2e176480885db21f117662ec85e7203d0a8e15182af0d8d4f160438008a78717840ee533fa67e3a3a59bc917166e21029dbc84f10a220ec74193e102494e9e07c94fe8f7f1efc73d93979a06206a002c0d50009002606c80089c6b06c471a533182764cc26f7c5931bdd309e1648c26a533019c94c4471828611c27f4c1351fd14e4e36696ac95c31094570526b826649aa1dbc79b076d033606b80cc9e6b04ec79a51a984ba46a276ec62b1db9080611e820085431c0c1504b4b809a2d2a241c5cf09051d3e325939286471d3c1914a078f3a281a088c0350221088e121822291930344464533181a24cc2872c6f321c9380e3db8e029be705e46f94def8f6e37ba23fc6c508fd4b1e0a996828f7f1d5c3df52bd999e27ea819c0eb0a393e9e64a852719313e5e35886b905813dc68328f7f064e4162501ca032579134e36086bb09a532ee7cb8fa70c9a3dc2636c82b2535314e043903295af179c9634ac38e226094b3048e991d218e2281c50315862b5a613c6bd0d8a495a611cc23184d31266368c530b6e16d46244c539976314a8d0d1a1234a15aa9c2c0d901ae3ed29bacf3b01ea3eb29b6c2d305a201fa86fc46721bd435ea21871c98531b2c3688ab688f711ec10b4c279852309a78fcf1f21ad3d669de8f590165486e90d947727ed1ba606780db1df103f607e86e924794bbe0f18554a117422c8255295827604d479b4f1f895e3c7a944c30d293149e66dc831aa3f70f5484650ed81960344745508b86523e627a3c1ff1e453d167dd8b431df12c0e90f891f1605125e24b86ed25ae127c22e84028cab422c84142fd8caa3d1c17e8f449b3b1d5c3b487671b39422e81f864d20e5249e35889268e3f1c7c9ba5063865a0ca48465057851e5dc2829d85d310249e408f500b873e2f2a7f1c1352c0d058e42481629d2f270c4e685851481270e4e18a4b0b1228e2556d29521d920562f396068dd317242aa46b5865a57aa321d47d2105121e3879348880f47ec0b1430186022ab207ec4870aaa1854afe80fd0312205474b40fdabfa121c35a80fd0c86121c0a986b501fa047c38995fd0aaa1854993938517ee01fc221844b080e0b7c387972120164bb40de87e728ae4ce482b46b5a76e1552321d72530a5121e2aa938517ee4c9c243814d00fe110c30886072bfa101c32186e90206422c04686b52e111ba630a86070335190e2aa8487029a185430395fd20a60662243c4070aaa) (ReplayFast.packedGroup 6 0x1c44720544b80d2018c28f4cc199823252a11c55500e15086370947aa8136284077891530f9291664a8a450cd2291a97ac6bb0d664bd439d4d859b0a36d409b8d7c9b0b04d40a08d84a5eb5fa439f52d1ac965024a115185a16217a485b516999320eb45e344c18982145286fd42117a112e638186c709721cfa47bc8f730014336213841125ea13c270bc027003a00941388e16a0c7411c8318f909ecf4b447b350bf891e145281cc48f2999392e212842f1c9540d685f90b6a06712fc81947318e6212ecc2b4ced9846139c6765007a2d2106a7ffc13f02863cea7b3cfff1e863b7c7b592df166e401a02ec24300b9030606090de848f091c12790349e830364b0d4f35afb65eec23c482da0f241cc77c906b105a3eea799c4af2749284679a8a109e3f033c25693a495cb512c5728b209e2b3c7c25484ad1e2928467b38f4102723cca3cfc79f142129e6024903889db13b42198a789de34d348c282bc950312b42548ef094f310b421a90cc94ef2a0453c85ab14ed49561d7879324aa51e2a2ec3bf039d462612a9188a8b717a48d851838866460a572c36315c9514e2209032a89b0da484e544b86be0da45bd45378b9e1fe491e452f8a5e14da0aac18102a95126033806506fa2cd2822d0450bdd2cc69798b30a88b099c3d8974ea88703f487847bd89c6232a350c4150f7a2474350984ca87b199420497b517951aae29185a70d554696062922691d31b2c474451b8a46146a7d8d1a522ed233629188cc9d273a4c7d884771f6950ce3b89848a3e3103445388f5096e47c43bf4a6b8b661ebc37d8a6aa85f060468252d39912081c5b84cfda5a65d92119c273046533e667c8cfca84f074c08181d08f431dc43d053ed8ee22f3a179c79d05e535ae3c4864f8de619acbb9864f0432102403542f3a52e0bca535c40d0c4e148c8d78d6b14d6234405a826511ea4fb416354219966081c5be48fb85ca23eaa07d8e318f51dde3bb8bc8a32b1dd4a334531943e2342190d765064214c2535c455232a62520aaca6b02aa0ee4be4827908d611a426480309c2b529470a4a1f8d9e287a89fc2f3227d502ec1e94c4a7db08643bf44c5898a4422466c45511991af638282d52dc905f63b3875d0ed205f462b400d9d5a4194069800c8d6f1adc35e8738801b41947c88f07211a00348234b3d967a61f2676cced19294f460648d08a7830f3c84f4f419e6a3d9c7a0531b806a4c6c6b153b3a1da032476f539f810e033c7528c5309ba5692929c00707de494a2bbc5770afd11ee23d830f042d4d6e61e854918614d6612d820ea6231da4a35831aa5ff2a842a48a98a56f4a242c592b398fa152465952899f9e300a039c07b00e61472328c651179d47365d2858b17a1400658a8549164119d68e686752001473633a901682d303d46b18383105e211c0b4468b8d1a1a2c03f5175810a021c745516da4ba45b4ac55143a0aa286a850c711214144ae37087c4a1cf13e438195d329c942fe85885e32175428603c80ed05be502c8a1505785d20c5a82ac58b137d3fdebfa90551fee0f6482f501fa21a2d4a3d2c7a50fe9362eb538d8a9d6303b439a8eb08d7f42fcb2b46b98d721afc39e5001a03e17748084ff581ea58acbb34fd1a07a0a3c013967a9f9f15246074f8587ae0f2c8324edd8e6e1fd2752c0c91d13314ca4b93a49ae31edc2328ea523990c9e1938d709c07021c0428e889bab036406b9074858b03cc9ac40038ce63512000c2c5000220044148003273d33ce3208c8899e3050409a8f8499d343fc7d2853b21cd141607c959e89ff13fc282917297532f5c5d44ce58a461154a494c1f9fa240021fec3fd0a2917f62fe91d480ef01dcc474b3382f2516a58ed879196d2c1636d93d0846708cc16040af815e03ba580c7730f2d1f8e3b8935a8f2f1e1ca2287a287231dcc3d1407180e238c41c880710eae1acc3e393f88be34f9c40d439180e238c403887570d661f1c5808d0300e1023e73d8e710bca371a038c08f00e20e442f88797156a47f40bc83a116311e5eb1d931522ea4ff4377826f0eb6056c3d29311192a3264b7483a9190231cc58c8c8f0a461e5c2da836912361f449628939192246ec9e08edc8a371bd428d856c87230e4404780710be347f40bc8595ad3a2f1a038d209011e16540388bd30fc601c45e1807117ae17c445eca970f970e8457945f1ac764c54377876f0f4a2f3c2a4933316662d4a038c7e328c658ec03886ed0f8e1e943a9876f02f22c1445e87cb0be122f61d68f0d117a16ac3c887d11276236c1ca8b1b16424ec420a84090cca19a4b188b1c80e3307c3f1963b160a01c42f8cab107362c52038c3ad1e1a234c2d587910a464a8c3e8893b0be201c457f4c1f875a58ec9fe86ef0f4a2c1478688d316de4a8c3e54b6f872a2bfa582cc71075a1e442d787d11276236c58b98b1191101c63d880708be32c141cd8ab68b2b16545e98595308262245e945958b2a47f43ac817928d22dba2cac59523fa1d643b781790be20e5458a4b6f97862bcc3c88bcf176258b4c5847cb98f61a7c5998b6e8be316bc1d687910fa224fc4039469072a16bc3c88aff16122c8426e85490aea17c23d2c7f70f891ab663f8549196915d61ea83cb19d21e92047cce5072215d40478ce50fea05c4bff87cb198633cc62c9177127a23ac62c8cf12766)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6540c594ac8ae718a43178d3d26fa15cc0cb4d3d9a7a33e43fc86c30ed20c6c8e1937699f31aec31486b30c561ce46e38e8119f22064a748e37073254b41538389179534f6314862b31d25574a7493f89a6f55bc6cc4d33863a51ec3e04ccb99963782061c0ed088e36a2022c045032a06440618c239a665cda061c04518461acc3ab87c1032206542cc84d30c5218ac347855328425cdc317862d2a0e34dc08d85d3018600c269bc62b0c521a3c35d86c102a2098ca0485d2984701140c88c22849737ec6f1824b1bc9308eb9b84d3008a06547188c231a6718a4a9a947c98471b0c359819505361da4314862f05ee308cbf48d17862a4dda611c6b30c5218ac34786bb0e7e182692c8d111b6e0f246d942158ed218a43178e330429011602284d30aa9011661180448223001c3148e252ad6373a022d7370222134c4b98609007a1da418e933b0636168431483752a3e547428f85172c8e1294022818d28f9011672588210d8601149154d1187960f5c6fe4045863e0cf419d80112a5e01146a18d3c8c13044418e860912e6168426986b30d761cf499d86c31b9a53d49de82c292e70c74a374111ae6e044436186b312e6063414d933b28ee36ba4b9c1110c12134c0cb86bb0d661fcc3fc873d091e173c2d141119042182426987690aa6396406d85731a220c5ca7895371afa044458c8b392ade03d44b988129a23182426986290c5656dc36187f328de50748ec97f30b45182635d86b30c1a1824611c18703261d8a59cd5291abd183639d94928c1318ac31498e70d1d134e30484d3167203b450486bb0c161d742fa87df0c0a18343598d110a2249d4c2294f70b26308a688c6b30eae1f0400386290c56371c7388e81003210bc0a196c11c6e33e4a9a82a707460e94a33460989a6182c35987570f822ce43048d171c62344268bc4d30c161acc3ab87c1167206348204c23989239fa59cc4d30c161834c7386098c16524a269cb3924a61aec2698607000e18a4359862b0c1263a439c8e811cc634ccaa3847718452ce60ca84d30c0e1aec35986090c5218bc9be8769063663a439c8fab1e69182626986070c123842269c6bb0ed21acc2cf84d30c1e06440c98e3129261ce469b946089a7528c269818b1c46167c72c8007295252b457894b304fa332c08d8d9b0552093c59c8dbd1a2e36c406a847726a12ce62cf8e2309a6062ca5194ad167252ce3b4946b062a473aa56c62f0c5a02fe0a880bf240952a6314862b2aba5b04b73862f0c5a02fca8e54a389a6388c36186b30536062c2cf862f0c5a473c05fc11b006202fc6cd4dcd8d661b0c14d800707de18a468e83d71b99134e2cf8e231c621da42699461862e332c9bb44d38b3e388c718819728c2175469b94a30bee134c688c27f26224dda269c8210eba1aec315862d0fe21f9c0dc82ad0022134c21095192c1a344498892069a2309f466582fb1a21528e35d86b329331ce4a495485a90a397aa49d5672fb534de314862b0d1e09fca374d11aa7a524c68880831a6d524e741953d013e344271bc3cb1c6d518636186b305361da4a30831726ed518636186b3053651bc99d9460a8df1da4314862f05ee4e4618d950686330064a3741118ed20c64a6481109c47167c0ca818d1c4641063b486290c5e4df418d8e3126ee1da4314862f26fa0c6c71880ab021a5e64a9b8e97a0822c8a711c59f032a063471887690c5218bc711946126ee0bdc719d33b062d388e36186b301560a5c08695592e6e1aec361825b27220afa65cc31b26ee1da4314862f26fa0c6c055810d2f325b02612cdc51cbe39f40048d549847308c61249c393863a5c65c858b1381383611289f0822b382c7108df11bb635cc6d582830229377671083d31c1505d600387690c5218bc9be818f1a76376c0ba8d7297af2c9c281839b17ad34be00386291cfa34bc5d18ddc9b3b494c2d143cd9c1a388c1e68e328ec71d743b18d9c85331b0c31486b30532630455b4d9d836606bc6ce4da7800e00e40088d85101a3a0c6d383d51a41093ea49824f04863792a49ce25048237d2a47c6770ed20c643618e3111f24dda6dad5771b6e0f1c6da40ad815a0634086548b9c624ddaa44d535032a63546f0c0070c523a046998ba31bc135e66bc83031bc14d7636186b3052e001c1f786291c1639dc6ed967d26b938467088dc69a330a0c1438d1893b716e42da89da9acf04ec0a08d66a90b11dc6984b399996046c59c8d9a93fb352c15489fc9bf7090411f8dfa822336fc6af8d9912e60442a3ecd1d07ae36baa3dc25f0e6e47a26eccba31bb136bec6a80070c5236ba6eccdd90bd2375aa3cce770bca39baa3bc18d0c5251d61eb8d1c9c230f5c7084d43803201141eb8d428ae715cc0c692529b4f001caa788371b4d4dfeabd8d16808b0114003803910022094000937e9a9f34f46a685e91a9d51c68ec85a2a677001c1f786b30c5e096c99d40db803236f406d8db29c97392c00351cf8d861da48e79376a8cf37840f68df6a8c31da418d86c30d660a5c9bbd377203535f6a3098ad048a373a230c4611af92bc6a338af11b7d51be00380392c0d352e02580451a953966003842d085e3962a34c75d0ec601441548b131b392086aad88209b5f36bc68b8ba31b89519e0a281431b695186c568dfa9afb36fc09c8d7c9b0301240238d809c83) (ReplayFast.packedGroup 6 0x79c2ff8e7d3056394412383df0a6a11bc8ae42479cfa1b043b380450af239bc7288535180631c42c48c7c83cf18ac314868f008a0444ab3800707de455c30c8e5f08ea30446078c0d149211120bec131008a1884a49851103ce1c4c30d803d1c961aec31486b30c5e006c0ce817d0e7627f4c22937d048d05f650494c68263011400d819a822318ac314868f008a559c73b40bfaace3a02056ce7b008b011403480ad053e02b4022805300a2013c35d86c313e22d1c11240ad808a019403480ad0abe01146e980670c5e18a405f831d042202b4029804f00ca018c03481310b4227ec4f8801708e636bc088944b0e6e51d2088c0070c5237649bf40bf808a02b403280690abe02b405f813111fe011405681310c120442098c0451ba6014c028804f0c5639c46ca838924ca395205fc045015a02fc08892592ac904466e9805300a2013c314862b074e08945198a27145228b433495752d5502fe6e98053009e18a431594e9144e291423940ad808a014c02780ad17ee3832056c0451ba6014c02780690c5217dc2f985f50e2a02b44f884731576551c52a40ad9ba6014c02786290c5628c45298a5b2ada11ca022c75d0ece1da431486b30c561d5c2698045015a04440ca818b032238c462b80bf063a1f042d0946b2aba36bc3b1831d1a5e001c3ae862902fa530413f80a90c5604c20bec0070c5205f413fc5e1160d05f60038819290a301a05fc7690eae1d9c022875d015a062c62b8191032a0444269817d06a623fc504875d0d761f7c05f827f1412097ca9a84ff31aa16f469740bf817e4fd20bec0ad032a05f213fd4f7017e3252088c0ad032202b408881951845093e03e98908223044418e80ad008a134c3ae86290d6618ac3ab868f298202a496385a10b3238c43e085532a5604c68b48bc7180e320455a82d9192104460568191026202b40888c22826304440be8553026105f63b487570ece01143ae80ad0316315c2698d9c8263044436186b3053618bc31482f70c561a3c718876925ea345a088c195015b0114269875d0d7618a4359862b0eae02b40988111063a51ac0c98599030e1f04988817d2aba54dc71a87e7164e34ba088c131015a04440c38e3102fa19dc6a1417d921a51a4a0e8e3519ea3692098c0ad008a134c3b4862902620c740c9817d042a347418d8d191a5e1664127953714e9093e18e86bb06ea5c84281417d89a602b409881930eae0c74022875d0ed218a4315862f0d1e0bdc4b994c1063638d40be8e3101522f5c1e641318d861da435981110536093c10a8130849f1b0c359811105361da4314862f05ee04c618d948a8223064c056c0ad1a79043600380391b8e3a046fb93f30032359c218885b0d2502fe73f8dc70bbe39c2056c0bf008a134c3ae87670ed21acc3ab818d18ae09fc23c80ad0e6e123c3e085a2815b02fc314862f26fa02b4a9b84d3008a063413f84790ed21d5c3b3875d18ae38c4088831b000e0fbc9e6810d298216849de9719163236d404082a7049e54c40988dc319fe29dc1cb8af68263001c01c80191ace200441280b71aa617846a6410d89a6011405f818d015a1da43ab87670eba315ca4785a2815b1da43ab8767008a1d740c68c57017e134c056848f0ae6168a056c4d3008a02fc0c6827f0c5218bc9be81110ed20c6c3159799240a02b4086813102b24ef4040952b1982309223cc6290c5e4df4088876906361834a9b847919d63712306c6290c5e4df43b4831b240d09fe3b487570ece01143ae818d18ae134c05f86290c5e4df4361831d11f2168a088c769063618a431598e92aba2824a958d79163102fe36186290d66044405f829b042a51f205fd73702220114269875d0ece1b0c3b48757031a315c05f827f042902fe36186b3052e1aec08880bf0e7a123c073876906360114269862b2a3a3d6481c40bf817e1da418d804509a61fdcb9283748223183431786290d861acc14d82f70221183602284d30eba1d9c36187690c5218bc3ab818d18ae044417b827f863a51c2088d7370ed24e4205fc04509a61aec35980bf0c1a1d5c3ae87670ed25fa498e83d31c4d02fe35d86b30e7e4fd473f8e630bc2371a022c11104fe011405f84d32d821d8e39b88ff063a16849094247a9ee2bc4003803907de371c7138e81319a0064123939484ff011405f8a0909a615cc47f948904fd15ce35987571a6509fe02280bf1412134c47f85730ec64c4413f94928ec75534665457389a6011405f88ff1c621da4314862f26fa063465c40bf817e04460c98191030e1d8a05fc0450ae60c74a358769017e0c5431586290d661d5c3e0955d000e0fbc9e68111032a062c8c38daf2ff62bf41278d811b6a004400380391b0a200442381c91b36369c1ea80f1072e36848938d20822301142b9831d28d602fc31586290d661d5c3e0955d0b42001c1f793cd09a636d41538d3d049e1da418a9537163206349de95310aaa54dc3b4831515e2044459c8d371a9e0f5498d80cf1b7902fe022862f0c5a33e40ca818b017d33e63ab8573008a0c74a35876904be4e6c2d093112f3233e469ec01b032d33e60c693bd077e072a2b9c5731c6201142698d3d19f249646da4d438ed20c54c6a93769a7b001c1f786290c5663a4aae94e91a7a06549188c072a06398a69ec7690cee0c5ca9b8b188ae7134c0228e310ae6)) (q (ReplayFast.packedGroup 6 0x4fc08a8d2d015a154caae8e5b1c1611dc0028c09042609149fd92691821045600097dd015a18ac314955d008a1fcc6ee80010c5218acadb941d28de313c1e0410d800e10bc3148c071812303c6028c1113fe13bc2ee87730da60f848c640f1808a2824bf48b452df6097408a409d808a39dc00383ef1f12455c2378e6900021b04359862b0c5a35cc088813f1656401c72680ad0e6e027402ccc4f00b102a60f18000803711dc06a95e1249213ca00cc001008a05d2000c045000e0fbc314862b0c5e006c00c806700a2014c6e980011b825aac6e28a4714a25404108831d14be162c9f389c4802318d4528400180324a1400c8dd300a64f84027801100ca018c028804300d2006c022800700720fbc3608e771b2602a409a8001094a563412896070abe51e2000cdd3009e364c0268d55026a01446fa80451cee014c9f0801100ca010c03380072ca234c41288001063e0ca41bd8e24811f011400383ef2cfa0a6200cc0190036155200cc0450d661d5c3e38019003618ac022862901e2330401e8d0317020186334923f194100f60228cb32db6340c6444019808a0184237801b0c5618a40788cc129c2023c6e08e690032050c2ef8e75007a393404ec045000e559c6878737049a382a030c01b0c5618a40788cc100c202740988585021a04bc6418669190904be00d806127b20272086d3d927e10276022939680c303c404e810d025e0c740038045003618ac3148cc129c2370473485df1cea00f472683df0096050c00c808f086200e41f795670e6e382c1268061111a0fe4b3e933b299d04be0788007008a006c3158629198253846e08e690bbe39d401e8e4d07be10c40258019028600e404795670e6e382c1268061111a0fe431992b329f248546818cf2821b011400d862b0c5233049448e6881e30274022801b000e00e43148e771b8a39bc00c9479085e050c64789f91a0603c42f8943f2c0e18a4317823b03f608446ef40f1992a18ac64887890c52323c02286b3063a4fec55a877b16310276022801b000e0fbc314862b0c5a1a3c04e846f22ae1424595855314125fa4b7d841b011e2bc41258c91186a39541ef8d0f081a00648ae8dbe813b011400d809d0aa61efa04ec045003603c404e939681e3006c02294e1180e3964315862d1cb60274af680451b8239a40a18019249a006c64a8045192e001c3148c8f07e2370473481431c9a59b423b8d2d0ee621b40b3920b242a320200dc01b01b72fdc6e98053009e27c494284728153013402991ad008a001c1f791571ba6397c6aa847517fe26e200dc01b013b0114bb7401b803602743088dc701b6027400d80a90a02310c9f086110d661aec39d89fd018617540788dd10476389c0a0831881e31d743b48153029a19dc1aa8afd021902a63089492813b006c315862d31761b0435d80f1099a1d9c02285790c3a036c04e80070c521acc317812f2ace1fb439e80a9028e34a423a937d1cba375c31a8c471905051e06d804501e2027400383ef22ae04c4097c6c10d761334022800707de455c72f8e511cfa11d42548bfc81e3036c35d86b3003617eca4c40db8036112c8a08a1c813b011400d862b0c5a370400c809d01b662ec0228e750d8239dc0038e5b085a175435d86b31c9a13341ef84a901e21c4c39e84f1219a22ac32688251be20aa405d8d5081e3011472d84a91cee1754314862b2a2a001c1ef8629195a43343348c5e81b701142fd8e7a813b0114314862b31d2112c70595b707b2388200dc5d502fa079c13f80db0bfe154c289850b0a02144439b8c43003636fc6dd8dc51b8614d4a7c401b8036091ca7c8225028e03ec8c3812f2e6d006e7258821048e53e4112801b0032011435d86c303320a0c0e1809d057e03c4589945116990a0e00c8007007218ac3178d4b2c0e074411d90192a5d036e06d80450c3218ac3168282826318a4315951281b7011430c800707de455c13f817d03ce1fb438985d50d7618a4359813101b61cf4226829f053637146de950108ea302214fd54d023a48da14dc00707de17540be81e70e261fb413f80450c3204c406d844d0d661aec39e829b028e0b5a14dc9fd1cb2118414d8019000e00e41f781dd149e215459d88b108ea13ca06dce59000e18a4315955d01b60b14332829f038e344214fc4611cb20a7c1eb8e08853f02a4b7494fb01b61694003803903ba581c428885310c6230c662836b0796001c14f87d1162224ec46d8390858b36ec6de8ae108ea218c45684f2853f011400383ef22ae18ac724938908ea302a13fc17d03ce01146e0827f0e6e0f5c705427f808a18ac316861904fe0a0e2e3842084ff01146e08e690286001c217817d03ce17541f786bb0d6609fc14f8147230e0bec141873d089a0b5a141c019008a18a4315955d1c160f6471095351626376c6f8828303d90a7e02280191b1e21b4aed801b1b5509fe00380451c9a0f7c72d8e69085e17546b9827f053e2d2c0b38d51247234b214fc045033509fe0228e69000e10bc6c7886d0589079e0f3982b02fa079c2ff811104fe011400383ef0d8218a4359862d053e141c9f38a210312361c08d91ce853f18ac314868f2ace091a14dc00707de550c02291570c56371472f8e51003211d41ef8c0b18060fd42068863115a13b213fc62b0c521a3c0be85d5000e208408895671cde) (q (ReplayFast.packedGroup 6 0x159cc5a890301f213bc22c92831155057e370879122564fec3f78c070b5e1f4449d88db15fe4464607415d974a2dbc2de815d300a16649fd86e1072e2aa20aec5f116de15dc60187910f923034370935327f61fbc2c18c070b5e3f3c3e8893f100e15cc0ed81d9180a16bc3c887d1127e201c2f58939237624ec45c87c90a46159cc5a91f7120660e429f815f02ba115c21384ef115e224c41f84110246452c10e869f13921ffa2f8cb6f0be216649fd86e1181917c63328b6f180617c41cb8aa68be31e44c3b93fd266e30344dd89bd180a1fbc2c18c090a4616d49798c0f180e3f3cc5a88dd12364bdc3b98c648b7b2e945b78c030dea0e5c55393fd300a160c60298b517fa196496d45798cca19ac0b34577875a48245d2457382f247f42c192890bd9154e2d58b308a3705c49af41758f1205d2281c2ed0a05144e37b88fc84db09c4136451182724f7a286c53b0a72424a283d3ed175648545ee441d8e061072266c1792d8d122636f868b0e7100f60fd803d048b1fb48ff403d8b3e133465b84cd0b3e00f4b8090de807b13342cf8b7d0b26322c0fd85d50b062c8c171835f21be32cc1ba816f017e12242fb860b007a16dc2838c3e807b0ebc3c98c8b26664d9c7de803d213224ec9da8433048912262ea84891f7e427c61f86fd0b6e62d43cb9255086e028a266c4cd16fe05bc9a183a31649133690484cc8a0f05bcbc044cd8b06164ca0298df260e133227fc3a515351336a078bc284ff60540e741fb84fe1724b9285930b3e07ec64581fb0b260f14b438761202a50120fdc59d0b92167c2c187af03f61c3c8ff83c52d0e182c6088caf196621ac3b086cf202a31f42918b7d17a232a41cb8a6b24422afc61f8b2304d60314b769827058e062c168928083f716742e48583078a5a1c4358761202a134c27585d503f60e64109cbcb16a6084c5e7427f8b26167c13f8c8b04fe167c657827f0b3a167c2c184ff0dea1332281c205062913fe13f859f196d13ee86f8cb6899b30447638c7c84ff164c2668c87099a164ca0291dd099a164c13f940489db526c5ab427f8b26160c0b78c8d16e2526c49c880504fe0e949388ab289d70e645d244cd899a4824269c399179913362ce920907322f4c5d286f510062f0a0fdc9ed18f607ec63b44cb82e64d1a060c0ab018112e69698bc489131404936447b85e646ca23cce291d4511d62e38463227d11ce5d28c0f0d3e2d82230d291053d112e065844588523362000c0011c2d106e00087248827000425c43f9800242821fac0011ae10fc6000847a87c300046c5430b80020c2a145c00105150f6600091bc879b000459942a380020a8a1e0c0012009024600080908713000471f436b8002132a1acc00127dd0d5600097c8866f00048b0409580020252199c00128750c8e000974686430004b53431d8002355a152c001054904260008108861f000418743198002571a184c001294d0bde0008d0085af00046a342cf80021222162c00106b103fe00080fe853f0004363429b80021db214cc3df08250a0ec5a8c3c84ff1de458b42518e0a0cca126c029005e11a46c1424b916213c2122c87111b60912123c78906d619c43d142459aca028c9a042338c4a1dccb884225a83a4b020fdc771309224bc46d893111d61b34a3988ef21ca342cbb28049047e13ac0fd421599fa05f2109c771309224bc46d87ab0de619ac19088ee82fb1e240be41fb828a460a0f3d2672d8905f6379983482eb189c33588fa82cf50045e5401b885a006a0a3c5b50a3504c659e84ce825f5c7c8b641158aee334a088d0e70e8104362c38742800f0efc00340f78c0240ca078c09b2765036e064905081ab1c2c11940d3828633c205fc77127b502b619b8308815316248d189010e8a114c3a597ef0ac902762cf9052811f1d2419140618b0a486202cc6cf236900f601e97e6808b13ec75740418f72431a01ec6a50d4500662ce850c800f09ac50340058b6644d2000c0db008a1acc3ab87c7000200640ab80a92ac6011468180050152001c1f791571035006602286b30eae1f1c02c8041003200140228d030152000400383ef0d8218a4359862b0c5a206c5c0846f1f122cac0c29007011e3304030803c811f001c7378d771b5a394409f95a080b3011435987570f8e016405487f880b3010400c80be8083011468180050152000400383ef059d006602286b30eae1f1c00280451a0602a4000800707de1da4314862f103617c48ab8f8905ee5fa469d953716322c8c2c38b16800b02a42aa8001008a001c1f7800522ae3e240c7818501e20272002c0451a0602a400080070d661d5c0028e770032063c3e38d2d015a01045868e5b08ee04c2020c045011e54d46ee4019815218ac02286291a06001473b8cc1000e39a421780390c4635cc088813f0262006469684771cb602b439b8e0b0cda023c06980411b1e0164a828a15194e327c6449365102618cc3ca80f72599016600081490d6618b4a65825b06f64cec0968da2803301147348d73027e001c73b842f000200e40c280191b564d7407a8215022602ac41895591be201643494005808a39a400080070c521acc31587570d1e1c4c0028183031e1f1c6d58d2d010a045472d847701aa578440e8823110e22640864115808a2824bf48ddc800b19940228e69000e18a4359862b1ae6) (ReplayFast.packedGroup 6 0xa404085f906ca41f483584bb014641cc7a7853b0a210206040862086cb00e40148fe5026a011c83f85d50bf241f421784071df2032cae681dd19b2581c7a7885110a614ec11d839d118641cc7518cc500a610ec073818922e63eec82c83652b31101e0148fe5057707247c240299fca420430d861d0052038c77c82b5837a3e12071c13520fe032c317884f10a2209474180e31d46020cb0f95d72b7a11bc257906b2bce41ca071d07f01960624b508f4e81033f9409a907f20f2187456b884f10a220ec741883101023eec0df8ef92c423a8c0c48f4f01e6126cab4956105f60c0c18f90592052056489440819fca175483c80d92b32493c77c831f0c3a04840e490651ee20cb40ac903f04aa0dea014cfbb01f23f9483f85f92102158c0148ea30596021420340298bf204847098029039e073415a82bb058900a67f28fbb20fe17e484080e7088e04d42ea80e30a02107c05980290102573c6c89072883f175483f8fe51f76111c2fc908101c614042b181350a1a18d40ee8b772b32213c8398847083e188c0b292fd1742081c62446359fca616c349450d8bf23eec7f281210a1a073a071c5631c9e12940718b771d1241cc25e8ef881c703e409a80cb1df2038c839853d1b22003c432450d8bf242042ea85010dca3054843907316ee18d4286984e814741fc2f286771d4606247dd84bb20e610a429d80a28cef41fc2f281430cee3eec0df86b28cef41fc0a185e501a20774428839d20d6213c41d80850cee3dfc07c959f0d4741cc25dc4bb24b919de0a181dd109e20940e280b71df10e7621795c282db41fc83e85e502860e740c48f4f0cee3be406595cd28a205b47bf800b20f206ec00490808cef06fc0db90811efe14e4288416da0fa41fc0b7839d03123d3c0b685e503ae57348bc8f7f05f60c0c0dd90290c36442c3e28af4873b41fc83e85e50286075c75180d103ba213c42888251d061a8c33b90810c361a9477c80832bae587cade84a5095e11bc835851520e60e74c10917e8cef3a8c83e814320fe179406881dd10a23a0c427883b104a06ec0df81c11efe3be483286770106575c82c95bd094a3fa4835853b24ba41ca33bcea320fa050c83f85e501a2077442888311d0619dc17d86b5037606fc7bf8ef90936020c7a7809f0d770c3448c46b58d4641f40a1907f0bca03440ee81d72102186c35286b3882e3be2352c853118606dc7bf90e30a7241cc9db846f1e7d1a8e83e814320fe179406881dd10a23a0c83c84332c42336477c81bf036e40ea33bc1d702d65e7c0d040c782b2111c33b80c701a2032c3498d7f1d463be412d903f031206dc0de90291e9e3dfc83283030d6919de33b848d891a3dfa33bc15902d6047c83f8f4f0cee5a84840469381b2032c83c8e3b1df119de22395448cdb00bcad8466788de11dc57d906a8cb30adc81f463581960aec77c463399061624650448d83723e12048c48d08825c0c70980e7091a110419080910dbe59fa317c5db30111436130826303ae2ab21b6d33506da4cd498c44cb89963c0484c84ab2125132e2658efd09523bfa265c4ad211d1276286909087fb318c76843fb8bd242720f2c5e10bbe425a0bbc2ff2bd5006600c816f2871006600c82f902e64b0a00cc47f23b61bc43dc80190546446a00cc0b104de4f1c00c847f23b61bc43dc817700625f1419982a307f6405424e875b07f9006623f919b04de23e48ed8259016200642ce81e5124e06741fd84ca8c5b1b841aa462b8dc21fa49a9462980d2593a311d2290af5184629e85351f4118361c18e3c8c133e7484c8329209917c677583291da516f622096c90a2915de335866717e515cea0d844908765ed2298c40b0cde4e22293c03d0c310c162569330846708cc9048bc684670c14119837f1f4d08ce1828527192608ccb4d43058a4e324c29883050a4e324c64a87f7073219cc64b8c8f0dce15ca182c52719260e5458c837f060a32542988c9922d21fdc3c38a492342325c16698771569149e1cc8c97072a2c640bc852728423262293cc950dc20dfc2938787075a0e5458c973f27f6301c2c185991902114cb4f87d5186a0bcc6399163192115ce1ca9353163114c62b9931f186a1c4c2bb8c8108aa1ebc3cd83c323ba2f1cb9285a518e6148c2de8707243e1fe4b1d85830b4262542988c068b7b32543c587130dee0c1464886270cd6618c8ca88f116320ddc3758267156915de2e79693302515ce1e185770ae65dfc64045778e265f422b9cc95191e19cc31291dd178e1ec498f8c35060a31cc3c58523232a2c64b9f82e9180e4544484836684672dcc1738c950f620e5c55a969d300a32043c689fb0f6a1c3c1358c731bda148c1198c8e8acf52341dec3bd0ec240522b2c6cf2e9113be06580d90965135e5558399152511663f591fe88af0b34553421d9806167c6038fcf0aaa1c4c2cc858302ba304c6078c050b4e1ef45fe85d1043a404c0c384571f8d08761e5821c88af1c342d385230f16160c0eb819125ee3d6c47088df01ea22e48dd93b10a8215942048133089e135ca1b98bd01be4794865421d878a42ca0edc36914f90766b1d982d22890576904815c82bf05741bf857718061e44606815f0b06167c2cc8c070b5e3f3c3e8893b127224fc45c91bb100e17b42f581db180a303c29191f703b2109c9d841d98b5e)))) (q (q (ReplayFast.packedGroup 6 0x28c7bf80850c1901d600a80a31efe04dc063835d047601d403e8029010e0b6c7518103210206d48328f71064e4f4441e8841094a3a0c08c85172c3e136c83c410381463dfc0bd907f03223d3c04381371ac60bfc417936f1fea2094081417b80ea01f401493230ac641e40bd8ea485b7028c7bf813706ba064c0c7907f1e9e0bfcaf58ff51ee2158c1104263810a364212dc0a31efe04dc193812520ca14f4110c1b5210105060eb8140829300540a0c35d1559012e0258039084a581a088c5bb016f41cc90e84a90366420200ac23b00f201d403e90591afe096c131903f2052420c0f580151fca02dc0888149028241cc110846f05b6124c835864307be0fdc585888a85b7195483c80d9205200dc81f8049005241fc9679607026a050c09d8f7f20fa3d3c07d88d90eaa190cb8586470cbe339a110d07901b2098c088825b205200dc03a807d00f235fc81f8049047600a4110907f259e581c09a814302763dfc83e8f4f01f623643aa906b0c86191c60e4221847606347dd8221027606547a7422181b200dc024880d1002216c41295ad1df24ef40ca827d2abe3d3a0a0d05904c602dc088825b205200dc03a807d00f235fc81f8049002a3f940a4907901b208ec0a080292c0e17a4964907c828300a409a81430281052682c8263016e01f40148149299a4f4ca0b4149a0b2096c13180b70122190c8358111002a3f94841807500fa01e46bf903f005212940a4851f08de088483983df25ba56a2110d05904c602dc048825b00fa01d401480151fca052428f84910c8a506483f8643022240a401b80791afe40fc024823b22b612f48408ef90bb6032cb039691027633547a78563043f06247dd4149894a096c131906b022240a401b807500fa01e46bf903f0092420c11d8029241e1c0c16d808d06ca4ef47dd8ef9274a20a444988112b5204d40a1907302833dfc628907c812300a48b794d90e060242088d083005210d4218842b20f241ac839916f29b20f8c08840b7a0b200547f2825b205200dc03a807d00f235fc81f804904c6420c75180b70292050484081c7038207247bf8fbb1df2087c21a8431085641e4351906a843f034411d807500fa00a440096131192209483c846f2bae05ee25285168283416400a8fe51d46034412d9029006e01d403e80791afe40fc0248263210608ec0a0907d029b00a499541499fca04d409d8f7f1e9e0cf47434141828610dc2ef9606827f14e47dd81bf210102de83280151fca3a8c068825b205200dc03a807d00f235fc81f81eb0092098c841823b005202dc7bf8135065a087c40b88691002210c21b84312ad241f4835810591b23d3a05bc23b00ea01f403c8d7f04c6096c814903f03d600dc00a8fe51d46419405b8ef9036e3eec09f8143027641f47a780fb02822074433821f063e04120a0cea31232554209fc23b00ea01f403c8d7f04c6096c814903f03d600dc00a8fe520ca02dc77c81b71f76071484080d1210600a409f8853103a077455285df0bc211bc83e9079018a620a09fc04910ce2044a01821f044210dc839831f0c96274c83e40b781a240fc0249083010602dc4148867043e088418f832d0c9619547bf89d320fa050cc37401584b600540d281851df23a8c48c81fe802b3eec0518f7f04b640a403a807d00f235fc81f80151e9e229418189192bd6126c0c9832d105e41fc8328847036a06c48408ef90ac6314a00acfbb0052031c12d9029006e01d403e80791afe40fc0f5804904c6420c0338191031e41fc75191211232021409f814126ee0dfc8938015109a0f7440f817b222206c477c414185f64e04a1f88590ac2578a09fd2d7248e2e8ca3241038b66575a063c0a31efe03e407980811f7502ee7a78423088e110421d907d20d641cc09f83df095e14d420793e31121028e0d681ab1df2028c7a7814920ca068c0d78fbb210203d404381e107060584425884d106620ac6b1905910e612b4257907920e610ec6bf82bc814706b483281831f7606ac0d78ef9210206440c7907f1d46158c064838302ca213441595828053028c0f18fe5028241640148f7f02763d3c07d923b1f09028e05180291efe1754709839d20fa05340f18fe5080e3eec0dd90810c3a06dc77c80cb3012213c41281b9020602ec25284af20e6421cae7879d07d60f340638a02880f00a47bf80a3073a41f40f184070bf20534b3944078146078c7f2907f00523dfc83c861d01b22b5c4278825038a560c77c439d83c63f942ea80a300523dfc2a3861b037607147a2438588922cb2051c0a303c63f921b2c0d101963a8c9de8ef8814700a47bf80a303863e12051c1d700523dfc77c80a31f760d941c290790bea18140e8803d067a2ab21c2c1951d4600a47bf9187010e0e142f99081001212b40a080db0d7641621c2c4d91d46075c2ea907d03f6050c56987412c1e199c48c43658146075c2ea92ba814700a424640a182764f12014c1e30052028483c860520fa17d484085391fca17540518f4f159a0e1441e40a38316065423c8fba8143028c0f18029032a3a8c05181e31fca036409a80290baa0774427885110763a0c1ce95e1014241ac23795e720e6101c8408b7706c9101e0f18029031617cc7dd850520f90e760f18029010a0d960c58fba8147078c7f285d51e9e03cc06c94508103060c7a740299fca) (q (ReplayFast.packedGroup 6 0x3a8c06880a11efe002477c81bf210214e466c405f80be002477c801520fa02847bf85392102072407d405f802a41f403e8fe501423dfc09a80a31076213c06f80091df2017c9de80a3108a22cc420889501ba005483e80a11efe01f47f2802901223cfc835907321c628042f284a520fe502c85f405f81462114459801520fa01f47f280a11efe04d402f8fbb28b641e4048848f20d641fc21785e50a9d017e05188451166210400a907d00fa3f940508f7f026a011c0048ef9037e05b484081190bbe017c2a740a381423dfc03e80ad1fc902060508f7f00fa3f9441e80a3010202b648b93a7043e3d3a040c83d015a41940508f7f01020cb481f80a310a2005483e807d1fca04d40048ef90052384c29d907305660ae406380dfa0f20364b0a40c7858a3cfa040c01520fa01f47f280a11efe04d40048ef9010204fc09440ad802a41f40508f7f00123be403e8fe5037a07247dd84712101028e03e8fe51d460344428801520fa02847bf813500123be40ee80758bbe031a00ac07d1fca002477c8075002a41e42f080c6802b01d403e80091df2005471d815302b241645018f4f00123be403e8fe5005206f40e48fbb2102176c83f80a31e7e11bc2478ea3154a02b440e40a381423dfc839853d05fe4dba03ac0a11efe002477c801500ea41e471d815302b23d3c82c80a3134a55a483283290cb1028e0508f7f1e9e03cc82c883d1062558203ac07d1fca02847bf813501b2028c7a7807501423dfc03e8fe500123be407181bd20ca0f3c82c815901be4204014853d2a4e41ca071c0df210202847bf80a31e9e01f47f280d900523eeca5b959916ee41cc21e92c906be416206fc0a11efe028c7a7807d1fca03640048ef9002a06fc0e48fbb20ca52dc1e7959905f6416418f8f3c814701f47f280091df2028c063c2bb2101028e0048ef900fa3f9405182b51f75028e0a9807d1fca02847bf81350052028c751960f08ee236483540a381423dfc0048ef900fa3f9400a80dd25b2387c221907320d614f4ae49425274d02860048ef900fa070c06f400980fa3f940508fbb01f606e47bf813503824204063802901c606347518083001241e422392c90145038e03e8fe501423eec07d81b91efe0704071908081f701f406fcf851fc9031e0508fbb00fa3f94063908103823e12063c07d1fca41f40a185df01423eec0b6818d082e3a8a05dc13501960c7c1e180811a1220f425280ba815b01f47f281031e9d028603e8fe5130620a441980a127d23d3a050c0a10147031c82c40a180fa3f944c18829107e02847bf8081063e037c00a80ad01460c3426640a181be01f47f28983104a213c70980a1020a071c84080c720b202b407d907d0286044207dc0fb0eaa041c925829a8223177cc0441058142037c03e8a0301f649ea050c0df00fa3f944c1882910663d3c09d976705f60284a188a02814301f47f28f4f02762d0c01481c7210202842ef90792b6641f206fc07d1fca260c06f807d1fca3d3c414810390664fa206fc0b5057a0efc00a80c720b205441bd40c780fa031a051c151002a0dca040c135275101f603e9081036606d415e808101463dfc03e908103523eec07c81b503663be402380150052040c01781e901aa08c40f88ac52052108401b90730a7641f406f94068207014400a8e2b0102028c7bf807d210206a47dd80f903663be40da8047002a108c081907d027214ec839843b087e10e483c908320d61ba401c9583105220fcb2d966902464164124831f231240a499c82c2820701f484081b50366005458181a91f763be404380a31efe03e40148447087a41e48398ac32b5a174c413856102c5037e0438447088641e483595ad07be4aa205dc8490ba6158462940b780a20af2040c0a31efe01f484081a91f7603e4040907d13ee2104415883d106206cc77c929b02823a8a040c07d210206a40da81b3002a055c0a4808101d6040a040c07d210206a40d98149002a02040298e2a810301f484081b320f21ba40518f7f03523be40149073105a02dc2138b37020901f60518f7f002a01f483e815701023eec05d8ef9009a037c71d8e1f00fe41e483984430a7a41acae48893110a235c4228111122e4a7a05dc07d20fa028c7bf8015017614f48398053087a38aa05dc0b5010201f483e80bb0293111c221843d105902ee00a8e2b0102028c7bf8fbb01f201f483e802900a641cc25780bb1082096c9649058817720ac44a95d72b5a28047519079012241aa040c081034a3be405d90790dd201f483e815701463dfc00a802919ee41ccaca8e1e8177069c0d2807d20fa055c00a80eb088e040a03ec07d1f76060c0ef80ba80fb028c7bf853901f227dc41e8e83106221240a08ea3010a01f40b081b11df20e5c88841258a7217748d840bb834e069477c80a31efe00547a780f3117e41e407580bb02074bc415e40158292028c00a4075a4be2b3200acf7f00ea3eec00a835d034e060c7b881771e9d01d60a6801506ba01d47bf80a3155901d600a907d00ea11bc1ae8aad01f205140bd883d024a0c9c29c810282f73a0c418884902823a8cb0f8ef9036201f20a0c18f2cba3d3a08cc48f092641e47a0906a820708848324075802a01d4063c1411fc901d600a80a3018e3dfc03a8ef903624194193883d1062212403e8ea3031e358c7a7407da0ca) (ReplayFast.packedGroup 6 0x19948c89480815b161c35540a78ace029c36687ab0ba21c34bd78bcb078a5efc3c280a3179d029e2b38bd0814b12542d38be48147193c8cc8909018a028c685826531b5028e31386f30cd6193c478919906ee2424227896e81434f2c5c8409f8b4e49da049c38706ed000637287b700020fd2048c46502e217346c14081a1a24d548688bd080fb1734b4840758dee114426f84b280bb1b6437e858b0b624a34498804b913e229c89b803783fe4a1a01acff9030a3aaa019d8d7260500b60fd8618802f234449e892c801700cc1cc801700163b7c0168185006a49c44d3403580660e9400b800b1dbe00b40c2934312a100ce0058edf005a005c0c987c31435005e0058edf005a06140c78ec5032600cc78180511dd6013c76980650042019c00b88a51dc6083c7aa9881006a00dc62689b4806f446c9618335225100d61d18974802f002c76f802d031e3b140198f0300ca018c010806700d209f49ac80171dc6491c18183a5130100b601698471d16002c76f802d03223cac01a8f0f08fa060c76a917500663c0c0288eeb05f60c3409e8ee2806b002c76f802d03063b548ba8e8b00663c0c0288eeb004601a401a82fb061a3b8c1ff828908de029201ad847005b3a2c0198f0300a63c6c0288eeb009e3b4c03280211d8a00dc7718035005a3d54ad891451e621934894974b12fa0e8c52f402d804601a42018ec5009e3b4c17d849b106a239c0288eeb006e3b8c0198f03060e04cc0058edf00a63c6c033802d0c624d1431f8f3104861934215910f0cfe002438980e8806b013c76980511dd63a2c01b8ee300163b7c0298f1b00c600840338f0f084a0f7c01a82fb02f2126c025883504fa0a1c4448211001218c41fb82df08ee44ecc0c917b1e4500d60278ed300a23bac01b8ee3006a3d52025c0531e363c3c212804f1da604cc7458033093620bc41a8839111e207c44488b306da012c793853b25a2154414c85251621012e30983a6806f0a2445240359e1e013c769813301e6014c78d8631246a044a005c0531e360144775804f1da6008403381d7026a00d401b8ee3041e3d5413e863100963a2c87698471d8a068402e8f0f07be01d4121823f283e3cc4004846f08ee3c8c0058eb10c0a3c9a03ac0531e363c3c212804f285a3b4a02ec0531e360144775802d0c7e3cc4121842b197e11bc314404b806a00dc77180670042083c14783d7001100de01a804f1da604d40298f1b00a23bac0328067006e08f40258f0f00ba611c76288a500fa09f441a810b01263c8a02ec0511dd600d40278ed31d160a24452807480970144775823d006e013c769813500a63c6c016842500963a2c8768289197e2034452847d1d063b14795955103163b52025c04b1d8a00d4c23404b80a23bac0278ed300a63c6c032806300ce01a4452827d002e11bc652403580a63c6c0288eeb009e3b4c032806300ce01a40258ec5006a43b406b87210012020477188a504fa042c02e80168103014c78d804f1da6019400e8067051e40f4085805d88de3294787403585f6013c769804b1d8a126c41a8889103e20c401a813500a63c6c0288eeb004600b402e8f3101223b8c04f880d27d63c3c04080511dd608fc004802100ce08449be827d1d1659e41b6409f80a63c6c0118425013d024617d804f1da6012c762849b106a217c01a813500a63c6c0288eeb00ca019c016823d03d65e44101809323f23a2c3188f23084a5934787404b85f6013c769813500663c0c0298f1b00a23bac0118069061a3b8c048804b1d160a24bc881ed10ba109440e8f0f2bfe029a025c09100a23bac0198f03061a3b8c11e8037009e3b4c09a80531e36008c01681951e561f0c025846f01423c8cb058d0f1e1d028621388148097013c769813500a63c6c011806907fe450c0258f0e812300cc781830d1dc60bec0eb80531e360144775804f1da60194031806700d2356487680d70e4206540c480091e561f0c76a80f90122005c8a189fb04fa4e0442c883b274e567c29e8f270bf23cba048c48509220a8cc21403380a2013c76985f10122028405180331d89028e05680a2818f543c09440a381463a2c0488051009e17c4769813700a63c6c0c181911daa3cac8ba826301f23cbc093883d109218340da8f06815b063c051c3d51dbd028605082ff1d89028617d9846813f4fac7874091809e3b4c0298f1b0a762fdc7934075b08e3b12019d37124d5002e224823b0852002c11f8f03001203b44eb8ed30a76112407689d71da603cc39a8edf1ab2565c2ea8075297e0ccc8f4400b8852090401680f11dbe04ec019880d10c63a0c8fc88352ca6204c99684051dc6002c17d846f04ba027c13e91a9042e3c3c040c631162101f6181849a80eb17542f48eb11e45017e29d898e80530c5c82b876125d207d200acc21032d0026014807d1fca002477c80a11efe005483e805f1d460344048907900ea3eec0df816d2102177c29c80811e7e122c835842f19b1020600a907d01423dfc0048ef900ea3eec0df90810a7201f47f285df00be3a8c068844520e501d60048ef9012241e403e8fe500be3a8c0408e83002a41f40508f7f00522a942378f3f20e614ec03a8e288123017c0408e83002a41f40508f7f00123be403e8fe501223eec985945b024a14ec840958720e5024600a907d086601f47f285e900be))) (q (ReplayFast.packedGroup 6 0x3b3c2558f9480770434882803b1415017e24e8f868077013402984cf021a017c4ea806500c6019c3f68069251e05040b181f102f6014402981f52092090c0f1805321b21754011804d00d21864801859d273a0ffc01d417b809a014c267810d00be2754032806300ce1fb4034928f02c607c40fa90d9086a3c5c06780512092090c0a085d50086185407e9003128e3f8a0b1c06500c6019c086805f0fda01a4947804d00a6133c4ea814102c612bc25681eb02f6014c2d9853903f643520b1c06500c6019c086805f0fda01a4947804d00a6133c4ea814102c612a40ea85b30a723c4c0fdc0fd03da28f20eac04d00a6133c086805f13aa019403180670fda01a4947816309523c640bdca310cd628ca0b1c05300a201340f58ee70c9a3c420a0c05300a201340278cbb028212bc2548ecc8283014c026804f1f2612b4765405f809a014c26789d5021a07540fd805f0b5a05ec512405f809a014c02783fd021a07540b181fb00ca014403383a730263c941bd814121b2182402f4141809a014c02783fd00a2010c27285e30bd2050463081911d8203ccad5958f0a7640220fdca3902f705c40bd41d583aa16a42d98a2683ab27c41198053009a0e9c7928549142d05ee1e294a4821b058c0ea81fb1436085c0bd8a23021a08ca0bdca37042e07540bd8a26842f27c40fd81d5144616cc22a804d009e45dc49c91bb03c6527c0e641fb82c607ec50d4203934e081c4c641fb83f608cc0f689f483f70754029804d03f605044fa969120a907ee2ea806500a601340278069144627d44f885570b62165c79283fd137e14ec94e41ed809a013c0f192ea83ab013402981bd899e27520b1c163009a01440de81d50fd2293453481ed0e461ccc92b82bd04ea26dc34f83bf133d07b60268053099e27ac0f6805130ae29840f8866914b207d486c84dd2d16273a0fac051009a193477484ab209907c6029804d21d23cb425590f683ab013402984cf00ca018c027806700d207544f589dd13ca441494789e113ce19ac0f883a713b2152430890e083e3013402984cf13ce279488289e10cd60194031806700d24a3c028874f188a5cfc4b6837d06d2428a0f6c5ad146d07563fb823303e244140338069046607b4029805114b61d3c26e89c72e7e25fc0ea9725133107c60f6806700d24414029805109c61d3c50541ed80ca018c0338069251e16b40f68a311466138c33581ea83db441451641eb80a6013486d84af1e4106f60b181bc83d32534166897e83ab0bec0328053009a019c18f835f06e6132a0dec04d00a6133c4ea823302f7014c03280690abe01342d88f2502ef285c0bac54913e1058e03280690ab6058a0b6c13d20e1058e2cf974c82b3014c02886ff2d09055e37b97cc829b16a48d74149a1b2421c87741419e2a3ca209fc19d30b2068209ecef7095641da08cc079078a4692088c7b5066601e603c91e3006504061b1835f164100ce074803300f301e42e897bf247a11643cc87e9027a484c08c407980b204442e880e90ace040498f870d2f7e0f1491e80c50f0a1e6403c81d7027e0d8c9c7413f87560b9c1ed887f10fa21c443a8331065e048410c81d5058e056c97c41118ba203a42b380590222050409f9251153905061d2811080f30314a13807b00f2107439b92b8827f17540a641118ba203a42b38bad17f22de43f68bef078a316c5ef875f27962fa40628110820305040a48abf029204fc2e883c50fca1fb4bd681410ace0b2402c931f0e1a1ed41cb8bef17be2fe42a480c505865fac9bc982706c608a436281010cae4cac1f0902b050a3aa20a4c3a5027e17441e287e50fda05042b3805909ae0e645508a99153a1dc42a48148829b4e3c1d283990ee2135c54e92ff02934b2c9464141827e1fa45bc413f8ba248f407482c90fd604f62e883c5018a4de4127982681cf039c0594125a81a0e5c3284119818a0f142e8982724224dea085d73f15e50286b9f8b2080b3042c050871301d2116407e85d12f7e1e643c28753078a4c7c38687b5020e159c082805916ba2d5c54187af02310416062934d04d61bbc98a82d1058e453c11c829d005606341a440598ba2028438980e9020e042c22c80fd2f7e1e643c28753018a0f1498f870d0f6a04945c78b87173a2a4416685a70de6099c02c8b6722be1bb49c3973f09ea451ca578104824b1ec4083811915122a2c5468549141a148c54281752e7e29ba08cc1070e26031436880a317062e2c1668549141a169c5b1907b22be116cb9f83f92e0a5134574410b81421c4c07480fb88b208ca050c5d1247a03ec98f80a1021603a43f68b9482171fa422c8b928143174491e80c5263e042c05087e9195a2e1408c8b8d02225cfc5b24119b1565efa050c5d12f7e1d7c06280fb263e03a45cf8b8923c62da405081118a92169c9518585119e475c45c88dd2f664ec2085c10b0ace0202085d7bf0f321e142e8923d263e1fa46568b8517362bac88c86270eea041c2b3891d171a2d6c3d7852305ca244a083c5990e5104165ce8aed15224d5c5cc4103ae4e4b9a07dc7bb01d20f142b3931f018a489c1cc83a5150503c61c8835d062d03a6053856709a632ba053c0a70732174491e931f19664eb405387b10ba21c343fc83c52e1e5eb46088ca90d9e028a071c1791b720a6a06fc04d00a61b749c3944a81af) (q (ReplayFast.packedGroup 6 0x285c36f83a923a624ec46d893d11ea00143b881270dfa1e5c332817a824f001495583a90f1e1b7c9e48631009a002c027817b0cca390c9c487a1229612ac0a28f9f316e0ca40ea90312b76432409388831621049e41d88172826049a0ead59327ba35720bdc05300a21d046fc86b7054505d684d84ab212903364f483a50d7a254a063ca3b0b122712002c0c7019a1eec00287f2807709d40b140058076173c01d87d90fba44143da80cd0f76031c0288043009e1fe4389817502f62cd40ea8c951292297451f8a331336279c2c38795081a3dbc8dc9895000a1394270821b11a2234c2a5880f11ea24cc43c9107260a1a0a0eac03b018e03340ba87dd0f6a1f640bd91050b4a07540b7910500a201340279713076e0af20eacb35040618f40ea82e7135a2f2c4d589a903f6268a101c63d131e26244cb8993132207ee20685490b0e00120eac7710f56014402783631ede07540f8c399134507560f883ab179626ac2a289a882f70194033837b06fa0d6c1e641758ba200ea086d00b12bd034e4f59225139d0336063803b142e033452587f3220a297c3c485cf1482174451a89e90a92103495e8004819b031c01d8053009a033437087e9021a034ca2493fb0b32174c08bc4c930f9034e3f4811701a5058e028804d0e0a0b1a08bc11700a601342e9838f0d8a61f208bc5992625043601d80c7019a1fa42d2810d022e47740a0c233144625d44c6877502ea4cca08bc6e100ca019c9fd82eb07660dec18b818b26850436063803b019a1fa4370801f004601a4086973f27f60ffc2cc852d0ba6045c0298051004201340338e4105aa1a7208bc04d00a61b849fd85992e7e0ea43d9806500a2019c0a0837b28ae390494b82d5022d05060bc83191309045e51189bf1416269c4ab82d913e90436066803b003e019408f806300a200740268705036a07040cd81970b420ec405940cd818e00ec066810d141e173c4fa8233137e28344f8410d818e1fda069c20314450336b9f86ed0b42031c507963b1eaa019c032837d00c6007c0118069023e117420180b12402126416f8c270466014402782fd0602138c4b640c783aa07ec0638cad0fde299a063c03b0b8e07540fd80cd028200ec2fb802100ce031c1ae836314361fbc9fe8c67133208444c240cd93d21fbc4f240c782c600ec2d2817b241a24ec46d92c505f624f447a864b0c061754026806700d203344888921220e1e9c20580c70286153c46388c110c220c4ac9811719b21c7c9b080cb01a61ccc34b40d39d860c3477040c780ca014c026806713de08841bd8139063e031a066c163007616940bd920d05f607540fd821f127a23d430185fb0baa019402980510086013403386650ce219bc069837b063e03340868c1f044204e4af5880f23f23afc434886110820c34094840d0efe088c7e6410d8086581c09a8143021903360b1803b0b4a05ec9068941101224f445386f90c06014402680cd01b2032c25a864d1dcd033602680cd1d0a0c7c17d805307b60ea411095eb1d7e0624c214221809e32ac7b240d380a6010c026804f13de034c9b09606843f252c3f78946828307ec0ea803b02c605ec2d2920d1276236c49e88a70df21e3c30185f70baa01940298043009a019c10f894b13d226043ba837d048e0da4c5b8141222e27bc33781392c0e170c27784551481087e3f7897f06d24b14b1d8a5283f7075401d816302f61694906893b11b624f447a878f0bee07ec10f866b044208a472198b712d908a6c5b8976844317dc50d871300c60144026806727fa4fec16f8f96843f279c533821f2c76295210fd743146507ee2e3803a83ab05ec3dd87c93186075401d81f58b8e27520eac163007616940bd920d127246ec49e88a70df217540ea91c108aa27c4721840d28be527425b8435019e13cc45588252b0507562e189f482f700ec2e48a2282c700ec0b1817b0fda288c3f785a500a601440ea815930ae19942e389e713d226243b888e5270621ba0eac9e114ba297c2df92030ee228ec51698a7138905ee0b1803b0bee16940298051009a019c034817b220a07544f58a690b7e2e9c3848a43146e273c32f869924ee58ec53641d5807617dc029805103ea07ec4f38a670e12075432f41fb803e0074010802303f6171c4f141fb8f0e17dc2d28053009a60cc49d88db03f62e9c4f4973f12da0884c5b41fb8b4a60cc49e88eb0bee07ec4f489b90d9e087c110c6732c76277a10fc051009a15ac26a82c922b2254a0fdc5a5306624f4475805300a20134384865f09a219940fd821782ba27320fdc6cf184e15aa0fad10523bd05ee2fb85a500a601344f08a5b14ba17146638a610f0e60cc49d88db02f6477c52f417b82f64fecc5b897c82c7058c505417b8fde296c339963b14a1058e01d85a500a60144882816303ea19940bd87ef02b21bfc34286630ec207ec3c28a230ee21bf48f5879712760da41b1899512d61b4c8a841fb94da267452b86fd06c62c020bdc03b0bee07d4882806700d205ec3f841f180a601340f841f580a60144b4041f1a10a12ac77d41638bee014c028816314ce1fbc0ea86610cbe1d4c358931527f6258c0f5c3a116410756033806902f758ec34c416387320e944d9896307465054590414180ca014c026804f00ce0bec1b4837d1f063e042558ec8821b014c026804f1f36) (ReplayFast.packedGroup 6 0x144033806913ba139c82790dd018e0b2438e8905222a526c4c4814f221a48344f040c78dea01440269159057a27841d487cf0c9a5102044c46f015209f40028011141e1b3c026800b00a6486c0bd845109be16947308089018e479a044c6f50f5a241c4828377222a02240f7949b23aa483411383ad10ce09a2063c00500a6013490d805105920af40da83d725bd02a60028011141e0134005806300a6014400e806705be02cc00482cd1c82254c0ff80ce80470014008803b141e018c0298051009a019c066802301520b7c0868009059a115c7208953238205fc4ad40a9800a004401d80cd141e008c05480c682ff170c0f640a99446164c1cc80a92fda26aa054c5830d9a46fc0bf80a9137d05fe029804d0b4a133c4d181e307725be20bac053009a271451d80a92382169426789e08047008c2cf8a1a8047008cc408a1a8047283c031801d0046019c03482df01660024166845712ca167c96b84011d6505164f48117a79e033a086c06300ce0b7c4b482cd0011034e0318053009a019c16f8009059a33244a940cf80a601347ab8eb8819b167400280c783c62fdc310404380a6013426496608077004400280cd021a00ec063804313c9031e91e80c701fa014c02781b50ba23e448549261216d031e07e80c7019e013402783c50395033e33a8b4900ca014c026804f00ce01a40c6818b03824c348c28f66819b0014008803b00a6013400583c50379031e4ee80438ba21b7201dc3a90f6a018c028804d00ce0af426486370e1e1a0414f401180a601340638011008600ec264987d03e1010e00880c7000a019402980510086007c026804f0016045c3709353228a047c7aa80d31f2242c482390a91ea640b4067842701e604cc06640d3822e034c3708053009a13241aa987d13460eb44f54117809a014c08b89e882630eb44da4011818e18dc2648355000a01340058053037a05142528011136a04c41d6817e82ab01340058053009e05520a2c0c7000a05120aad8b91f310516029804d001606f40bd921b094a01940338155220a17242e7926f06f605d4192814482ab01340058053037a486c2d284a502aa078c2e1984302b605bc35e816304ca08044d589b717ee470495689a084031eac1d68a37148625a41d58455293a1b6c4cf88d12ea2056453041558ba618dc0aa8a2303f70eb44d341bda16212ac854410d80ca01a42e481e30ab6187a069d14500ce01a488286952225031e00280c700a601342d2921b0379031e002806700d2031c08680d302fe44140fd89e92226451434a41fb818e0434069817f000a0044098ca6724de04c44ce417f94da00444f5417b809a002c0298051209612ac82740d380a6001402680c7021a0f144f5921b036a0704026800513d6014c96f8721243629a43b887ab00a2013c51b878b01a6290c2e992770a4617544e792ad0a8e05ec7298f9920963f0c29f9599065622da0bdc04d000a002c02784ab1f3e493c7e240d3946e014c02689eb243629a43b8806500d2170c526855d0a922d242cb80d2828b080c4cd4131809a002c032805300ce0c7c1bd836302e90436063800500a6013436e987d08ca04342e8920314d2273c5219277146d0436026805302621b740338069021a451451191050d2904362e88a6c818f001408680c6824f290452589c3120628d2086c3a924060134029987d08ca04340934137947e272c8d1920d0fa21e1489e4127942e4d9c50d89bf234627d2086c04d00a604c43818cc700a2019c03491450d2a5ac433140c7818e2754008c0050dc24d4c8a28f5500d2008c201801f00ca047c026800b00a60144021804f0022033c2558e9b1f32412c862902f026603cc21680cd847a204a008c0cd004601a42018f552192004481840cd809a002c032805300ce01a40ac83790ab605d40bf90f08023014c86e804d0016014403380690d2a43ec0ea8010818f0014026800b07520144027806700d203348e9893d127623d446d8127018e285c0868a57026e12ac7cf904f065226740ac869502f6297a09bc05300a2013c8458b6b133a056452f410d8f0e23b4002804d00160ea40298051009e019c0348145021a199434a87a102b205fc25584332096422c1208943026d05fe0298051009e43747cf904f0a76259a086c05300a2013c76d9857140a294480681371f3e413c19489972db20ecc0864137809a002c02980510086013c06784ab1f32412c845813702fd051647a87ad000a0134005805300a2010c027806700d2192c29892ab0d2a3dcc09b817b128a05140ea90dd019e129c919880f105221840fd8005009a002c029805120961d04010827d040239b49be929b1d6907ee02980510042019c5828211156e5d441408e6c83ab12ac326904e828b05149c4417b8cd22dac0a2c4ab21f5031e1d491d31272201449d88db0dfa0134005806500a6019c0ba80c714ce051452e815906f50516032806700d2192c34a87412e0a0e641da89b2818f019402980510f0e05143b887970cca1d0435b98572e0a0cd41d28399018e4b141da89ae818f29444af8bcb260a602c2c192fb018d0516029805114ae0e44962866530ae297a093c3a923a624f447a8127000a4f2452f86df02f6433c51a4127800a4f240938a5d0ee205141ae8363074a0da44cb895f2f4225f20a2c6df0dfa1e5c3328e44824f))))) (q (q (q (ReplayFast.packedGroup 6 0xebc0e594a5130e09d404140b780461f243f9806700ca017c1be80b7135a2b9cbfe40b780be008c3e487f300ce01941be80690abe285c572893713e1017e05b83bf00bd02ee05d8fa2816f033401187c90fe602dc002806500a6013c8548f912ac642dc50d853b073226a2066c023016e07ea041c051009a01a4163816301ed017e02f8705000a018c03487110a39017e02f80230f92001492b8edd019e020c06640cf809a002c002806300d209f416a81ff0a3e14740588d350665033605b89a680bf09ac02f40b980ca014402780670fe60dec831405f816e008c05c805f136902e605b80b907322542064c951040e258a05cc39f134d02de01a93428087021c78582f4807702dc0024035806a05bc4d34035807600d402180b9072a25ec4c0858702e225e2063c26b05aa1c1492b40b9817200ec01a858300461f24010c0050042019c98a98810dde56043d287370e4e4ffc9a440b98172010e01d80350b0600140218083016f1f0cb9f93fb0e5a512a041c399072e259202fca67040e2672021c03b006a160c9fe8171257900ee04180b7006a160c06387ef0076010c02f403b800a018c034973f00764fea02fc17102de25e41ca89aa808702dc01a85830106031c3f780050c2e2fdc2ea815b00460194033804309ee2ca40ae93fb08a60df402f85b513e1017e01180c9028e017cb4a897e8193014c0268a3312ee0da484e8fef2126112c7804043816e00d42c18083018e1fbc002861700ce0194034800500c61464b9f837d0dda014c028801f009e1f1cb1d811f0ea61d6c3b7869929420d5c3308042818f001403180690f8a44ac923803a816f27c40b7808303da008c3c8815b000a078cb7c83a9016e13dc4fa85b50a461f4449c91bb0ada114c4e68399134102de4ed80c68107056c01185a50b8e05c40b780b70106031e06483ad0732290406389e8819326ac67289a2816f05bc0e081710b8e00142ff85a5006a160c0ad802330ba620405b80c9075e0eb4a248986819303244d589790736256a064c0b91346031e466978881730e541cb894c816f26a41ca8976810702dc4d44035806a020c2e18035000a020c2fa80b902de034c4d540b9800a00d404185f50bfe171c0e0816f0046033401183ad2175020e0028035038205c401187c90ba612fc041944b0b4a02e4906800500a6014402682bd0e6a615c50540b9804600d40e08171035216940ad87c9000a014c02889392376174c25f8083289602e435386f90ad228ec32f87311d624a6450140b982e2056c91680228107001427c80a8806b031c0eb8183030e033c0d38053009a013c01a8f5121723e3c8528f050106032407981330a7a12bc9df80b8819f008c0b8816f0752014c02883ad135601ac066c9a3316a26a2063c15b00460014b7c817102de0ea406389ab13521e44291890b0faa408c37a89a3135a14044d840c7adf20ea40b8815b00460334063859f046627d4811852313e1031e1d48023019e031c05b40cdadf20ea406680d3872a0e5c4bc895b27fa033e1cc8a40819b008c06380b7072a0e5c4bb93fd12b1031e3c89308816f0e6451a405f80a6013c02f40239446008c002804d009e02dc2ff861725d902de05b800500c601a428e80df0e1a1f7405440b7800a1cdc1e2804d016d008e01191ff144502a6028804d00ce0af4163826b23d102262c489be8087282c4ab8a17141e5bcc4c6403b96521462011ca2300c600140348b790a2e008c2cb858309b208cc4fa89f113aa232c50b402396f2008c002806300d2147401d89e9220a297c0298051009e49bc4ce8a35081a412c7cc832d078a42a201dc00500c601a428e83c511ed008e11989f10f760e9c0088ccf2f96450a008c053009e33a2002c005002200ec50780230086293404489eb09c6014c86e815500ca01a451b853b0aba43c2044c03b000a00445078043021a09ac13e8023149a01340058053198e1b7466483230b4a29944e78a430d9e16140ff889b0a4628da021c023000a00445078053009a033c0218cc9011202a406383992fda268a063c043000a00445078023019e022405480b1009a11bc08b800a81531b34031806705be034c00482cd12ba498c4ad4089809a014c0218cc9019e008c00280110076283c04480b101a6174c90d4089809a014c0218cc908de00140058069029e0512021c0cf004600140088a0f0152031c09b8043019a022410b404380a6013436e96610086169422783a923aa24f449c88eb2376085c36782c90dea014c028871d0ad61994b408127228a33b209bc0a9019e008c0028011141e1eec36689c302ea033436e8711008616941d487e3026d033606689b882eb033c01187bb13860044507962901122702063c0a904d6033c01180050022283c0298051009a0af4720915930be0ea4358817b138605fc36681750f1e4724063874713ba1f5451c40c7809a014415e83a900a639040058c45209e437406381d50b6217f20bfc005015209ac028804d30be1ac40bd80531c82273404489e882f700840338d7b052d053e2d08496819f00140088053009a283c067814f2436008c031805100ce05ec2cb931705be002415e83a7059a06d45a4895c82f7033c4df414f80a601340a78cdb1371053e98b80d2819f008c0028011141e014c026846f0152022466d80cd8d9e1bd4032806300a6) (q (ReplayFast.packedGroup 6 0x138c51785ad21de30242e780070f7a160cb1d40fb843a4ff2037d1ff00aa03f43898233251248f42e88bfd0a2a01ba071d7390c41015602a8c1103da300c0f580070a461ebc02a8c1103d22bfc0f28c0b0c4e30340718b61181e350407d41eb80aa30440f48aff181a07ac60985910fd2038c1198b6106be0dd40f741eb83d601560f4805483db057460941e9ae022e940f480c7818e304a0f5c15d182107a60bc8c0d0732508460841e5981a07940f58c130f3207b457f8c0f16c20d840f48375285608cc0f7c5552512427a0f6c1ed03d6286460941e98fd207a20f6caff07422a9a0f5caff02ba07a61d18c1083cb30340f28c1103d2057c60941e983ca18ac60841e583ca07a460980c72f3a2e920f4c79931b207966018c0f0ee205e400381e918261e64a158d27046630242d386d303ca35b45fe41e9818e5c045d241e58f761e648e382330aaa206c2d192890ba243f2063c15d0732304204bca87040e2af200ec3bf03c614042e396ed23c205ac0ac4007a4122f1400380c71916007455993fd2245007690483971789001e6448097191a001c1198459003a322a003c097191a1754003417b84d6019a04bc58324122f143e48787075a05ec49f88070732322c2cf82330c821aa42f685a1012e15d20bdd20909721e1c0bd919e818f322400e8c8d018e482425c40c78732031a0ead3012325007600387bb18e217241228c8701d230cc0bf8c850e0e1e6400e417f8d9a1dc4c31840d2332085448483d31a1500768e89404800f007400381bd02fd0076320801d02ff322c0bf8bc52e2e0e94559417f8732322a00ec1bd077600745e240078f325d8c643823318e217446198a2f1906001c33297b524ba4a9c0bf8c8a800f30cc64382330c8231c43c5800719161e84a369392800f08cc6438c71186628bc64184e30c8203f43be86e7078a0eec0f28bc503aa2dc4003847b221a5a8c1f582d683ab0c7c1d58363211242d485591b7068100766448c8701fa31c41e28c850cd60754b928b71075600720eac6f30cd616942e881d51865079663883c5247a487c2d285d1190a30cc33586fb03ab103445d92d4837b0f14b464119823203a204bc5d50ee6320c8a280970fed05ce2d784152706483204bc77d0dc2025c3468c890eea2c5c9a987e90e6632340b987810c920f9c6448775162e1df43e381bd178a12e41cb82e900d22aca0dec2eb1ac20c7418a84cd03160cfc1c6417399121dd458b820d15660e5cb808bc4812f1b840de8c890eea2c5c99b8ab30fd21df4c0c86e1012e0e5c063d1dd1789025e6468c890eea2c5c25c862d2686025c1f28173018d06f69a98b170eea32220bfc7bb19122abc38980e9078a30cc638864125aa603c64240cd819a00620bdc6f90dfa32141798c32825304d492f812882ef17dc016c60b0c1e181c01641758b0e1dc435040e38fd2247a002c00501c500060028000812300140484019800a00620b1c00504d90566002847482ab0014244414f800a0932061c00501850516002942282830014a174137800a1a2a08ac005022901c60028070826300142874127800a4db208bc00524f1043600284fc808300140204101800a1d9207bc0051ae903ce0028b9681cf001471640df800a38aa069c0050a99033e0028e1a819b001470c40c9800a3412063c005041102e60028d2a816f001470240a9800a34fa044c0051bfd020e0028df280ff00146f74069800a150a033c0051bd901960028dea80c70014177405f800a379a029c0051ba10146002847e809f00146e5404d800a36a2021c005121900ee0028d8c806b00146c44031800a00c2011c00500fd00860f283fb2131007ea77856908a6300a00ec363216a089484440118dea435a005c6cb2c7d00164f88005004200d42fc85ff0bea00442e1801d0016286c04489f480170084002850b141e00d40108023003e45dc49e88eb000a17fc026800b0bf21bf426c8053009e46740ff8e470162255a00ec005004218042fa85ff00460194028806730ba620400e92a506fa142c3a9875b00864a4c01d4035806a013402781cd0046007c2dc8021000a184c30b8053009e44047d490ea803f008400f803503c6013402781cc803f07d4010401d804200d40028065003e0074c2e9881023e039c0cc404380c6019c16f8009006a01941be81e9008604041b489b30ab2266a021c04d0016013c7df80431f1500ee01d896b0736253a01dc37f040e07ac064402180d2008c4c68021040e285a010c02300d2017c0108599006a1f2411989a713ea16ac50b934302810086034898d0046017c3e4803b040e0e5c0108962807700ec1dc89a6807700d402f912f134e020c011805f0076081c7f84083931a01a600280831416017c011800509b21be43c780b70076160c2cc823302ee01a489c87cc80d316bc2d58a2480bf00d4011800509b2018c026804f00d2017c52580b90106297c37c878f0152031c28b89e90b621f3449f8807077e0d6c0e5930f03ae333c2f740c78046001427c89cd00a6014402692731ab6031c4da813114820b644b240a98172001403180690a3a0efc38880a88107018c029805100d25a140ac80828173017c01187c9133a0ebc53380b9040e0ee44da40838e12147202fc05f010602de033806506fa0144027835081070e6401a8023000a013402780b70752) (ReplayFast.packedGroup 6 0x1c3402097df00871c340bc972b1d32118c01a80fb1a9204243f383c300850106138804080b31bbc00c93fb0b3e08ccb9f801709ce0872020c467053d00a600b871300520a34af9870f0ea100a6377801927f6065404d80250b3e08cc2c1973f002e1c4c18d831305d2089499b802905921c3c9a4844f043a1b3c27384811142243ca8a869a80531bbcafd40258dde00649fd973f002e1c4c3cc8707004a5cbc33195e7087e4b9cb5796772f825e92012c05910d61c1c377801927f66014b9f80170e2609f43d9826b02f64714116823700820aa4055829d005203ec01280950182041406f81d70e26167c2b982c90b4a08cc2c192e3043a1b3c27390450dee4d6c0f241058f32065c671830a80870c34a0e8043032d03ee2e8846c80531c4c2cf973f0ae60b24116886b0b4a1e643d983ed07d20c2c18780290cca167c1198583043a139c8a6890f100e409c2f740ab81560654af9811706260fa4a0e92e080834714135805910d61e64377801927f6167c11998052e7e005c38987b3269e0a5c77880ab03261304263846d07da1554187804080b31e64377801927f6167c9a980170e2653d4bb1404b8ad2114c0194019afda00640258059000d0066025801901f6167c98a98c7191903ee02580170e260762037c0df0521012e00b86ef03de07c481280fb2d1600cc22984e7141a01bc61886f70b5207a4471804b0bd501be07d810500dd03ee085902503de005c3d9803326065ee4199876f03f203ea085c01902be07bc81281f1002e283437781051862042c58a4105878a1c3cbdf931f2f5a17443a981048217283427384530dee07a463a88d1124619cc085814c83e307bc2ea80170e261ecc2c18585262a58ec8cb80330ede5ee419981f922fa07c464f8c3d0dee138c47486652e5e54520f8c1ef0b0a00ccbdc81f90f66005c2c1963b06664c543b780fb83e22c2458d86f709c603ea0f8c01703e21b2c339863911aa0e54484863b176107c61ca8bc883df0064119859f31021fac0af41e991d6227c36784810e3a026c164934e803300645e78ff1003300642cc90c30eb2005c3e487132ea6465a00cc0170dea1bbc00381e90c4a1b2c3398773003243040f7893d11da23ac75386392efa15aa0f7d787297107a63e4801700de2f2458d8207075a1dd41b48b751a2a1994a00951480df01bc00bc01703d207bc2cf93fd03da58e40f7c017046507b658f8395179907a672b823283cb3c7406d8eb6837b1614019404ba0020e54328402180423fb47f585dd1fdd01067c68ff70bd23f4a00bc04b03da005c02081bd2fda2dfa020c1eb0081056e1b7820b1309010602091dd037a1ab463f815b2e7e057ea318bd282b71e2c0ad8b25072a0da45d78beb00c22f020adc6ef27f6160c0038c4103d200ca020c1bd1969005e02581ed03ca010400b801faf8a00ca00bc007075a3c34469837f037a1ecc0f792a318f6005c0f88c30802f16ac23783ad1e1a234c2c2801f02b64a8c454827d0dfa1ff433c8017250e075c36a80b5072a31d40e681d120020d349a5404183da001c02586ef2f8a057c2c281f5179e31ec020828283eb06f4bf680070b0a19440f887fd1761079602585d503da06f437785d303ca057c02081f1800e161422981f117864a8c96d88d30df23c345e582f32db901060b7826f008107c600383ad1e1a234c0f581ef800e4a8ca0741ed809606f42ea90c30b3205c43ac81450af606cc0da922683d709ac16a83bf018a48aa0f2c5a12f850166861859902e2173c3ac857a8097012cb8b8bcd0dde0e5458f973f27f660142c18007195a00cc0f585d518f215549b181e5264a169c7358d6f193a30ec3b993ab00b107ae2e88c79187607a626e88ca83cb00cc6568c7926c6169c95188cf23ae22e446d88dd276244642f58409163e136426e92e72e4630ec1f285d13179012e0f285a103d200cc658804b1e1a234c992986480970ea41d692231799005e37e804b002d07a62ea81d983b2001a0f2c5d5232d07662cc919681ff03fc08f410b8e9662da07dc67311d103361cb87ca8033006401987130f925f82063c397179d0066019859b0032031c066810b01f64ff457983ad04d61bb4b45887682170e5c08540fbae7e29d2066cb21179e4ff41cb8abc818f031c1ca8bce818f00cc06383690eea345433586651a2600cc066940101f65a2c5e440fb840e5a2c5ba40cd80665a2c64d40c78dea1f241d696dd179e0da43ba970f1762163c00385b70af21e5a00cc0c7019a03ec2cd86ed27f6006458d9303288e1d6cbc940198b361bb49fd836907421f1c3ad97931a26006455b40fb8b361bb49fd8b2100320e8455e40cd818e0b3407d80cd157903ee166859b0dda4fec0668ab714ea1dcc33991dd06d234541d78a86818f1f24037c71303b100ce01997ed154e0e84b808afe806700cc239806f23ba2e92037c0c7006701bc01987eb1822303c60180550e2617240748bfd02fe302c3cc870723a213aa019c06f00aa303c60180fd0e2608cc3fc9289006607945b0836301f653d484e85a70b5a001c0838bfc81f7303c0f28b6106c600cc119928900aa03f484483ab306e2e92019c1e5236e0154389941d0a3e0dd4119806f0ff203ec944805501fa1c4c22b80330d222ff4271907483cb08cc944806f00aa1c4c3fc8c0f180603f498f8bfd0a2a))) (q (ReplayFast.packedGroup 6 0x55c10481dd109e214441d8e83010a3de474788371ee902160949569010908267b093e51e75081e7078a11040e3d84af58f3a840f077442a88b1040e3df47bc8f7b086613cc278933f0952579c7bb4207abd604a4042cf4b0a723d3200dc085003507ce303800882db05b4540896083cb05dc004417f80ce0022074c7f100ce1fe205fc6f72339019ebba81f30fda1fac2e480e903ca019c6568b7b179e30f465383ab078a31ec07e840d03c652ac29380070b66520c853406783ca1fb43f580e903e6019c5e88bcd17622f2c0bf8bc280cf1c3c0f287ed0fd603a4bba87b5040e0e645be8c3f195231f41b18397081a2afc10a826b0ee602fc0338ca0840f0e6465741e58fda1fac1e281e48407406c1cc83a5152d080617696c5040a0c5412a84cc83f70d741ea8fd283eb5c6c77641f38b920e2a083c10721223e1c29a8f8083e33f4c1e58fe683df1994a008ad881d703ac20d84653079059e332857702cd07a612b891483cb487c4b8886a83b3097c7b141d78ce6127a0acc15923c105ee7a983032059057e27c8cc882af19b4a5e40738e2601ca0a4c589000d04d60c58070824f0544b964117ada6306ca6a8c2e821731f42c198b5187d04263479020820f048424e40cb81965732082c5e10609029e38980a682032d7c65b4047826a03e402380d9094503ee12c8fd12be607cc38282ce8183001c2c48ca8814b032c799403f81b24f0a01bc2d50a2a005cbf68233006e1fd401f8055179a005c16a827d0732343463485b109ba0eb487c90b1054e0ab40da81c1209e3c8c05290111f8a0a3c4c1903110520e5442e9380807f00ccbf68101120e241445180c11762201444e84e71cce1b3cbf6801704fa00fc79181ff239a44da01fd7ed002e02d415880750b622fecc67803f02f62f22060c0172fda040448380c109ce398473286cf01f642c4082845107020dda082c3ad073231ba060c6f50dee03041cc8bc08203139cbf682c923ce57d48a686f5167e19945e0940101f62db41d590b081f7139c733801704fa0b2415682af1e4602940ff828b089e03ec48395f50732030207dc4e71cc21b3c3d8889d0902160c2c580c106ee0e1c7e2818503821762060c6f50dee31ba01bc233002e0b5413e8537018200dc60c8c2b182e300407d87bd185903ee00b881a806f00dc6258c6918aa283463540378592137401b8cd119be16144658cac806f137436786f702ae241c482889d1146322c2d4803731190306bf6803301570e6400c40a59e8e3ae204fd1cb2802443417983eb0831026e2958030812b1dd41d683691a29010e3d784550a2500d6592802d074632da016d209002e2b02012c1012f510066012801917a100960218095006a1fa4012809b09ce00b45ee85a70b5a2f9c0838bbc805b025401a87e9004a026c36780432e4a00b423783c52ec621ac3c28bcb0de619ac38c89092332236c3278b4f06c619443d3409b814a2f6a012c0350fd2010cb928095003200b4237802513e61454b7a87e91796026c04f8bdd177a459c47990d90cca15dc92e92a681372f2c04d8bdb16aa0d8c3359099044a43da04dcbcb0a9243bc0a480fd081a2eea012c02500f1010e2e880350032026c04f87d9012a02ac5ef98d9008502ae01a87e901362f3204fccad0fd22fe204dc09b006a1f64c6c409b8136025404f801717ce2a845ee92a311a223ac2e898af1779027e00c8be917be006404a85850d9e00d43ee87d90b4a1c3c95188d102322efc50f8a6b1795026e3898035005a1fe404d809f0b9602542cc8af317862ec46338a2f1791027e04a8007141a2f0a04dc713005a00d43fc80250742025401a87d915322834c6c8a9a80332f0c38780950f76046400c8bbd0b5a4fb4328922480331dc42a49329003224bc49488db23ae4d049518b512f9e2ed204ac233005b00d43f5802d2e4a17042e28bcf17a22f0c003901d176100b601a87ed2d0e1e643ec87db005a2f2c3f687eb179e2f445e68bc3042605fc2c48bb12356001a02cc585046500d62378bc300b247fc91e83c52c822de42e7921f0ea600d45e582330a9250844f9851528862fb44f98bbb22a62f92037c6690cd62fc202cc05916f22ef202cc4a523fe600c0374035806a001a00cc7710a92006201ac05902322f0c8ff8035012a027c5db40958ee262a45e14035806a2fba02ccbc302322f9c5fc8bbd0b660162037cbbd17ce2f0c64a8c5d0ff62f2a02cc46f0a0d010e5f4803588de4fdc5df8585119500a637d975104ca47c200cc5ad2449005e01286ef00324fec2cf93530d5e005a012c6ef00324fec0148761004a082ca2b831b032a4482012c0190dde0094014879b012a5b149fd859f0466005cb9f821d09ce15549a987d70fb61d8438984cd041a1a3c1359349057e0b1cb8382d3098a00d418b941d2642147ca8a8058806b047408d8127006a145422640298e1e00a2020c195063500a601280170e261ecc00c973f0dde00a404a826b079a601414f806f0082338c0158d4905ee010c19d95f330e60dacb924095a29e09ac14b916b04a61332037c3cd04d6118202cd0af201d00a637780170e260064012802901365cfc9fd859f012a0164c0287b3090e0f14b95820b2e0e1c4c34785150aaa4424948844d061e01ba04dc179266e0834b7882610529025600c96c500526014377973f0f66) (q (ReplayFast.packedGroup 6 0x148c950855325e6234c48d911d1e1903369048397179100e601e9209002e00e453a40c781ea632c08940af916e22e48dd893b12061a9c462406d805a001a02dc1fb03e100b601687c900065fdc02d8017007a0e5c53a405b80da00b43e480032fee00f4579402d815e016c01640af80b6000cbfb40a5818e2af2051d0f30fba42b204ed0b7217a177c7fd4097875a1ab204ac58b00a902160bc8b2080d7148c3c5862725ca2ae202dc5cf02e21664024c3c5242d00f61ca80170742482454b40138466000e22c8e570006469c2cf8017002600f40f186210c3a04fc2e393271b3e012404e4013a412005c2cf84e9007a004c26c803503da22f41d68397156e516455e404982a6038a01ec00330b9004ec3a80038006019c00b98412412000c0338bd28007004c1cb8003003748245e740118f2216e40084013802e2af4001c01700061fbc0bb801300362a7cb1d8ab723ba2a3c01e8a7b009224ec4728495159e16d4563404985c60ebc3b987870f5a21c446d88971aca4d042998ac6807b5c0454f401b8fde004c00181772c762adc3c380670f661a7c1d68395151e29ec17481790f8e1b240f7809f1a8a2b6c8cf40038fde05dcb1d80130006005c1d694b9127a23b455b86730ee630a431c81f91a260d7404a8a75130a025a001c0170fde05dcb1d80130f0e1eb43d98ab7185219cc01e81792ce21f1c358804905d2006c0019151152660cc484809f077e16941b38bcb01462a52024c0492e022a0a024c363075e344a01ec7ef02ee58ec0098ab700b600f41d792090091016e8ee80130f0e29c41b487750af262dc68a938d1246246c1d485a511ea44540358bcb05e6016a035cd6b00b72a548bb8a988093005c541403da88e076c6894013a4120e5c3f78bcd072e1fbc0bb801306c60ebc689963b24122f22009c049075260dc1cb803d00260e8457140138fde05dc0bc9635009200f41cb83a9059a1bd413e87870f5a1fbc02d8013124624f45ba983300d618943b9867303ae51fc35884d506ba2d54329831512120b84297406b96aa45dcc178b5100fe13b202dc6d1059a1bd401e88eb0e3619cc0098b7480930b3401e87ef02ee511cb1d8b74807b012417491dd007a09f43f78177077e0e5c02d85c7018a4fec5ac949103b247a202dc7b3013e2f2c5dd9373241a24f447a8bdb220e319c0374049a3ba00f43f781ec807b1fbc0bb963b007900fe23d8bca807b1b443c3803d05d200fc33984d522a2242201fd1dd007a1ecc1cb803f0752027c0b38bcb09aa24244829199222a05f4bb99833081208642d2806b177245dc5ec403f872e1b44166878702ce468201ed1dd019900e61cb8af280370ed4b1b40138fde05dcb1d400f801e17dc004400f801e182c004400f83e602140f185930b3e16740f2871302fe1754007818b031a06e40db8e0f0036004caf384cf02da310401e8fe11d2a3b5c01c922e807b521c917803d00720f2c74e403d87963bb201cc3a501b5006e9d18fda8027004c7f08e951dae57647eb4013a742004c44c885703ba050c09d8f4a802713c41e581f4801f02140f1803d03ca167c2ce87130baa006c00795e70026050c01c8fb91f6a4e1401f843310aa01244588e9309e500e62c9808503c600f4096800f26d2006c2ea812b0072381c02d83cd023e3d240fe81291de5016e1a683451ed100e62c9808503c600f4007801b0baa0794389859d2bce004c0a1859f01b210cc0ee885110aa3a0c45884f1094a012401c81c300b602941a7879d28221ae48f740a5825a4da41e6827e80b7380467d8d1e8073175406c871303ba215445884f1094a04ac07781d1067a0d2c01c9411045e245201cc0d90baa1e7c81b9607007229e2024c0d90e26077442a88b109e21294af3812b032a02940e8833d069a0d1c1a59057015e40dc01c8eef095a41a201cc0d903ba215401c960700b6012477240af887e1064a0883eb289e08bc3c18023053602bc55140a583864ef406e86e530d61c140f4873c802741ec83a8dd520ce3edc9d080a509e212b400940a5915a2264741885719f60774750813b032a3d2a007c01b03c602140f287130baa055c007907b20ea3edc83784a9084e13c445588251e3e004e77a81c30796417a007c1e3010a006c0ab81e50b261c4c0bf85d5028607744278855108e22c400790771f7241c421984f109e604f40e19061002605941d68c8c8027167c0098cb7196a49dc63f4013894a4704085400f83c6021400d81570baa050c0ee885511620794389800f1f6a3ecc21984a909e1003e2ea814303ba2154458884f010a0794389800f086613c4254816d03860f2c82d400f904a02140bf906d0852029429a8ef318fe070c82e83ad108e223c0b285b7081e003c009816082af036438f812983864e8a00dc08503c600f42c9859d03ca1c4c0bf85d51fc23f747ed8fad0866006c7eb95e71fb212a429a8c7f02ae13c438f81c31faa47741c181291765055eaf38fd91fb63f8445788ab11262094423966b1e3e003c0098ed702c2070c1d68fd480373eb47ed815702de065400d8e9482df10cc79d93751ffe001c0899597106a16cc12541578e3e070c7ea91dd0706001c5e185b517a502160f1859f0b3a07942ea81f3007a0c7c042945c82531c0ca4093d4810b1c4c0c5818d02de2844707820705f64ddc13e82950d7e) (ReplayFast.packedGroup 6 0x17403f8d690b0e00cc5e7804f012a1f8a03fc037000d01be1cc8bcf00ba0e649f6800f006e0094868806f009e033c5e48d1b179901be0038033314e2f0a02ec01f0621003e02e81e307920f2c01b8025003e43441cc826b001e0b541688bcf03c603a46e4806f1796027cb6e406f8c9601bc99b911f25cd01be325806f0211003e8ec800f1fbe0524019405d8792007c0f4800904660f1c1e58037004a43441d2839905a215543288ba91ce6427c80b91012642174c0d982e91db20ccc793817303e6044c0ff8ebc806f009400f839900ba0f2c1e4807f03d2002411982d505a200dc2aa8651202e037c2de843b1ab501fe01290d100be5b841004037a62e5acc01b405db1be009405586e5003e43441d283990ee22f4c041805d04664ee40198bc324fe462c03f405d8f0e1dc43db805d042e2ec202ec05d0b6200cc99e804f012b1b4c5e44083804a02ac38990d1010608cc04a804f262e5b24284912d261d020e2c1801f07322f4c01280ab0dca43449dc8bc300fe24f449d88f511b6020c5e493370206199434291251796441c5d8407fa2ee01fc5d840838732009405590d1003e2f4c041820100bd020e3c387b705d202e41c880f106ba046c041832081731b943db86650cd22f2c37f91cb0f3a5f8c294852b0cb608d40b180b922e102ae1cc8bcd31be009400f90d107322f4c68d8a492e622f22030c43b2161007e0308399179a04449c580ab003d044610d823302220e6405580332f960e94328821d123a088410982151531088640290d10732013c003821531462f6210fc587000d08760888771073202ac01997cb0f6a43449a0821d17aa4ebc5aa85870b52013c3cd83cd17b21484997421daf96085400341118ee20e6405580332f96044486883a5176a2a542c3804f1772628c497893311b6201c5d985a72929086e1cc821d04365f1403084d2843701841d28399153e02ac4c5803280c3009410d84d921a21ed41cc80ab0066013c37880b1262e2f2400380350466138c2c38bb100c21c3422d97c7054a631210ec0190065086e8688399015600cc012804f0eee0e6405580330d9a1ed410d893111d65cd419982c917621bdc38e421ba1a20e6405580333092160c0278bc92f96001cc51823300ce03f48a44173a07a34ea0a6c7730cd205ca021d1d708aa05342d485690e9a0e1c02142198b5616bc0bc406181624764a2a895503f20fbca6b405581b200d4119820b0aaa0d8c009803b0b5a086400381f10f5e015400b97a706ea021470e8d4080ab1c4c01a823304161e341b1806100aa15541bf83ab211238bc1ba93ab0ee602bc02780248433120c2e791f5002d085e2328320842b161c291814d119e22e40ba93b1157250f20b2c2f1071900fe01f816484270e6427f41e7b0960c6a04dc7b701360012013c0270056079a04cc2770131000e00184fa8183000c060411980060462053c003014d020600180808423000c319420d80060fca105c0032565082600191cc840f000c95b420380062c720fec0033019045e001811683f7000c89941f580062bba0f9c003103507c600193b483df000c94541ed8006496a0f4c0030fe503a600180e883cb000c3fa41db80062e420ebc0031711074e0018c4a83a3000c56f41c380062fe20dec00319ad06e60018bde82ff000c670417d80062fa20bcc003197905de0018cdc82df000c65b416d80062e520b3c00319dd05960018bee82bb000c66141578006341a0a9c003173d050e0018c58827f000c666413d800631ba096c00318a904a60018b2e822b000c53f41138006168a085c003180104060018ad081df000c56440e380062b7206dc00317e903660018cb2819b000c5be40af80063282052c003195d02860018ca8810b000c591407980062afa01dc003187d00c601d8279022a0e4c234846b05f200c203bcacb03a501b61c18650807f000c56a403d80063a5a01cc61b01ee187201ac06723fd00b60018100804b000c101401b80064dda00bc00317a1004e0018c7c80173a1c0e540038006005c558920900060e5c5e14003807a004c016800b0006009400b801b072e5032012c06d037a01b401992a323ae23740368033196a02142d380170bd6139c26e80388017000c009802d00da169c00b8549001600940bc8033254616148eb88dd0bd6137401a8039a84201e461d4035a412005cc754025800600cc009802d0a9201b42d38017254616148eb88dd0bd6137459280791611002e0368a0d0065000e2d0963b2e7e2c6cb9f85a10dda11bc009806d002e000c050878b0a9228ac5178d391246246c1f788eb116a4ec421283df0016104444888632c31002e3b9800b2dde13649008a7280075cfc590973f002600b40368035002e01e429186250a921dcc92387e92e7e16843768003161e09ec5a0870700722bac9d5802515f100e63cc94012e4a443411b807724ba456c32e8498805b004c01c802d007e5a2c0ae403f807a1df437385af002e482403685232542114c2c288d325b624fc78686f911ca0eb401f8ae2805b00e4009973f18ce05742c180a50b5e00b490480070a464a8422980af11a64b6c9d8893f1e1a1be420488e5075a407c5e540a5802e029201cc013002e00e406680a5a4120292066c00302f21f248fe85832e7e057400b80d9019a2ada06cc5490f2216bc0168773000e)))) (q (q (ReplayFast.packedGroup 6 0x1edc0b8802b261e01f43ac875f225a0144039804f017100a6c0e918f02d60564115812b0219007e0b78019815600d405383c32e4a16942e781ef015a00640de815d0a4600cc047879b0e1e007c46881f303f5007e3678029143e059a00cc033006a02ac053805f015a5c942e7808f0b4a006403a80330d9e5ab4332940123ce0b2438785cf0b4a029cb01805f017e0324135802f03e6044c00f83d10e2d032608080ef18ba038a03ac6cf120e24148dd889d1146284c03a8409221a032409f8179288a03fa064d2a3124a05da056c0a7007502ae01a8233006a02ac07e8033014e173c0098095024a00ea055c035015606f40bc80c90066139c0ed80ad02f90326053820c815700d405580c90b66169c0538142819305742d480a703a502ae05581b903ae00d4019815d09ce02b61d580a7003d02ae0198035015605b45068152815700cc00c80350756029c02f801e811f1144229812c809707cc0254089ac06017c8584067a412006a017c1b3036a0b0a013c02f004d017e055813a808f07a4033403d8066004c01d8fb10ac900ae2e181e3011209cc01585932d96011c28d87b702e25d4c0a0857d039e07343ac876b0ebe0efc15b865d03ee108402f9429011e047c1c4803c811f5b14084403d823a2b9401e81070746004a02fc1710b26066a023c1710b26017c743819a803f044c0f99603003d010e01a8007008608cc04a80470076138c00984b10141011e3cc80e52c81010e00380c9008600d4119935b0b0e50cc49988071252475c49788db117251cc3b889d1186230e40ba878b0a46169ca7680ad0a8219f433d85eb0bda023c023404381921b3401a82330b0e50cc02189288193003c06c40498066052406c402381c2037c0114021801e082a002c5cf000a05c41e28020800b05c4024817101920634002876b032202041e1880a800b05c40a787b50b0211ac0c88189000a02020c4c7610f3606220c6c171014a1f9c4408e15242e1d840c88189901602020c3c00f00250616119821f0415060e8088f231f3e3f1408dcffd130504260f181710b86163c0e693bd0b260672075c26b02e60424075811a81ff07fcc4640b981fe0662028c71300a1016e05c805a806f00dc02d405580aa016a0c0c25100b503ae075805a82bf057c02d417b83d6016a00ec01d00b50006000805a82ab055402d41738d7a016a0b1c41300b504be097805a826f04dc02d41518556016a098c13100b504ee38981fc826b0a8402d41279432016a092c7131add046ea62805a822b47cc02d40cf819e016a088d2ad00b5042eb44805a816f02dc02d4109866e016a054c0a900b50416bae805a82075f1402d40f78642016a029c05300b503c6184805a81db483c02d40e9a44e016a072c71301d10386344805a81bf1a1c02d40d18e56016a065c70500b5030e381805a814b1c0402d40a38dc6016a04ec6df00b5023627c805a80f7142402d40678e72016a030c06702dd016e00780a480a31bc43d494530941008601080e9247900860e78051006a1c0444087e71d0e1d843af805b062e00842ca405b82960f041ba941d24fa008a010c0350aaa008202cc523256900860e7870111021f9c3b08e87062e24d400781f500b60082028c3bd257d002e0c5800a809b0494119403fa55e42a201cc0db00c23fec1ea908d04be01440078171007e06240c58151061a3ab4b7180f121763fec0df81b7217a00e40518f91059606f44288059194500fe06d80611ff60f54846805105f63d4c09d803f031a3ab4068804d00f63e4424d882f1062209442881dd25363c1c0df809d01864f5a03dcffb01a206ec0db90bd1e0e04148588447013a45e2026c03f031a3ab47a980db00c23fec1ea908d04be01347c881bb036e275c85e8f0701da0414858404d80c23fec01f818d1d5a03447a9813b07aa423402882fb01b6126c4178831104a21440ee80e125363c1a01fcf5301b601847fd83d5211a097c85d81a101ca00fc02689d7216e0d0c7c88511019614e478381bf217900fe85d817100a24dac06d80611ff60f54846825f05f6003c03d808d1f2206ec01c80a3007e02c40f9408d8276126c9b7883110a22b5c8588447087642dc29d90a880c3014406d8187030a060c85d8ead1ea63a7c0d481a50346037c85e8f071f22108c869932300c242a2028c08d0306014407b408d9ff60f548468127011903860df80e1009a027207bc01b04fa06140d280f11d59023604080519ea6003ca58936b00a242341ea82ff1ff6061404696a903e9023606d800f2cf65b8c08a405181b64daca58800f04be03dc107817b022a5b8c072808d31361b8c028835481ef0d74b5481d481b7002406d8ead050e3e147fd92ef216e03dc85e80f1035606947c88fc10a7204e45f192411bd103de75681b301e307fc78340db9f0a3fec97790b70012003c0c9818f030a42ec7a98fc12cba20bc41c882510f6036c85e81b305ea3c1a06dc5d70ac6163205cd39930f902ae27384e3021501ae3ba806a81471cbc07b85d880630604018409f875a036a04dc14b04aa584204ac20b0465020e0c1813480ff09cc13b809a80df1c4c0f290f880bf05c42c997530a56017c0f18d252dae50a40cd405b8e6e016a02ec035046500de16e9242803f028c87a400fa41201bc01b801f073208cc5d4806f0466003c01290d10732) (q (ReplayFast.packedGroup 6 0x24bf6803100760dc4004801100625fb401d82e9004e03040ad8053030209ac01b8022807705240014027804e0024bf6801100620524030846f0152084436a878f0092005c33483ad1a8a1f3a018c011019e00ca013c009004e00cc0a480112fda000c1b8815b00a605ca013c011019d002601581710b0600ec013806504661edc028819f06360c5c9a280b1051e0a4c0fc828d06ba00cc018858b2dd2009406c80af1a46058c004403b8b06002c2aa803b2ffd00160f181130022078c002808d0015001600281930022078c0f081df004a002c0618135020a05548c04005832600440f181e103be06cc01f80a3007a030c046845b020a13448c08137000900fe0f18112800b0014023402d800a00b201dc0050105000e0028002806300141014029800a2f82012c00503d10066002816e801700140058018804300140198233022e0eb4012400b8466002c01085b1186100860028c7e803300240f482330aaa0084880400b800a08cc2d685af001e04f2004c005001600a40f485550316002400c82330ba6158401090171f9200c4a1a4039879600e2014c005005215540058009024200640f480110466174c2b087b702e2165c2b88021032e3f24018807701ee4ef2018c00503d2072408d8f26805300142aa801903d208cc0109016802b03a400d400b800a00640a24009800a00640f48009001606ec7b58f37031600547d2400b800a00240f4800b046615540108fa2802b08cc2f385e51f3e0d4c7d1400b803200a40ce8031005200140f481c50032071c2aa8197002a174c00587b70ade0d648fd803b278100c600281e90032071c2aa8ffb202e3d0c018803b838e071400c8233001605940254031800a07a400c81c70aaa405c7fd82330ba600c40254029800a07a400c855500523d0c0ca803a805300642aa8029007700140384029800a07a40e3819507963d4a004c005003207a4004803b038a071c76f83cb005100ee00281e9001200ec087801900223b4c01e81971b2e043c04580dd016e066c059857101ed00ee0dd81bf1da50026002801903d200240e081bb1ed60f2c7c8403585f6019a004c005021e00640f48197033600d40e38f6b1ebe4a541eb800900764914bb3403b9b2e0bec18180fb1ed900d6002810f0032066c0cb80b503d2072c01a8faf07963f0201ac005021e00640f4803b1ff60f54846803501b500ee00280f5010e02d4087801903d20e0c0b0884b1066358c01d83cb1fe500ee04d82bd006b00140a580112e0a481412f8339068a0c6c2e9828f0f6e15bc01a83f0803300140f481b5036606a40d7803b0322064c00c8f911da63cdc7af8e91070603d401f4019800a00ec0c98191035206cc0da81e900323b147a98f391d1a0e0c07c803fa24e31b44264019800a00ec0c981a9036606d40f48133003200a476a91750706031a00cc005026600ec0c981a9036606d40ef81e9007a15842aa8019216e3f2475d8e0302d2410c7fa909f00120bec902403d800a174a01dc0050ba600140d781a9036606d40f4856100760c7c01e80291f823e4462980f9109620fc091813925de42da01ec00503be00c42b081e9002208cc01e8051007e4bbc0c78043009643fc7e48fa31d764e7c1c1904321e2082400481d90261012e00280970ca1010e76a806d1e4d00fe0028555063e00c40f4801101d201347d193e51eb900f600280310f6e07a4008803c807700140da80310f6e07a4008803b007b03ac00d403b800a06d401881af035207a401d8555030e507401e84c3007d00ee0028051006207a40088233062e15540c3818f007a42ec85b803f007604bc103403d800a5b7201dd0bb216e40d403d8206806b1edc06583cd0a5201fc017c7b7013a034c14f400182e217340004029800a07a478340258b1616140be400580524c7c0088005004a5e0c0f7818700ba003c003801700760214172802f006900ee0078029263e00ec0088025030e036405283c30fc2017410582e9015202bc13d8035824e0282014c00f019a04640078011005100969048024805f0364035803a80530f1402a401f80c200ecc5a80128033003c04a40118022003c00c8085072a005a00cd7ed00ce004600780110076006476c801f000e05c42e697ff27960244031852b040a5b14281802703ce0aa493d8f08803f00640079701002e004401d80a702de0eb400f82330052241488a803480534eec01984530b8e029c0b79701002e1ec4014802f127a00d6c1780128053029cb8082650052000a017c0330d9e1bd4bf88c37014202bc38492e701ae4cda00fc56102de0eb437a87b10baa16ac3e98f0d0d5e24e4469801f006607cc089804b0d9e114c73c8092803f013c0578d1b01b10066b80802480235c0401284a5001e5c0400b80110032010c0014019801e5c0400b8011019a0eac252802b005e017c11996030032007c2d8806f0d5e00d40444011894a003cb80801700d2001c015802f00be580c0198019003e004c0f6806f0d9e07a41d68011011200f40da83d722a901a617486f7094a003cb8080170ac21154021816f075a634c49e88eb00e60d7406c8d13015e013c034892b006501ce1749701002e1ec495880af186e0e1c0a3801280530efc0f185c700525cca028c7610ed6039c2bf403582e215840e481c7036a060a017d3172d921104058845f0b2e) (ReplayFast.packedGroup 4 0x441d49209018a0052001c0110002006411980052e02002c10c96e900060ea401680c502f60bcc0048033004200ec0068549003601642918121005200e42a9400d803200dc07740098022030c05180ed022a057c022826106e22452001c0010466006410c80050006155404a90b7202e44040e081c9038e3f2405d8f2680075c0400140058016004400080050012006411984a5022a00cc006801b03e642ec0d381b5035a06c47e591031f4a3cac2d7958500ae3a2200dc01907520eb49b5817c801b16ac2c29103036606a40d781b51e563f2c7d290bb010e0eb471e94970179002600882330002002c061800503c2077c09b80232d06006c0d981af036a4dac0178e39217640d4004808d01a203cc8bd838507b20032017c019075a027c0e181b9029a2f2a00dc1df2d06000411980190432001488181852201000600580110002482400d8011279614a43af876b0b9a05c4bff84650002030c3db80c502a201fc53180f1005e0354160809122ca010404c401da412005c00e8395010900f69048002803b001c00e800f003f002403c83972412005a00ec00f003e0044904801d0005007e007801e807707440bf81c30dae055a01bc17903721b5c09f403183c60442013c56103e2004a004c0110012040c0194009804e002423781f2804f))) (q (ReplayFast.packedGroup 2 0x3c004837101090026007803c800b00d4bf682fb0101000e00880310003009400780950026000c00580050022000400580090066116c04680c3003208cc2d7879100061f4449d88b911b60034291853f0812016cc64400d802204543328129316e05fa004c001046600640049131000d00260058003000b) (q (ReplayFast.packedGroup 1 0xac00380050002003c00e80030066009c00c80850026036490485b5002e0eb49b389392376007c8f6400380020044004859d0006042c2ad4009800a) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38793 : (runProg 6 (evenMask 217) (s38793,get4 s38793 0) p38793).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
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
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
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
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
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
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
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
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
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
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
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
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5984 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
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
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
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
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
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
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6649 := (m.poolC false [34, 63] [48] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h30 h32 h42 h64 h78 h79 h87 h96 h106 h107 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u94 := (R u30 Z1500 30)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s38793 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3323,Z7469,(R u1 Z4 1)⟩,⟨Z887,(R (R Z4567 u42 42) u106 106),Z887,Z887⟩,⟨Z1761,Z5661,Z1761,Z1761⟩,⟨Z2489,Z6464,Z2489,Z2489⟩⟩,⟨⟨Z175,Z3619,(R Z7686 u64 64),Z175⟩,⟨(R u30 Z1081 30),Z5087,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z1948,(R (R Z5761 u42 42) u106 106),Z1948,Z1948⟩,⟨Z2690,(R Z6710 u64 64),Z2690,Z2690⟩⟩,⟨⟨(R u65 Z422 65),Z3806,(R Z7847 u64 64),(R u65 Z422 65)⟩,⟨Z1302,Z5355,Z1302,Z1302⟩,⟨Z2064,(R Z5860 u124 124),Z2064,Z2064⟩,⟨(R u117 Z2834 117),Z6989,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u79 Z641 79),Z4308,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u30 Z1449 30),(R Z5474 u107 107),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨Z2347,Z6182,Z2347,Z2347⟩,⟨(R u121 Z2981 121),Z7241,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3378,(R Z7488 u64 64),(R u65 Z26 65)⟩,⟨(R Z940 u23 23),(R (R Z4587 u42 42) u106 106),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R Z1817 u107 107),Z5692,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2506,Z6518,Z2506,Z2506⟩⟩,⟨⟨(R Z250 u14 14),Z3677,(R Z7729 u64 64),(R Z250 u14 14)⟩,⟨(R u87 Z1156 87),(R Z5112 u124 124),(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨Z1975,(R (R Z5777 u42 42) u106 106),Z1975,Z1975⟩,⟨(R u53 Z2724 53),Z6824,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z493,Z3861,Z493,Z493⟩,⟨Z1343,(R (R (R Z5379 u42 42) u106 106) u124 124),Z1343,Z1343⟩,⟨Z2083,Z5986,Z2083,Z2083⟩,⟨(R Z2885 u64 64),Z7025,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z4376,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R u32 (R u30 Z1511 30) 32),(R Z5507 u124 124),(R u32 (R u30 Z1511 30) 32),(R u32 (R u30 Z1511 30) 32)⟩,⟨(R u78 Z2394 78),Z6250,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨(R Z3073 u64 64),Z7285,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3427,Z7582,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z978 4),Z4644,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1857 68),(R (R Z5716 u42 42) u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2607,Z6614,Z2607,Z2607⟩⟩,⟨⟨(R u79 Z322 79),Z3726,Z7800,(R u79 Z322 79)⟩,⟨(R u87 Z1178 87),(R (R Z5156 u42 42) u106 106),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2012,(R Z5797 u107 107),Z2012,Z2012⟩,⟨(R u117 Z2747 117),Z6898,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z563 4),Z3886,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1375,Z5408,Z1375,Z1375⟩,⟨Z2212,Z6050,Z2212,Z2212⟩,⟨Z2910,Z7077,Z2910,Z2910⟩⟩,⟨⟨(R u79 Z747 79),Z4484,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u87 Z1597 87),Z5541,(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨Z2430,Z6334,Z2430,Z2430⟩,⟨(R Z3206 u94 94),(R Z7369 u64 64),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3495,Z7657,(R u4 Z158 4)⟩,⟨(R u68 Z1015 68),Z4708,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1907 117),(R Z5740 u124 124),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2663,(R Z6669 u64 64),Z2663,Z2663⟩⟩,⟨⟨(R u68 Z366 68),Z3760,Z7825,(R u68 Z366 68)⟩,⟨Z1235,Z5192,Z1235,Z1235⟩,⟨Z2035,(R Z5835 u124 124),Z2035,Z2035⟩,⟨(R u117 Z2781 117),Z6957,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4175,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1398,(R (R Z5444 u42 42) u106 106),Z1398,Z1398⟩,⟨Z2295,Z6114,Z2295,Z2295⟩,⟨(R u121 Z2938 121),Z7190,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u79 (R u78 Z786 78) 79),Z4536,(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨(R u1 Z1668 1),(R Z5558 u107 107),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2463,(R Z6398 u64 64),Z2463,Z2463⟩,⟨Z3259,Z7431,Z3259,Z3259⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3339,Z7474,(R u1 Z11 1)⟩,⟨Z899,(R (R Z4571 u42 42) u106 106),Z899,Z899⟩,⟨Z1765,(R (R Z5666 u42 42) u106 106),Z1765,Z1765⟩,⟨Z2493,Z6474,Z2493,Z2493⟩⟩,⟨⟨(R u1 Z187 1),Z3637,Z7700,(R u1 Z187 1)⟩,⟨(R u30 Z1093 30),(R Z5093 u107 107),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z1959,(R (R (R Z5765 u42 42) u106 106) u124 124),Z1959,Z1959⟩,⟨Z2699,Z6726,Z2699,Z2699⟩⟩,⟨⟨(R u65 Z430 65),Z3828,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1317,(R (R Z5363 u42 42) u106 106),Z1317,Z1317⟩,⟨Z2068,(R Z5867 u124 124),Z2068,Z2068⟩,⟨(R u117 Z2844 117),Z7009,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u78 Z683 78),Z4328,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1473,(R Z5479 u107 107),Z1473,Z1473⟩,⟨Z2356,Z6206,Z2356,Z2356⟩,⟨(R u57 Z3001 57),Z7246,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3385,(R Z7511 u64 64),(R u65 Z30 65)⟩,⟨(R u87 Z944 87),(R Z4600 u107 107),(R u87 Z944 87),(R u87 Z944 87)⟩,⟨(R u4 Z1827 4),(R Z5699 u124 124),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6570,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u78 Z256 78),Z3686,(R Z7781 u64 64),(R u78 Z256 78)⟩,⟨(R u87 Z1161 87),Z5134,(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z1982,(R (R Z5781 u42 42) u106 106),Z1982,Z1982⟩,⟨(R u53 Z2729 53),Z6834,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z518 u15 15),Z3873,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1349,(R Z5383 u107 107),Z1349,Z1349⟩,⟨(R u121 Z2126 121),Z6006,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2895,Z7031,Z2895,Z2895⟩⟩,⟨⟨(R u79 Z735 79),(R Z4388 u107 107),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨Z1553,Z5528,Z1553,Z1553⟩,⟨Z2403,Z6274,Z2403,Z2403⟩,⟨(R Z3078 u64 64),(R Z7291 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3443,Z7615,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z986 4),Z4658,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1863 68),(R (R Z5722 u107 107) u124 124),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2611,Z6630,Z2611,Z2611⟩⟩,⟨⟨(R u4 Z335 4),Z3732,(R Z7807 u64 64),(R u4 Z335 4)⟩,⟨Z1182,(R Z5163 u107 107),Z1182,Z1182⟩,⟨Z2021,(R (R Z5804 u107 107) u124 124),Z2021,Z2021⟩,⟨Z2753,Z6906,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z577 68),(R Z3962 u124 124),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1381,(R Z5415 u124 124),Z1381,Z1381⟩,⟨Z2248,Z6070,Z2248,Z2248⟩,⟨(R u57 Z2918 57),Z7112,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4501 u124 124),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u32 (R u30 Z1608 30) 32),(R (R Z5545 u42 42) u106 106),(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,⟨(R u79 Z2437 79),(R Z6348 u64 64),(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3211,(R Z7391 u64 64),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3505,Z7664,(R u68 Z163 68)⟩,⟨(R Z1044 u23 23),(R Z4728 u124 124),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u117 Z1914 117),Z5748,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2668,Z6674,Z2668,Z2668⟩⟩,⟨⟨(R u68 Z377 68),Z3776,Z7830,(R u68 Z377 68)⟩,⟨(R u121 Z1265 121),Z5322,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2045,Z5839,Z2045,Z2045⟩,⟨(R u117 Z2785 117),Z6968,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z624 u14 14),Z4188,(R Z624 u14 14),(R Z624 u14 14)⟩,⟨(R u32 Z1407 32),Z5452,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2319,Z6134,Z2319,Z2319⟩,⟨(R u121 Z2943 121),Z7200,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z811,Z4548,Z811,Z811⟩,⟨(R u65 Z1698 65),Z5564,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2472,Z6418,Z2472,Z2472⟩,⟨Z3292,Z7437,Z3292,Z3292⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3353,(R Z7478 u64 64),(R u1 Z15 1)⟩,⟨Z913,(R (R (R Z4577 u42 42) u106 106) u124 124),Z913,Z913⟩,⟨Z1788,(R (R Z5670 u42 42) u106 106),Z1788,Z1788⟩,⟨Z2497,(R Z6490 u64 64),Z2497,Z2497⟩⟩,⟨⟨(R u65 Z208 65),Z3644,Z7713,(R u65 Z208 65)⟩,⟨Z1118,(R Z5099 u124 124),Z1118,Z1118⟩,⟨Z1966,(R (R Z5769 u42 42) u106 106),Z1966,Z1966⟩,⟨(R Z2714 u124 124),(R Z6763 u64 64),(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R Z461 u14 14),Z3833,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1330,(R Z5370 u124 124),Z1330,Z1330⟩,⟨Z2073,Z5958,Z2073,Z2073⟩,⟨(R u117 (R u87 Z2848 87) 117),Z7016,(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨(R u78 Z691 78),Z4340,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R Z1498 u94 94),Z5486,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2377,Z6222,Z2377,Z2377⟩,⟨(R u57 Z3011 57),(R Z7264 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3413,(R Z7556 u64 64),(R u65 Z34 65)⟩,⟨(R u87 Z954 87),(R Z4608 u107 107),(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R u4 Z1834 4),(R (R (R Z5708 u42 42) u106 106) u107 107),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2560,Z6582,Z2560,Z2560⟩⟩,⟨⟨(R u78 Z274 78),Z3692,(R Z7786 u64 64),(R u78 Z274 78)⟩,⟨(R u87 Z1165 87),(R (R (R Z5148 u42 42) u106 106) u107 107),(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z1998,(R (R Z5785 u42 42) u106 106),Z1998,Z1998⟩,⟨(R u117 Z2737 117),Z6861,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z546,Z3877,Z546,Z546⟩,⟨Z1364,Z5396,Z1364,Z1364⟩,⟨Z2191,Z6022,Z2191,Z2191⟩,⟨Z2902,(R Z7036 u64 64),Z2902,Z2902⟩⟩,⟨⟨(R u79 Z739 79),Z4408,(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1566,(R (R Z5532 u42 42) u106 106),Z1566,Z1566⟩,⟨Z2409,Z6298,Z2409,Z2409⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7335,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3470,Z7634,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z999 68),Z4676,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u53 Z1874 53),Z5727,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2635,Z6646,Z2635,Z2635⟩⟩,⟨⟨(R u4 Z345 4),Z3738,Z7813,(R u4 Z345 4)⟩,⟨(R u87 Z1209 87),Z5170,(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z2026,(R Z5812 u107 107),Z2026,Z2026⟩,⟨(R u53 Z2757 53),Z6914,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z586 68),Z4136,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1388,Z5420,Z1388,Z1388⟩,⟨(R Z2266 u42 42),Z6086,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u57 Z2929 57),Z7141,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4513 u42 42) u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u32 Z1614 32),(R (R Z5549 u42 42) u106 106),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u79 Z2447 79),Z6366,(R u79 Z2447 79),(R u79 Z2447 79)⟩,⟨(R Z3234 u64 64),Z7418,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3575,Z7670,(R u68 Z167 68)⟩,⟨(R u117 Z1059 117),Z5074,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1925,(R (R (R Z5753 u42 42) u106 106) u107 107),Z1925,Z1925⟩,⟨Z2675,(R Z6686 u64 64),Z2675,Z2675⟩⟩,⟨⟨Z387,Z3786,(R Z7836 u64 64),Z387⟩,⟨(R u121 Z1274 121),Z5329,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2055,Z5848,Z2055,Z2055⟩,⟨(R u117 Z2789 117),Z6975,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),(R (R Z4274 u42 42) u106 106),(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨Z1423,(R (R Z5465 u42 42) u106 106),Z1423,Z1423⟩,⟨Z2323,Z6150,Z2323,Z2323⟩,⟨(R u57 Z2947 57),Z7224,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4556 u42 42) u106 106) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1718,Z5573,Z1718,Z1718⟩,⟨(R Z2479 u64 64),Z6434,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨(R (R Z3312 u96 96) u124 124),Z7442,(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3372,Z7484,(R u65 Z21 65)⟩,⟨Z917,(R (R Z4582 u42 42) u106 106),Z917,Z917⟩,⟨(R Z1813 u107 107),Z5685,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2502,Z6506,Z2502,Z2502⟩⟩,⟨⟨Z225,Z3651,Z7720,Z225⟩,⟨Z1125,(R Z5106 u107 107),Z1125,Z1125⟩,⟨Z1971,(R (R Z5773 u42 42) u106 106),Z1971,Z1971⟩,⟨(R Z2718 u124 124),Z6791,(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R u78 Z467 78),Z3854,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1338,(R (R Z5375 u42 42) u106 106),Z1338,Z1338⟩,⟨Z2079,Z5974,Z2079,Z2079⟩,⟨(R Z2880 u64 64),Z7020,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u78 Z700 78),Z4356,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u32 (R u30 Z1504 30) 32),(R Z5496 u124 124),(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,⟨(R u78 Z2384 78),Z6234,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R u121 Z3036 121),(R Z7277 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3420,Z7570,(R u4 (R u1 Z39 1) 4)⟩,⟨Z967,Z4624,Z967,Z967⟩,⟨(R u68 Z1848 68),(R (R Z5712 u42 42) u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2582,(R Z6600 u64 64),Z2582,Z2582⟩⟩,⟨⟨(R Z303 u15 15),Z3719,Z7791,(R Z303 u15 15)⟩,⟨(R u87 Z1174 87),(R (R Z5152 u42 42) u106 106),(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z2005,(R Z5789 u107 107),Z2005,Z2005⟩,⟨(R u117 Z2741 117),(R Z6873 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z555 4),Z3882,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1370,Z5404,Z1370,Z1370⟩,⟨Z2196,Z6034,Z2196,Z2196⟩,⟨Z2906,(R Z7067 u64 64),Z2906,Z2906⟩⟩,⟨⟨(R u79 Z743 79),Z4472,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u87 (R u79 Z1593 79) 87),Z5536,(R u87 (R u79 Z1593 79) 87),(R u87 (R u79 Z1593 79) 87)⟩,⟨Z2418,Z6318,Z2418,Z2418⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7340,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3488,(R Z7642 u64 64),(R u4 Z153 4)⟩,⟨(R u68 Z1008 68),Z4692,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1891 53),Z5736,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2659,Z6654,Z2659,Z2659⟩⟩,⟨⟨(R u4 Z352 4),Z3754,Z7820,(R u4 Z352 4)⟩,⟨(R u87 Z1218 87),Z5179,(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨Z2030,Z5822,Z2030,Z2030⟩,⟨(R u53 Z2761 53),Z6935,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4156 u107 107),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1392,Z5424,Z1392,Z1392⟩,⟨(R (R (R Z2291 u106 106) u107 107) u124 124),(R Z6100 u64 64),(R (R (R Z2291 u106 106) u107 107) u124 124),(R (R (R Z2291 u106 106) u107 107) u124 124)⟩,⟨(R u121 Z2933 121),Z7160,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u32 Z777 32),(R Z4520 u107 107),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u32 Z1623 32),(R Z5553 u107 107),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2456,Z6382,Z2456,Z2456⟩,⟨Z3243,Z7427,Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3603,(R Z7677 u64 64),(R u68 Z171 68)⟩,⟨(R u117 Z1067 117),Z5081,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1938,(R (R (R Z5757 u42 42) u106 106) u107 107),Z1938,Z1938⟩,⟨Z2681,(R Z6697 u64 64),Z2681,Z2681⟩⟩,⟨⟨(R u1 Z398 1),Z3799,(R Z7841 u64 64),(R u1 Z398 1)⟩,⟨(R u121 Z1280 121),Z5336,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2059,Z5855,Z2059,Z2059⟩,⟨(R u53 Z2817 53),(R Z6981 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u78 Z635 78),Z4284,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R Z1444 u124 124),(R (R Z5469 u42 42) u106 106),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2342,(R Z6166 u64 64),Z2342,Z2342⟩,⟨(R u57 Z2953 57),Z7232,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z864,(R (R Z4563 u42 42) u106 106),Z864,Z864⟩,⟨(R Z1736 u42 42),(R Z5584 u124 124),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2485,(R Z6448 u64 64),Z2485,Z2485⟩,⟨(R (R Z3316 u96 96) u124 124),Z7457,(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3325,Z7471,(R u1 Z5 1)⟩,⟨Z888,(R (R Z4568 u42 42) u106 106),Z888,Z888⟩,⟨(R Z1762 u106 106),(R (R (R Z5663 u42 42) u106 106) u107 107),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2490,Z6466,Z2490,Z2490⟩⟩,⟨⟨(R u1 Z176 1),Z3632,(R Z7687 u64 64),(R u1 Z176 1)⟩,⟨(R u30 Z1087 30),Z5088,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z1952,(R (R Z5762 u42 42) u106 106),Z1952,Z1952⟩,⟨Z2692,(R Z6712 u64 64),Z2692,Z2692⟩⟩,⟨⟨(R u65 Z424 65),Z3823,(R Z7850 u64 64),(R u65 Z424 65)⟩,⟨(R u30 Z1305 30),Z5356,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2065,(R Z5861 u124 124),Z2065,Z2065⟩,⟨(R u117 Z2835 117),(R Z6991 u64 64),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u78 Z679 78),Z4310,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u30 Z1450 30),(R Z5476 u107 107),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2348,Z6186,Z2348,Z2348⟩,⟨(R (R Z2998 u106 106) u124 124),Z7242,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3380,(R Z7500 u64 64),(R u65 Z27 65)⟩,⟨Z941,(R (R Z4588 u42 42) u106 106),Z941,Z941⟩,⟨Z1818,Z5693,Z1818,Z1818⟩,⟨Z2507,Z6522,Z2507,Z2507⟩⟩,⟨⟨Z251,Z3680,Z7730,Z251⟩,⟨(R u87 Z1157 87),Z5113,(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z1976,(R (R Z5778 u42 42) u106 106),Z1976,Z1976⟩,⟨(R u53 Z2726 53),(R Z6828 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z514 u15 15),Z3862,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1344,(R (R Z5380 u42 42) u106 106),Z1344,Z1344⟩,⟨(R u57 Z2095 57),Z5994,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2890,(R Z7026 u64 64),Z2890,Z2890⟩⟩,⟨⟨(R u79 Z732 79),Z4380,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u32 (R u30 Z1513 30) 32),Z5521,(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,⟨(R Z2395 u106 106),Z6262,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R Z3074 u64 64),(R Z7286 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3428,Z7586,Z88⟩,⟨(R u4 Z980 4),Z4648,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1859 68),(R Z5717 u107 107),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2608,Z6618,Z2608,Z2608⟩⟩,⟨⟨(R u87 Z323 87),Z3727,Z7801,(R u87 Z323 87)⟩,⟨(R u87 Z1179 87),(R Z5157 u107 107),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2014,(R Z5800 u107 107),Z2014,Z2014⟩,⟨(R u117 Z2748 117),Z6899,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z564 4),Z3914,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1376,(R Z5409 u124 124),Z1376,Z1376⟩,⟨Z2213,Z6054,Z2213,Z2213⟩,⟨Z2911,(R Z7081 u64 64),Z2911,Z2911⟩⟩,⟨⟨(R u79 Z748 79),Z4488,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u79 Z1598 79),(R (R (R Z5542 u42 42) u106 106) u107 107),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R u79 Z2431 79),Z6338,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨(R Z3207 u94 94),(R Z7382 u64 64),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3498,Z7658,(R u68 Z160 68)⟩,⟨(R u68 Z1016 68),Z4718,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1909 117),Z5741,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2665,(R Z6670 u64 64),Z2665,Z2665⟩⟩,⟨⟨(R u68 Z367 68),Z3761,(R Z7826 u64 64),(R u68 Z367 68)⟩,⟨(R u57 Z1239 57),Z5313,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2038,(R Z5836 u124 124),Z2038,Z2038⟩,⟨(R u117 Z2782 117),(R Z6958 u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4180 u124 124),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u32 Z1401 32),Z5449,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2299,Z6118,Z2299,Z2299⟩,⟨(R u121 Z2939 121),Z7195,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u79 (R u78 Z788 78) 79),Z4538,(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨(R u65 Z1689 65),Z5559,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2465,Z6402,Z2465,Z2465⟩,⟨Z3260,Z7432,Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3341,Z7475,(R u1 Z12 1)⟩,⟨Z901,(R (R Z4572 u42 42) u106 106),Z901,Z901⟩,⟨Z1771,(R (R Z5667 u42 42) u106 106),Z1771,Z1771⟩,⟨Z2494,Z6478,Z2494,Z2494⟩⟩,⟨⟨(R u65 Z202 65),Z3639,Z7703,(R u65 Z202 65)⟩,⟨Z1105,Z5094,Z1105,Z1105⟩,⟨Z1961,(R (R Z5766 u42 42) u106 106),Z1961,Z1961⟩,⟨Z2704,(R Z6730 u64 64),Z2704,Z2704⟩⟩,⟨⟨(R u65 Z431 65),Z3829,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1322,Z5367,Z1322,Z1322⟩,⟨Z2070,(R Z5869 u124 124),Z2070,Z2070⟩,⟨(R u117 (R u87 Z2845 87) 117),Z7010,(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u78 Z685 78),(R (R Z4330 u42 42) u106 106),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R Z1495 u94 94),Z5483,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2362,Z6210,Z2362,Z2362⟩,⟨(R u57 Z3002 57),(R Z7247 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3386,Z7517,(R u65 Z31 65)⟩,⟨(R u87 Z948 87),(R Z4602 u107 107),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R u4 Z1828 4),Z5703,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6574,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u78 Z262 78),Z3689,Z7782,(R u78 Z262 78)⟩,⟨(R u87 Z1162 87),Z5136,(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨Z1984,(R (R Z5782 u42 42) u106 106),Z1984,Z1984⟩,⟨(R u53 Z2731 53),Z6852,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u79 Z525 79),Z3874,(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1355,(R Z5389 u107 107),Z1355,Z1355⟩,⟨(R u121 Z2128 121),Z6010,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2897,(R Z7033 u64 64),Z2897,Z2897⟩⟩,⟨⟨(R u79 Z736 79),Z4392,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u32 Z1554 32),(R Z5529 u124 124),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2404,Z6278,Z2404,Z2404⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7292 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3445,(R Z7617 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z987 4),Z4668,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1864 68),(R Z5723 u107 107),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2613,Z6634,Z2613,Z2613⟩⟩,⟨⟨(R u4 Z339 4),Z3733,Z7809,(R u4 Z339 4)⟩,⟨(R u32 Z1196 32),(R Z5164 u107 107),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2023,(R (R Z5808 u107 107) u124 124),Z2023,Z2023⟩,⟨(R u53 Z2754 53),Z6910,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z580 68),Z3966,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1384,(R Z5416 u124 124),Z1384,Z1384⟩,⟨Z2249,Z6074,Z2249,Z2249⟩,⟨(R u57 Z2921 57),Z7113,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4504 u124 124),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u32 (R u30 Z1609 30) 32),(R (R Z5546 u42 42) u106 106),(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,⟨Z2441,Z6350,Z2441,Z2441⟩,⟨Z3231,(R Z7394 u64 64),Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3521,(R Z7666 u64 64),(R u68 Z164 68)⟩,⟨(R u117 (R u87 Z1053 87) 117),Z4730,(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨(R u117 Z1917 117),(R Z5750 u124 124),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2671,Z6677,Z2671,Z2671⟩⟩,⟨⟨(R u68 Z378 68),Z3778,(R Z7831 u64 64),(R u68 Z378 68)⟩,⟨(R u121 Z1268 121),Z5323,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2046,(R Z5840 u124 124),Z2046,Z2046⟩,⟨(R u117 Z2786 117),(R Z6970 u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z4256,(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨(R u32 Z1412 32),(R (R Z5454 u42 42) u106 106),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2320,Z6138,Z2320,Z2320⟩,⟨(R u121 Z2944 121),(R Z7201 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u1 Z814 1),Z4552,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1700 65),Z5565,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2475 u64 64),Z6422,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3293,Z7438,Z3293,Z3293⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3355,Z7480,(R u1 Z16 1)⟩,⟨Z914,(R (R (R Z4578 u42 42) u106 106) u124 124),Z914,Z914⟩,⟨Z1789,(R (R Z5671 u42 42) u106 106),Z1789,Z1789⟩,⟨Z2498,(R Z6492 u64 64),Z2498,Z2498⟩⟩,⟨⟨(R u65 Z212 65),Z3645,Z7715,(R u65 Z212 65)⟩,⟨Z1121,Z5103,Z1121,Z1121⟩,⟨Z1968,(R (R Z5770 u42 42) u106 106),Z1968,Z1968⟩,⟨Z2715,Z6767,Z2715,Z2715⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z3835,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R Z1335 u94 94),Z5371,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2076,Z5962,Z2076,Z2076⟩,⟨Z2859,Z7017,Z2859,Z2859⟩⟩,⟨⟨(R u78 Z693 78),Z4344,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1499,Z5490,Z1499,Z1499⟩,⟨(R u78 Z2378 78),Z6226,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u57 Z3012 57),Z7272,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3415,(R Z7560 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u87 Z956 87),(R (R Z4612 u107 107) u124 124),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u4 Z1836 4),(R (R Z5709 u42 42) u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2574,Z6590,Z2574,Z2574⟩⟩,⟨⟨Z277,Z3696,Z7788,Z277⟩,⟨(R u87 Z1167 87),(R (R Z5149 u42 42) u106 106),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z2001,(R (R (R Z5786 u42 42) u106 106) u124 124),Z2001,Z2001⟩,⟨(R u117 Z2738 117),(R Z6862 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z548 4),Z3878,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1367,Z5401,Z1367,Z1367⟩,⟨Z2193,(R Z6026 u64 64),Z2193,Z2193⟩,⟨Z2903,Z7038,Z2903,Z2903⟩⟩,⟨⟨(R u79 Z740 79),(R Z4412 u124 124),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R u87 Z1590 87),(R Z5533 u107 107),(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨Z2412,Z6302,Z2412,Z2412⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7336,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3471,Z7637,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1002 68),Z4680,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u53 Z1879 53),(R Z5729 u124 124),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2639,(R Z6649 u64 64),Z2639,Z2639⟩⟩,⟨⟨(R u4 Z346 4),Z3739,(R Z7814 u64 64),(R u4 Z346 4)⟩,⟨(R u87 Z1211 87),Z5171,(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨Z2027,(R (R Z5815 u107 107) u124 124),Z2027,Z2027⟩,⟨(R u53 Z2758 53),(R Z6916 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z587 68),Z4148,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1389,(R (R Z5421 u42 42) u106 106),Z1389,Z1389⟩,⟨(R Z2268 u42 42),Z6090,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u121 Z2930 121),(R Z7144 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u79 Z756 79),(R (R Z4514 u42 42) u106 106),(R u79 Z756 79),(R u79 Z756 79)⟩,⟨(R u32 (R u30 Z1617 30) 32),(R (R Z5550 u42 42) u106 106),(R u32 (R u30 Z1617 30) 32),(R u32 (R u30 Z1617 30) 32)⟩,⟨(R Z2448 u107 107),Z6370,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨(R Z3235 u64 64),Z7423,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3581,(R Z7672 u64 64),(R u68 Z168 68)⟩,⟨(R u117 (R u87 Z1062 87) 117),Z5077,(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z1926,(R (R (R Z5754 u42 42) u106 106) u107 107),Z1926,Z1926⟩,⟨Z2677,(R Z6688 u64 64),Z2677,Z2677⟩⟩,⟨⟨(R u1 Z389 1),Z3787,Z7837,(R u1 Z389 1)⟩,⟨(R u121 Z1276 121),(R (R Z5330 u42 42) u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2056,Z5852,Z2056,Z2056⟩,⟨(R u53 Z2807 53),Z6976,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z4275 u42 42) u106 106),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z1441 u96 96),(R (R Z5466 u42 42) u106 106),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2325,Z6154,Z2325,Z2325⟩,⟨(R u57 Z2948 57),(R Z7226 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4558 u42 42) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1724,(R Z5574 u124 124),Z1724,Z1724⟩,⟨Z2481,Z6438,Z2481,Z2481⟩,⟨(R (R Z3313 u96 96) u124 124),(R Z7443 u64 64),(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3373,(R Z7485 u64 64),(R u65 Z23 65)⟩,⟨Z926,(R (R Z4584 u42 42) u106 106),Z926,Z926⟩,⟨Z1814,Z5686,Z1814,Z1814⟩,⟨Z2503,Z6510,Z2503,Z2503⟩⟩,⟨⟨Z228,Z3671,(R Z7722 u64 64),Z228⟩,⟨(R Z1126 u94 94),Z5107,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1972,(R (R Z5774 u42 42) u106 106),Z1972,Z1972⟩,⟨(R u53 Z2721 53),(R Z6805 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u78 Z472 78),Z3858,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R Z1339 u94 94),(R (R Z5376 u42 42) u106 106),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2080,Z5978,Z2080,Z2080⟩,⟨(R Z2881 u64 64),(R Z7021 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R Z4360 u124 124),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R u30 Z1505 30),Z5499,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨Z2388,Z6238,Z2388,Z2388⟩,⟨(R u121 Z3038 121),Z7278,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3422,Z7572,(R u68 (R u65 Z62 65) 68)⟩,⟨Z970,Z4632,Z970,Z970⟩,⟨(R u68 Z1851 68),(R (R Z5713 u42 42) u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2585,Z6602,Z2585,Z2585⟩⟩,⟨⟨(R (R Z306 u15 15) u23 23),Z3721,(R Z7793 u64 64),(R (R Z306 u15 15) u23 23)⟩,⟨(R u87 Z1175 87),(R (R Z5153 u42 42) u106 106),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2008,(R (R Z5793 u107 107) u124 124),Z2008,Z2008⟩,⟨(R u117 Z2742 117),(R Z6877 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z557 4),Z3883,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1372,(R Z5405 u124 124),Z1372,Z1372⟩,⟨Z2198,Z6038,Z2198,Z2198⟩,⟨Z2907,Z7070,Z2907,Z2907⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4473 u42 42) u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u87 Z1594 87),Z5538,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨(R Z2423 u15 15),Z6322,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3158,(R Z7342 u64 64),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3489,Z7653,(R u4 Z154 4)⟩,⟨(R u68 Z1010 68),Z4696,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1900 117),Z5737,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2660,Z6658,Z2660,Z2660⟩⟩,⟨⟨(R u4 Z353 4),Z3756,Z7821,(R u4 Z353 4)⟩,⟨Z1221,Z5183,Z1221,Z1221⟩,⟨Z2031,Z5823,Z2031,Z2031⟩,⟨(R u53 Z2762 53),Z6940,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z599,Z4160,Z599,Z599⟩,⟨Z1393,Z5427,Z1393,Z1393⟩,⟨(R (R (R Z2292 u106 106) u107 107) u124 124),Z6102,(R (R (R Z2292 u106 106) u107 107) u124 124),(R (R (R Z2292 u106 106) u107 107) u124 124)⟩,⟨(R u121 Z2934 121),Z7164,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u32 Z778 32),Z4524,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R (R u32 Z1631 32) u64 64),(R Z5555 u107 107),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2458,Z6386,Z2458,Z2458⟩,⟨Z3244,Z7428,Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3613,Z7679,(R u68 Z172 68)⟩,⟨(R u117 Z1069 117),Z5084,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1939,(R (R (R (R Z5758 u42 42) u106 106) u107 107) u124 124),Z1939,Z1939⟩,⟨Z2683,(R Z6698 u64 64),Z2683,Z2683⟩⟩,⟨⟨(R u65 Z415 65),Z3800,(R Z7842 u64 64),(R u65 Z415 65)⟩,⟨Z1288,Z5338,Z1288,Z1288⟩,⟨Z2060,Z5856,Z2060,Z2060⟩,⟨(R u53 Z2818 53),Z6983,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u79 Z637 79),Z4288,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R (R Z1445 u96 96) u124 124),(R (R (R Z5470 u42 42) u106 106) u124 124),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2344,Z6170,Z2344,Z2344⟩,⟨(R u57 Z2955 57),Z7233,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z877,(R (R Z4564 u42 42) u106 106),Z877,Z877⟩,⟨Z1744,Z5586,Z1744,Z1744⟩,⟨Z2486,Z6450,Z2486,Z2486⟩,⟨Z3318,(R Z7460 u64 64),Z3318,Z3318⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3331,Z7472,(R u1 Z8 1)⟩,⟨Z895,(R (R Z4569 u42 42) u106 106),Z895,Z895⟩,⟨(R Z1763 u106 106),(R (R Z5664 u42 42) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2491,Z6470,Z2491,Z2491⟩⟩,⟨⟨(R u1 Z180 1),Z3633,Z7698,(R u1 Z180 1)⟩,⟨Z1088,Z5090,Z1088,Z1088⟩,⟨Z1954,(R (R Z5763 u42 42) u106 106),Z1954,Z1954⟩,⟨Z2693,Z6716,Z2693,Z2693⟩⟩,⟨⟨(R u65 Z427 65),Z3826,(R Z7851 u64 64),(R u65 Z427 65)⟩,⟨Z1312,Z5357,Z1312,Z1312⟩,⟨Z2066,Z5864,Z2066,Z2066⟩,⟨(R u117 (R u87 Z2836 87) 117),Z7005,(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨(R u78 Z680 78),Z4312,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u30 Z1453 30),(R Z5477 u107 107),(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨Z2350,Z6190,Z2350,Z2350⟩,⟨Z2999,Z7243,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3382,Z7501,(R u65 Z28 65)⟩,⟨(R Z942 u23 23),(R Z4592 u107 107),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u4 Z1822 4),Z5694,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6526,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R Z253 u14 14),Z3683,Z7778,(R Z253 u14 14)⟩,⟨(R u87 Z1158 87),Z5114,(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z1977,(R (R Z5779 u42 42) u106 106),Z1977,Z1977⟩,⟨(R u53 Z2727 53),Z6830,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R Z515 u15 15),Z3866,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1346,(R (R Z5381 u42 42) u106 106),Z1346,Z1346⟩,⟨(R u57 Z2100 57),Z5998,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2891,Z7028,Z2891,Z2891⟩⟩,⟨⟨(R u79 Z733 79),(R (R Z4382 u42 42) u106 106),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u32 (R u30 Z1515 30) 32),(R (R Z5522 u42 42) u106 106),(R u32 (R u30 Z1515 30) 32),(R u32 (R u30 Z1515 30) 32)⟩,⟨Z2401,Z6266,Z2401,Z2401⟩,⟨(R Z3075 u64 64),(R Z7289 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3430,Z7599,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z982 4),Z4652,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1860 68),(R Z5718 u107 107),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2609,Z6622,Z2609,Z2609⟩⟩,⟨⟨(R u87 (R u79 Z327 79) 87),Z3729,(R Z7802 u64 64),(R u87 (R u79 Z327 79) 87)⟩,⟨(R u87 Z1180 87),(R Z5158 u107 107),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2016,(R Z5801 u107 107),Z2016,Z2016⟩,⟨(R u117 Z2751 117),(R Z6900 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z566 4),Z3950,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1377,Z5411,Z1377,Z1377⟩,⟨Z2215,Z6058,Z2215,Z2215⟩,⟨(R u57 Z2914 57),Z7083,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u79 Z749 79),Z4496,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u87 (R u79 Z1599 79) 87),(R (R Z5543 u42 42) u106 106),(R u87 (R u79 Z1599 79) 87),(R u87 (R u79 Z1599 79) 87)⟩,⟨Z2435,Z6342,Z2435,Z2435⟩,⟨(R Z3208 u94 94),(R Z7387 u64 64),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3500,(R Z7659 u64 64),(R u68 Z161 68)⟩,⟨Z1023,Z4720,Z1023,Z1023⟩,⟨(R u117 Z1911 117),Z5745,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2666,(R Z6671 u64 64),Z2666,Z2666⟩⟩,⟨⟨(R u68 Z372 68),Z3762,Z7827,(R u68 Z372 68)⟩,⟨(R u57 Z1242 57),(R (R Z5317 u42 42) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2039,Z5837,Z2039,Z2039⟩,⟨(R u117 Z2783 117),Z6959,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4184,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1403,Z5450,Z1403,Z1403⟩,⟨Z2316,Z6122,Z2316,Z2316⟩,⟨(R u121 Z2941 121),Z7196,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u78 Z797 78),Z4540,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u65 Z1692 65),Z5562,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2467,Z6406,Z2467,Z2467⟩,⟨Z3261,(R Z7433 u64 64),Z3261,Z3261⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3351,Z7476,(R u1 Z13 1)⟩,⟨Z908,(R (R Z4574 u42 42) u106 106),Z908,Z908⟩,⟨Z1782,(R (R Z5668 u42 42) u106 106),Z1782,Z1782⟩,⟨Z2495,Z6482,Z2495,Z2495⟩⟩,⟨⟨(R u65 Z206 65),Z3641,(R Z7704 u64 64),(R u65 Z206 65)⟩,⟨Z1108,Z5097,Z1108,Z1108⟩,⟨Z1963,(R (R Z5767 u42 42) u106 106),Z1963,Z1963⟩,⟨Z2705,(R Z6747 u64 64),Z2705,Z2705⟩⟩,⟨⟨Z436,Z3830,Z436,Z436⟩,⟨Z1328,Z5368,Z1328,Z1328⟩,⟨Z2071,Z5871,Z2071,Z2071⟩,⟨(R u117 Z2846 117),Z7013,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u78 Z687 78),(R (R Z4332 u42 42) u106 106),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R Z1496 u94 94),Z5484,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R Z2371 u14 14) u42 42),Z6214,(R (R Z2371 u14 14) u42 42),(R (R Z2371 u14 14) u42 42)⟩,⟨(R u57 Z3003 57),Z7259,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3390,(R Z7538 u64 64),(R u65 Z32 65)⟩,⟨(R u87 Z950 87),(R Z4604 u107 107),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u4 Z1831 4),(R Z5705 u124 124),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6578,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u78 Z263 78),Z3690,Z7783,(R u78 Z263 78)⟩,⟨(R u87 Z1163 87),Z5142,(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z1986,(R (R (R Z5783 u42 42) u106 106) u124 124),Z1986,Z1986⟩,⟨(R u53 Z2735 53),(R Z6855 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u79 Z531 79),Z3875,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1358,Z5390,Z1358,Z1358⟩,⟨(R (R Z2131 u106 106) u107 107),Z6014,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z2899,Z7034,Z2899,Z2899⟩⟩,⟨⟨(R u79 Z737 79),Z4396,(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u32 Z1557 32),Z5530,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2406,Z6286,Z2406,Z2406⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7295,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3446,Z7620,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z989 4),Z4672,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1865,(R Z5724 u107 107),Z1865,Z1865⟩,⟨Z2623,Z6638,Z2623,Z2623⟩⟩,⟨⟨(R u4 Z340 4),Z3735,Z7810,(R u4 Z340 4)⟩,⟨(R u32 Z1197 32),Z5165,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2024,(R Z5809 u107 107),Z2024,Z2024⟩,⟨(R u53 Z2755 53),Z6911,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z581 68),Z4128,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1386,Z5417,Z1386,Z1386⟩,⟨Z2252,Z6078,Z2252,Z2252⟩,⟨(R u57 Z2926 57),Z7115,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u79 Z753 79),Z4508,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u32 Z1611 32),(R (R Z5547 u42 42) u106 106),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u79 Z2442 79),Z6354,(R u79 Z2442 79),(R u79 Z2442 79)⟩,⟨(R Z3232 u64 64),Z7404,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3550,Z7667,(R u68 Z165 68)⟩,⟨(R u117 Z1056 117),Z4732,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1919,(R Z5751 u124 124),Z1919,Z1919⟩,⟨Z2672,Z6678,Z2672,Z2672⟩⟩,⟨⟨(R u68 Z379 68),Z3780,(R Z7832 u64 64),(R u68 Z379 68)⟩,⟨(R u121 Z1270 121),(R Z5324 u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2052,Z5843,Z2052,Z2052⟩,⟨(R u117 Z2787 117),Z6973,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z4272,(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨Z1418,Z5463,Z1418,Z1418⟩,⟨Z2321,Z6142,Z2321,Z2321⟩,⟨(R u121 Z2945 121),(R Z7214 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4553 u42 42) u106 106) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1703 65),Z5568,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2477 u64 64),Z6426,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3298,Z7439,Z3298,Z3298⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3357,Z7481,(R u1 Z18 1)⟩,⟨Z915,(R (R (R Z4579 u42 42) u106 106) u124 124),Z915,Z915⟩,⟨Z1797,(R Z5675 u107 107),Z1797,Z1797⟩,⟨Z2499,Z6498,Z2499,Z2499⟩⟩,⟨⟨(R u65 Z218 65),Z3647,(R Z7717 u64 64),(R u65 Z218 65)⟩,⟨(R Z1123 u94 94),Z5104,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1969,(R (R (R Z5771 u42 42) u106 106) u124 124),Z1969,Z1969⟩,⟨(R Z2716 u124 124),Z6781,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R Z464 u42 42),Z3837,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R Z1336 u94 94),(R (R (R Z5373 u42 42) u106 106) u107 107),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2077,Z5966,Z2077,Z2077⟩,⟨Z2869,Z7018,Z2869,Z2869⟩⟩,⟨⟨(R u78 Z696 78),Z4348,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u32 (R u30 Z1501 30) 32),Z5492,(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,⟨Z2382,(R Z6230 u64 64),Z2382,Z2382⟩,⟨(R u57 Z3013 57),Z7273,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3417,(R Z7566 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨Z958,(R Z4616 u107 107),Z958,Z958⟩,⟨(R u4 Z1837 4),(R (R Z5710 u42 42) u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2576,Z6594,Z2576,Z2576⟩⟩,⟨⟨Z281,Z3716,Z7789,Z281⟩,⟨(R u87 Z1169 87),(R (R Z5150 u42 42) u106 106),(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z2002,(R (R (R Z5787 u42 42) u106 106) u124 124),Z2002,Z2002⟩,⟨(R u117 Z2739 117),(R Z6868 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z551 4),Z3880,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1368,Z5402,Z1368,Z1368⟩,⟨Z2194,(R Z6028 u64 64),Z2194,Z2194⟩,⟨Z2904,Z7048,Z2904,Z2904⟩⟩,⟨⟨(R u79 Z741 79),Z4416,(R u79 Z741 79),(R u79 Z741 79)⟩,⟨(R u79 Z1591 79),Z5534,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2413,Z6306,Z2413,Z2413⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7337,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3472,Z7638,(R u4 Z144 4)⟩,⟨(R u68 Z1004 68),(R Z4684 u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u53 Z1885 53),Z5730,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2649,(R Z6650 u64 64),Z2649,Z2649⟩⟩,⟨⟨(R u4 Z347 4),Z3749,Z7818,(R u4 Z347 4)⟩,⟨(R u87 Z1212 87),Z5176,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2028,Z5817,Z2028,Z2028⟩,⟨(R u53 Z2759 53),(R Z6931 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4150 u42 42) u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1390,(R Z5422 u107 107),Z1390,Z1390⟩,⟨(R (R (R Z2289 u106 106) u107 107) u124 124),Z6094,(R (R (R Z2289 u106 106) u107 107) u124 124),(R (R (R Z2289 u106 106) u107 107) u124 124)⟩,⟨(R u121 Z2931 121),Z7155,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4516 u42 42) u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u32 (R u30 Z1618 30) 32),(R Z5551 u107 107),(R u32 (R u30 Z1618 30) 32),(R u32 (R u30 Z1618 30) 32)⟩,⟨Z2454,Z6374,Z2454,Z2454⟩,⟨Z3237,Z7425,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3591,Z7673,(R u68 Z169 68)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R (R Z5078 u42 42) u106 106),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z1935,(R (R (R Z5755 u42 42) u106 106) u107 107),Z1935,Z1935⟩,⟨Z2678,Z6690,Z2678,Z2678⟩⟩,⟨⟨(R u1 Z392 1),Z3789,(R Z7839 u64 64),(R u1 Z392 1)⟩,⟨(R u121 Z1277 121),Z5333,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2057,Z5853,Z2057,Z2057⟩,⟨(R u53 Z2808 53),Z6977,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z4276 u42 42) u106 106),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R Z1442 u96 96) u124 124),(R (R Z5467 u42 42) u106 106),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨Z2332,Z6158,Z2332,Z2332⟩,⟨(R u57 Z2950 57),Z7230,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4560 u42 42) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1734 u42 42),Z5575,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2482,Z6442,Z2482,Z2482⟩,⟨(R Z3314 u96 96),Z7455,(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3375,Z7486,(R u65 Z24 65)⟩,⟨Z932,(R (R Z4585 u42 42) u106 106),Z932,Z932⟩,⟨(R Z1815 u107 107),Z5687,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2504,Z6513,Z2504,Z2504⟩⟩,⟨⟨Z244,Z3672,Z7724,Z244⟩,⟨(R Z1127 u94 94),Z5108,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1973,(R (R Z5775 u42 42) u106 106),Z1973,Z1973⟩,⟨(R u53 Z2722 53),Z6820,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u78 Z478 78),Z3859,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R Z1340 u94 94),(R (R Z5377 u42 42) u106 106),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2081,Z5982,Z2081,Z2081⟩,⟨(R Z2883 u64 64),Z7022,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z4364,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u30 Z1507 30),(R Z5500 u124 124),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R u78 Z2389 78),Z6242,(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨(R u121 Z3040 121),Z7280,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3424,Z7576,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z973 4),Z4636,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1853 68),(R (R (R Z5714 u42 42) u106 106) u124 124),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2601,Z6606,Z2601,Z2601⟩⟩,⟨⟨(R (R Z307 u15 15) u23 23),Z3722,(R Z7795 u64 64),(R (R Z307 u15 15) u23 23)⟩,⟨(R u87 Z1176 87),(R (R (R Z5154 u42 42) u106 106) u124 124),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2010,(R Z5794 u107 107),Z2010,Z2010⟩,⟨(R u117 Z2744 117),(R Z6880 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z560 4),Z3884,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1373,Z5406,Z1373,Z1373⟩,⟨Z2207,Z6042,Z2207,Z2207⟩,⟨Z2908,Z7075,Z2908,Z2908⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4475 u42 42) u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u79 Z1595 79),(R Z5539 u124 124),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R Z2425 u15 15),Z6326,(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨(R Z3179 u64 64),Z7350,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3491,Z7654,(R u4 Z155 4)⟩,⟨(R u68 Z1012 68),(R Z4700 u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1903 117),Z5738,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2661,Z6662,Z2661,Z2661⟩⟩,⟨⟨(R u68 Z361 68),Z3758,(R Z7822 u64 64),(R u68 Z361 68)⟩,⟨Z1224,Z5185,Z1224,Z1224⟩,⟨Z2032,Z5830,Z2032,Z2032⟩,⟨(R u53 Z2763 53),Z6943,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z618,Z4164,Z618,Z618⟩,⟨Z1394,(R Z5428 u124 124),Z1394,Z1394⟩,⟨(R (R Z2293 u107 107) u124 124),Z6106,(R (R Z2293 u107 107) u124 124),(R (R Z2293 u107 107) u124 124)⟩,⟨(R u121 Z2936 121),(R Z7166 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z4528,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1659,(R (R Z5556 u107 107) u124 124),Z1659,Z1659⟩,⟨Z2459,Z6390,Z2459,Z2459⟩,⟨Z3247,Z7429,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3615,(R Z7681 u64 64),(R u68 Z173 68)⟩,⟨Z1076,(R Z5085 u124 124),Z1076,Z1076⟩,⟨Z1942,(R (R (R Z5759 u42 42) u106 106) u107 107),Z1942,Z1942⟩,⟨Z2684,Z6702,Z2684,Z2684⟩⟩,⟨⟨(R u65 Z418 65),Z3801,Z7843,(R u65 Z418 65)⟩,⟨(R u30 Z1299 30),Z5339,(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨Z2061,Z5858,Z2061,Z2061⟩,⟨(R u53 Z2820 53),Z6985,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u79 Z638 79),Z4296,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R Z5471 u42 42) u106 106),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2345,Z6174,Z2345,Z2345⟩,⟨(R u121 Z2977 121),Z7235,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z882,(R (R Z4565 u42 42) u106 106),Z882,Z882⟩,⟨Z1750,(R (R Z5653 u42 42) u106 106),Z1750,Z1750⟩,⟨Z2487,Z6458,Z2487,Z2487⟩,⟨Z3319,(R Z7467 u64 64),Z3319,Z3319⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3337,(R Z7473 u64 64),(R u1 Z9 1)⟩,⟨Z897,(R (R Z4570 u42 42) u106 106),Z897,Z897⟩,⟨(R Z1764 u106 106),(R (R Z5665 u42 42) u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2492,Z6472,Z2492,Z2492⟩⟩,⟨⟨(R u1 Z186 1),Z3635,Z7699,(R u1 Z186 1)⟩,⟨(R u30 Z1090 30),(R (R Z5092 u42 42) u106 106),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z1957,(R (R Z5764 u42 42) u106 106),Z1957,Z1957⟩,⟨Z2698,Z6725,Z2698,Z2698⟩⟩,⟨⟨(R u65 Z428 65),Z3827,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1316,Z5361,Z1316,Z1316⟩,⟨Z2067,(R Z5866 u124 124),Z2067,Z2067⟩,⟨(R u117 Z2843 117),(R Z7008 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u78 Z682 78),Z4316,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u30 Z1455 30),(R (R Z5478 u107 107) u124 124),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2351,Z6202,Z2351,Z2351⟩,⟨(R u57 Z3000 57),Z7245,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3384,Z7506,(R u65 Z29 65)⟩,⟨(R Z943 u23 23),(R Z4596 u107 107),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R u4 Z1825 4),(R Z5695 u124 124),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6530 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R Z254 u14 14),Z3684,Z7779,(R Z254 u14 14)⟩,⟨(R u87 Z1160 87),(R (R Z5128 u42 42) u106 106),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z1981,(R (R (R Z5780 u42 42) u106 106) u124 124),Z1981,Z1981⟩,⟨(R u53 Z2728 53),Z6831,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z517,Z3868,Z517,Z517⟩,⟨Z1347,(R Z5382 u107 107),Z1347,Z1347⟩,⟨(R u57 Z2102 57),Z6002,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2893,(R Z7030 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u79 Z734 79),(R (R Z4384 u42 42) u106 106),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u30 (R Z1525 u14 14) 30),Z5525,(R u30 (R Z1525 u14 14) 30),(R u30 (R Z1525 u14 14) 30)⟩,⟨Z2402,Z6270,Z2402,Z2402⟩,⟨(R Z3077 u64 64),Z7290,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3441,(R Z7604 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z984 4),Z4656,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1862 68),(R Z5719 u107 107),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2610,(R Z6626 u64 64),Z2610,Z2610⟩⟩,⟨⟨Z334,Z3730,Z7805,Z334⟩,⟨(R u87 Z1181 87),(R Z5161 u107 107),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2018,(R Z5802 u107 107),Z2018,Z2018⟩,⟨(R u117 Z2752 117),Z6902,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z574 68),Z3958,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1379,(R Z5412 u124 124),Z1379,Z1379⟩,⟨Z2242,Z6066,Z2242,Z2242⟩,⟨(R u57 Z2917 57),Z7107,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u79 Z750 79),Z4500,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u32 (R u30 Z1607 30) 32),(R (R Z5544 u42 42) u106 106),(R u32 (R u30 Z1607 30) 32),(R u32 (R u30 Z1607 30) 32)⟩,⟨(R u79 Z2436 79),(R Z6346 u64 64),(R u79 Z2436 79),(R u79 Z2436 79)⟩,⟨(R Z3209 u94 94),Z7389,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3501,Z7662,(R u68 Z162 68)⟩,⟨(R u53 Z1032 53),(R Z4724 u124 124),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1913 117),Z5746,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2667,(R Z6672 u64 64),Z2667,Z2667⟩⟩,⟨⟨(R u68 Z373 68),Z3763,(R Z7829 u64 64),(R u68 Z373 68)⟩,⟨(R u57 Z1248 57),Z5320,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2044,Z5838,Z2044,Z2044⟩,⟨(R u117 Z2784 117),Z6965,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4186,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1404,(R Z5451 u124 124),Z1404,Z1404⟩,⟨Z2318,Z6126,Z2318,Z2318⟩,⟨(R u121 Z2942 121),Z7197,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z799 78),(R Z4544 u124 124),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u65 Z1694 65),(R Z5563 u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2469,Z6414,Z2469,Z2469⟩,⟨Z3263,Z7435,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3352,Z7477,(R u1 Z14 1)⟩,⟨Z911,(R (R Z4576 u42 42) u106 106),Z911,Z911⟩,⟨Z1787,(R (R (R Z5669 u42 42) u106 106) u124 124),Z1787,Z1787⟩,⟨Z2496,Z6486,Z2496,Z2496⟩⟩,⟨⟨(R u65 Z207 65),Z3642,Z7712,(R u65 Z207 65)⟩,⟨Z1114,Z5098,Z1114,Z1114⟩,⟨Z1965,(R (R Z5768 u42 42) u106 106),Z1965,Z1965⟩,⟨(R Z2713 u124 124),Z6752,(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨Z440,Z3831,Z440,Z440⟩,⟨Z1329,Z5369,Z1329,Z1329⟩,⟨Z2072,Z5954,Z2072,Z2072⟩,⟨(R u117 (R u87 Z2847 87) 117),(R Z7015 u64 64),(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4336 u107 107),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R Z1497 u94 94),(R Z5485 u124 124),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2376,Z6218,Z2376,Z2376⟩,⟨(R u57 Z3010 57),Z7261,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3412,(R Z7551 u64 64),(R u65 Z33 65)⟩,⟨Z952,(R Z4606 u107 107),Z952,Z952⟩,⟨(R u4 Z1833 4),Z5707,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6581,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u78 Z268 78),Z3691,Z7785,(R u78 Z268 78)⟩,⟨(R u87 Z1164 87),Z5143,(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z1995,(R (R Z5784 u42 42) u106 106),Z1995,Z1995⟩,⟨(R u53 Z2736 53),Z6858,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z543 u107 107),Z3876,(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1363,Z5395,Z1363,Z1363⟩,⟨Z2190,Z6018,Z2190,Z2190⟩,⟨Z2901,(R Z7035 u64 64),Z2901,Z2901⟩⟩,⟨⟨(R u79 Z738 79),Z4400,(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R u32 Z1560 32),Z5531,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2407,Z6294,Z2407,Z2407⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7306 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3469,(R Z7622 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z990 4),Z4674,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1871,Z5725,Z1871,Z1871⟩,⟨Z2634,Z6642,Z2634,Z2634⟩⟩,⟨⟨(R u4 Z341 4),Z3737,(R Z7811 u64 64),(R u4 Z341 4)⟩,⟨(R Z1205 u23 23),Z5168,(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2025,(R (R Z5811 u107 107) u124 124),Z2025,Z2025⟩,⟨(R u53 Z2756 53),Z6912,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z583 68),Z4132,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1387,Z5419,Z1387,Z1387⟩,⟨(R Z2264 u42 42),Z6082,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u57 Z2928 57),(R Z7117 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u79 Z754 79),Z4512,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u32 Z1612 32),(R (R (R Z5548 u42 42) u106 106) u124 124),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u79 Z2443 79),Z6358,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨(R Z3233 u64 64),(R Z7410 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3566,Z7668,(R u68 Z166 68)⟩,⟨(R u117 Z1058 117),Z5073,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1924,Z5752,Z1924,Z1924⟩,⟨Z2674,Z6682,Z2674,Z2674⟩⟩,⟨⟨Z384,Z3784,Z7834,Z384⟩,⟨(R u121 Z1271 121),Z5325,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2053,Z5845,Z2053,Z2053⟩,⟨(R u117 Z2788 117),Z6974,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),(R (R Z4273 u42 42) u106 106),(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨Z1422,(R (R (R Z5464 u42 42) u106 106) u107 107),Z1422,Z1422⟩,⟨Z2322,Z6146,Z2322,Z2322⟩,⟨Z2946,Z7221,Z2946,Z2946⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4554 u42 42) u106 106) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1712,Z5570,Z1712,Z1712⟩,⟨(R Z2478 u64 64),Z6430,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3304,Z7441,Z3304,Z3304⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3359,(R Z7482 u64 64),(R u65 Z20 65)⟩,⟨Z916,(R (R (R Z4580 u42 42) u106 106) u124 124),Z916,Z916⟩,⟨Z1803,(R Z5678 u107 107),Z1803,Z1803⟩,⟨Z2500,Z6502,Z2500,Z2500⟩⟩,⟨⟨(R u65 Z219 65),Z3649,Z7718,(R u65 Z219 65)⟩,⟨(R Z1124 u94 94),(R (R Z5105 u42 42) u106 106),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1970,(R (R Z5772 u42 42) u106 106),Z1970,Z1970⟩,⟨(R Z2717 u124 124),Z6787,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z3840,(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R Z1337 u94 94),(R (R Z5374 u42 42) u106 106),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2078,Z5970,Z2078,Z2078⟩,⟨Z2878,Z7019,Z2878,Z2878⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4352,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u32 (R u30 Z1502 30) 32),Z5494,(R u32 (R u30 Z1502 30) 32),(R u32 (R u30 Z1502 30) 32)⟩,⟨(R u78 Z2383 78),(R Z6232 u64 64),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R u57 Z3015 57),Z7275,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3418,Z7567,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u87 Z961 87),(R Z4620 u107 107),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u4 Z1838 4),(R (R Z5711 u42 42) u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2581,(R Z6598 u64 64),Z2581,Z2581⟩⟩,⟨⟨(R (R Z302 u15 15) u23 23),Z3718,(R Z7790 u64 64),(R (R Z302 u15 15) u23 23)⟩,⟨(R u87 Z1172 87),(R (R Z5151 u42 42) u106 106),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2003,(R (R Z5788 u42 42) u106 106),Z2003,Z2003⟩,⟨(R u117 Z2740 117),Z6869,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z554 4),Z3881,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1369,Z5403,Z1369,Z1369⟩,⟨Z2195,Z6030,Z2195,Z2195⟩,⟨Z2905,(R Z7052 u64 64),Z2905,Z2905⟩⟩,⟨⟨(R u79 Z742 79),Z4420,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1592,Z5535,Z1592,Z1592⟩,⟨Z2415,Z6314,Z2415,Z2415⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7338,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3475,Z7641,(R u4 Z152 4)⟩,⟨(R u68 Z1006 68),Z4688,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1888 53),Z5731,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2658,(R Z6652 u64 64),Z2658,Z2658⟩⟩,⟨⟨(R u4 Z351 4),Z3753,Z7819,(R u4 Z351 4)⟩,⟨(R u87 Z1215 87),Z5177,(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z2029,Z5821,Z2029,Z2029⟩,⟨(R u53 Z2760 53),Z6934,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4152 u42 42) u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1391,Z5423,Z1391,Z1391⟩,⟨(R (R Z2290 u106 106) u107 107),(R Z6098 u64 64),(R (R Z2290 u106 106) u107 107),(R (R Z2290 u106 106) u107 107)⟩,⟨(R u121 Z2932 121),(R Z7157 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z758,(R Z4518 u107 107),Z758,Z758⟩,⟨(R u32 (R u30 Z1620 30) 32),(R Z5552 u107 107),(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,⟨Z2455,Z6378,Z2455,Z2455⟩,⟨Z3242,Z7426,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3593,Z7675,(R u68 Z170 68)⟩,⟨(R u117 (R u87 Z1065 87) 117),Z5080,(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z1937,(R (R (R Z5756 u42 42) u106 106) u107 107),Z1937,Z1937⟩,⟨Z2680,Z6694,Z2680,Z2680⟩⟩,⟨⟨(R u1 Z395 1),Z3797,Z7840,(R u1 Z395 1)⟩,⟨(R u121 Z1279 121),Z5334,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2058,(R Z5854 u124 124),Z2058,Z2058⟩,⟨(R u53 Z2809 53),Z6979,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4280 u107 107),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R (R Z1443 u96 96) u124 124),(R (R Z5468 u42 42) u106 106),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨Z2334,Z6162,Z2334,Z2334⟩,⟨(R u57 Z2951 57),Z7231,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z859,(R (R Z4562 u42 42) u106 106),Z859,Z859⟩,⟨Z1735,Z5583,Z1735,Z1735⟩,⟨Z2483,(R Z6446 u64 64),Z2483,Z2483⟩,⟨(R (R Z3315 u96 96) u124 124),Z7456,(R (R Z3315 u96 96) u124 124),(R (R Z3315 u96 96) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3376,(R Z7487 u64 64),(R u65 Z25 65)⟩,⟨(R Z938 u23 23),(R (R Z4586 u42 42) u106 106),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R Z1816 u107 107),Z5691,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2505,Z6514,Z2505,Z2505⟩⟩,⟨⟨(R Z249 u14 14),Z3675,(R Z7726 u64 64),(R Z249 u14 14)⟩,⟨(R Z1128 u94 94),Z5111,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1974,(R (R (R Z5776 u42 42) u106 106) u124 124),Z1974,Z1974⟩,⟨(R u53 Z2723 53),Z6823,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R Z490 u106 106),Z3860,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1341,(R (R Z5378 u42 42) u106 106),Z1341,Z1341⟩,⟨Z2082,Z5984,Z2082,Z2082⟩,⟨(R Z2884 u64 64),Z7023,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z4368,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u30 Z1509 30),(R Z5506 u124 124),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R u78 Z2390 78),Z6246,(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨Z3072,(R Z7282 u64 64),Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3425,(R Z7577 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z976 4),(R Z4640 u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1854 68),(R (R Z5715 u42 42) u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2602,Z6610,Z2602,Z2602⟩⟩,⟨⟨(R u87 (R u79 Z321 79) 87),Z3725,Z7797,(R u87 (R u79 Z321 79) 87)⟩,⟨(R u87 Z1177 87),(R (R Z5155 u42 42) u106 106),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2011,(R Z5795 u107 107),Z2011,Z2011⟩,⟨(R u117 Z2745 117),Z6886,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z561 4),Z3885,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1374,Z5407,Z1374,Z1374⟩,⟨Z2210,Z6046,Z2210,Z2210⟩,⟨Z2909,Z7076,Z2909,Z2909⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4476 u42 42) u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u87 (R u79 Z1596 79) 87),Z5540,(R u87 (R u79 Z1596 79) 87),(R u87 (R u79 Z1596 79) 87)⟩,⟨Z2429,Z6330,Z2429,Z2429⟩,⟨Z3205,(R Z7352 u64 64),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3493,Z7655,(R u4 Z157 4)⟩,⟨(R u68 Z1013 68),Z4704,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1905 117),Z5739,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2662,Z6666,Z2662,Z2662⟩⟩,⟨⟨(R u68 Z365 68),Z3759,Z7824,(R u68 Z365 68)⟩,⟨(R Z1234 u96 96),(R Z5190 u124 124),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2033,Z5833,Z2033,Z2033⟩,⟨(R u117 Z2780 117),(R Z6945 u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z619,Z4172,Z619,Z619⟩,⟨(R u32 Z1395 32),Z5429,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R (R Z2294 u106 106) u124 124),Z6110,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R u121 Z2937 121),(R Z7187 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u79 (R u78 Z785 78) 79),Z4532,(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨(R u1 Z1663 1),(R Z5557 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2461,Z6394,Z2461,Z2461⟩,⟨Z3258,Z7430,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3616,(R Z7684 u64 64),(R u68 Z174 68)⟩,⟨Z1077,Z5086,Z1077,Z1077⟩,⟨Z1946,(R (R (R Z5760 u42 42) u106 106) u107 107),Z1946,Z1946⟩,⟨Z2689,(R Z6706 u64 64),Z2689,Z2689⟩⟩,⟨⟨(R u65 Z421 65),Z3803,(R Z7845 u64 64),(R u65 Z421 65)⟩,⟨(R u30 Z1300 30),(R (R Z5353 u42 42) u106 106),(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨Z2062,Z5859,Z2062,Z2062⟩,⟨(R u117 Z2833 117),Z6986,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u79 Z640 79),Z4300,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1447,(R (R Z5472 u42 42) u106 106),Z1447,Z1447⟩,⟨Z2346,Z6178,Z2346,Z2346⟩,⟨(R u121 Z2979 121),(R Z7237 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z885,(R (R Z4566 u42 42) u106 106),Z885,Z885⟩,⟨(R Z1760 u106 106),Z5655,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2488,Z6462,Z2488,Z2488⟩,⟨Z3321,Z7468,Z3321,Z3321⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38793 ok38793)
