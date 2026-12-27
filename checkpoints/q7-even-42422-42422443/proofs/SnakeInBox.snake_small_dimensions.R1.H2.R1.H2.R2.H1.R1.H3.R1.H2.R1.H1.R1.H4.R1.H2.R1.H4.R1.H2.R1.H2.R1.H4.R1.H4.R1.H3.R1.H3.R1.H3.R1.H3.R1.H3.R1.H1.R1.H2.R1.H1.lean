import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s32343 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3391835) (lf 936852082894962748) (lf 77978150488493595035746308)) (node (lf 100617059360931) (lf 9371981911925203976236) (lf 100617059360931) (lf 100617059360931)) (node (lf 15638077641) (lf 981902372551442516) (lf 15638077641) (lf 15638077641)) (node (lf 136904835899593) (lf 114355853836368) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 13624369291) (lf 918828887084204037) (lf 13624369291) (lf 13624369291)) (node (lf 8707709974640019669132) (lf 9371864822732938641460) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123709085573325) (lf 139652607492186) (lf 123709085573325) (lf 123709085573325)) (node (lf 958515) (lf 846753702068322316) (lf 958515) (lf 958515))) (node (node (lf 1237015) (lf 1135019265344110668) (lf 1237015) (lf 1237015)) (node (lf 9002857884217955877012) (lf 119858981978166) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 136904298930329) (lf 1022399588717477908) (lf 136904298930329) (lf 136904298930329)) (node (lf 1007707) (lf 7969840197942238478356) (lf 1007707) (lf 1007707))) (node (node (lf 10478164982626674442252) (lf 16912539772) (lf 10478164982626674442252) (lf 10478164982626674442252)) (node (lf 12617908384) (lf 963882476215369804) (lf 12617908384) (lf 12617908384)) (node (lf 6510338141) (lf 124805576065060) (lf 6510338141) (lf 6510338141)) (node (lf 3211559) (lf 846764695037116448) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1089541) (lf 3359079) (lf 1044949469739335760) (lf 1089541)) (node (lf 7046766629) (lf 8043618181331607306286) (lf 7046766629) (lf 7046766629)) (node (lf 14698537163) (lf 1144037459110920276) (lf 14698537163) (lf 14698537163)) (node (lf 811051) (lf 6124958620587021942796) (lf 811051) (lf 811051))) (node (node (lf 11745222795) (lf 837768495663366196) (lf 11745222795) (lf 11745222795)) (node (lf 1071953480082866342) (lf 1144013269855010868) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 6107619411) (lf 138553766936676) (lf 6107619411) (lf 6107619411)) (node (lf 1859763) (lf 666610814337318926) (lf 1859763) (lf 1859763))) (node (node (lf 5972893719) (lf 1089620) (lf 5972893719) (lf 5972893719)) (node (lf 12282282134) (lf 139650191573046) (lf 12282282134) (lf 12282282134)) (node (lf 121510733373595) (lf 1022438071625023508) (lf 121510733373595) (lf 121510733373595)) (node (lf 2089087) (lf 1044916484390502420) (lf 2089087) (lf 2089087))) (node (node (lf 1297089471455625232) (lf 9371756731943835041836) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 55530505150531) (lf 9298140910026889052236) (lf 55530505150531) (lf 55530505150531)) (node (lf 123709890961617) (lf 1022438072832983078) (lf 123709890961617) (lf 123709890961617)) (node (lf 3522869) (lf 8560280130087163756576) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1630343) (lf 3424627) (lf 1630343) (lf 1630343)) (node (lf 11611234467) (lf 9298122879135705120814) (lf 11611234467) (lf 11611234467)) (node (lf 130306960662733) (lf 9371927891819419615318) (lf 130306960662733) (lf 130306960662733)) (node (lf 9224444023323630321834) (lf 6051225687487578062860) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10805715087) (lf 1026920779524898870) (lf 10805715087) (lf 10805715087)) (node (lf 3557187619) (lf 9298194940028278063156) (lf 3557187619) (lf 3557187619)) (node (lf 102762974726248130400518164) (lf 1022399588180606988) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16712114357) (lf 7969687075554907602964) (lf 16712114357) (lf 16712114357))) (node (node (lf 6107127827) (lf 1035947769988956250) (lf 6107127827) (lf 6107127827)) (node (lf 103916399583387) (lf 1008908577555513402) (lf 103916399583387) (lf 103916399583387)) (node (lf 8389369947) (lf 124804636852246) (lf 8389369947) (lf 8389369947)) (node (lf 211114555015264) (lf 936831192174034966) (lf 211114555015264) (lf 211114555015264))) (node (node (lf 8338730055520019054755) (lf 7896125292435443646508) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 47834057990211) (lf 981897974504915022) (lf 47834057990211) (lf 47834057990211)) (node (lf 1876069) (lf 138002668585016) (lf 1876069) (lf 1876069)) (node (lf 3195205) (lf 8117360117232259432486) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1384593) (lf 3359103) (lf 1384593) (lf 1384593)) (node (lf 97318390292645) (lf 9372080992216517935150) (lf 97318390292645) (lf 97318390292645)) (node (lf 131405666967751) (lf 9298276023513268551766) (lf 131405666967751) (lf 131405666967751)) (node (lf 8523735143) (lf 720652912501719052) (lf 8523735143) (lf 8523735143))) (node (node (lf 10403111059) (lf 12482723847) (lf 10403111059) (lf 10403111059)) (node (lf 6863008549520194945170) (lf 112162400469046) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 118211594469526) (lf 124803965763596) (lf 118211594469526) (lf 118211594469526)) (node (lf 8121147481) (lf 7674584206371291693076) (lf 8121147481) (lf 8121147481))) (node (node (lf 1812111373) (lf 1035953267681312868) (lf 1812111373) (lf 1812111373)) (node (lf 8389107757) (lf 125356808634426) (lf 8389107757) (lf 8389107757)) (node (lf 138553499295962) (lf 1022407286104293408) (lf 138553499295962) (lf 138553499295962)) (node (lf 3244303) (lf 846761396502233114) (lf 3244303) (lf 3244303))) (node (node (lf 6641602578041397330052) (lf 1135001672419541036) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4899528773) (lf 9150566958536455831630) (lf 4899528773) (lf 4899528773)) (node (lf 128108608413863) (lf 124809334456382) (lf 128108608413863) (lf 128108608413863)) (node (lf 3244369) (lf 990895278289027128) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1597573) (lf 3539291) (lf 8560280145480326545468) (lf 1597573)) (node (lf 6715398561535624495238) (lf 9372062976718496792620) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 5167996995) (lf 14362001492) (lf 5167996995) (lf 5167996995)) (node (lf 1049465172316979368) (lf 990910671921840216) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 5167489035) (lf 1008900880973791237) (lf 5167489035) (lf 5167489035)) (node (lf 26941189316623) (lf 8265069185507607035956) (lf 26941189316623) (lf 26941189316623)) (node (lf 123709085556937) (lf 125359358771296) (lf 123709085556937) (lf 123709085556937)) (node (lf 811091) (lf 990868890009976844) (lf 811091) (lf 811091))) (node (node (lf 118207768879251) (lf 1008919575154917454) (lf 118207768879251) (lf 118207768879251)) (node (lf 34638441930791) (lf 123157516910646) (lf 34638441930791) (lf 34638441930791)) (node (lf 1117012018962432152) (lf 1022408384810631188) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 2056411) (lf 882786895388983316) (lf 2056411) (lf 2056411))) (node (node (lf 10478164998020239884300) (lf 17046757502) (lf 10478164998020239884300) (lf 10478164998020239884300)) (node (lf 1441952) (lf 13690896460) (lf 1441952) (lf 1441952)) (node (lf 53332690018337) (lf 1022431475628900388) (lf 53332690018337) (lf 53332690018337)) (node (lf 3375405) (lf 846764697184600096) (lf 3375405) (lf 3375405)))) (node (node (node (lf 565253) (lf 3178857) (lf 565253) (lf 565253)) (node (lf 11342766245) (lf 9297996778346138517550) (lf 11342766245) (lf 11342766245)) (node (lf 1679437) (lf 1144040757645852756) (lf 1679437) (lf 1679437)) (node (lf 1941731) (lf 5903624713299868942348) (lf 1941731) (lf 1941731))) (node (node (lf 1187857) (lf 1008905279020367877) (lf 1187857) (lf 1187857)) (node (lf 1450033) (lf 9371909858729212428340) (lf 1450033) (lf 1450033)) (node (lf 14430134419) (lf 136354877866086) (lf 14430134419) (lf 14430134419)) (node (lf 8389599349) (lf 7674566188674247294990) (lf 8389599349) (lf 8389599349))) (node (node (lf 3825475609) (lf 138547525812308) (lf 3825475609) (lf 3825475609)) (node (lf 11511025036863824265240) (lf 918836584202731578) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 9224362949183415074970) (lf 1022405086409916438) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 8523735103) (lf 8117288050842128351254) (lf 8523735103) (lf 8523735103))) (node (node (lf 15100813457) (lf 9297978762848117375020) (lf 15100813457) (lf 15100813457)) (node (lf 55531042086981) (lf 9298167931624653324364) (lf 55531042086981) (lf 55531042086981)) (node (lf 1013430876934635680) (lf 1022431476434206768) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3178809) (lf 8560081973902582349860) (lf 3178809) (lf 3178809)))) (node (node (node (lf 598033) (lf 3252619) (lf 598033) (lf 598033)) (node (lf 12550791339) (lf 9371927869829187059758) (lf 12550791339) (lf 12550791339)) (node (lf 8707854109071898132676) (lf 9298167937122211463254) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315693613) (lf 693631312589963276) (lf 7315693613) (lf 7315693613))) (node (node (lf 11879456909) (lf 1135007170581987382) (lf 11879456909) (lf 11879456909)) (node (lf 3691405331) (lf 139650057355316) (lf 3691405331) (lf 3691405331)) (node (lf 48934106488855) (lf 1022407284762116108) (lf 48934106488855) (lf 48934106488855)) (node (lf 1135043461982748852) (lf 6051252713483388846100) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 50031738707979) (lf 14630838362) (lf 50031738707979) (lf 50031738707979)) (node (lf 9224218816401005428890) (lf 1144016568389894202) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 68725987057741) (lf 1022408385213284378) (lf 68725987057741) (lf 68725987057741)) (node (lf 3260675) (lf 720660606532976666) (lf 3260675) (lf 3260675))) (node (node (lf 55528894275619) (lf 9371864818334892130348) (lf 55528894275619) (lf 55528894275619)) (node (lf 98531217821732469624815622) (lf 1144027563506171982) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 107598678076771388835266596) (lf 127558583386168) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3211591) (lf 1044926379994841126) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1646761) (lf 3473791) (lf 1646761) (lf 1646761)) (node (lf 103915460059277) (lf 9371765743541136310324) (lf 103915460059277) (lf 103915460059277)) (node (lf 1071971074416656582) (lf 123159932829786) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 8523735087) (lf 738667311011233804) (lf 8523735087) (lf 8523735087))) (node (node (lf 14161240211) (lf 1144016568860000314) (lf 14161240211) (lf 14161240211)) (node (lf 33538930286613) (lf 8043708257722201391158) (lf 33538930286613) (lf 33538930286613)) (node (lf 66526426882133) (lf 1022405085873045518) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121032761) (lf 747678906165018644) (lf 8121032761) (lf 8121032761))) (node (node (lf 6241345549) (lf 15436128358) (lf 6241345549) (lf 6241345549)) (node (lf 103916399665325) (lf 136351925076026) (lf 103916399665325) (lf 103916399665325)) (node (lf 53332690034767) (lf 1022420480244023328) (lf 53332690034767) (lf 53332690034767)) (node (lf 3326231) (lf 990876586591371290) (lf 3326231) (lf 3326231))) (node (node (lf 8412526040113757855876) (lf 9150548925446248644652) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 5973286981) (lf 9298167932724164952142) (lf 5973286981) (lf 5973286981)) (node (lf 1071983720075411622) (lf 124807723860036) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3424597) (lf 108857959956536) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1597575) (lf 3318163) (lf 1044943972181000254) (lf 1597575)) (node (lf 8486322024707295297670) (lf 9297969756748374245422) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6107521091) (lf 1008926169741606996) (lf 6107521091) (lf 6107521091)) (node (lf 893027) (lf 118755510960216) (lf 893027) (lf 893027))) (node (node (lf 774698310208405636) (lf 1116987274514333740) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 91277957880799342247591950) (lf 9298086853637220974644) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1008921229322190992) (lf 138553498501216) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2056437) (lf 8117450174931155845132) (lf 2056437) (lf 2056437))) (node (node (lf 12282159251) (lf 13825531982) (lf 12282159251) (lf 12282159251)) (node (lf 34638307581975) (lf 9150611981338590085174) (lf 34638307581975) (lf 34638307581975)) (node (lf 52233044189211) (lf 1022420479438716948) (lf 52233044189211) (lf 52233044189211)) (node (lf 114852565098911132447113276) (lf 8117450179329202356244) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10403111055) (lf 9371729710346070769708) (lf 10403111055) (lf 10403111055)) (node (lf 13356277955) (lf 8043744298613848326220) (lf 13356277955) (lf 13356277955)) (node (lf 6510321753) (lf 1044959919126413348) (lf 6510321753) (lf 6510321753)) (node (lf 3522861) (lf 1044923081460006944) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1613957) (lf 3359083) (lf 1613957) (lf 1613957)) (node (lf 15637749925) (lf 9298086850338686091310) (lf 15637749925) (lf 15637749925)) (node (lf 100344827939109294114947140) (lf 1135043453861691476) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2056431) (lf 6936642381429482881036) (lf 2056431) (lf 2056431))) (node (node (lf 5435957263) (lf 12080685108) (lf 5435957263) (lf 5435957263)) (node (lf 11879702697) (lf 9298140896832749518900) (lf 11879702697) (lf 11879702697)) (node (lf 46734814781461) (lf 9372063008604333998182) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389566565) (lf 78071634313230) (lf 8389566565) (lf 8389566565))) (node (node (lf 10805780631) (lf 1035945571099918422) (lf 10805780631) (lf 10805780631)) (node (lf 34638710399003) (lf 112162668904506) (lf 34638710399003) (lf 34638710399003)) (node (lf 53332555817037) (lf 124804636540950) (lf 53332555817037) (lf 53332555817037)) (node (lf 2089210) (lf 747680007824130070) (lf 2089210) (lf 2089210))) (node (node (lf 2617548835) (lf 7896044227642150830124) (lf 2617548835) (lf 2617548835)) (node (lf 125907840311491) (lf 9371972922318135263308) (lf 125907840311491) (lf 125907840311491)) (node (lf 827491) (lf 124806381682736) (lf 827491) (lf 827491)) (node (lf 3391803) (lf 846766894060372004) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1253511) (lf 3219847) (lf 1253511) (lf 1253511)) (node (lf 1417261) (lf 9371972905825460846638) (lf 1417261) (lf 1417261)) (node (lf 8707854107422429315212) (lf 9150611998930776129622) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16980484325) (lf 8559982881516640485388) (lf 16980484325) (lf 16980484325))) (node (node (lf 14027202705) (lf 918836587491065914) (lf 14027202705) (lf 14027202705)) (node (lf 12550840499) (lf 8043618185729653817398) (lf 12550840499) (lf 12550840499)) (node (lf 103367511405016791359471638) (lf 1022420478901846028) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8121147447) (lf 720657308400746516) (lf 8121147447) (lf 8121147447))) (node (node (lf 14698111115) (lf 1035951068658057312) (lf 14698111115) (lf 14698111115)) (node (lf 4094124085) (lf 119859250413626) (lf 4094124085) (lf 4094124085)) (node (lf 6241820749) (lf 124804905025562) (lf 6241820749) (lf 6241820749)) (node (lf 3514795) (lf 8117288053041151606810) (lf 3514795) (lf 3514795))) (node (node (lf 88255274414891845003001860) (lf 113261241024556) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127007486173379) (lf 8486466157483194499150) (lf 127007486173379) (lf 127007486173379)) (node (lf 8707908163813707907236) (lf 1130524465366270012) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3244363) (lf 1044926379994890278) (lf 3244363) (lf 3244363)))) (node (node (node (lf 9597722763) (lf 3244417) (lf 9597722763) (lf 9597722763)) (node (lf 103915728511117) (lf 9297996781644673400884) (lf 103915728511117) (lf 103915728511117)) (node (lf 1071971074416623758) (lf 125358956118106) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16040911023) (lf 846753699786588172) (lf 16040911023) (lf 16040911023))) (node (node (lf 5704458261) (lf 981896877879017548) (lf 5704458261) (lf 5704458261)) (node (lf 93091568025198314593337364) (lf 1008906378532257846) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103971162662587912732344344) (lf 124804099670030) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 136905641238745) (lf 81368021663764) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 6241394709) (lf 1144040758250029158) (lf 6241394709) (lf 6241394709)) (node (lf 16980091053) (lf 9372080998813587701818) (lf 16980091053) (lf 16980091053)) (node (lf 69825498701903) (lf 1022431475360464928) (lf 69825498701903) (lf 69825498701903)) (node (lf 3522845) (lf 6936714450018637217824) (lf 3522845) (lf 3522845))) (node (node (lf 88858040197222780681601030) (lf 9298140892434703007788) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13490512069) (lf 9298185947122674466894) (lf 13490512069) (lf 13490512069)) (node (lf 66527500738601) (lf 1022438074980466758) (lf 66527500738601) (lf 66527500738601)) (node (lf 3359063) (lf 127550328913976) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1335443) (lf 3424613) (lf 8117504248913009967172) (lf 1335443)) (node (lf 3825541159) (lf 8486322024702932336686) (lf 3825541159) (lf 3825541159)) (node (lf 13758980291) (lf 1144034160575987796) (lf 13758980291) (lf 13758980291)) (node (lf 909411) (lf 138003474006108) (lf 909411) (lf 909411))) (node (node (lf 1171471) (lf 1135002772669693998) (lf 1171471) (lf 1171471)) (node (lf 97318524510351) (lf 1026919677798547508) (lf 97318524510351) (lf 97318524510351)) (node (lf 5839167571) (lf 126459138850916) (lf 5839167571) (lf 5839167571)) (node (lf 2056419) (lf 8560262104693537964044) (lf 2056419) (lf 2056419))) (node (node (lf 1253401) (lf 123154228576340) (lf 1253401) (lf 1253401)) (node (lf 100617327796375) (lf 9150620988537844842550) (lf 100617327796375) (lf 100617327796375)) (node (lf 104576584825608357357895706) (lf 1022431474555158548) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1139548161054703804) (lf 972858889681436692) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10738679950) (lf 8043591158634331406380) (lf 10738679950) (lf 10738679950)) (node (lf 14161600707) (lf 9298122895628379537484) (lf 14161600707) (lf 14161600707)) (node (lf 6510288977) (lf 1022424878693253158) (lf 6510288977) (lf 6510288977)) (node (lf 3375413) (lf 8117540257918819696672) (lf 3375413) (lf 3375413)))) (node (node (node (lf 581639) (lf 3285391) (lf 581639) (lf 581639)) (node (lf 3959791659) (lf 1144009971320127534) (lf 3959791659) (lf 3959791659)) (node (lf 100344827939109294114897932) (lf 8412697199984778100822) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1859755) (lf 8117234002149041668108) (lf 1859755) (lf 1859755))) (node (node (lf 3288604689) (lf 1144013270325116980) (lf 3288604689) (lf 3288604689)) (node (lf 797232803100295312) (lf 9371954894725486215220) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 102762974726248130400632900) (lf 139654889193596) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7852564533) (lf 6125012668180596998164) (lf 7852564533) (lf 7852564533))) (node (node (lf 14563942553) (lf 1135024762768031830) (lf 14563942553) (lf 14563942553)) (node (lf 94905178124558541550600218) (lf 8043708259921224646714) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725718605909) (lf 1022431474689376278) (lf 68725718605909) (lf 68725718605909)) (node (lf 8523849825) (lf 8117414151631694954518) (lf 8523849825) (lf 8523849825))) (node (node (lf 11476967587) (lf 9297996777246626889772) (lf 11476967587) (lf 11476967587)) (node (lf 1026930679425286276) (lf 139651667968076) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1876195) (lf 15234220088) (lf 1876195) (lf 1876195)) (node (lf 3522875) (lf 8117414159328276348964) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1253509) (lf 3441021) (lf 1253509) (lf 1253509)) (node (lf 90673421238059478307651620) (lf 138550143057966) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 52232104501263) (lf 9298194958719975735382) (lf 52232104501263) (lf 52232104501263)) (node (lf 16980484269) (lf 720652910354235404) (lf 16980484269) (lf 16980484269))) (node (node (lf 10134659219) (lf 1008908580172857402) (lf 10134659219) (lf 10134659219)) (node (lf 12282388643) (lf 9297996782744185028662) (lf 12282388643) (lf 12282388643)) (node (lf 118761685926086) (lf 972854491970469900) (lf 118761685926086) (lf 118761685926086)) (node (lf 7986798679) (lf 8560009907512451268628) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214813717) (lf 15033491552) (lf 2214813717) (lf 2214813717)) (node (lf 8389107771) (lf 123157785346106) (lf 8389107771) (lf 8389107771)) (node (lf 139103322218715) (lf 1022435873004388378) (lf 139103322218715) (lf 139103322218715)) (node (lf 3227913) (lf 8117306067439661121562) (lf 3227913) (lf 3227913))) (node (node (lf 99517413531813) (lf 963864884029325356) (lf 99517413531813) (lf 99517413531813)) (node (lf 8486430125394151096454) (lf 9371909873022863589454) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 57731273252903) (lf 124807723647038) (lf 57731273252903) (lf 57731273252903)) (node (lf 3490125) (lf 1044931877553029168) (lf 3490125) (lf 3490125)))) (node (node (node (lf 10403045515) (lf 810742499852582956) (lf 10403045515) (lf 10403045515)) (node (lf 6936768500368374268044) (lf 8043699249423435006004) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12396644407632502292552) (lf 9298194960918998990938) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 1144045712428351662) (lf 846753699920838668) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 83572884127876) (lf 13691297868) (lf 83572884127876) (lf 83572884127876)) (node (lf 846776247694688404) (lf 8043744286519220420662) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 123709622509721) (lf 1022435872199081998) (lf 123709622509721) (lf 123709622509721)) (node (lf 136905574121688) (lf 81370169147412) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 4093812749) (lf 16644104312) (lf 4093812749) (lf 4093812749)) (node (lf 69823216705591) (lf 8265069198701746569292) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825364418639) (lf 124805307940896) (lf 69825364418639) (lf 69825364418639)) (node (lf 3178789) (lf 846764694902865952) (lf 3178789) (lf 3178789))) (node (node (lf 127004935774371) (lf 9371954890327439704108) (lf 127004935774371) (lf 127004935774371)) (node (lf 14027399365) (lf 136353267253326) (lf 14027399365) (lf 14027399365)) (node (lf 136904835916005) (lf 1022435876628267088) (lf 136904835916005) (lf 136904835916005)) (node (lf 3490135) (lf 990895278289043516) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 1138821) (lf 3440987) (lf 8117540273311982485564) (lf 1138821)) (node (lf 127005338427555) (lf 136350985551916) (lf 127005338427555) (lf 127005338427555)) (node (lf 15638143177) (lf 1008923970718318676) (lf 15638143177) (lf 15638143177)) (node (lf 136904835899561) (lf 124808529166416) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 7453250302387237781643) (lf 918828890909671468) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8707709976289488437388) (lf 927840484922605620) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912858316945) (lf 9298276025712291807322) (lf 114912858316945) (lf 114912858316945)) (node (lf 974947) (lf 8560136003903971360780) (lf 974947) (lf 974947))) (node (node (lf 10256632912558071889926) (lf 1144026464464650316) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1098981675319459988) (lf 9298140897932261146678) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1117015867454570696) (lf 1022401787740766228) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1007675) (lf 8117414150532183326740) (lf 1007675) (lf 1007675))) (node (node (lf 10478164998020239933460) (lf 17046683653) (lf 10478164998020239933460) (lf 10478164998020239933460)) (node (lf 1540272) (lf 981896874993287244) (lf 1540272) (lf 1540272)) (node (lf 53332690051105) (lf 1022420480512458788) (lf 53332690051105) (lf 53332690051105)) (node (lf 3260711) (lf 7674692299359418548256) (lf 3260711) (lf 3260711)))) (node (node (node (lf 106501) (lf 3408231) (lf 990910671586295896) (lf 106501)) (node (lf 3825606697) (lf 8264979110216524578862) (lf 3825606697) (lf 3825606697)) (node (lf 13893197963) (lf 15301640276) (lf 13893197963) (lf 13893197963)) (node (lf 614443) (lf 639588117061419020) (lf 614443) (lf 614443))) (node (node (lf 13892706443) (lf 918833285130780677) (lf 13892706443) (lf 13892706443)) (node (lf 1071953480082866318) (lf 8265105214304626065460) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 5839151171) (lf 139653278580836) (lf 5839151171) (lf 5839151171)) (node (lf 1728691) (lf 675618015739559950) (lf 1728691) (lf 1728691))) (node (node (lf 2214797333) (lf 688135) (lf 2214797333) (lf 2214797333)) (node (lf 100617260679318) (lf 9298276005921082507318) (lf 100617260679318) (lf 100617260679318)) (node (lf 1126020867820241098) (lf 124804502634516) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 8523800687) (lf 6125039690877872898070) (lf 8523800687) (lf 8523800687))) (node (node (lf 1319065) (lf 819749695819005996) (lf 1319065) (lf 1319065)) (node (lf 55531042021443) (lf 9371927886321861476428) (lf 55531042021443) (lf 55531042021443)) (node (lf 123709890961569) (lf 124805710594086) (lf 123709890961569) (lf 123709890961569)) (node (lf 3359031) (lf 1044923081460269088) (lf 3359031) (lf 3359031)))) (node (node (node (lf 139271) (lf 3473779) (lf 139271) (lf 139271)) (node (lf 12550774955) (lf 9371909855430677545006) (lf 12550774955) (lf 12550774955)) (node (lf 121510062301325) (lf 8412724221582542372950) (lf 121510062301325) (lf 121510062301325)) (node (lf 1941613) (lf 6125012663782550487052) (lf 1941613) (lf 1941613))) (node (node (lf 11879456911) (lf 12214902838) (lf 11879456911) (lf 11879456911)) (node (lf 3557187603) (lf 9371981916323250487348) (lf 3557187603) (lf 3557187603)) (node (lf 1761367) (lf 1022401787203895308) (lf 1761367) (lf 1761367)) (node (lf 16980549861) (lf 8117261028144852451348) (lf 16980549861) (lf 16980549861))) (node (node (lf 3959644171) (lf 14630469637) (lf 3959644171) (lf 3959644171)) (node (lf 1126003273486450858) (lf 12482936890) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 53332555767885) (lf 1044959918186889238) (lf 53332555767885) (lf 53332555767885)) (node (lf 3162371) (lf 990874387702579222) (lf 3162371) (lf 3162371))) (node (node (lf 1351717) (lf 8043699245025388494892) (lf 1351717) (lf 1351717)) (node (lf 56630687948871) (lf 1026933971449708622) (lf 56630687948871) (lf 56630687948871)) (node (lf 57731139018789) (lf 124809065988152) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260741) (lf 8560081975002093977638) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1646737) (lf 3383707) (lf 1646737) (lf 1646737)) (node (lf 103915728511147) (lf 6863008549512073887796) (lf 103915728511147) (lf 103915728511147)) (node (lf 114912858267791) (lf 9372062999808240975958) (lf 114912858267791) (lf 114912858267791)) (node (lf 7449927759) (lf 8560009903114404757516) (lf 7449927759) (lf 7449927759))) (node (node (lf 12013723795) (lf 12483354682) (lf 12013723795) (lf 12013723795)) (node (lf 1482805) (lf 9150503894947532996662) (lf 1482805) (lf 1482805)) (node (lf 1777753) (lf 1044959917515800588) (lf 1777753) (lf 1777753)) (node (lf 8121147449) (lf 8117306064141126238228) (lf 8121147449) (lf 8121147449))) (node (node (lf 4093861909) (lf 15301910628) (lf 4093861909) (lf 4093861909)) (node (lf 12685107381) (lf 9298185936127558189114) (lf 12685107381) (lf 12685107381)) (node (lf 138553297944780) (lf 1022408385615937568) (lf 138553297944780) (lf 138553297944780)) (node (lf 3162391) (lf 7969840201240773361690) (lf 3162391) (lf 3162391))) (node (node (lf 8412490009117514285188) (lf 1144008871808499756) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5436416071) (lf 9298140911126400680014) (lf 5436416071) (lf 5436416071)) (node (lf 1071984270166999238) (lf 6644547646) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3342673) (lf 103360401735736) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1138823) (lf 3162463) (lf 1044938474623057980) (lf 1138823)) (node (lf 8486285992611741450374) (lf 9372080991117006307372) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6107537483) (lf 1117010363385823316) (lf 6107537483) (lf 6107537483)) (node (lf 9150634525732254580904) (lf 1022438076188426328) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 5167521805) (lf 1008900883591462956) (lf 5167521805) (lf 5167521805)) (node (lf 34637904994319) (lf 8412643138097551884340) (lf 34637904994319) (lf 34637904994319)) (node (lf 123709085556881) (lf 9371972933313251541088) (lf 123709085556881) (lf 123709085556881)) (node (lf 811059) (lf 76972122685452) (lf 811059) (lf 811059))) (node (node (lf 12282175639) (lf 13825064965) (lf 12282175639) (lf 12282175639)) (node (lf 34638441930775) (lf 9371954895824997842998) (lf 34638441930775) (lf 34638441930775)) (node (lf 9150593986187843141784) (lf 1022413882368851988) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 2056379) (lf 990873288056487956) (lf 2056379) (lf 2056379))) (node (node (lf 10805797015) (lf 1135043454465704056) (lf 10805797015) (lf 10805797015)) (node (lf 12617908384) (lf 1117004865827668044) (lf 12617908384) (lf 12617908384)) (node (lf 6510338129) (lf 1022435873675477028) (lf 6510338129) (lf 6510338129)) (node (lf 3440941) (lf 8560136014899087638560) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1155205) (lf 3228009) (lf 1155205) (lf 1155205)) (node (lf 11879653543) (lf 9371783754641110941742) (lf 11879653543) (lf 11879653543)) (node (lf 42336231399437) (lf 16643981396) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941707) (lf 6051198665889813790732) (lf 1941707) (lf 1941707))) (node (node (lf 1140973581) (lf 1008905281503756340) (lf 1140973581) (lf 1140973581)) (node (lf 26941189365801) (lf 8412697181293080428596) (lf 26941189365801) (lf 26941189365801)) (node (lf 14698569923) (lf 138553901154406) (lf 14698569923) (lf 14698569923)) (node (lf 8121131109) (lf 8117315068041846112270) (lf 8121131109) (lf 8121131109))) (node (node (lf 5972959257) (lf 981902375437156438) (lf 5972959257) (lf 5972959257)) (node (lf 11511308765289750265880) (lf 7896125300132025040954) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1126020317460381850) (lf 1022407285433204758) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 8523604031) (lf 6936714444521079078934) (lf 8523604031) (lf 8523604031))) (node (node (lf 1843361) (lf 7527109346167288709164) (lf 1843361) (lf 1843361)) (node (lf 97926090784102505085681668) (lf 9371954907919625748556) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123709823844512) (lf 1130517867491098672) (lf 123709823844512) (lf 123709823844512)) (node (lf 3277113) (lf 882795691481956388) (lf 3277113) (lf 3277113)))) (node (node (node (lf 335897) (lf 3408249) (lf 335897) (lf 335897)) (node (lf 11745452171) (lf 123156980039726) (lf 11745452171) (lf 11745452171)) (node (lf 8117504253868195217548) (lf 9371954913417183887446) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8389501005) (lf 7969687071156861091852) (lf 8389501005) (lf 8389501005))) (node (node (lf 14026940557) (lf 1135007170716205110) (lf 14026940557) (lf 14026940557)) (node (lf 3959840803) (lf 9372062981116543303732) (lf 3959840803) (lf 3959840803)) (node (lf 52232641372183) (lf 1022408384273760268) (lf 52232641372183) (lf 52232641372183)) (node (lf 8523817079) (lf 6125039689778361270292) (lf 8523817079) (lf 8523817079))) (node (node (lf 12550627475) (lf 1117012563281772634) (lf 12550627475) (lf 12550627475)) (node (lf 1126002723126591642) (lf 8265105217603160948794) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6510321741) (lf 1022413882771505178) (lf 6510321741) (lf 6510321741)) (node (lf 3293443) (lf 6936696432321592819738) (lf 3293443) (lf 3293443))) (node (node (lf 55528894341157) (lf 927836086876094508) (lf 55528894341157) (lf 55528894341157)) (node (lf 113812943986883) (lf 8043744299713359953998) (lf 113812943986883) (lf 113812943986883)) (node (lf 134705812644005) (lf 1022431477239513148) (lf 134705812644005) (lf 134705812644005)) (node (lf 3260743) (lf 846767993571999782) (lf 3260743) (lf 3260743)))) (node (node (node (lf 7379454317793767374980) (lf 3506559) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 103915728511141) (lf 7527109350565335220276) (lf 103915728511141) (lf 103915728511141)) (node (lf 936862535504150670) (lf 9298167939321234718810) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 7449731119) (lf 747674508118507532) (lf 7449731119) (lf 7449731119))) (node (node (lf 7748434236364146507923) (lf 927853682350473292) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339638464533) (lf 113261912113206) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106603545) (lf 1022407284896333838) (lf 48934106603545) (lf 48934106603545)) (node (lf 8120901689) (lf 8117315071340380995604) (lf 8120901689) (lf 8120901689))) (node (node (lf 6241624091) (lf 15436144742) (lf 6241624091) (lf 6241624091)) (node (lf 139100906021037) (lf 138550948364346) (lf 139100906021037) (lf 139100906021037)) (node (lf 69825498701915) (lf 124805307678752) (lf 69825498701915) (lf 69825498701915)) (node (lf 3375389) (lf 84668704079898) (lf 3375389) (lf 3375389))) (node (node (lf 1368103) (lf 9298122878036193493036) (lf 1368103) (lf 1368103)) (node (lf 7047028805) (lf 9371954909019137376334) (lf 7047028805) (lf 7047028805)) (node (lf 1908841) (lf 1022431477910601798) (lf 1908841) (lf 1908841)) (node (lf 3473749) (lf 114355518177336) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1204363) (lf 3514795) (lf 114355518177342) (lf 1204363)) (node (lf 1384489) (lf 9371756733043346669614) (lf 1384489) (lf 1384489)) (node (lf 6107521035) (lf 1026940568519524436) (lf 6107521035) (lf 6107521035)) (node (lf 1007725) (lf 1044959922616074328) (lf 1007725) (lf 1007725))) (node (node (lf 918813498284261508) (lf 1135001673023848492) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 91277957943850287122169870) (lf 9371873829932193398836) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1008921229322158224) (lf 139653010145376) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2007267) (lf 882782499087351820) (lf 2007267) (lf 2007267))) (node (node (lf 14429642899) (lf 1135020364117164039) (lf 14429642899) (lf 14429642899)) (node (lf 93696104730989123407855654) (lf 9298185933928534933558) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 52232909905995) (lf 81370504740884) (lf 52232909905995) (lf 52232909905995)) (node (lf 139104664395965) (lf 8117504222524730900500) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 87971266216078) (lf 6862999537914772619308) (lf 87971266216078) (lf 87971266216078)) (node (lf 13624713411) (lf 8265105227498765598796) (lf 13624713411) (lf 13624713411)) (node (lf 53332555800609) (lf 1022413883576811558) (lf 53332555800609) (lf 53332555800609)) (node (lf 3359023) (lf 7969930276531855818784) (lf 3359023) (lf 3359023)))) (node (node (node (lf 122887) (lf 3457387) (lf 122887) (lf 122887)) (node (lf 15637815465) (lf 9371873826633658515502) (lf 15637815465) (lf 15637815465)) (node (lf 100344237589254090412032012) (lf 1144050653250650196) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1958091) (lf 666609714825691148) (lf 1958091) (lf 1958091))) (node (node (lf 2214731789) (lf 12080701492) (lf 2214731789) (lf 2214731789)) (node (lf 11879702673) (lf 9371927873127721943092) (lf 11879702673) (lf 11879702673)) (node (lf 51133264076869) (lf 9372081023002843512934) (lf 51133264076869) (lf 51133264076869)) (node (lf 8389566549) (lf 990869989656068110) (lf 8389566549) (lf 8389566549))) (node (node (lf 14563877015) (lf 14362386518) (lf 14563877015) (lf 14563877015)) (node (lf 34638576115755) (lf 9150503897146556252218) (lf 34638576115755) (lf 34638576115755)) (node (lf 68725987057755) (lf 1022420479572934678) (lf 68725987057755) (lf 68725987057755)) (node (lf 17114808558) (lf 846759197344727062) (lf 17114808558) (lf 17114808558))) (node (node (lf 3422855203) (lf 8264979109117012951084) (lf 3422855203) (lf 3422855203)) (node (lf 125907840344261) (lf 126457528238156) (lf 125907840344261) (lf 125907840344261)) (node (lf 843875) (lf 1044959919931719728) (lf 843875) (lf 843875)) (node (lf 3440955) (lf 7231970443788607258660) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1384583) (lf 3375485) (lf 1384583) (lf 1384583)) (node (lf 24741897609229) (lf 126455514972206) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898083468) (lf 9371972927815693402198) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906676941) (lf 6125039685380314759180) (lf 15906676941) (lf 15906676941))) (node (node (lf 1204243) (lf 102263507550266) (lf 1204243) (lf 1204243)) (node (lf 12148170915) (lf 8264979114614571089974) (lf 12148170915) (lf 12148170915)) (node (lf 103367511432038389123694614) (lf 124803965501452) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8523800679) (lf 7969714097152671875092) (lf 8523800679) (lf 8523800679))) (node (node (lf 14698373275) (lf 15033171973) (lf 14698373275) (lf 14698373275)) (node (lf 68723570860085) (lf 9298140900131284402234) (lf 68723570860085) (lf 68723570860085)) (node (lf 8389369941) (lf 1022425977399590938) (lf 8389369941) (lf 8389369941)) (node (lf 3383707) (lf 720660609083113498) (lf 3383707) (lf 3383707))) (node (node (lf 99517413499043) (lf 9150512896649229615148) (lf 99517413499043) (lf 99517413499043)) (node (lf 127008023044291) (lf 117661569302606) (lf 127008023044291) (lf 127008023044291)) (node (lf 9003056068993060733092) (lf 103360737558588) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3375437) (lf 891803991993270310) (lf 3375437) (lf 3375437)))) (node (node (node (lf 10403029131) (lf 1089543) (lf 10403029131) (lf 10403029131)) (node (lf 130304812916909) (lf 9371783757939645825076) (lf 130304812916909) (lf 130304812916909)) (node (lf 1071970524325265550) (lf 9150612001129799385178) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 17114718415) (lf 76969975152652) (lf 17114718415) (lf 17114718415))) (node (node (lf 46732801155093) (lf 1008918473160097797) (lf 46732801155093) (lf 46732801155093)) (node (lf 93091568007182266614972436) (lf 12214501430) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 103972048137830297584074776) (lf 1022425976594284558) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 136905574121688) (lf 882786895388934164) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 4093911053) (lf 16643981317) (lf 4093911053) (lf 4093911053)) (node (lf 139100905971885) (lf 927853679062138956) (lf 139100905971885) (lf 139100905971885)) (node (lf 52232909938767) (lf 1130517866417356832) (lf 52232909938767) (lf 52232909938767)) (node (lf 3178785) (lf 747685502832132128) (lf 3178785) (lf 3178785))) (node (node (lf 88859811084653856798556166) (lf 9371927868729675431980) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027399367) (lf 9371972923417646891086) (lf 14027399367) (lf 14027399367)) (node (lf 108807751456828358694338600) (lf 124807858077766) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3408215) (lf 882808885621538876) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1597587) (lf 3457381) (lf 990900775981645894) (lf 1597587)) (node (lf 7046766631) (lf 100067235512366) (lf 7046766631) (lf 7046766631)) (node (lf 14698520779) (lf 1026943867054456916) (lf 14698520779) (lf 14698520779)) (node (lf 909387) (lf 1044959922884509788) (lf 909387) (lf 909387))) (node (node (lf 9961593089371192508422) (lf 1144009971924451374) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 97318524477583) (lf 12080283700) (lf 97318524477583) (lf 97318524477583)) (node (lf 6107603027) (lf 9150621013826612281444) (lf 6107603027) (lf 6107603027)) (node (lf 2056403) (lf 990868890144440332) (lf 2056403) (lf 2056403))) (node (node (lf 1677910037) (lf 123154362794068) (lf 1677910037) (lf 1677910037)) (node (lf 12282380454) (lf 9371981917422762115126) (lf 12282380454) (lf 12282380454)) (node (lf 104576584816600607743361050) (lf 972858890016981012) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1139548161054572732) (lf 8560262109091584475156) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 10738647182) (lf 8264952087519248678956) (lf 10738647182) (lf 10738647182)) (node (lf 8338874188302428700867) (lf 9371909871923351961676) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332287299617) (lf 1022425978204897318) (lf 53332287299617) (lf 53332287299617)) (node (lf 3424565) (lf 972865486751203360) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1171591) (lf 3482023) (lf 1171591) (lf 1171591)) (node (lf 3959808043) (lf 8043744282121173909550) (lf 3959808043) (lf 3959808043)) (node (lf 121510062301387) (lf 119861129461846) (lf 121510062301387) (lf 121510062301387)) (node (lf 2056395) (lf 666609716973174796) (lf 2056395) (lf 2056395))) (node (node (lf 5436088337) (lf 837769595174993974) (lf 5436088337) (lf 5436088337)) (node (lf 1466419) (lf 125356405981236) (lf 1466419) (lf 1466419)) (node (lf 102762089264516544363790356) (lf 9372081032898448162936) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7852433461) (lf 693635710233821204) (lf 7852433461) (lf 7852433461))) (node (node (lf 972865490711134356) (lf 1144031962022789206) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 94905178115550791936065562) (lf 113262180548666) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6241869909) (lf 1130517865746268182) (lf 6241869909) (lf 6241869909)) (node (lf 8523817057) (lf 846759199626461206) (lf 8523817057) (lf 8523817057))) (node (node (lf 12013838499) (lf 9371783753541599313964) (lf 12013838499) (lf 12013838499)) (node (lf 1026932878448541828) (lf 9372062994310682837068) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1892579) (lf 124807723647032) (lf 1892579) (lf 1892579)) (node (lf 3350935) (lf 1044925280483262500) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1384581) (lf 3473789) (lf 1384581) (lf 1384581)) (node (lf 90673421238059478307651596) (lf 139649654702126) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100949364644900102929465414) (lf 136353804124246) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906480301) (lf 7674566187574735667212) (lf 15906480301) (lf 15906480301))) (node (node (lf 10403094675) (lf 1026922978548154426) (lf 10403094675) (lf 10403094675)) (node (lf 12282388627) (lf 9371783759039157452854) (lf 12282388627) (lf 12282388627)) (node (lf 118761685926038) (lf 1022435872064864268) (lf 118761685926038) (lf 118761685926038)) (node (lf 7986798647) (lf 6936714443421567451156) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214813709) (lf 1144037459580928096) (lf 2214813709) (lf 2214813709)) (node (lf 4094074925) (lf 9298167921729048674362) (lf 4094074925) (lf 4094074925)) (node (lf 139103053766861) (lf 1022438072027676698) (lf 139103053766861) (lf 139103053766861)) (node (lf 3260681) (lf 747682204699901978) (lf 3260681) (lf 3260681))) (node (node (lf 125905692598437) (lf 981879282807242796) (lf 125905692598437) (lf 125905692598437)) (node (lf 8486466154191170060422) (lf 8265123242996786741326) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108203214782563847118798918) (lf 124807857881150) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3440975) (lf 103358254252088) (lf 3440975) (lf 3440975)))) (node (node (node (lf 11476787339) (lf 819749699107340332) (lf 11476787339) (lf 11476787339)) (node (lf 8707709976289488486564) (lf 8265060178308352278580) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12396644407632502292496) (lf 9371981937213971415130) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 974965) (lf 7231970430594467725324) (lf 974965) (lf 974965))) (node (node (lf 810731505810817156) (lf 13691314252) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1098981675319574692) (lf 117659958689846) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 136903762043081) (lf 1022438071222370318) (lf 136903762043081) (lf 136903762043081)) (node (lf 16712007896) (lf 846758097967349780) (lf 16712007896) (lf 16712007896))) (node (node (lf 6241296397) (lf 16912449541) (lf 6241296397) (lf 6241296397)) (node (lf 69823216705583) (lf 113263388508236) (lf 69823216705583) (lf 69823216705583)) (node (lf 12913153249393756520526) (lf 137999447474208) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3195173) (lf 87965091430432) (lf 3195173) (lf 3195173))) (node (node (lf 100617059377319) (lf 125355869110316) (lf 100617059377319) (lf 100617059377319)) (node (lf 14564270277) (lf 138552290541646) (lf 14564270277) (lf 14564270277)) (node (lf 128108608659657) (lf 1130522267685158992) (lf 128108608659657) (lf 128108608659657)) (node (lf 3178841) (lf 103360401752124) (lf 3178841) (lf 3178841)))))) (node (node (node (node (node (lf 1204357) (lf 3473755) (lf 972880879913992252) (lf 1204357)) (node (lf 127005875298467) (lf 138550008840236) (lf 127005875298467) (lf 127005875298467)) (node (lf 1663051) (lf 1026938369496236116) (lf 1663051) (lf 1663051)) (node (lf 1117020816129425608) (lf 138002668699728) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1155085) (lf 94566926155820) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 7896134304032744914996) (lf 1433647) (lf 1433647)) (node (lf 123709085573321) (lf 9372063002007264231514) (lf 123709085573321) (lf 123709085573321)) (node (lf 974931) (lf 936825693676224524) (lf 974931) (lf 974931))) (node (node (lf 10256777027746147745798) (lf 963883578881130574) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1499191) (lf 9371927874227233570870) (lf 1499191) (lf 1499191)) (node (lf 1008925627905540248) (lf 1022405086275698708) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2072827) (lf 846758100114833428) (lf 2072827) (lf 2072827))) (node (node (lf 10478164998020239933452) (lf 17046741118) (lf 10478164998020239933452) (lf 10478164998020239933452)) (node (lf 1540256) (lf 1008918473160163404) (lf 1540256) (lf 1540256)) (node (lf 53332690018385) (lf 124805576114212) (lf 53332690018385) (lf 53332690018385)) (node (lf 3309863) (lf 7969840204539308245024) (lf 3309863) (lf 3309863)))) (node (node (node (lf 172037) (lf 3424615) (lf 1044953867785846872) (lf 172037)) (node (lf 7046832169) (lf 102266258800686) (lf 7046832169) (lf 7046832169)) (node (lf 14698504387) (lf 1144039658134208596) (lf 14698504387) (lf 14698504387)) (node (lf 109412288176133264657432618) (lf 7674485122781442850828) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 13892968591) (lf 918833288956182580) (lf 13892968591) (lf 13892968591)) (node (lf 1071953480082833550) (lf 117659824472116) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14698602707) (lf 9372063007504822370404) (lf 14698602707) (lf 14698602707)) (node (lf 1126034062429536434) (lf 6125012664882062114830) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 3825410069) (lf 1106004) (lf 3825410069) (lf 3825410069)) (node (lf 66524279136309) (lf 9372062982216054931510) (lf 66524279136309) (lf 66524279136309)) (node (lf 1126020867820241050) (lf 1044959918052671508) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 8523800639) (lf 720658407509721110) (lf 8523800639) (lf 8523800639))) (node (node (lf 15100813465) (lf 8264961094718503436332) (lf 15100813465) (lf 15100813465)) (node (lf 46734412161093) (lf 8412724216084984234060) (lf 46734412161093) (lf 46734412161093)) (node (lf 123709890896033) (lf 1044959919260631078) (lf 123709890896033) (lf 123709890896033)) (node (lf 3408183) (lf 6936723459416915230756) (lf 3408183) (lf 3408183)))) (node (node (node (lf 204817) (lf 3506547) (lf 204817) (lf 204817)) (node (lf 11611234443) (lf 119858445107246) (lf 11611234443) (lf 11611234443)) (node (lf 130306155323533) (lf 8486511197877514797142) (lf 130306155323533) (lf 130306155323533)) (node (lf 8389501029) (lf 693631312187310092) (lf 8389501029) (lf 8389501029))) (node (node (lf 14026940559) (lf 12214919222) (lf 14026940559) (lf 14026940559)) (node (lf 3959873587) (lf 136351522422836) (lf 3959873587) (lf 3959873587)) (node (lf 52232775721031) (lf 720652912837263372) (lf 52232775721031) (lf 52232775721031)) (node (lf 16980549813) (lf 693635712783958036) (lf 16980549813) (lf 16980549813))) (node (node (lf 6107127819) (lf 14630821978) (lf 6107127819) (lf 6107127819)) (node (lf 1126003273486450842) (lf 1116994970223018042) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 68725987057749) (lf 1022405086678351898) (lf 68725987057749) (lf 68725987057749)) (node (lf 3195139) (lf 1044917583902130198) (lf 3195139) (lf 3195139))) (node (node (lf 29140078338083) (lf 112161729380396) (lf 29140078338083) (lf 29140078338083)) (node (lf 98530627489893313900199942) (lf 13825114190) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 107598678076773038304280644) (lf 124809334456376) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3293509) (lf 846767993437749286) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1384601) (lf 3408255) (lf 1384601) (lf 1384601)) (node (lf 97318390292621) (lf 100067638165556) (lf 97318390292621) (lf 97318390292621)) (node (lf 131405666967695) (lf 9372081014206750490710) (lf 131405666967695) (lf 131405666967695)) (node (lf 7449927727) (lf 6936714439023520940044) (lf 7449927727) (lf 7449927727))) (node (node (lf 14161207443) (lf 1116994971095728186) (lf 14161207443) (lf 14161207443)) (node (lf 31339638579221) (lf 9371864823832450269238) (lf 31339638579221) (lf 31339638579221)) (node (lf 53332287348821) (lf 1022398488803180558) (lf 53332287348821) (lf 53332287348821)) (node (lf 66528440164409) (lf 738671709057744916) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 6241345557) (lf 1117018060839911524) (lf 6241345557) (lf 6241345557)) (node (lf 12685107373) (lf 9371972912422530613306) (lf 12685107373) (lf 12685107373)) (node (lf 138553499295948) (lf 1022413883174158368) (lf 138553499295948) (lf 138553499295948)) (node (lf 3277079) (lf 8117414153830718210074) (lf 3277079) (lf 3277079))) (node (node (lf 8412526037914533249156) (lf 8265105209906579554348) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5973286983) (lf 9371927887421373104206) (lf 5973286983) (lf 5973286983)) (node (lf 1071984270166999206) (lf 127558583386174) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3375445) (lf 118753161887800) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1204359) (lf 3244383) (lf 1044942872669356094) (lf 1204359)) (node (lf 8486322021408760414342) (lf 98967723868206) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5167996939) (lf 1135024762163740756) (lf 5167996939) (lf 5167996939)) (node (lf 1117020816129196200) (lf 118753900347480) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 5167751181) (lf 1026915281966759980) (lf 5167751181) (lf 5167751181)) (node (lf 34637770711055) (lf 113261777895476) (lf 34637770711055) (lf 34637770711055)) (node (lf 1008921229322191048) (lf 126458870415456) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 679987) (lf 1044912086343729164) (lf 679987) (lf 679987))) (node (node (lf 14429659287) (lf 13825515598) (lf 14429659287) (lf 14429659287)) (node (lf 31339772698647) (lf 8486529194683838267446) (lf 31339772698647) (lf 31339772698647)) (node (lf 1117015867454455960) (lf 81370504691732) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 2072701) (lf 81370169196564) (lf 2072701) (lf 2072701))) (node (node (lf 10805797007) (lf 95669054717996) (lf 10805797007) (lf 10805797007)) (node (lf 1597507) (lf 1135019264605585484) (lf 1597507) (lf 1597507)) (node (lf 53332689952801) (lf 1022438072698765348) (lf 53332689952801) (lf 53332689952801)) (node (lf 3457325) (lf 990879885126254624) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1220741) (lf 3309929) (lf 1220741) (lf 1220741)) (node (lf 15637749927) (lf 9298077843139431333934) (lf 15637749927) (lf 15637749927)) (node (lf 44535388872717) (lf 16912449620) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941675) (lf 6124985642184786214924) (lf 1941675) (lf 1941675))) (node (node (lf 2214731791) (lf 1026919680013271092) (lf 2214731791) (lf 2214731791)) (node (lf 1369121227842846736) (lf 119858847760436) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 14698569875) (lf 139653412798566) (lf 14698569875) (lf 14698569875)) (node (lf 8121131093) (lf 8117360104038119899150) (lf 8121131093) (lf 8121131093))) (node (node (lf 5973155865) (lf 1008923973201428566) (lf 5973155865) (lf 5973155865)) (node (lf 1531963) (lf 8043699252721969889338) (lf 1531963) (lf 1531963)) (node (lf 1810525) (lf 1022408384944848918) (lf 1810525) (lf 1810525)) (node (lf 115457101795695841518534718) (lf 6936723451720333836310) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 15100813465) (lf 7600896322462261133356) (lf 15100813465) (lf 15100813465)) (node (lf 97926681079912863791333380) (lf 125358016593996) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123709823778976) (lf 1022435874480783408) (lf 123709823778976) (lf 123709823778976)) (node (lf 3309881) (lf 936838887815708708) (lf 3309881) (lf 3309881)))) (node (node (node (lf 79791760605869320014184452) (lf 3449251) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12550758563) (lf 9371954891426951331886) (lf 12550758563) (lf 12550758563)) (node (lf 8707800064226900869260) (lf 8486529212276024311894) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8389500973) (lf 8117261023746805940236) (lf 8389500973) (lf 8389500973))) (node (node (lf 11879587985) (lf 1144014369970962486) (lf 11879587985) (lf 11879587985)) (node (lf 3959840787) (lf 9372080995515052818484) (lf 3959840787) (lf 3959840787)) (node (lf 103367511432038939215151174) (lf 1022413881831981068) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121147495) (lf 720657307998093332) (lf 8121147495) (lf 8121147495))) (node (node (lf 14698111123) (lf 1135026961791287386) (lf 14698111123) (lf 14698111123)) (node (lf 1548349) (lf 117660227125306) (lf 1548349) (lf 1548349)) (node (lf 8389402717) (lf 846761398985261082) (lf 8389402717) (lf 8389402717)) (node (lf 3416479) (lf 720660606935629850) (lf 3416479) (lf 3416479))) (node (node (lf 88253503491431971867082756) (lf 7896134299634698403884) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 127007486189767) (lf 8265105228598277226574) (lf 127007486189767) (lf 127007486189767)) (node (lf 9003074085041039229124) (lf 1130517868296405052) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3293511) (lf 990883183661137958) (lf 3293511) (lf 3293511)))) (node (node (node (lf 5033271307) (lf 3539327) (lf 5033271307) (lf 5033271307)) (node (lf 97318390243469) (lf 8264979113515059462196) (lf 97318390243469) (lf 97318390243469)) (node (lf 8781587041621250719886) (lf 9371954915616207143002) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 17114718439) (lf 8117315066942334484492) (lf 17114718439) (lf 17114718439))) (node (node (lf 1220629) (lf 112159112200268) (lf 1220629) (lf 1220629)) (node (lf 33538661720085) (lf 9298086854736732602422) (lf 33538661720085) (lf 33538661720085)) (node (lf 66526963769431) (lf 1022408384407977998) (lf 66526963769431) (lf 66526963769431)) (node (lf 66527500640313) (lf 792714902438805524) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 2214764557) (lf 1135033558995271782) (lf 2214764557) (lf 2214764557)) (node (lf 12685058221) (lf 139650460008506) (lf 12685058221) (lf 12685058221)) (node (lf 53332690001999) (lf 1022424878290599968) (lf 53332690001999) (lf 53332690001999)) (node (lf 3440925) (lf 990876586725834778) (lf 3440925) (lf 3440925))) (node (node (lf 56628540153895) (lf 119858310889516) (lf 56628540153895) (lf 56628540153895)) (node (lf 7047094345) (lf 125358150811726) (lf 7047094345) (lf 7047094345)) (node (lf 66527500755045) (lf 1130517868967493702) (lf 66527500755045) (lf 66527500755045)) (node (lf 3490133) (lf 118753564753976) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1335435) (lf 3375461) (lf 1044949469739221054) (lf 1335435)) (node (lf 2751782949) (lf 8043600166933097791534) (lf 2751782949) (lf 2751782949)) (node (lf 99739700883462732043010058) (lf 14630469716) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 893003) (lf 120952923603036) (lf 893003) (lf 893003))) (node (node (lf 918828891447050372) (lf 1135001673158066220) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 91277957943849737030778894) (lf 981883680853753908) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1008921229187940496) (lf 9372063005305799114848) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2007251) (lf 8117504218126684389388) (lf 2007251) (lf 2007251))) (node (node (lf 14429905047) (lf 1144027563976278094) (lf 14429905047) (lf 14429905047)) (node (lf 93696104730989123407855638) (lf 9371972910223507357750) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608357357961290) (lf 124804502372372) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 139104127525053) (lf 936830092662407188) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 87971266216078) (lf 7527082324569524437036) (lf 87971266216078) (lf 87971266216078)) (node (lf 14161584323) (lf 8486466156383682871372) (lf 14161584323) (lf 14161584323)) (node (lf 6510321745) (lf 124805710282790) (lf 6510321745) (lf 6510321745)) (node (lf 3457327) (lf 8117504229121800667168) (lf 3457327) (lf 3457327)))) (node (node (node (lf 188423) (lf 3506539) (lf 188423) (lf 188423)) (node (lf 1400875) (lf 11677630510) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114947084) (lf 1144052852273938516) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1958059) (lf 7674512144379207122956) (lf 1958059) (lf 1958059))) (node (node (lf 3288473613) (lf 1116991672560844852) (lf 3288473613) (lf 3288473613)) (node (lf 11879686313) (lf 123157382692916) (lf 11879686313) (lf 11879686313)) (node (lf 48933972254741) (lf 138555109113976) (lf 48933972254741) (lf 48933972254741)) (node (lf 8389566517) (lf 675621311724306452) (lf 8389566517) (lf 8389566517))) (node (node (lf 10805780629) (lf 14362402902) (lf 10805780629) (lf 10805780629)) (node (lf 94905178124558541550665770) (lf 9298077849736501100602) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6510321755) (lf 124804636590102) (lf 6510321755) (lf 6510321755)) (node (lf 17114808558) (lf 990874387568066582) (lf 17114808558) (lf 17114808558))) (node (node (lf 3422904355) (lf 102266124582956) (lf 3422904355) (lf 3422904355)) (node (lf 918844288368394372) (lf 136353133035596) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 811075) (lf 103360737280056) (lf 811075) (lf 811075)) (node (lf 3473723) (lf 7674692301558441803812) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1646727) (lf 3391869) (lf 1646727) (lf 1646727)) (node (lf 59926403915789) (lf 9298194936729743179822) (lf 59926403915789) (lf 59926403915789)) (node (lf 1695823) (lf 126458199326806) (lf 1695823) (lf 1695823)) (node (lf 15906676909) (lf 720652909951582220) (lf 15906676909) (lf 15906676909))) (node (node (lf 1543675923) (lf 963872583764852794) (lf 1543675923) (lf 1543675923)) (node (lf 12148170899) (lf 102266795671606) (lf 12148170899) (lf 12148170899)) (node (lf 119311441748119) (lf 1022425976460066828) (lf 119311441748119) (lf 119311441748119)) (node (lf 8523800663) (lf 8117288049742616723476) (lf 8523800663) (lf 8523800663))) (node (node (lf 120409073868939) (lf 15033475168) (lf 120409073868939) (lf 120409073868939)) (node (lf 4094124077) (lf 9371927876426256826426) (lf 4094124077) (lf 4094124077)) (node (lf 8389369933) (lf 1022431474957811738) (lf 8389369933) (lf 8389369933)) (node (lf 3178761) (lf 8560009910810986151962) (lf 3178761) (lf 3178761))) (node (node (lf 125905692565667) (lf 9298086849239174463532) (lf 125905692565667) (lf 125905692565667)) (node (lf 127008023109831) (lf 9150548944137946316878) (lf 127008023109831) (lf 127008023109831)) (node (lf 9003074083391570215076) (lf 138001326522428) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3440973) (lf 1044931877552980016) (lf 3440973) (lf 3440973)))) (node (node (node (lf 11476770955) (lf 783720902088310828) (lf 11476770955) (lf 11476770955)) (node (lf 103915460010125) (lf 7600977391653600460852) (lf 103915460010125) (lf 103915460010125)) (node (lf 1712209) (lf 9298185953719744233562) (lf 1712209) (lf 1712209)) (node (lf 17114718383) (lf 990868890009927692) (lf 17114718383) (lf 17114718383))) (node (node (lf 5704687637) (lf 1026932874152804428) (lf 5704687637) (lf 5704687637)) (node (lf 93091568025196665124454420) (lf 1135007169977679926) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 123709622509769) (lf 1022431474152505358) (lf 123709622509769) (lf 123709622509769)) (node (lf 16712106216) (lf 936830091722686484) (lf 16712106216) (lf 16712106216))) (node (node (lf 6241394701) (lf 16644087928) (lf 6241394701) (lf 6241394701)) (node (lf 1135011022429913260) (lf 7896134317226884448332) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 69825364451415) (lf 1022435873407041568) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244321) (lf 747685503234785312) (lf 3244321) (lf 3244321))) (node (node (lf 88859811120682653817520134) (lf 123156845821996) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14564270279) (lf 126457662455886) (lf 14564270279) (lf 14564270279)) (node (lf 13282196222757367775272) (lf 1044959921408114758) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3424599) (lf 891816085010497596) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1597603) (lf 3506533) (lf 972891875030270032) (lf 1597603)) (node (lf 3288670245) (lf 9150404811357684154414) (lf 3288670245) (lf 3288670245)) (node (lf 13758980235) (lf 15033172052) (lf 13758980235) (lf 13758980235)) (node (lf 909355) (lf 127558583386206) (lf 909355) (lf 909355))) (node (node (lf 11745239183) (lf 819754097153851444) (lf 11745239183) (lf 11745239183)) (node (lf 131403519221903) (lf 1116991671688134708) (lf 131403519221903) (lf 131403519221903)) (node (lf 5704933443) (lf 9371981942711529554020) (lf 5704933443) (lf 5704933443)) (node (lf 2056371) (lf 8560280119092047478796) (lf 2056371) (lf 2056371))) (node (node (lf 2214797335) (lf 125353251864660) (lf 2214797335) (lf 2214797335)) (node (lf 12282380438) (lf 136351656640566) (lf 12282380438) (lf 12282380438)) (node (lf 104576584825607806998102042) (lf 1022435872601735188) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1139548160517701820) (lf 990873288190951444) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 10335993998) (lf 98967589650476) (lf 10335993998) (lf 10335993998)) (node (lf 1613893) (lf 8412697194487219961932) (lf 1613893) (lf 1613893)) (node (lf 6510288929) (lf 1022431475763118118) (lf 6510288929) (lf 6510288929)) (node (lf 3473717) (lf 8560262115688654241824) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1237127) (lf 3359091) (lf 1237127) (lf 1237127)) (node (lf 90067113590792198824411146) (lf 117659421818926) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912724082829) (lf 9150566962934502342742) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056363) (lf 8559955859918876213260) (lf 2056363) (lf 2056363))) (node (node (lf 5436219409) (lf 918834388467810358) (lf 5436219409) (lf 5436219409)) (node (lf 3691421747) (lf 9371972909123995729972) (lf 3691421747) (lf 3691421747)) (node (lf 102762974726248130400632852) (lf 1022395190134030348) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16980582645) (lf 6936669407425293664276) (lf 16980582645) (lf 16980582645))) (node (node (lf 1269787) (lf 1008926172224684122) (lf 1269787) (lf 1269787)) (node (lf 94905178124557991190806554) (lf 9298086856935755857978) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 68725718605901) (lf 1022435872735952918) (lf 68725718605901) (lf 68725718605901)) (node (lf 8389599329) (lf 990874387568115734) (lf 8389599329) (lf 8389599329))) (node (node (lf 11476983971) (lf 7600977387255553949740) (lf 11476983971) (lf 11476983971)) (node (lf 1026932878649892996) (lf 9372081008709192351820) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1859779) (lf 124807857881144) (lf 1859779) (lf 1859779)) (node (lf 3547567) (lf 1044925280483524644) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1646725) (lf 3506557) (lf 1646725) (lf 1646725)) (node (lf 90673421238057828838834188) (lf 9298276001523035996206) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100949364644899552838074382) (lf 138552827412566) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1135037413527748780) (lf 7969714092754625363980) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 12013707411) (lf 12482723845) (lf 12013707411) (lf 12013707411)) (node (lf 12550824099) (lf 918834385179476022) (lf 12550824099) (lf 12550824099)) (node (lf 972895731106496662) (lf 1022438071088152588) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 7986667575) (lf 738671706910261268) (lf 7986667575) (lf 7986667575))) (node (node (lf 4093911067) (lf 1144037459715145824) (lf 4093911067) (lf 4093911067)) (node (lf 68723570810925) (lf 9371954898024021098554) (lf 68723570810925) (lf 68723570810925)) (node (lf 139103322218701) (lf 124804905287706) (lf 139103322218701) (lf 139103322218701)) (node (lf 3293449) (lf 8117315074638915878938) (lf 3293449) (lf 3293449))) (node (node (lf 125906229469349) (lf 11543412780) (lf 125906229469349) (lf 125906229469349)) (node (lf 8486466157489772093574) (lf 8412697195586731589710) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 108203214782563847118798886) (lf 124808529051710) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3457359) (lf 882808885621522488) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13624270987) (lf 837764092583575557) (lf 13624270987) (lf 13624270987)) (node (lf 8707655931444491223180) (lf 8412634130898297126964) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12396644407632502259728) (lf 136354072559706) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 958563) (lf 7969840193544191967244) (lf 958563) (lf 958563))) (node (node (lf 98966046916740) (lf 1117004866700378188) (lf 98966046916740) (lf 98966046916740)) (node (lf 1098981675319574676) (lf 9150548930943806783542) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 136903762043033) (lf 124804099981326) (lf 136903762043033) (lf 136903762043033)) (node (lf 1024123) (lf 7231970434992514236436) (lf 1024123) (lf 1024123))) (node (node (lf 6241624085) (lf 16912523388) (lf 6241624085) (lf 6241624085)) (node (lf 69823216672815) (lf 9150512914241415659596) (lf 69823216672815) (lf 69823216672815)) (node (lf 1843297) (lf 1044959918857977888) (lf 1843297) (lf 1843297)) (node (lf 3227941) (lf 990879885126205472) (lf 3227941) (lf 3227941))) (node (node (lf 127005338443943) (lf 126455380754476) (lf 127005338443943) (lf 127005338443943)) (node (lf 15638012101) (lf 139651802185806) (lf 15638012101) (lf 15638012101)) (node (lf 136904835915977) (lf 990906273875329104) (lf 136904835915977) (lf 136904835915977)) (node (lf 3277145) (lf 1044938474622795836) (lf 3277145) (lf 3277145)))))) (node (node (node (node (node (lf 1335429) (lf 3490139) (lf 990895278423507004) (lf 1335429)) (node (lf 127005875364007) (lf 139649520484396) (lf 127005875364007) (lf 127005875364007)) (node (lf 5302231115) (lf 1035945568885194836) (lf 5302231115) (lf 5302231115)) (node (lf 1117020816129425576) (lf 1044959922079203408) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 3020005387) (lf 981879285692973100) (lf 3020005387) (lf 3020005387)) (node (lf 34637904994343) (lf 8043708256622689763380) (lf 34637904994343) (lf 34637904994343)) (node (lf 123709085573265) (lf 9372081016405773746266) (lf 123709085573265) (lf 123709085573265)) (node (lf 974899) (lf 972854491232059404) (lf 974899) (lf 974899))) (node (node (lf 84023517546404981246148614) (lf 981897977390645326) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 34638441930803) (lf 8412724203990356328502) (lf 34638441930803) (lf 34638441930803)) (node (lf 1117015867454570648) (lf 1022407285298987028) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 2089211) (lf 8560136008302017871892) (lf 2089211) (lf 2089211))) (node (node (lf 10478164998019837231116) (lf 17046683655) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 12617908384) (lf 1026932871938080844) (lf 12617908384) (lf 12617908384)) (node (lf 6510338137) (lf 1022425978070679588) (lf 6510338137) (lf 6510338137)) (node (lf 3309867) (lf 8117414157129253093408) (lf 3309867) (lf 3309867)))) (node (node (node (lf 303109) (lf 3457383) (lf 1044956066809102428) (lf 303109)) (node (lf 7046897705) (lf 9150422825756193669166) (lf 7046897705) (lf 7046897705)) (node (lf 14698504331) (lf 15435874388) (lf 14698504331) (lf 14698504331)) (node (lf 1958125) (lf 5682263784414951669772) (lf 1958125) (lf 1958125))) (node (node (lf 7600842263877932630150) (lf 98964972666932) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1071952929991475342) (lf 9298122882434240004148) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14430134467) (lf 9372081021903331885156) (lf 14430134467) (lf 14430134467)) (node (lf 2007157) (lf 693632412101591054) (lf 2007157) (lf 2007157))) (node (node (lf 5972893717) (lf 136348368306260) (lf 5972893717) (lf 5972893717)) (node (lf 66524279119897) (lf 9372080996614564446262) (lf 66524279119897) (lf 66524279119897)) (node (lf 1126020867820175514) (lf 1022401787874983958) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 8523735135) (lf 720658407912374294) (lf 8523735135) (lf 8523735135))) (node (node (lf 1319057) (lf 100067101294636) (lf 1319057) (lf 1319057)) (node (lf 55531042054213) (lf 123158993305676) (lf 55531042054213) (lf 55531042054213)) (node (lf 123709622460577) (lf 1022425978875985968) (lf 123709622460577) (lf 123709622460577)) (node (lf 3424567) (lf 792723698129174564) (lf 3424567) (lf 3424567)))) (node (node (node (lf 335889) (lf 3539315) (lf 335889) (lf 335889)) (node (lf 11745452195) (lf 9298140893534214635566) (lf 11745452195) (lf 11745452195)) (node (lf 121509793800333) (lf 123159664394326) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315693645) (lf 6936669403027247153164) (lf 7315693645) (lf 7315693645))) (node (node (lf 10805715085) (lf 1116992772072472630) (lf 10805715085) (lf 10805715085)) (node (lf 3691405347) (lf 138550545711156) (lf 3691405347) (lf 3691405347)) (node (lf 52232775720983) (lf 1022405085738827788) (lf 52232775720983) (lf 52232775720983)) (node (lf 16443547829) (lf 8559982885914686996500) (lf 16443547829) (lf 16443547829))) (node (node (lf 6107389979) (lf 14630469639) (lf 6107389979) (lf 6107389979)) (node (lf 1126003273486385306) (lf 1135009369000935482) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 6510321749) (lf 1022407285701640218) (lf 6510321749) (lf 6510321749)) (node (lf 3227907) (lf 6125039693076896153626) (lf 3227907) (lf 3227907))) (node (node (lf 55528357404707) (lf 9150503889449974857772) (lf 55528357404707) (lf 55528357404707)) (node (lf 98531217785703672605851654) (lf 1117005965339295822) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 107598678076773038304280612) (lf 15234482232) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3162439) (lf 990883183661088806) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1646745) (lf 3441023) (lf 1646745) (lf 1646745)) (node (lf 103915460059301) (lf 9297978767246163886132) (lf 103915460059301) (lf 103915460059301)) (node (lf 113813078204559) (lf 8412724223781565628506) (lf 113813078204559) (lf 113813078204559)) (node (lf 8523735119) (lf 8117306059743079727116) (lf 8523735119) (lf 8523735119))) (node (node (lf 12013756563) (lf 1135009369605242938) (lf 12013756563) (lf 12013756563)) (node (lf 33538930286629) (lf 7896134305132256542774) (lf 33538930286629) (lf 33538930286629)) (node (lf 48934106603593) (lf 1022399588314824718) (lf 48934106603593) (lf 48934106603593)) (node (lf 8121032793) (lf 747678905762365460) (lf 8121032793) (lf 8121032793))) (node (node (lf 4093861901) (lf 1135032459349426276) (lf 4093861901) (lf 4093861901)) (node (lf 16980091067) (lf 126456320278586) (lf 16980091067) (lf 16980091067)) (node (lf 53332690034775) (lf 124805307629600) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293463) (lf 846761398649716762) (lf 3293463) (lf 3293463))) (node (node (lf 8412526040113556504708) (lf 117659287601196) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7047028807) (lf 123159127523406) (lf 7047028807) (lf 7047028807)) (node (lf 1044962122311188646) (lf 1022425980218163268) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3391829) (lf 120952453578808) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1335431) (lf 3277151) (lf 108857959956542) (lf 1335431)) (node (lf 8486322024707362447494) (lf 9150395804158429397038) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 6107553867) (lf 1144031961552699476) (lf 6107553867) (lf 6107553867)) (node (lf 1117020815994978472) (lf 124809066037336) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 112711552835723) (lf 11543814188) (lf 112711552835723) (lf 112711552835723)) (node (lf 91277957943850287122169894) (lf 9150512901047276126260) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 941365585509941392) (lf 136354475212896) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 111830139851395718072385586) (lf 7674728317161321299980) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 118209782161559) (lf 13825064967) (lf 118209782161559) (lf 118209782161559)) (node (lf 34638307680279) (lf 125356540198966) (lf 34638307680279) (lf 34638307680279)) (node (lf 1794139) (lf 124804502323220) (lf 1794139) (lf 1794139)) (node (lf 8389369917) (lf 1044916484390240276) (lf 8389369917) (lf 8389369917))) (node (node (lf 10805764239) (lf 9297942734051098345516) (lf 10805764239) (lf 10805764239)) (node (lf 4765294659) (lf 1144026463994544204) (lf 4765294659) (lf 4765294659)) (node (lf 6510338081) (lf 124805576376356) (lf 6510338081) (lf 6510338081)) (node (lf 3506477) (lf 87967238963232) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1351813) (lf 3342697) (lf 1351813) (lf 1351813)) (node (lf 11879653541) (lf 113261375242286) (lf 11879653541) (lf 11879653541)) (node (lf 51132458639373) (lf 17046683732) (lf 51132458639373) (lf 51132458639373)) (node (lf 1958115) (lf 666609714423037964) (lf 1958115) (lf 1958115))) (node (node (lf 3288473615) (lf 1035926879268028468) (lf 3288473615) (lf 3288473615)) (node (lf 11879702701) (lf 9150566944242804670516) (lf 11879702701) (lf 11879702701)) (node (lf 981902380672499858) (lf 9298276032309361573990) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8121131061) (lf 990869989521604622) (lf 8121131061) (lf 8121131061))) (node (node (lf 10268893333) (lf 1026938371710943318) (lf 10268893333) (lf 10268893333)) (node (lf 34638710399027) (lf 8265060181606887161914) (lf 34638710399027) (lf 34638710399027)) (node (lf 53332555817045) (lf 1022413882503069718) (lf 53332555817045) (lf 53332555817045)) (node (lf 17114808558) (lf 8117315072439892623382) (lf 17114808558) (lf 17114808558))) (node (node (lf 1335331) (lf 837764094328520748) (lf 1335331) (lf 1335331)) (node (lf 97926681115941660810297348) (lf 9150611993433217990732) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123709555343520) (lf 1022438073504071728) (lf 123709555343520) (lf 123709555343520)) (node (lf 3359035) (lf 1044925280483213348) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1187975) (lf 3187075) (lf 1187975) (lf 1187975)) (node (lf 12550758539) (lf 8486529190285791756334) (lf 12550758539) (lf 12550758539)) (node (lf 8707854109071898132620) (lf 125358687682646) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315497005) (lf 693631314737446924) (lf 7315497005) (lf 7315497005))) (node (node (lf 14027071633) (lf 918836583665713157) (lf 14027071633) (lf 14027071633)) (node (lf 12282405043) (lf 7896044233139708969014) (lf 12282405043) (lf 12282405043)) (node (lf 103367511432038939215151126) (lf 846753702403866636) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121147479) (lf 6936696429023057936404) (lf 8121147479) (lf 8121147479))) (node (node (lf 12550627467) (lf 1144034161046044762) (lf 12550627467) (lf 12550627467)) (node (lf 33539064504365) (lf 9298122885732774887482) (lf 33539064504365) (lf 33539064504365)) (node (lf 68725718556749) (lf 1022420479841370138) (lf 68725718556749) (lf 68725718556749)) (node (lf 3449251) (lf 7969714100451206758426) (lf 3449251) (lf 3449251))) (node (node (lf 88255274378863047984037892) (lf 8043708252224643252268) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 118211393151171) (lf 8412679181188222074958) (lf 118211393151171) (lf 118211393151171)) (node (lf 9003074085041039229092) (lf 972880880249536572) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3342663) (lf 91265773846566) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1812062219) (lf 3178881) (lf 1812062219) (lf 1812062219)) (node (lf 130304007577765) (lf 102266661453876) (lf 130304007577765) (lf 130304007577765)) (node (lf 1071971074416656526) (lf 8486529214475047567450) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 16040911055) (lf 792710504392294412) (lf 16040911055) (lf 16040911055))) (node (node (lf 5704425491) (lf 963882479369502796) (lf 5704425491) (lf 5704425491)) (node (lf 93091568025198314593337380) (lf 9371873831031705026614) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 66526963769429) (lf 1022413881966198798) (lf 66526963769429) (lf 66526963769429)) (node (lf 113643491687329514818043960) (lf 846758097833099284) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 4093911061) (lf 1144040758115811430) (lf 4093911061) (lf 4093911061)) (node (lf 16980091061) (lf 9372062984415078187066) (lf 16980091061) (lf 16980091061)) (node (lf 69825498701911) (lf 1022425977802244128) (lf 69825498701911) (lf 69825498701911)) (node (lf 3490077) (lf 738678303577374752) (lf 3490077) (lf 3490077))) (node (node (lf 56628540203047) (lf 9150566939844758159404) (lf 56628540203047) (lf 56628540203047)) (node (lf 7047159881) (lf 9150611994532729618510) (lf 7047159881) (lf 7047159881)) (node (lf 66527500738633) (lf 1022435875957178438) (lf 66527500738633) (lf 66527500738633)) (node (lf 3539285) (lf 120952588042296) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1597579) (lf 3391845) (lf 120952588042302) (lf 1597579)) (node (lf 3288670247) (lf 8264961095818015064110) (lf 3288670247) (lf 3288670247)) (node (lf 13893214411) (lf 1135026961187029076) (lf 13893214411) (lf 13893214411)) (node (lf 892971) (lf 124809334472796) (lf 892971) (lf 892971))) (node (node (lf 918828891648401540) (lf 11678031918) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 97318524510375) (lf 1008905279020630068) (lf 97318524510375) (lf 97318524510375)) (node (lf 1728595) (lf 9372081019704308629600) (lf 1728595) (lf 1728595)) (node (lf 2007219) (lf 936825694615896076) (lf 2007219) (lf 2007219))) (node (node (lf 7896026202252887867526) (lf 119855693643860) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 93696104730988573316399126) (lf 126456051843126) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 104576584825608357357961242) (lf 1022425976996937748) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1139548161054703836) (lf 8117540251321749930004) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10738679958) (lf 7600869300864496861228) (lf 10738679958) (lf 10738679958)) (node (lf 13624729795) (lf 117661435084876) (lf 13624729795) (lf 13624729795)) (node (lf 6510321697) (lf 124805710331942) (lf 6510321697) (lf 6510321697)) (node (lf 3309873) (lf 936836689732173856) (lf 3309873) (lf 3309873)))) (node (node (node (lf 319495) (lf 3539307) (lf 319495) (lf 319495)) (node (lf 3154485291) (lf 1135002771931168814) (lf 3154485291) (lf 3154485291)) (node (lf 100344827939107644646129676) (lf 8265123247394833252438) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1859787) (lf 7969660049559096819724) (lf 1859787) (lf 1859787))) (node (node (lf 5435957261) (lf 1135006071070359604) (lf 5435957261) (lf 5435957261)) (node (lf 11879686289) (lf 9298167918430513791028) (lf 11879686289) (lf 11879686289)) (node (lf 51132995510293) (lf 139654620758136) (lf 51132995510293) (lf 51132995510293)) (node (lf 7852564565) (lf 5903651739295679725588) (lf 7852564565) (lf 7852564565))) (node (node (lf 14563877013) (lf 1117010364258517078) (lf 14563877013) (lf 14563877013)) (node (lf 94905178124558541550665754) (lf 9371864826031473524794) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 51133398294605) (lf 1022425977131155478) (lf 51133398294605) (lf 51133398294605)) (node (lf 8523849849) (lf 846759197478977558) (lf 8523849849) (lf 8523849849))) (node (node (lf 11208532131) (lf 9150422824656682041388) (lf 11208532131) (lf 11208532131)) (node (lf 8412634141899923931268) (lf 138552156323916) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 811043) (lf 124807186710584) (lf 811043) (lf 811043)) (node (lf 3506491) (lf 7969840206738331500580) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1187973) (lf 3416479) (lf 1187973) (lf 1187973)) (node (lf 90671650296583557193433100) (lf 136351119769646) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 44535523106831) (lf 9150621006130030886998) (lf 44535523106831) (lf 44535523106831)) (node (lf 16980484301) (lf 6936696424625011425292) (lf 16980484301) (lf 16980484301))) (node (node (lf 1812127763) (lf 981886982274367546) (lf 1812127763) (lf 1812127763)) (node (lf 12550856883) (lf 9150422830154240180278) (lf 12550856883) (lf 12550856883)) (node (lf 119311441649815) (lf 1022431474018287628) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523800631) (lf 720657310548230164) (lf 8523800631) (lf 8523800631))) (node (node (lf 981886983751221386) (lf 15033171975) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 68723570860077) (lf 8412724206189379584058) (lf 68723570860077) (lf 68723570860077)) (node (lf 123709890977997) (lf 1130517866014703642) (lf 123709890977997) (lf 123709890977997)) (node (lf 3211529) (lf 6936714446720102334490) (lf 3211529) (lf 3211529))) (node (node (lf 125906229436579) (lf 9371873825534146887724) (lf 125906229436579) (lf 125906229436579)) (node (lf 7896134315035445444742) (lf 9298122896727891165262) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1892455) (lf 1044959920737026108) (lf 1892455) (lf 1892455)) (node (lf 3457357) (lf 990888681219276848) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13624254603) (lf 810742494416699397) (lf 13624254603) (lf 13624254603)) (node (lf 130304812884133) (lf 918833285667848244) (lf 130304812884133) (lf 130304812884133)) (node (lf 53331750412365) (lf 126458467762266) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040714415) (lf 76972122636300) (lf 16040714415) (lf 16040714415))) (node (node (lf 810731505810817156) (lf 1035940073407561804) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 93091568025198314593222676) (lf 1144014369366638646) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 136904298930391) (lf 1130517865209397262) (lf 136904298930391) (lf 136904298930391)) (node (lf 16712106200) (lf 990873288056438804) (lf 16712106200) (lf 16712106200))) (node (node (lf 6241624097) (lf 16643981319) (lf 6241624097) (lf 6241624097)) (node (lf 34638576148527) (lf 8043708269816829296716) (lf 34638576148527) (lf 34638576148527)) (node (lf 69825364451407) (lf 1022438072430329888) (lf 69825364451407) (lf 69825364451407)) (node (lf 3326241) (lf 8117315077937450762272) (lf 3326241) (lf 3326241))) (node (node (lf 100616656707747) (lf 9298167914032467279916) (lf 100616656707747) (lf 100616656707747)) (node (lf 15638012103) (lf 9298194954321929224270) (lf 15638012103) (lf 15638012103)) (node (lf 13282196222757233557544) (lf 972891875365814352) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3473751) (lf 972880879511126076) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 7158066364012550996100) (lf 3539301) (lf 990906273539784784) (lf 7158066364012550996100)) (node (lf 3825541157) (lf 9297978763947629002798) (lf 3825541157) (lf 3825541157)) (node (lf 13893198019) (lf 1135030259721961556) (lf 13893198019) (lf 13893198019)) (node (lf 811083) (lf 5903597691702104670220) (lf 811083) (lf 811083))) (node (node (lf 13892722831) (lf 837768490630152197) (lf 13892722831) (lf 13892722831)) (node (lf 792729753094504590) (lf 1135006070466052148) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 5704933395) (lf 136354743648356) (lf 5704933395) (lf 5704933395)) (node (lf 1859795) (lf 6124985643284297842702) (lf 1859795) (lf 1859795))) (node (node (lf 3825410071) (lf 688133) (lf 3825410071) (lf 3825410071)) (node (lf 100617260679318) (lf 138550679928886) (lf 100617260679318) (lf 100617260679318)) (node (lf 121510733439131) (lf 990873288526495764) (lf 121510733439131) (lf 121510733439131)) (node (lf 9335178535360133824700) (lf 8560280123490093989908) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1318945) (lf 9297969755648862617644) (lf 1318945) (lf 1318945)) (node (lf 46734412128323) (lf 119860458373196) (lf 46734412128323) (lf 46734412128323)) (node (lf 6510223393) (lf 1022435873809694758) (lf 6510223393) (lf 6510223393)) (node (lf 3506485) (lf 990879885260718112) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1368199) (lf 3391859) (lf 1368199) (lf 1368199)) (node (lf 11745468587) (lf 9150548926545760272430) (lf 11745468587) (lf 11745468587)) (node (lf 121510062301381) (lf 9298140915524447191126) (lf 121510062301381) (lf 121510062301381)) (node (lf 1663147) (lf 5903651734897633214476) (lf 1663147) (lf 1663147))) (node (node (lf 9731956877) (lf 981884783251111990) (lf 9731956877) (lf 9731956877)) (node (lf 3959857203) (lf 126455917625396) (lf 3959857203) (lf 3959857203)) (node (lf 102762974726246480931749908) (lf 1022398488668962828) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16712114405) (lf 693635710636474388) (lf 16712114405) (lf 16712114405))) (node (node (lf 3959644179) (lf 1026940570734198874) (lf 3959644179) (lf 3959644179)) (node (lf 103916399648923) (lf 9371873833230728282170) (lf 103916399648923) (lf 103916399648923)) (node (lf 6241869901) (lf 1022438071759241238) (lf 6241869901) (lf 6241869901)) (node (lf 211114689232992) (lf 891795195900248086) (lf 211114689232992) (lf 211114689232992))) (node (node (lf 12013854883) (lf 918828887621337132) (lf 12013854883) (lf 12013854883)) (node (lf 1630279) (lf 963883575726997582) (lf 1630279) (lf 1630279)) (node (lf 1859747) (lf 124808529051704) (lf 1859747) (lf 1859747)) (node (lf 3178821) (lf 792724797640802342) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1253521) (lf 3539325) (lf 1253521) (lf 1253521)) (node (lf 90673421238059478307602444) (lf 9372062977818008420398) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 114912858300559) (lf 139652339056726) (lf 114912858300559) (lf 114912858300559)) (node (lf 1957999) (lf 8117288045344570212364) (lf 1957999) (lf 1957999))) (node (node (lf 14161191059) (lf 12483338298) (lf 14161191059) (lf 14161191059)) (node (lf 12550824083) (lf 8486421108292781178934) (lf 12550824083) (lf 12550824083)) (node (lf 118761685827734) (lf 76972458491916) (lf 118761685827734) (lf 118761685827734)) (node (lf 2039929) (lf 7231862348601457147924) (lf 2039929) (lf 2039929))) (node (node (lf 6241394715) (lf 1035953267547095140) (lf 6241394715) (lf 6241394715)) (node (lf 8389107765) (lf 8486529196882861523002) (lf 8389107765) (lf 8389107765)) (node (lf 123160135155916) (lf 1044959918455324698) (lf 123160135155916) (lf 123160135155916)) (node (lf 3326217) (lf 792718200973688858) (lf 3326217) (lf 3326217))) (node (node (lf 125906229502117) (lf 1116987273641623596) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486466157489704943750) (lf 119860592590926) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108203214782563297027211302) (lf 138002668585022) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3178833) (lf 936852081955274808) (lf 3178833) (lf 3178833)))) (node (node (node (lf 11476885643) (lf 837764097616855084) (lf 11476885643) (lf 11476885643)) (node (lf 8707709976289488486540) (lf 112162266251316) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912858317001) (lf 138553095848026) (lf 114912858317001) (lf 114912858317001)) (node (lf 958547) (lf 8117414146134136815628) (lf 958547) (lf 958547))) (node (node (lf 98966248267908) (lf 1135019265209892940) (lf 98966248267908) (lf 98966248267908)) (node (lf 1098977826827436180) (lf 9298122883533751631926) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 136904298930377) (lf 1044959917650018318) (lf 136904298930377) (lf 136904298930377)) (node (lf 1040507) (lf 7674692292762348781588) (lf 1040507) (lf 1040507))) (node (node (lf 6241624077) (lf 16912449543) (lf 6241624077) (lf 6241624077)) (node (lf 12685025441) (lf 9371873843126332932172) (lf 12685025441) (lf 12685025441)) (node (lf 53332690051161) (lf 1022408385884373028) (lf 53332690051161) (lf 53332690051161)) (node (lf 3309861) (lf 87967238914080) (lf 3309861) (lf 3309861))) (node (node (lf 127005875314855) (lf 9298194935630231552044) (lf 127005875314855) (lf 127005875314855)) (node (lf 14564335817) (lf 9372062995410194464846) (lf 14564335817) (lf 14564335817)) (node (lf 136904835915945) (lf 1022438075651555408) (lf 136904835915945) (lf 136904835915945)) (node (lf 3359067) (lf 7969930291925018607676) (lf 3359067) (lf 3359067)))))))
set_option maxRecDepth 524288 in
private def p32343 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20ec3fb50b78e5a42dc14750cb8c4a201441d8832a19318d43188342a0a3414439650c7858a0cd2862c23b058a0cf2861c49909994306252811509c142fe28a84350ffe218c3e950bd8b46066a85dc7ff2173218c429479590761e5285bc795107621a285ac0c101860e22859c03f041219c484747ab865601343d5875b90721d6a858c2db0d4a039418e4303805e08a40db81e485f30be434b8302812300ac1388090a15f129429240dd81be037435250ad85a20d0a855c2cf063942a601686c101fd429e35184d8a14b06dc0f181e10d8e0bf2851c1b703c542860208397082e0f5a84fc3f107e6112284ec70b0486190284dc66f2133105c32040f781b603da84bc23f0cb6106c320509580820fdc035509384ea424601580908ef721443bd508d807e4232847c229007e06dc106508d841a001c0355085807e08ac10747c7909e1f1a33ac7070ce94206244806aa0f31bf43d787b70ea61d4442988070a2e146433f86150e2119d633a872ea0eb0cec346851aa0e3090c140827b069201cc0648092a0df072c1ad8490a0b71c1432886c30e314156200806aa08b1acc37f86d50932410e81e871110a61d4c3d7883d066a1884347503d8c22185c34783351e2b210442687b29d2b054c8354bf581b203f23a7c70920a912462a883a90d6e02342d885c910321d3c18cc78b0faa412c3118436830332b42be818118ee1ce439d8cab19521af418c84910ab62ecc74a8f1517ea12342b8847720253c5635e8c270e1225a4210906f0a561a8c256903f16ce416c7fd836f157e03f407a8f0c9d2b0c6439d8ca90e7232ac74a84210e1240f435e896b0a561a8c255903f16ce0dec52980a50cee11cc37a83f707b53a56394872b0e7232ac39d8ca90d7a0c64248855b1766309c83a87090afa1bfc4b48bf5091a11dc74a871906de2afc07a86f71e2a04dc07f502f80be141274ac4070c5a190c32c86510e2a27f464c8347011a16c45b3907b04721ec63ec86250ea220d2248c7090e2e18ac29343198e7232ac39d8ca90d7a1c242be8969029a05440a9849116ce416c3d8872b06f60de45298b170632420438b8bf50cb2195c4fe809517661234046854b08ee3a5218cc1510e1215f44b589690a3e156c18c8bb3091a2fd423b900106e227f404a808d1d2d1ec6248873919561cec65486bd0e1215f44b5896920862c5c37a86f7080641c43d885710ade40bc5fa8c550a3e0c6408a831d06420b64116820a8f63054c5b3905b092204f435e87090dfe3fec1b8836f208a27f455f87af0f620afc3a9874d0f321f94432872d0daa31542528523184e14b483c507182a62d9c2488151029a1c242be896b12d2199c3348bf514a642040529083210a1412821c73919561cec654815316ce416c2488151029a04f4384857d0dfe25ac4b486d7058a41c43d787b10ea61d343b587f310ca410c396865f0cce19a45fa8a53210202948428473184e31541df90598932139426650438e7232ac39d8ca920b61af438486ff0b1e160481781850ab6309c5d9808d20864162845c67708e542260a68151003d421e43187aea10b029433b846f08e60fcc1e7801f0b7e091c32082a308820acc24a4319814a19dc237847307e6420c842806b034e0acc241819b05460a942b2863906320e0438986a4a10b07ec15882a4a107068c085819aa1031c244b58969205e148c2558c27003e151c80b837b06f2294c58b80a50cee091c10082a6a0ff1d3443244918afa106c210852117662fd42a5857108ee407c246c48d00c6124283ec115033941ee23b8407086941e635d80f505ea070c0e58c990b7219442ea839d0982138c27786f7195141de351852aa05b40b42955043a08a1ebc3a9876b0306061407a808d208541be384906ea0eb151c613506f8ae215bc5fa903d18a906060c08caca0d71c2c1218365068d412e327904aa0a3413c19c50478b621ae43249046a07f1c2c1b387190c5a0d0a0c0d03f0ea61f4c3b585350ad615f439c873b195632a4382906f16ce4144835862d0c86195c32c8347176627f409e840b011a06042cf8434a0df1af4382850f0dfe051c83788070ea21edc82d9071057e2afc1b787190e3641ce32b855ea0b70d3482d50718dfe0cdc19d837b0472294c4fe82af06e20e0a837c5170936309a81fc5350ad61bfc3d787ff20de27f481f8b6706aa051c11c833b0d1a145a81fc73919561c142b586ff20a241ac3168657068e2ecc09e903ea0df1ffc29a856b0dfe309c24d85150a2e102c0a38bb316ce196c835c70b0e721cec8288cab20d632a2836c2d1060141ae35e8718a0d316e42e65067868a0d1c34b862d0e3d4196384841b0a51418e32b871ca0c30d6c0e5905f81ea3b6a0c0c6bd030a060482d835b01da2d9c55f82d105f941761fd86f2a0b71af4382835520b327f432c8718a0af1c2425290558842148a829c7092079414639c83671955413e432904d90ae1ec2825c08d04b9412615f8334a08f072c2e45045869a0ce419b8239057e410e4fe8373157d41061fe860ca07f102c28c503d884240ee252852a8e671c1c3995039858a0cea81bc2d705ba083281ac701093614e428a503387220fc435f83b8a063218c430502f8ade148c2528c54a05b12ac256801ea05716ec33882070bd140a61cb83de8c0f15b420383c308b5181630280690c0d) (ReplayFast.packedGroup 6 0x1d5402640018e9200023a5c74b00011d1e3a380008e8b1d14000518b8752191c35b8437010a0a040e185c8a0a30dec33486ff028e08ec82847b98f721ef4436872c866b1c0c19a433d8e060cf219bc703066d0cee381833a8e231bf4388472d8dfe1cb228cc7010a311476380851c8a2b1c0428a45178e02145a28dc7010a35171e2d885c68b9316c42e4506f8c9e41ba8bdc04122f545062de9140a3131b048a750b3845242ca048c0c9012143ae2dc90eaa1b319dc86c50638e0a418a81dc709207542be38490aea15b1c2c85650a38452428a07bc02d01ed082601f8208841700fc105420d807e0832108c03f04210f6e02083da87bf01041ef43d980820f621ebc04107ad0f7602083dca053010481447318e0e1cc2107c03f041d078e01781e2a06f00fc81b45278e12149a292c7090a4914ae384852a8a471c2429145298e1214a238dc7050e3502560158094812700ac04941c18b7e07021cdc5bd073503f601680fc81f300b407c40a78076029a2f4c5bb0bd12fd60168bf4822f00f408b40978056025a07dc02d01f5461e01680fe8b9f16e42e745d38b72174a2f3c5bb0bcd17962dd85e48bc716ec2f141e1805e07820f4c02f03d1079601781e483cf00bc0f343b780620eda1dac03107690eee01883ba877300c41dc43bd80620ef21a1c70b06850d163858344868f1c2c1a343498e160d222e8c5b90ba117562dc85d48e3f1c1438f471d8e0a1c7238cc7050e311c5e3828716a2e71bf48b951118e124442874c03f21d140ce0189032a30b14242d747438e8600021f1c0bd07c61f8203ec07d0c810e661ed85bd07321a928c1c639049e09343529181894e12a400f517fa2fe3e0c2cc8f84a2ff167c2ce8ffea2fb19842ee517b872e0f628bcc6930de545de32481cb04b145d616b90f0a2e71c0437f8c86a2e3010426f4c498cca1b4c3964be98da61b5462c4bd797d215c42b78bd697d32fa42bc8c488b9b1afc82e85cca2bf45ac8af516f89b645b634a86f6a2d715c42b58be2a2bf2fa42bb8c6a9f1b3a24785816d1f1945061fa83fb07352e8627f9140971b457c5c6853b174139360ac816d1c9945a609986f6a2cf14042d75165a2ca05c40ba8e3aa2cb3c740b68e9aa2c73964768817b1f193ac6758901308ae403a8b0c03d007e0c8a8afc5510a7e305a8aec10b0639456e43d887506ee21fa3d5c5b30cca1b6c3d547af83560e223d5c1ef0bb9049609287aa8ea71d4c3d751598d2a135437b51578b6220542e391558bd61bd2824c79d0f1b20ec3c64f47881e40d2765c23b2091394e7a38e5302c23b2a8a9c2630c813ff625085750a2d3e467c88ffc8fbb20ec3ee4f918b863fca746cf0f1d1a05b47c851519c8e395c0b08f4a9c8f05640b68e46a29f00b401782fe9a2b3454669816d1ad5452e360914aa29b1c0c11d83770669206e40d883b0f391e2e40c884d0f153c5678a868ea29700b401782cf05fd209610a8da486970a641a547db904a21343ed51499076206a2edc6610bb51d66424875900991f8623e87e10099451e40c884d10b1451626b819aa28744c437b4763909e1d8a8a0c50100d520fe42b883f0d1d1dd63ba81a0a27f26841a989ba986f03540824beb8e0e30dc5e6cbcd0ace15a42b58bd8979b2f345f5857318952f362ba8577179930de3848707227e31b45edcbdb0af230da89fc7090e0e44ec89ecc410ada2f9289dc56f0ae22f2a89cc6d30db62c9a89bc2bf058a299a3d3c84d0f4d44d635c8841909a21043475121a26a448461f51358aea15e45f1513386ee2c9a866c6d9099a43342ed513182720334035512f86f20dec50f512d86ae0d4c43c512b819e01aa894c19f071530e62b58c38a24f1f9425e5125a09a1e923f0c75910921f82891c03b054d1df6424877c900f1b542ba84a10a2e201c40987b710d60ce430e872ca24315dc5eb511f84720d5c19c511d823e04b4267511b8f721ef4404472f8e0e19b439747f5909a1fd288cc0d100d541d638181470a7e41d288bc7bd0f71209e41d8826a18f1c0c1bc90c6a22b421c42951138942159c28a510d8e164432867c5b3219d444631b869f0a51443e1e185daa21b0d0c34b8718a0f7152c327808d20f5442e38582d70695442620b84488eb71d6c02647ad90221eb23c4c4a1099d1d4e3a98788a20f0d9c872483390661892872c70b0e3a1c6c31690e4a1c3156438d86950a452a7638586a305ba0b7c870852a90ab1acc54e474d8e9a2152882c2d721ad440e3858249068d41de052846e8fff218c3ff41558e16055421390770e16093c0aa8348a2030f5481550678e16419a87fc37d21fb07bc7e750fb8e160b5c1a150f989ca133a283c70b05ae0d12281c50300ce141a39ac70b0e6943de1b38560a1731c2c1a54793a1721e4a87ac70b0e6143ce3858153207543c608a8322a1df108c20f801e8bbf16cc2ef50ed9d1605e47fd50eb845a08a42e750e98b7616fc10541ad835a0e12418c75310621892873c7110c4a214c4318830a1cb1a5c1a147518ea2201a400c8571001438e21390e1884a007a86fc41d0832007a83fd07f1001434e8698866a1bb16f42df801e8faf20ec3eb50638aba418a84ec65b2139436e24d85370a29436605282490545435e08a831c90c342e443050d58d461382869c84d1049434611d828ea19f0f0c2ef50cd904e)) (q (ReplayFast.packedGroup 6 0xc8a957c2d70d494ab62cc8430a557070c1ce85d4a5530d4454d52a78cb24a961b88718a53b1aec94e4ecb8cd23b2a951c08d086d4a7694e8a9aa54319bc1ea85e2a53f072c35c85c6a53b1adc55d529b8c460cf294cc7391839492691d8cb92492324294bc6870e594a5639c8b58a5270d4c41e5291859e46b2947c3630709483e1b2920ea51b1afc2ea528b8d8a1c62864c36721924a269118718a50f1af437b52858d8a0dbc38c528385b2082a940c617067549fe30b8710a4fb0b3c17d527b847e0a8a93cc23f0c8149de0e582eea48b192c92252758c8a19344fd52738936145a938c3a90b9149be1689183215949b614084470ba948a61ac8147245149ae39c8ab4a4d31cdc91c526789ee492a932c481082e47fe33791fea1d71afc87552638c3e1452921c6b50c9a490a3f9c4bd0fcf1f9c3f9526180e2007a92fc3630e6618d485651e98d7e47a292ec66914a5496e0a38806a4b30abc1c351d58d6a475292bc6d70da232da92ac4991829494e27484cea45f0b1491752518c9a0d8412c524f8c9646c2926c6110e21492e36086f6a4931cec65a524783be173a922c64d1389490e1ae8710a48316cc36d8840a47f1ce439e8cb6a47748ec91ec73d0e6e324a91dccb724731ce4647503d8cd640f291bc24923f548d635486b3185548ce3af8852a46301a4032850ca2530aa489450f9893243e2917c2bd14dd472631091c8a45b128424d8c08a4570b1419b5229a0f20cda913d227158e0d445b5522786be0d6453752258f421a3a911c6270e65432634b90c90e654886910835f06b62812910cac706c2267290fc3d1003d487602f849484ef09dc32051d38932474a90dc1df243319542ea521784720afc19d521584720ce2909c6770c81484624c84b8a41f090c1a1520d85a21a92905c2390675482612191faa40f01d4848518d88364632902c4812407155c2d652018ede06128ffc3d508d147f6337869507aa178c37884d8a3f70d8c85651f9872a0ed28fbc6bb108147d68a485c4a3e7005417050eb8bf243aa8f3c7510a2d43ae2f185e70c4e19c487591e7041147c633885e2a3df17e48ab51ed837607828f5c0f506be12fc38887ed10b947a62fc86f4a3cf06dc2e751e587220f5a8f1c64709ca1adc24c8543075212e421887d70fd547863588645100a1d448a4885d0b8e1c440e191df869a0be28eec6ab094213a486d51ab8aba46aa8edc4030bc5476627f85fd0de5475e1168208a3ab0d7c38851d389d213328e8c6510d861c5a2e6c6010b99473e32983b320d1473641f8864a397092415351c98ea21f4286dc3a921b5471e35e9157238b100c37b50e7880e439a8e1c4870b5d47065708b0f134e41bc57951bf85460a94123820ca37b12842749035237713348dcc7f5100546de12483428f2f46c428c475783963ff2156c7570f2e0ab285bc5ed204b191c85b4ff18dd61b9c7f84feda04a3fb286dc53721b620aa8dac4810aba16b28d9c865100220aa8d8d0bb0e2146be3268710a35b1b0417e4749820e1d8c3a450bf80ca13f437d90bf0ded46ae32b8716a35318ac38b51a78902105c23451a585660ac403545318a62102c41951a38b8a468625c919f8fda20728cec6570ab61c5a303c4770c0d465e11d9196a3370d9c82d519988421564291519786b21c4488a8338a32b1f7440251938cae1c62812c6e92049464632b871ca31f128429e840b0a2946362ab8522a1cf1bf411d835921cd0b9617284bca2fb08bc0f451578d7a1bd288fc2330c11444e24d910f881e1452870c2b7056a01aa86dc4b9219b1fa440140c1818201aa862c4a50a4542fe35f8608a16f0ea42e250a58c8a1c4283ac23b067941c6119860ca08719cc399503d846e2062235c63308d540e61c883daa05b1d0c3a4482b881620aa7fec6b922ad0f8e01c83e29d971bfc85b4e4d8e0242fa723c70b20e1312637e9042986f16cc8664863881641d2403c703100d215e384902c90a300bc85246138c2640f22e6c5b90b99213e36c910e909b1c2487044918c9e1242303c6630c0d21262d9917c908f1bfc624484582e239321a5c70b0695210e0b78e46907b1c0c765483b806a30da2edc5b30bb520e616b831a906f1bfc7fe48358e06447a419c701222520be1bb90c490571c0486d40ff805603fa19cc703067117162d885c4839f009c0e741d1804e07420e6c02703990eb601483ac875700a41d543af80520eba083c035020d041601a8104820700d4081409b8066026a0f9c03703e507d601b81f483e300dc0f848218e0640e21e3c039078d0f2601c83c8878b00e41e245dd8b6617723f3c8570fcd205e42b88168ebf218c3af481390c620823f8c8630fe11e8e43187a2800320e400047c390721f0a3c1c8390f051f2e41c87ca8e8f21243a347bd909220aa3d0c7bd0f411e463de87908ee31ef43b847f990261fe23f6c8130fd91f6640987d88edf204c3b74819907620ca3cdc84d0f351fa642687e89023213440c47bb8f7620ba3f1c7bb0fc51f3e3dd87ce847b204411e482d902220b23cbc8110f2d1e1640887848eff20443bf474590a21d123e0c8510f811d0e42787429017213c405468f908e1a3a3e8c8450d1d1e1e421868e8ebf20f43474625906e18923aec8350c4910563e88414847b1e1c11e404d8ebe01323abc75d00991d563ab804c8e93) (ReplayFast.packedGroup 6 0x150429d8c1e89e71d6c3fe84f2a14311ac81c93eb214219bc23753f3876a4fac1c984688f9f47941c887ce81d301a4032850481cf03a407353f1836207c29dac00d000a04dc1ff806a8f870fd4035428381964ed213cc2790c5a0a0a1d7c4710791049e25a838f024e1f0c1d753ef87fa0ee29f6c3f707b5031e0639090a7d70e441f883b4a7d30fec282411f823e089c081832b0f5b1eb43b353e780e202fc04953e5871e132c1e253e381b64f229f0c005001a01aa9efc003001601aa9eec0dd01f14f6e02f80630a194f6641f88230bbd4f5e07d90a901b94f562438ba0a7a719bc2f253d180ea01dc320536384524d8a1e3c38f0bb20f1a9e7c0bf21211f061f0838f078a0eac3e087c8a6070dcc98153cd872a0eea5c6cb8d0aa615042aa8b8284bf00741e8820a84af095c30b825ea7970fdc2f0917a8607172c18152c3804e048401a83ef25854f2609b80f8a05f018c8174775842a06c40e8429981721dd203dc07b0532029a82ac0d120a9210e4218e2702ba38c2952c6590d264a92140c27b0502032404953c7863a08329e1c07921b9344631c93c29a1f34446c08db705da343a9e2c0ad19e94f0e14092ef04fd4f0608d80d502054efe350818f06452ece2dd8bb318560ea45da4bb38bda2ecc1d48c269a9f16e455d48259a9e20946c853bd85da314a9ddc02f00560a02977c5b90b7e4bba9dcc0bd015e33d26c1c12f01b203e2688cd831a220b9c6834d8385d20bac6c153b780ca07648c353b58886024a6a7c221043635fa681cd4f02de05746814d4f9a2205646a74cd7816602ec66b4c07980e302a9d9c00b009e024a9d8c071014d4ebe68b84c91a014eb62d28716a75704d48c353a98ede1eda9d3c0db01f94e9664685ed19114e8e84387989adb170c6b653a1823a04123e1c7c30ec94e7e01c80351a6d301e2dc85bb180e17b4602539d8d3e136a9cdd39b0dce1ba46e1539b9b921bac7095399813e11ba9cbc33b272b188c28d41e58b7216fc11881e4a727433425e51a38c8e0ea48d153918ace4e3e2508516a71b16e42de83b8a7170c34694537d805a4df29c4c6a106394e1e6c88d2505d6372266ed38719ba05b4690538782e205d465f4dbb9b02170c6dd537f9c36057c9bf47758eb21dd29c2c151029a43725edc721179a2f6a9c1cd671ac20bac68253819be6383c2648d408743191c1d08409086d4dfe6af8e1b02e205d46928ce326fb036c03990dca6f7019c0328608a6f31a4c38b53779012445c19b5375881e14629b9c0d10925491e3639246a6e3189c31682a2a6df0c0c9b1936d8caa41a29b5c13309ae045a9b4c3f50a114d9e1c883b8a6cb10842375363836e07829b0c0c921214d7e11582330bcd4d7616b831ca6b70b741268342a3af17a48eb85e2a6b317541189068a6af3d5c73281611db53e9632983b10ba93cae7d88fa506223caa07bc13701ed4d5606780d1070d4d4e01e803b03394d460a9934d953a4d329a7c41b0aae149a9a6c153269642e254ec6a315394d2e31f824d049e215a927c6bd2565463e8c7853d249d213e2d9884e953b14ac2138a9ca693129426c534787aa136218fc205063d4d1687981530c7e42e29a1c073068d4d060a98344a67f0d9c87d509b8b76426a99ec13d2677106c81d53398d8e077c99bc36d05f5205e40b85c6a66b1b9c25c51c38352470a999c1ab0b5d4cc68a48804a65f1f6440e505d877a0ff482e532d846207a2995c2bd0ebd4ca61b7871aa64f138c37b5325859e1a92991c23906694c8632b9284a63f06dc104510989024422425c1df0caa09ea40bc8171095491e32a9246a4df1c2c937531d8302323298dc6f10d49042600c801302124b8a98cc0e1022e0b64102831aa62f045c07280e30d494c5633882a0a627189c319844ca62317a4304445388a618ac225530f85ba09341a45099826a03e20f9c5d903e51f3e1dc83b50ca642623b1c76302051da636385d488e31f3c3b4446b88d611c2986c0d109294c2e065849293d308cc37d49d993d213bc27689d893d3277c27289e8a61304e42855307859e0c6a86ac11521aa43c2982c671040e1792981c659088b1b1438f443d887a11143204127824e03542648106a60300ec01e819aa5ff209c3c340e781ce1a9297ec5e10c114bee06d80f8a5f301cc04952f780be123a97ac23307114bce09e8196a5e3108429552ef845e0792976c0bb0fc14bae25284da9fff12bc3524a3b8ad628ea6eac4a10932305a2c2c4e508f740147ff858d1f09026e6ea85851b9901be037809a88f311e4024847aa5d337bc6cf85d91c254b9e250849918314b969728acb0d7630ca972c6ad0d5e2a82971d18109b547ae35a91ea852708ec149503987e240e2629c1b1039909b613681e29873314c61c8c42a5c317ac37d52df877e134a957c70b255d4b7609b9186a5b7313c83789e6a5b316c48e652d7811a06220e2c2c1038a0bd296ac2df06914b4e124910aa5a3139407a92cf893212f2060c0c105454b360638096a5970e7427184c0a59319bc10285e8847b08f43a552c78cd21cb2962c79b05e143e607a82f08fe7139424c90f90d7603d43f952c384421d6a960c3670a0d4afe1b091af8d6646ba938c64724e14af62058436a57703d425f52b98ffe1daa95bcab51912072c4fa52b589da139461552b38cb20dac38c52b1840e))) (q (q (ReplayFast.packedGroup 6 0x547634a86f8aa37058472f55198752501aa8bc153068d545633b846eaa270fa427954878902521aa88c6970df153d627194f4aa1f101c40c50e78c9619ac873550d8cd62062a85c6dd189154260a394b0a9b7421c3ff849b028e536aa83c1590979541601f80410bd11e0e0f887830ec952c624d94b0aa0719542e855018ca641a2a7fc025005212faa5bc5b3296d037606e80fca9fb108429354fb8fda1e7aa7cc4211a9953de2138425281a007c0e982faa4fb1b0493e54f581da12f2a79c6490b8900060008764a65f4cbca7254f1897253be3f687d0a9db16cc331881890a3214417c54eb828e5344a74d11b0671539e25286a4a9cb14dc95e54e3822a065aa70c01d07625172a6fc2db003d53769b182d921e1536e28d86230671536633b84210c81535e0398156a9ab421c3f254d3840e0c6aa68c14729214e5e3ff9087272d533e00980f8a99b019430754cba69e511c84452b9a9224ae40c3519fa33e12faa64d42b2921531e1ce84bea98b1ffc28d54c3a96653063d994bf8a36187c42054bd9a1a1d7a140c1df295a005c14054bb8936051ca38d4b3292151b611f947128da06dc13d54b982c212faa5bc6d910811d2e3bf874aa96b13a425e54b38e06200c4048841222e188419e54918a6e5242a58c40f0a353bb629b840b1dd9527620b949ca95f00bc0158278a9571da4a5585cea4a71b3c92954ada3ca491ca55c3fd0769113e2408417089d4cc629b9330a9534f3c0cc4f5f811a193c12d4eeda1965242737ceed1ebe058473754a79e0639fc0b68f86a94b193c40c54a38cca32caa50c17902f63e1aa4fc40f0a395276240846ea6974d2c54e8348a937149429386a30c7e0d22a4cccb5292f32842f68caaa92b42e431a8732a92716cc3af53318d6e0ea4998949189365232a47c16f02e638f2a46c40b0a35522e9e88092a91305bc0b98e2ea6634cc42e45487882e3532a42c0c9012d0e4e1c983baa907195c88454818bf21792a3fc0f51df551f60eb801e83c351740f083b4a2c71afc2fc90eb0b9e174c1f883910ca60ed27c6cf8d22c605c40ba8e32a6d301041e9801ea3b714249b491daa8f718cc295547981961ff298ac207262951de07e8ef6a8eb154429d8ba2a8e741bc5dd547184fe4f9c14f546f8936146aa36c27f27ce49eaa35c2fd1b0642aa9acd3eb20d20fdc9ac546981ea2b222d4c46b07f606342d454678d460cfc2945359a6b2183483454658a1204cc19041e1a8ba01a41fe81e10b9d518e36e85b3078649b43e883110ff2134aa30c1c30ba5517e0528198a8bb17549ac81e0a8b7209c2ef50778d961b546054d4d8cee41da667c2492171218e66794551a99189620586251032445c4028862a8b31b14168903ea8af1d4428c545580e60252a29c7371855514612490aca89f027c23550e38d460b54871852aa89b04040ca544b8a4a149c2568427003d512610281c0a88f12ac2128522a103122c84054459686051c60a54438cb22772a20c5ed0f5550fe815930507af0fdc1eb543d894a46323cbc40b0a7a1e5aa1dc6471711213638e862b109950e637f866904760dec40c87b5100a0cf4346851aa77b0d3c9de5343802a09041404e65811a0d6c7324075812a01d49a154378cb2090c886543183560e1a991c2bf069e4c8a9ecc2af1469171e35c87b50f6645243cd85c70dd20bba9dec2bf04720cd43da878d22ee0aa41c1526d8b664f62914c40309294846329926c8f9f0fc43e747f38a8e1fca8dec6cf2379460e3859182873301041cc4e4d881639321f2c6b32421049e1f281268213016408450db8a8248a27f8c6b721b53fb67f88feca17f019c85f485184522142090c2c52861041e0908106a25700f489543c787d60f1a10ac215277907ce10d81f2a86b0d9492c441d87f61422041c41d0105314e10a8c529a2318a4688484f8cc6213a95fc553257d09b6117826c90931b4c424483b823620ea2edc6d30bb520be381882e81ff04d407f53cf80e24f3a98fc229263d4ec609a92fa80f7030c03d536787e24d9a05fc0bf2761486e1fd938ca3cb1b1c90d50b387e247920dbc1b72165428e01790a2a86719dc05282a6a86308e41bc8334a81b0b54a064eef82da3bbaa17c1470a314a2e1b9928aa85b15dc28c542ba2360ceaa14d07f0e594ce61679338a84f100c2865425963e2dac1bb8a58a84708bc0f054218802507e119860ea83b032c04b541b87fe1422083c4c901ae041a3acc03502421d62a0cc6bf0b9d01f606180a700f601f2a0bc0f9230e004c9f081d92121505606487fca82718d431f8472a76b032c22192f8a0ab04dc9da80f8810308cc82a407f810201fc320541181a208cc15c540f819e1252a06c2d3003d502e9d182f0a25704c48955125858a0c5c8928334a41b1c2c906540985a60b5487752118a9e4842a03c40708614cde1679336a80b1af48d55233a3aa0af4919540389be456426c54018b7a16ec34f84d9054b0fcc1ec429f854a18d414f53ff8bf24c129fad3f508914ff616b920ea7f707540e0444b8896113c3299366a7f30b5c8db53f7826a03e497d80df0a5131ae1a883368ffb01cc848475b8a6a1d6a047c7fd011d3046608855318d5023e9fb855303563072041c08f048a020a5c2c5550aa62e125ebcbd7192d4fde0d58c90a7eb196c84884528ffb151c2a68c2c8eb7) (ReplayFast.packedGroup 6 0x1c7aaabc1ef0f661e9c189554b8a765592aa4c0f52745551e433872c93cb03d43af89e4aa0f033c1c45395814a4e52a52c08d01ea38ca931c85910a621043ff9262a8c7541c410545b8cc6518aa13c1c304b91fdea2d87f6a72b19dc95083d52116504c23584170546100498650b7894a14ac85b90aea68b129427084d90bc60434a13527fa47a32428dfd04d0e9a49fc19a50b78836159273ec55306b2542a621c29f045a46fa425c23f109530e60a3939506792d2e9d380fd05be0d124f2c79905e125762a8808d1ebe061c0c280b901e20682455c703047222aa496c41b0ab64312455c40729491b8635690b6864f054c54e934484ab0954371933f049a093c316885106ce0b5c9fe92c12a92257439086e1064e143c8b0814b115603d46218575125a2d2c4f2801f1872551c73e4c438dc60954960813d10a20d9caa483270a761b8424d86ad0a2e200c3f484bd09d22d2c82d8c429157095437192c102960b5c8b0813d267e0934127863f10a255244ae86cb064e14ec24d86ad11562a8c00f84e90aea20dc40187e90fea12e4266839d077e40fc34a839aaa93441412ac6e116b1094e12982551031537636185d529ba5172645c4e318971fb425e495d8dc21b8c4ae9557189643245ac495d8dc21b8caa5959301ea565499f90c927fa0b5c1b3824f049a256c4ae89f923025524ac68c8aab2b1b843988b5cab2729b48648ab8ab1b0d149ad93a72b195646324875c8dc3555c19387010a761cc437086cb2aca2ad2370c53b0e022ae41a886e0ab1f21043a8861f0a35561603f8156aaaf1b8caa5c36f059e1b14a354b4b8b822d2c551933f25824ff41b380f5049a4e9cac689e498972d749fe8c4a8f171e2c8bb4e7d81ea1b7c28186e306b6552c2748e7d1e024e9c960554b96962e4c960808d00ea4e9c7184c4b8dbe140c3718ab916ba27e462580f506b64b041b384e9274e3c028cfc3f3092932361b7905a92a7079c830481ba7560e1238fc1cb253e206c17a4327864e562c634871f12a64ff45ac49538e3e254c5ac89f5174e21448378ab492af26cc8378b2e92a71c7c371954b16b11c7e37186ad0e3e19641b88953156a03d41a882bf233e2e9c38c869712ae292c1bd883d0f6a1ecc8a4879b204a1ba417849578b821b7ca6982af070e323430293ab12ad467e2ad871c92af17b4783495386e24a9416786c526064cdcaab82fd0a5a156c0e18c4701da2e9c93884990752467a38fc6e30d5a255c4a989f506aa1c7c55a80f52b0a41bc9d18497174e04f420d855b0a511c7e16786c506de0bec0e18491174e195c38f53a3857e08e40e5833b27460bd2ac6c1e70bc3072c1ad8eda864f1b8c36f8327069a0d9c1b8836f18d22d6464489f5156a1b0c328823901ea563c5d385510bc2311c24c84e92b19563e361919cab1b023435684bd0fd61fbc3c687711ebe0624154819f0711562e3988c92ab131b3cac45359a7d64302193c32719111786860811527d64d6483485e106415626356849909d2449e3af9126ab0f196438e5585869e0ab2abec6492af9560e25e90cd0a29560605286772aff353431f82a2aafb0afc1a793230396171a99ac3a9266a4092193d05b0dc50ab615f82390d961bfc2d8864903961e1c34791490f1a1e8488b929f22ee097417783350be217bc05a832706f60ab2abdd0a3064155e684388148dc71b8c64855778cd6101c418524d90b24932a3ec35728fa46baa86c40f2a191b8e36f873124751b8624d86ad057e559407a86e10dc612f4a7d82f0aaeb1c4430a946eaacb126c07a86ad057e051c1a895650a36188c30f8f15067555ce052819a882b1d1c20a557187620e6aab7c5ed253d55b633085de85330a6412c556b8e8a1f241e24851a7fa0b5c1b190ab0636360c4285569a176490aab3c23b0675477636391dd05fd559615f86ad100620243a887e90f36445c25e82f106761b9431087d0a62b08fc1579314aac708ac15c55618d2616e485182faaabf129408a84daa9bf0b64a6f555d812609e21b9c6c50cb20dcc38c555b82a642baa3ed11510693d8ea9c947c9cfb26cc597808d1cfa025c04a9455259a017c0098f631f0a03e40ac8f00aaaf1c242529556aab300bc0168300aaaf1b14992555587aa19bc8eb5553877e11caaa8c13d292147760ee81d704150b362ba91dc839b0b3416587430ef207328c8c55b2321553e0f785deaa9b15dc889471f8ab61c7aaa5c41b02a6156c29355298e064134a94550782be541a403c1470a76201aaa4c5b90d864abaaa3c6c329c141fe83f910eaa8b066c0cb8079014d550e362919ca92b054ca4a5529aa5220faaa0c13d2a4554fe20b844caa7b05e471f553ba6d2475a995c6d1265554de2979536a4f3196495292789fef3fcc7fb83bd87f60ef23d8c7b1280d51c624d9470aa7300c401785d4a8fb51f4a5555378ad2444a7f8c49b1fe152d624c94b4a4a7126492954e585ae442c0a7916102964372a5cc8530ffe524424d88590fd2216c3eb94b929c954d687195338c6e1a92a85c2c50d66542aa98c153269d54bea438bfca997155ca6550e385a6438aa96c66f0bc554aea0686a4a96f1acc37e8499296d54a6310868b0669542e24c950aa5d713dc97555278ae63d1aa92d0a305fd0eb62e183acaa4714e493955218a0213dc08b546f8a7251baa8fc6bf28b9)) (q (ReplayFast.packedGroup 6 0x71c39d83a104aa0d4454b43a1838e4aa403081c70626196438e855920c60de436882c50d5a0d4453f94bb15590c4e1aa83511339071e03095bf06261b1494292a70e3614b432b864300c2416c1bc86d1058a071c4fd89ed138a0c54a2186ab28e1071e09087b70ea2071c60a87271711071e35681210f6e1d443d986d1058a1c0ca5f86ad02421ecc3f487b50fae452439d8b9f128631c44a383a90922569c0469025266a071c1d08437087217bc23e43138e7656f42e395bf00c2416c831831328861c74296832d182a27746118b89288a16c4a1d840b28724f64a1843138626171cadf8c05218e188c11a837924560184831905b2b2a051c3ce91490fae27b45cf8c710cb215448c543139536018483195bf20b60de436882c50e061ab41898a7d2456051c5564a7d8f66210424d8aac8b8f018482d873b058a048460d81210f6e1d44adf806120b60b148318a7d0b8e570c5c387271825570e0908c058f661e6caca4a7d82421edc3a88a7d153229dc54a85b1180929f61288a7cab831c6c2ac95bcab7f018439d884d2b7b095460e4c1b9836171c12a8a969837095460d484d8ab22132adcc0a5055e19dc93d55198356517aa46c3bf0bb50ab688b886d0f6e1d4425085750e5a186c28e4061855a0184951c73718591c9e29f814708161c9c344851a855b01841b782ad0d5e2a6a491d1d115750ab61b8873b00c20ab44918c1c980b14fc393c14704721c0c205864f0e4d248e1b7806112462a6a393c7270c49248e1928061069a0b144ee8c1502421ed43d985c70fae1e6c61182ef0d8619448e881c3235614b42ea8b89073a102c32792a28e4f1c9c28c491f8a7e5232156c3710e7601841b782ad092e1a2460e8061069a15648cc91d1153654644ee855923a2199c030834d06f21b4416281210b8e1ed488b88ab10da2e1c3aa943d18090ab639d8061183a0d341b780610ab247446118923123e27741568a9aaa330b144e88bed0b8e04828fac7870dce47d2a5fc49b028e52faa61c3d509c1171e0e586490b8d018603089f18e760952030c34d0d5a1cdc1bc86d1058a1c0c03095192b720db463f849b13e2051c29d94c2ab73546403087370da21c0cad1954b158d27c61bc922b0242051c4f855a98a765422a8cc061069a0dc41b78a7c9557199c2bb872c94fb1ab436882c50e0629f43d987b70f361d44aca8aad0936051c29d94be94fb0de49158121062b051c4f643138b62188455594eb14f9018639b83150d5a0d341bc86d1058a1c0c2ac837106de4744030919929fa125c09e83370f661e6c42085b12b2a2aea030c559288e47441bc82c52b5242bc862813d0c560cdc38b87b50f661a5c3eb87a7218a18fc857943d0da206ac2d585ad09ea11d4247806100ae013c0f49089038207ac1898325133a29fc5468abb0c9e1544a8c55a98dbe1e8a293c5250a4e1a548d447a38ab206ac3bdc5ab0b5a56b41ff805f091e56648ce43158d5a0d341bc86d1058a1e8c18a877b10ce21943cd95292b7212641b695bc8ef731745fd87558cce15e43964315869a0de40d592050eaa0db418a47558f461ab41a686d1058a1c0c196837505c625ec4bf8c5d176e281424c84e90aa253c411c95a90242023432787b50f661f5c3c687e91082412ca5a84b90c3e16dc10e81d101e20e9421a877b017a1d52aded595154d56ee1968374ab730de4162904d2a52048424c89eaab2b1ab41629594ab4f08e4ad8958ca5e719a4ad347a383560d341bc95b9062b1ab436882c5158e0c9417887990f46421c18a922b02024bcaadcd43d06da2814ad482a9071156de1a8947ea40348043db55b58ce21792ad9d5af04a956c63a98f5ea983155c8c695ad0b561a5435194c0ab5f06ac1c255ad8b56506c2d655ab89f2043426d426f84c209bc32055a984722edc327808d2b1a0d543a9825aab4f199c51855a5855e50c2ad1c73718fd56862d992ff0f55567e2b185aaab3b138c2d754f18b620ea4a78559b8b6e0b1c3af55998d2a4632a36c65528d9530609b82fc825f04bc08b54b386de1b1494290730e3530e629d94b3298230e2871c70921c61f7aa05c6ad2815565e11d958a8fbf16eca73447d893e02f4203840d0e861f7c23e4b57a10e20f24abc95716ad4a2e9458716ab2b0c94178c0f506a20bc2ac9c2c506794cd63569334ab170cd4aaed1150e2152d635694b484ab1cc412a47358c6a1cd293fc05f0571095612a927f06ce4d6caae8b4b286e416c0f38ab513ea4184644555d84aa516493f540b864a0af41af90f8a77b0f3c1cd5345806200ac22852c5a58a2162425c2af10951b8e32c946c84ab562c12a86e316113fde0cd81eb02020c5a371cff70d962d6438186e318d24d141b793bca68b1b8c82d8b590d963fdc63487030dc632249a289f506e64ef6aa58ab4a68b126c16286ad0e061b2c2d888410f6656327fbc2551fee2c22871d34505a6438c1e99088a5171a542914ff796b21b8c35682c51fee1b0c328905b254e4a141a689f5156a563419280f528153fde5ac83790dc632247fb837106de27d4abe8ab49fef2d641bc86e31fee27d432c928b156a0c941a88fda9fef2d641bc8c890dc61ab49de958d06aa2ad43da954322922e9c81283a90dce3fda820d1e5295a491c0ef9041002e0184119955cab1b0d54090546d855e51b2ab2c5ed0c92) (q (ReplayFast.packedGroup 6 0x534aa36c039006e51b2ae9c3cf09c1572e39886c72b96328aae8c73d04a9573e1b18344ab971cdcae555cd877e07aca3651b98a76051c2ba88372372494aae5c6c50d8e3282a14c575285220daae4c34d2359478e23b840723c54ab641588050fae102c1d48647255a3fc2ae3c4692b8b0fd41ed4e4d8a7e3932ae1c421280d56fe0d585aa9c9b193c0468e4cab2b1504a7051dda3ba0c6aac7c0a51a9a422c24283daa72754dc07a849b272555fe220824728e9435615e86bb107d033e08a80a50336033c86a81fb2ada55be26d86a3063955b609c806b07ea43c61ff846aa1ab43548789433079e092ca6f40cf814a19dc06780cd2afd558600a801902ad5576052842121120f3c8454297845606f414b8208aaaf1af438b554584e25052a83ce5502f63b32997d02507524cba18cc08d0c9e0c62625cc4b0f3d53ee04a9455049e0d22a72c01300be03ea909c249242553862508573221d536642c861123a94dd60a385350ad24dd295ec53f2579532e324956ea9771a84ab043ad87d60eb2a50c16d294152ae32994e0a8eb1c24a6c410980a204223aac6d50ea91f7e38487dea4e31adc938546d8da655b293cc70524f1518e31c94e4a04b1adc812544985b2512294fc649253d50de1b59436a7b34254035803b08d548ce1b28384a3eb1ad4919518b8bd617b42f18caca08317b4651484b8e62171a310d55d2455171e8fa80612316154c39e82550d5a1b44162870317720d64325871110b2214c3f490870356171c62f849909d252d442086211042518c09e816103324f9c66245c780c247d41ac86ad2316154c5dc864b0e22214c843907f14b61cf412a81ab0b8e21643cd95951592216c3c691490dbe0c148208ca30d8e212c5038239209620840e1813d207618ac21294aaa68711dc5fd5223aa8a030c0cd51f58e621e723d1c64726851e7603087a30f3a32e2871c35106aa26823cec25509de171c8c580610da20b143818547177251b4a3a8a070472438c564959524461e743cc8c5f0fae421c83d93d90675438e5dc8a07011a26144c4836f0d8a4a1482d86270c56328c8fa90e30932317a871c6df21c640ec98e860528aa17b4741547580c2462c5dc86ad06e64a9c56486c301ea5654651879f07521fb4260546d86a20d545648373140d488e07a959529f652d23d1c7a300c232e2425c655109545968b28f9f1dae05ec73047a38b8e156491186ad00c21b4436f82c50e0621341b88527027a51b43d19199092e281c11c833b0f661e6c42095950b6252eaa36c5c70ab206ac2d585ad07fe462c82b848f01a2541a911c5c7069a21328e4c2c52aae41fa5dec6c7288e1494a5581d72111171e8c586ad0b8e1c345c68bbd23922e7c1ac864b0e22214c843907f0cea29128e4cbbd00c232025dec731177930e61b695a4977b0b1436880610d5a462c2e38bb906b230e22e3c7310b8d1b8e91192848b8f018464085c70dc61ab436882c5177a30e624d8703028e53448e494c8977b126c8c586ad00c21b441628703139208e4a3a81472b1d171e0308c81231601843688703177a171c1b683712a962b325dec703177a0dccaa58a808dc701843718355140d1b8e1a6918b00c20944a6585c7190e0d4461c45c7a316018436882c50e060c1424d853723ea171c1bb95bf28da1b8c65355bf94c2416c52854cb977a0dcc1a88a80a97b0ddcac551f58d5a16c4a7883a90c8e47d2a3bc49b0a72498c38886110c2a21044019034a3171cc4a5e873d04aa462c19280612b7e0b8c6408989130a532c2ab855301ea0064a3b54bd80c256fca5e82551972462c03080f52b2a151c3cf87ed296a32044968c5ea97b56fc8c583250d5a018436886df058a1c0c0d595c3190e03d4aca8557287a1e64ad68c650b5604dc24c94bcab870184a608c80ab7f462c36895098e06552aa60c41b0cae156c945518b8e6244540308ac8a22b56fc398918b0e7a09540d580610dbe3204a1e8359269e530409e836d140e08e488a92bea31714e424d873d04aa1ab403086d1058a1c0c8c5948706b2051c5fe95092b83200c4048841222e188419d55bf8e6201849908cb8ab1f20843d9958f0f6d56f62a8853b14f156d629d8c3eab67019c97b55a7845e0e2aa87c2a91ebd52fe36291aa888b195c222546386b2518aa5dd1d1157a4ca63629328a95b00e401a84d0a8e3126c24c8c4090970db4425543b8ca254e29a1c3a92669445688a8820a5371d4c82551ff894a108482b93470b4247fa820c98513121ab481286e10bd632b4ada91f104060f4c844903b032e109c94d484b850252b40ef884b20824d0c31a83d323ad501e052908a888b0dbc22253d9827a414c5fe47b1880e1ec299ac477280d4aa62a18bbca537044c9b451b386ee284a8c5c0610da20b1452d83770b8d45363d9833aa12f445c19d507f858a4532635c23b066930e64f983731565306e60a856b18390ede648856b18fd0e461c883b68a3b4134400851c980b1594a7e4a9782c612f253ec7090b7619c484b4947a7ce11ba4a1c14718d5147694d851c8e4f192ca8745c7828e1c0c356849b187111f68d9872c87432aac2bb907e838f521c52c4061838e1cdc39d80612b6630b20e3c3a1250a071c23e8355288511f61d092850cae018439d86c52b824a9c0e383790da20b143568355138a27b418a94708743) (ReplayFast.packedGroup 6 0x1a5c58f8bb721ae0e1462e838906da13a424c9415140a468c04686e91ce50a5e0308b02838f073439b81cd038e01843628297144e2c7a14bc11d052e15d43628c5c852f1b1463f41c7838e4b243628b53052e48dc52341c7a5920a5c951811d039a1b142b585770aea09544f881c706d248dca5c8a2c86d30a5c96489f1023a15dc3628a3106d24a8c29b81c7052e4b244f8849b23ae1b14423923714a90da614b92c913e204742ba86c5246e29020e3c297259227c40e692a3023a15ac12a857523ae1b142f681c714824484a28948706d22e644f58647011a4cba0e3c11d0aee4a8c24d86c51462071c29b8812946348dc51841c7839a4a8c08e856b04aa1b140e392371459204e8eb81cd0bda4a8c3538695102527c60e692a3023a15ac12a85750aee126c8eb86c50d4e1a545148b3d169e521c59a8537108e2d9c2f688138dc2468c40a84e31026523426c48478d4e1a5495093470bd6138c8d14297839a1b1414b873716d50a5e08e81cd0d8a0a5c2ba95a2852f0d8c34b885126b60d140a5814f23f6579c08e8847039a1b1c36086c5052d25fe34a8d8301f213e426d4297835618d414287370e560e1c14b897d2a7632ac58f94970c0a07bc7e84847839a1b1439b8c5c8fc72d040308af0823b073439b811c8eef097405a825888f302f405b825a861f106c844903a823b1b14616811d1fe21b1434a95e5231a31fa08ec1cd061e27c40d5857d1fe210a40e691d70d8e1b04362869712fe25ec5fd84810b5e211c23c811d0bde17c4a4b86e90cde476c08c8feb25da3dfa23cc605080619bca6691da823b40847d1847901761f8c3bb81a1023a048c7a28d831e41211ea438a5921ae499458f8cab06fa5104423430f8a760c3aaeccb1f222701845b5430f861e126c0e686cb0d8a1a5c1d08c5d21ae2c7c030837d2bb22daa187c49b039a1b2c37f91d70b621b14353853b0742444c40187f51082494c080830f21562c7aa20d0d32881579eaf281cd0d8a4b2439d8c1eabcb27c40e64ff1839a3fc44f892a3839a1b1495155e389de09527f8d5e3039a1cdc0e691d70d8a31fc6168ff1176d578e0e687370d8a30b434b895d035607348eb86c50d4e2dac030838506da2edc58f8a050aa2023486b8c5d071213a424c948523461ba473b4ff190563fc440286e722924092af0c6492079576691b8a58a97328c4520926514a9514e598943d16994d061b6827aa59f08ec76552c98e6e073294bc669146949a627292ce944f1a5c86b4a1d943a0de451350cd8752191495e94b90e22059c0bc9491219a3c52748c08d1d21119e31f8467054d3e4611d950c9e8f3d1c29c91b0865f0ea43238543065d1ec624c87b09e2b126c1d48537097d30e67c88fb0906b1a5427047b189ca12e2310c6ff0cce101c40c87b510d24a5c19a432f88ee1ec213cc5650e9d073636095e10d82576419791d70d4e1a543228c7d04f210843a7852b0a5a04f40e68b1d0812054c5b4440986b20de431041cd8d8a1b04aec95e723ae0cbc63e92690d2a09e48c68bb507521d3c210852b027a14b49648721247e19142d886a710a257ac5b483590e22576c42d88532292421c9388221039a1a3424c833b066e316c11d8408839b070c1ac871110ba1dbc429908710b21fa442d89770dfe0b8c25f884101da03bc17c836d1406073441a4279a5921b04aec832f18fa49a436295e723ae16c43538bf90cce4d0491b8b6904f2316c24c85791872280c11c8357086e2c74aea8ca921564c1c1e187f7820207ac3fb84d2886f1bfc1628f15218d09e691b8b690c8a50f45da854f04f2216caf44279880e0ea491b8b690b6245243eb88ab24e210dc50181c3010a0db41578278a6831b045fc832f18fa1a5c52b934112ba2da29a0d5d90cce1b041978c7d24d2475c36295e70dfe16c4353869506f608ec9a08c5b0eaa21a4393918d17694d062d8943d176a153c87352c98d82576434b86d70daa57b458e44098812295a4aec363268110262048b1d06f248dc5b4440992f225d406741cd8f1a1bfc1ac83331032103420481b3004e1d0c0e6877312b90cbeaec86c1065e49a4af1432fabb21b04af194530d820cbc58e86a70d8a1b04aec832f259257941be8b69246e295aaf2d5d92bc614e48eb86450d4e1b14360832f25922da4af28bb507524824a5c92bf14055796aec86c10a7248dc52b866906c625e44ba86d72bca1a5c20b848123f6573c9ad8635049e04f40a584692852007c1e78c5aa59332d46158b1d093614e436b8379058a0d64624432f8d821b141978cb48bc7575433786c70d821a549a383d509ea4b242f1432fabd60cbc360885116d157aeaec86c10cc219a465495d514ad0cbe8eb86452bb216c436086a70d2e57ac24d853921ae316c36a8575065e051ca91432f8dfe200c3a8884110ba21ac388832f0e5957b686b8c5aabd757643609452abcb576436086c52bca579ea298c30abcb57648eb86a72bc6191429c95e52bce15dc7a3875110ba57a61ac8710abcf1b045fc55e5abc6475c32295d90b621b045fc86ff0aee199c2078f47100a20645b4823523f5578e36095e18d8a32d2aefc55521cd5776068848eabb7153c81291470e21487e337820508de11a4051921eabb31b04ae5c731196d475e36086c72b96327a2f1c5e90bc6475c0ff860eabaf106c29555d58d2e))))) (q (q (q (ReplayFast.packedGroup 6 0x25e44ba93510b96156465a8b6906b2572c2ab8bb50c9648d4296871110a6421c5138b1d2b1a41fc5018a57055e1eba513c5cb0ab232d45b483592b96155c5da864b246a14b43888853210e216c3c6914918562d3c52b837b25262b140d58a26969f172c2ac8cb50aae2ed432592350a5a2da41ac871110b61e348a48c2b0356289c1c28389055e0dd2513ca2714060e2411c950e944f047499c9337169e327a2e5c731196e4cbc0a98b690b9650f48c694c118b632d461583590aa625fc58e81ab268e56b24bfc3792a15172e997815316d225e44ba944721124e1409e8731196e2ed45139057218a25fc65a864b0aaa32d4319863f094a1c244bc8975246a102458e82d92abe43048ee86a507ea45ec36482052892172c2f2497f944e43143158bb5265e05348e887171856327c1c9811d12fe15441d48ac525ef03d47884a27976a4cbc0a8944725ee10846158a27196a474494583bb0cb202549cc4a27985615443a786a308424cbc0a98b69027a511c3988cb712ea48d43258409163a50b41bd8a57144e563aa16d23518564cbc0a98b69027a51f48cb8a032b72295a9ccc55123a24a2c64f865907523a4450153478d464572997d0af269e53f497bc1ab0b5616b4ad683ff25ed289ea1f8a2726094bb639095caa32b103ca70919508b93cae33980a517f206340c8813d02a631f43988cb725aa32d41b391b70d2e4d6c91b8ac52566416c1c38a03193e079c14d835b03963caa96ad237158a15047a28751286a21749218a028ce706340c88a5725aa2c741be8cb70e6619cc9118388a5ab295c96a8b6906f6572a96ac19126b94b260b68e78a4af32dc92b86d5163a045462d451d8aea1284156851d067a2194951c61d0e593a5e250949e9d0f3a1c2c38e8a9d0b3a143958e96a4df0fcc1ed523b857e1ad4ac551f786da0e0a8f0c18f07113e8e36c8fa2a3bb04743848637084e54aa8ebc7092a6614aa8e9c11d0e121294a9a903aa3931b4c39651bd8db647228c5d323209e1d528a7c49b23ed108e21180a308e5146632683570472146c28c867f0d1a1cacac544398d1219f4341868b189110ce21c86150865182e2dd85b90c1544f6a0395cd286544561ab8120a2270d5c32682390f6e21742a081470e221a0419d50e78b621c0c11c959087af1a0438843978bd217941cb83d6a19f08c40f150cd85ba093485c45138b6649042898818a04315947c64e739ce63bc40b68f7a9fe3072c7d84feb839636127e8c7ff2062146428b861b0d0a1cb27d1c663219d3e76212839a9e8b103ca164f218d7603d417a4f1b81fa4e9c96a4e998aaa192c8ea4c9580e6007a5ccc70929cd043e15091a5021e0c825a7c1c324e12d061b89586966b1a34342837b0f7241d2578d5e3192a13946314a31832e01e40cd4a278cde541410380a529f24ac414f810b010127ae08e914e8d8f120c9cc46c5823a0b44aac926e8d832f3489e45f1823a0bea2f7c2cf21ad178e167811d21564c1ca358d8306da4774a9245c7827a0ce229ec53906b2536a197c5b1065d122e58f884b16d5048ea3d8732823b1cc408e8123185d0da62d895e0839b155c20d81cd08a2122c3fe41cd8836155c2244123824604740e691d70d821a5429e836924762ee48c68c81035614e42f18c5f251e2db488a8b2121560e146c1838906da47842e38147296254ba2f1c1cd06d21b0491d811d03561a5c86b85ee8b8f07341b486c1247604740d5853d1772048c36384c309d24a3c5b69115164242ac6c1810b260e08ac15c80630192183c2848f9d1e3605b474c453d823a1b1465c81cd023a14f462f812323ae409440e87d90d4e1a5c2a790d71642171c5b6895d219a320229ec12323ae073435384e9093215448d14123823a07348eb85b10d821a9c34b85eb0bda0da43228123177230bc65683a90a9e14f4640923b0dce25745188b6d14b6212c873835916422ff438885e310b2317c3f483e48a7b0ea424d853d0dce12e43f587d72199179e31f8448824727ac1b481cd023a1a5c6178c81247a048c5fe85e718be435c0d585ef95e22c822f3c40f06d207348eb811d185e14e424d85ed195a191437e85eb0b621a9c27495270ae620144018f47237a1fa41a683bf097a179c0768a310be2296c4288f9116d9048e0e6811d0bd6475c1b48123185e27ac64085ed195a48f429c86450d4e4a8433786e90bde21643888813869a56ba2f8d31f05f117be0e6811d0bd6475c2f68cad185e28c48c583bf18be1b3c27485e506d248f429c849b0d4e1fa43fa84b909a2170c08090ab03564c7c7b741239026067c08e8123140e0a661b68384824704740e691d70bd6289c6178a3114b60da44f58c810a72126c4c389830afa067c32285f10bde1a9c11b86e7166a2c844288b6d06ae1c4442d88590f1a1fa425c84bd0b86048c14c4b35839a04746178af190964a3c5b64a31a60a48dc4f84a2d8d2a56aa513d1d7039a17b408e8cac93e32c844258b6c93d707341b495992479211e36791d290270da408e81cd2ba21cf4610479d96e21e7459343698d8a047465c41c78cde0f54a61819108e504760e686c506d21cdc5fd81cd038e047439b869712ba1b142bc8c5d16d6435c0308b1e86d3071c34b895d039a1b1439b9113039a4a8c39d8255035604740e38695231a1cac39b874f0a5a4bc48eb86c50d4e) (ReplayFast.packedGroup 6 0x4e9c07a91d116862d844b983bb26ce0ee424085a892e7520c598855107523c424a1c8310ab2130ca1e90af218a514c4a1811d145a1b0c53792fb16c22d0c1c983a90aa24bda4a1c55923524312431c2d90d4920c63988b6d16b215bc2b88b4d1676414c4968b3110621cec2c5872b16d21af495389b528aa02347438e591d0a0ffca0748318b1e2d623e1c73b04ad1e8e9a58a9d0e26475a091c153292a1a8c091479396da1ca64c4898526a1172602087c28b0318fc3169344858f0b44ae74257858e2da412b8c7d12f225d49a845199ff23a240bc8f0a85df0b1c5b482571d2a31f2163c25718fa0b1c3988cb70a320bbc39485710b92163c2c094c117f230ac5da9053027a1e4c501837306e22b149d395b68f270d54046920107ad1ca6177825718fa14642528c2b0e522ed42ad906523224674aa191d1168204f41a686a7158a327caa48a028e5330ac177851904ae31f4214872920a61e4c501945506aa0234740836f158a4e9c07a8e3a8f27146412b8c7d0e52414c1778c2b06e60dc456293a701ea0d44782472985de30ac21482c70afa2fe424684770e52280c1b98371158a03d41a88eff27564b748bf472997f2101c16384770e6232dc33384290afa123438182390c9e41ec339c7d31c0220c22e4c731196e0b1c2b88bf90a3225e44ba85c88b97150c3d142ef8e620bba2e4c37b06f2295c0678b1c8a331cc465b82c718b615bc2be8503256a0bbc28c873105de17241b78373200a0d5450145c998562b149d385c885df32dc17782c68a33095c63e82c7256a146429586950e6232dc2b78e0f18561c249538a0306aa40141b78ac501ba172607a8f188a33095c63e82c70842106c5fc8bb50a2715f422a856d08ee123480e41c7894a10840e342c98cca07bc14a85df0132554a12bc73104ae2da40a382c7196e15ac91f8cb50592202488b851306f61ca452b8519069a0dc41b78a03242e2b1228cc1470e02416c64f85b10a32280c1aa82390c920cec31282bf176a4c845624519855e0e0a289c14707ae280c1b98ac5057e250a1ebc3552429095e1638257247e32d41b3905b193e4d6ca2c9437158a280c0f3835b1fe1095e65b825714ae0df458e93fd14060b1c91f8cb506ce516482d935b158a327c0f38c2b1696418212bc2c7196e15ac91b8249158a144c1eb91b727f20d1c34b8b1d1e5648fc65a905b221a4a9c1648c9f0cae4dc4501880503962ed4154835b0f1a023412b43d787ae0b1a289c2c7027a440c1ebc36705df1ce465a42c9858e14d49398c2a824b219482688670f3621a43c691490c9208e415f834f0d72072c94f90c704b20bbc3bb82f50b920fac1128124858f0b1c64742ad8daa0ab2163d5cb0b9631f41638b69028e0b2450183d7176a102c29f8513196a0d64325851914ae56e41578bf90aee1e5c35a91f7158914661bd84392871144e2e58c7d08160b1c5b4837120b6569464f8a570b62191ca1c43d78592280c1eb8cb506e2418a1ebc2c91406172c63e82c716d2051c2a0835907ae0dec52b9487055e2fe42bb8f4520f21d4442e91f7158a0afc1f3d28123a90f5e1638b6907ce20243a8911710ba0ce419b861707ad0f9e2e58c7d058e2da47a28bf92b72295c11d8339222e217c61592352ae90b262e58c7d058e2da40a382c9196a150432691130ea23d145fc83e7176a521c52b837b246a465a1f3d1130ea215040a3840b0a310b2611c835504a2172c63e81470e020b245da864f011a0f9c562836f10c630ac312872929d50f9e1648bb504720d542e58c7d028e0afca648c2a85930d542e58c7d028e1574a5f91ab23a22b1461586a72a92327a163c5cb18fa0b1c9768cb707ce295c2898bf903560b249fe8a03046e15dc38085410c9a4a3c562924310b6214ca8687ff0d12443a289c2c725da32dc16b85cb18fa144c885834504860d3450181ab2582573ca718197196a2b1462d810124ae150435a92430aea463c42c8bb50fea1204ace87888a2706ac28982c9859232d2289c2c727fa280c0d5813d25da32dc2e58c7d0a8219341b0851318b620dc3a8885d251e4754562451387ce295c16393fd140608dc0d592ed196e19a48ba811503d6066c61580990ce646bc3c9829487cf0b1c9768cb70b9631f44bc897527f24b4c09e8367246e4ff465a8ac51406150492188530ffe20dc7a28c5b019e2fe2163c2c707ce19d465b43e7858e0f9c65a81ab0492172c63e897912ea144c88191b726b604f40a5814f25aa007c5fc841f21b219dc052943308e60ac41e890368a270f9c65a85cb18fa150458e82c70a262b140d582bd04920d94501924310a61ffc4b9897717f2553461549e587e6123a4bbcac50b9631f41b28a030c9a0d7c0d586b5290e517c5da813d0e561e5a4b9c853206221643d386d70b9631f45558bf9014a3fdca194513a46e0b1a1f3d459286e2b141f38a0288271c0424d86bb13c90f9e1b3905b20c6327c615906f17690b1eae582c7196a06ac164c36707090b1e91a85cb18fa150452b8b1d06fa19a436b870112ee25cc0d58b4f15561cb45fc857518b645ec501864d046e289c42d885910a6209c3ff932f195216cc3d581ef0a2620642ef82c70592104420983e72ad54cbe2e58c7d2aaa499461590cd2aa22ed28bdc1ab24652d3e2a088650e9a289c9198a02944f19341b087108b97)) (q (ReplayFast.packedGroup 6 0x21221c6d2c50e210bde30387db109d0b2634a81b2855712940d9428180aa0144282425b8cda541211ecd4d24de501a0ebc671040e0e5c93c41d3a88e4224a2541cd85a225720dac1b50ade15d463441b5988e15ac61d404b8e62012c04481b50e5207344be898126a107361b38153039907461d48e7a839b526c2ac81cd0ade24cc49a934a839b25544ac934a83930d9c42641b5836a26244c28326836b06d421090f2836b12940da81532ab607242b8895512b21e8c64841c982a624345fd891106ce4d2a0dac1c912fa06d20e4c5592ab506d64c08326836700f402084e0830f2444486801e81131cc43c98089009503be1d491ea8113054c39c872b26a64d44015802d12aa54c474a82c711f2248444794a51161012e3988b6d039a2dac94a81cd16d6074c5a18557166214b43988b6d009602245a686d509321cdc5b480ef16c216c41d48187229240942f581a1823a1bd20c3c6b30c961bfc3f5885b0f0e12fc38882bb01da5722077c73116da07345b581d30a5a155c5988b43009604740448b4d0af21cdc5b48b3b0d66192c47188df01de216c95f8711136a0d34923865523ca0a041fe86030c6a1bdc9ea93f281df1cc45b681cd16d615f40e9852d0aae2cc45a1804b023a02245a685790e6e2da436a864b0dfe1f5c3c688270366216407784e7098a13ac0d09247136a0d840468187086a10cc311839d28c2412a0d9c6b30c964afc38889b5069a491c99c95a50bd617e456a8a250f562d9a077c78d0fae170424c82e30d66192c47088dd0fd20f9425e839d073e0e9407780f123ca26d41b0808d030e10d4311861f081a412c12d8841043a06cc3a581d0830f2cec47088dd08ea53e4512823704b611e415587e08113012c0e68b6b0e622db493381ae809707345b581d31686155c598873116da29bc9138e9910b21e6c0258089169a414c81d818709ee06be39b8256830f109c212863f14de03d435988e311be557c56a922f28160bd45b481c325d6044c9a4801f0df61bdc9e586970381022602581cd16d6074c2ab8b3114de3a6442c87e910b6209c5a180f50d66192c296873116da15e424c94b5167647ac25e8b6925e20ea427184c50d2a2d840d086f8809707345b581d30aae2cc45378e9910ba1dbc42c87e910b6209c5a180f5244e1acc325852d11c223743988b6d027a061c04689b501122d8432a804b169a1264a5a91eb097a2da41ce84c50d7e41a40d0c5eb0bf2176c5b3404b83a6155c5988b4314de03d429681cd244e2dac74c885d0ede04f40c3808d136a2374470808916c2195428f85210e622db40d0804a811303d474c885d0ede061c044808b030621643f4885b22921acc32583a92bb649c48f584c104420fbc0e4849d093e06d20d0c08d136a05440a68e9910b6192c37f88e311be08d431a823f04822894844866903420e74215839b10324da42d98b6683433a6442c87e910b6209c3ca885301ea1acc32586ff23d61304342868909c655dcaaf8b3b15aa071c1be82c916cd012e26181d30aae2cc45a18a6f01ea14b40e6922716d63a6442e876f027a061c044808b0306237c47193850a4221643f4885b22921acc32588e111ba1c2432081a1211206bc0258b610752576c93891eb0982088424e849f07de06d6095902c8343074c290870911be238c9c286410aae2cc45a18a6f01ea14b40e6922716d63a6442e876f027a061c04689b50112021428f88590f361fa442d86b30c961cc45b686ff11c223741c681a11676101c0da83d326924b2c1cd41b596ce19e4a768285039e070c17a81b5058608f20e7c2af04f9068626181d30aae2cc45a18a6f01ea14b40e6922716d63a6442e876f027a061c045851f11be238c9c2852110b21e9c3cd87e910b6209c359857d0e622db4287845523fe51d41e7857b16ce2894860839b101e1b4c56a839d245e0df43d581ef09820bd49618316809717040e9855716622d0c53780f50a5a07349138b6b1d3221743b78187011a26d40458085030621643cd86b30afa1cc428781af03aa09f415781d70cf211542bd880d10161df43b981a1009604a40e782f683af2d0ca248ad522c6502c12b41d3839a2dac47188df0e622db40e98b3b0af22d34a2990c5094a50f4857862b0aaa075c5a18bbd14de4e9c07a83938e563c2a0ebd0af287a4314a238b61094a238c46f8b4307260ea48ee8b4314de4e9c97b41d3a88e07345b588e311be1d3ca7e8b43092e42242a981d314de489c9d380f51e060dd40d581d716c219148f5839d07522cc432d910883af1d3c34a81d50caa173c2ea83fd240a47e20e9cb6b168653f42a988e311be511c84481510d6604f43a786a30d2a0eec0eb85f1069a074c32186530caa1c4459889b510ba02343b7818701da0bfa0e9c1d720ae1d3c25686a30d2a511c47181d31ec60ecc3b443bb96d62d0ca7e855311c6237ca23908902a2415c3a786a308421c245b083bb03a626d42279109166251544b943bb8d3e1a8c1dd865d03a7074c1b685f0877718b431384810d8e11a43e793f4839b238c3988b6d10621564a238943169a15e459d94fd168605442d49303039a2d844ba83bb0cae113a4bac9b529062cc4a2a855112e70ea4748444f87764d9c240844f279e11aa0e6c559260646642568695288e19447b181cd0767120422783b3279e42822d4cb4314de) (ReplayFast.packedGroup 6 0x16e451581e7196e250c04e85bb0422226c6bf88b9065a0ddc4c8895c913716fc58e85b91456079c65b89430612360450985bb013a226c65b89430c721a845b481ef217225bc4ba48b98b7616fc04e8211163a16e451581e7196e250c31c86a11b2a35fc1858d2d007a294485c8bf512ea342417588b894a3257452881cb137528ae58e8cb71286027435085bb0b7e483c6af821112ba36cc5158b4f1b2a0c2c1928d2d16de11b46c94db3928632dc1bb8d5f14b529465b2837714a1357e4a18b1d196e027431786390c5216ec2df85bd1abe36cc15795b924f60a8413e80a1041a31f4015801f00d20f647008b1d196e250c2dd8ac315262b146e48df506160f0c6a1811315513a1604e8943163a357c65b8a731c032b147434a139322284a6d9c62f0c7200ec01f82a69abf18bc31c85bb211e4bbc1504b1d8b7616fc04e8d5f042232dc4a1863923f636cc700830b061234b458e8a5b1b27364c4a1828b23c233b258eccb7128620c458e837716d938066af85bb0c72250c8fd8cb70b7e02741088d9516d2296a6d9c9430b7616fc04e8d5f04221a8465b869305fe36cc6ca83111b0634c26d9c6930d420bfc2dd85bf013a357c1088cb712860c2c1848d831a59357e6af809d0c5e18e41508c7d1b161a4c1c486f50356113a6afc09d0c5e18e435086931a220abc1538db3106200ec1bf82ff279e2b143be8d7d1b0e357c0ad8ce29b1718a49428943196e38046c58377254a02742dc85bb0b7e079c742821112ba26446c083091afd3a1674285bf254a16e40f38cb712860274562877d1d0f37249c3830b17ea350a742ccb71c02362c349809d0efa1bd4565884b15411df631786390b7216ec63e877d0541380634986291bcf0d9c38c4d8b8d2618a438c92a5196e250c04e85b90b7e2d944dd836f03ce29cc0e58ac51b15375e1888d3092e326ec2dc8b650b7e079c4b88a729b6718bc31c86a10d2652ec17d8831054136666e483091b49362e6c08d91061231f46bf4943928632de04e8b20928716e42dd8943158a32da4a1c94308db16e42dd869308da1bd2688c5bb0b7e08ac10648cd919a00fc6884a019402359a688c62f0c72448c466c6a11199250e4a1809d158a34426c3c02d0b7e16f403c80db003d35b63228ca29a2318bc31c82a118fa379265bc6051bc932d616282392b15250e4a18a5a9953421c7fe4c9f82be05641c6499194a2072c4c84c7d8b7616fc116820c98f70d7c1a88b70985734b46a185d91a6d2ed6317863905412c761578a5a94034e2c6b14971839636024a1c943050a28040f78970940316ec2df809d0422365a4a1c94316d925c62dd85b9193a18e435085bf23f6483c5618a0103ce3faa4a1cac5058a16ec2df809d050a084458e834d18d61ed441387ab12e232cc4a18d9692e318a495292851769250e2dd896f0b7232744b8823b058a16fc2de86b10c8a562c2968943211244424a1c09d0b7631ec29c8942963b0e0c3498b1d0dea1bdc5fcc403177b16ec2dc911e976b16e42dd8c9d140223745614b1d8b7602745da8285163a212c4a14bb5958a16ec2df809d050a08442dc86051b492b1634985eb0dea2b125b4c377169f2d9c0f78a2a8f3b1e7461a4b1d99622c940f78a5e953b2a746f54a5794ae35ba562c5b90b76095c8208cac953b381c2ec8d9c94af358c2ec8d7c945b28b46108553192d28b62a685471869280e6c584b51a0d23364ba8cce913723344b881ef113525e625a8d2492ef1e8c6be49758296053c86e472999461ca4564480f901e32e24aed1b314e5250e61481ef15ed24662dd85b90c0923865728b8f1776212c59b48dda53e55e4991484d8466182a418c5b90b7e1da2407d13f06ba0d5c539480d845a082a3f0cd611ace0b9c6b447db8806182a3e7c5bb0b7a135c1ed47a79afe170c6cc45498a8a15245c747a39ada35823c9c40326211df6302869308d91dce2dc85bf04d61da611781e28e53072c503446d8dee100c88f409d813a1a84394831a813b1a1404e806907ea0ffc1fd85b9194626244c285bb195a18bc31b86390d42435c9c4831b18be044487490dd01420a8c23682af17fa428c1e18d871bea170c6f346858d261be407fd39b04ad030607093c2813b26244c2862f0c721a8406080ff21d20c74099806b234a027415140ff8d420c6a060c0c10d420c6c1158388818316e46518989130a16ec65686a10d2603fc1bf831d063604c439486f504ae17b43b480c103f6296c0c78684818318bc31c80c121d11da61bf862f0c7201a4874818f05451ca62dc85bb0d261814116877c83b3100c30440ff8b7218e435085bb0d2643ec3948b6d04ae1da43b980ff05f607643bed1c50c1103fe0f28ac91a2203fc68747738bd616e465185bf140e433c324927d15921ae468782bf069e03b438f47698e52095c3a5c6930de91ca631c90fb16da16e465185bb195a18a434986df0bda18146eb871906b232e2342ccff1bca0a2c6d9465d8cde0f542f445cf85d20bac7dc442b8856323a2e0d469185d16a656580f5186513ae12b873d292d11e656680f51869113e227923d1971113e647923f197510ae12a8c2087df0fbc25e424f849e053c88544278a9a1d6c2a38c16881b095464743ef8b3a060a1f2c1cb1db90eee39b897c87671cec12a8918874b151c9c9439f8caa17e4a0c4397904e))) (q (q (ReplayFast.packedGroup 6 0x334c85c8b6701421ccc6c38a4e80e302cc0218cc302b232fa021c0b90176010c7078971007629446e58d9d00e2034c2df85b904da36249be8d19042a0944a0a40d38176010c05c8e0f12e2372c0ae8d5480e302ec02180b91c1e29446ce803b005601c486e80d312e21de40f98d39024e37720f9c02b1b0232546814127808a0c443b140438b7e02e42dc826d015a1a143498765008633fc67585c303e633cc1a581f519f20f1401f8d11060a049c37c8cf1075a1bb45f783c3022a3142093ccf919e6067c3428ce7024e33949be8192878b02b402181f519f207cc679868501721d9467f85bf0b7209b467585c30b761a4c67685d9078a1bcc64d43c58eca1b9c67f43ad99f233fc2dc85bb0d261be467882a58dda326a0fac0ad008607cc679868501721d9467f85bf0b7209b467585c30b7607d467382a519da17649c48cf1061a2c320fac3ff06961a14056804303e633cc1c780b90eca33fc2df85b904da33ac2e1802b015200f4099806b19e208ac67685d903ea1f141d68429091d07d60d88049008e1e143bf882d03ea1dd419285f28697010c0f9862f0c6e11ca152d3891a2104160228049020907ce34280b90eca02b40218cff0b7e16e41368ceb0b8602a41528cfd0696163c0f9434b815a02e402186850eca33fc2df85b904da33ac2e183f30f9e33e4342834b096a360c672434b8b72308a0f9c19f0c5e16e4673938919e23444676830d160e0654a4e92f88087010c0a4c4630549010e05c8043276a1a1401d937d0d3e3604015807121ba034c52887650b7e16e413685bb09c205249bf81f302e234046918d071a12345c2e185d9099631320f9c8b91a7d052605c80710152029c1579414808700ec015807121ba02e452887650b7e16e4136804301521a841e283c7014e0a141a58745054a1e0c06986850c6e1a7c2dd8d271a5634b469b8c2b050606c41c781f316ce14a40a48780854b16ec2de82a48f0701c405c802b192a02446814745817201c405483c7014e1d946f28675128638721e3c03b005601c486e80d301721d942df85b904da18bc22a84630f060f1c39989431bc90f1e2df80b90b7209b422a84630e8a2944342862f0c721a842dd8d491a8e354c1e381b10bb21f3439990b91aa22d9c3c2809d06f607ca3a2c0a50b7e02e42dc826d0eca01c401d802b21ba034c22a84630f061a84349869f23ae067c31786390e66065c85c809d02221d143958dda8e8b00ec015807121ba034c05c8a510b7e16e413680430e8a1cac6cb47458d0a0e3c2dd85d9078e2d9c3e481491b0a0dec1bc8a1882931a1401485b90b7606c42e18745029231ba3c1c6a10d261a7c8eb80b914a2010c34280290c7216e42dd8da31b1e35746f98e1d03620e3c2e185d9078e31bc3e48745217205245af476588022ef21e2c0b900e200ec01590dd0b7e16e413680d305061e0c5288045009202a43428ccd014e115423187651b46366c1c784cb020b0f14082476581a601143b293a102060c346e384cb1b791d9602487650f96057c3428d5d27ca354a666c5bf017216e41368071007600ac86e80d305061e0c5288047050a362c3b3815f0f0a35246a38ccd27e1362e06980b914a201140818ccd1b2e0c2c6ca4ccd86220c346dc4783817229440228047015236346d081b11172029c1428de106221e0c08148b982020114024868508aa118c6c58df1020a0e3c1e2c7650f960f1205cc0b9017622e46668da900e23c641418dae9e3302e466688b9007605c40af8d0b26fa352a788cd5b02b23482748ce0b02e2347264ac03d19293a1e35c871e999b02e40598ccc806f00e401b8d9a9d0b36cc6f841298252370a707c0bb2789380635085bb0b7e4f1a6ebcd951bae36e213fc6390b7218a42df81e71b9209fa6a7c5bb1a9e0e0455f4df58aa656d26f4cd6b1ac229446b180d31a0a1a7c31c86a10d2634a40758323062255143b18d6906020d0c3bc82ed042a0d545314dd98dd2095a6e4c5bf0b7a00ec038801f0d3e1a840c7818d01d532be2dc85bb0efa06bc8908e0f1c3a1b9c1c08cae97b711542b88bda9b6f16e42dd86930b4e1bdc3024db39c16132469f4d9986ae1c42509c499097d1c3e3878d688d0b284c2dc85bd24364fbc3424c5b8d3e13746f88c5b1c15364e185811e9b17385c6f884cb1a7d361e1bd809c898f44ec5ed44c5a702361c26284c71a6d361e6f784cb1a79360601e80e1158935fe6828d7702f6331a62dce1b1a7e1b9c2648c5a9abf1a7c01e804109b934ce01d92609a630ffc2824cb78886159264ac0d921b931f6a67909096d3110ca0e4b4f8c524de258ec03b1b0d2c462dd85bd24dd2b162df85bd00563252528c22b053643a20f2c5b90b7e433c1b681e4945718bc3994a139bd23764317895c93230e04588497180e202420f8c219061a07c24b7c2a71a220a8a4aec73312871cac04e48b9815a02e4677489b84ae1cec644477d835e32821c0c5ed04ad02762dd85bf013a226c1c0877d1172083463e805b119a3a123bec381113628ac58e8cb7128618bc31c86a103d60c4418482a712e234c40c890b88703226c65b8943013a0e040f5877d158a36621c0cb1d1b1628ac1968943196e203c04e88b91a2218bc44d8639054625741c08db7031e0c2c699495d9456362c58e95ba9173226c04e877d158a369244dc5bf163a) (ReplayFast.packedGroup 6 0xdfc17d4047a77233bc0588da8808b022c02186390d4216e42df80b90326351406b80451ae202c405e8ce91aca29449e7826d12e209441a480d31ad24e243f08a0106b2298a022c0430326351406b80b901160114024804701521a1408280130126424414184291aee049c6b280af19d205246b7838f042a07cc1528d67140203ac3b182850f521efc05f832b075612042a2825481d7010c04580b90326351406b81050d3e1a8407580a9002642440938d65015e33a410a8d6103e60a946b181b1029235bc12880451ace28040f887630f0a1de43b38c53020e0b8c96e8d7483e7010c342839d12ee07ca152c22d1c01085600982831aee09d438741f38086022c34f863700260a0c2948d770b72154c2a08c12824f004c1418d771a8a02440934105820a022a0c9c08b00861a141ce85b90b7616fc0c98d7103e62b14050803f008233a40578d6504da1d944bb8a5712c107ce02181931ae2022c06d821519d202bc0f98d64842b1a14021808b032635c49da8d7701b6341425b869f017218dc0a48d6f1af2148c27084cb0a8230020f9d3b51aee3414aa2817d1ad1064e0458043008a16e42df81f28173022c02180450b7216fc05c81931ae207ce05880bd19d235940508b1d04da37a20c9c08b015202e43fe92a500861a143508693276a35dc0c980db1a0a12dc0be8d6904ea0bfc9c18a9e8327010c2dd8ac50142015401f804112da33a452b80af177a359205cc08b017204160508192817302e40218d45011602a4342839d0c6e1a7c31c86a10c52004c075909105064a946bb852903e6085496e83ff020a25dc5de9340842b1a146ba939d09662c4460684c91add07ce0218013050635dc054909104ea049e0b58d68820b16e463a85111af102e60218d4501ae022c2dc85bf1ae202c405e8ce91aca29449e7826d12e2094495280b901a7010c6b08a511ac60b8c6298779024e35aa05cd38914021f8453340a1805616fc2de8d32811702e405a80d3011607cc9ce8b11042a369c69780b51b5a1324342838f015633bc317869f0d421a4c1528b1d1a96035c08280a11b610a9605a80ab19de010c6b28d0b02c206346a5421583e6022c069821527121d9434986f9273a2c449cd84c515f908569c48d110eca1a4c37c939d16220f1c10a88312736323c152830d0616365a152d2a50b7216ec2758d42842b1a4c37c85b90b76085469e8d4318560ebc15242158d261be41e28214878f4e246888dd6878b1a141ce85b9061a366c6d287a709921bb462843ad8d0a16e450184b52bc634949d785c318a108566e1830d1b3d07ce04580d3017202d405580b7008635c469c8cf51b5229446ce8dbf27120c346df8df90c521a4c1bf8a2b0dee1c6404e86eb24722c8a045c693042a0fd405c80b703e602d46d480ab19ea29446ce8d390b7236fc9c4830d177a381c04586f50dd2264210ac0b9016e07cc05a8da917f202e405a80b71b5202ac67a8a51153a022e05c80b7016a36a40558cf514a2367469c8685073a18dc314844d0b7636fc9c4830d01162b7a0f9c215017202d40558cef029207cc09c83ff01a61a7c2708504842b07cc09c80d3017202ac05486850b7218a42dd86930eca0eb40a48ce719fe4e246788d1119da0c3410a85c9045e33ac2e18b0706fe1bd438c84ea842b1a142dc802f042a23021d7c685073a170c3d38dbb061a34aa1d6c76507fe1a7c34986f509c24c2210ac5c319d507ce05c80b50156010c6748d6502921d945288d6314ae35f469485bb0d26359c9c486f5061a1ba458c40d3817202d405580b700861a141ce86370c5216ec0f980d3042a169c58885a11a5233a46b28d6f1aee35e43b28a51099610bc52b84511729085605b862f1c061ccc04e872b1bb9034e342839d0c6e18a410a844d01a5085634f85a719d207d60a484e081a713d427b86850c5e16e431486931ae236a42d1884d0e661c5c70380d3013907ce34f84db017202d405580430d0a07cc0fa83af078a0eb469485a5098a085469f43c58d0a16ec6ba8cf91b5a16943b28a51098a382c974842f17290ebe342839d0c5e18dc3148451090215742d285571aca1ccc3b2809d22f232ba1d6c57d016a02ac021804500921a142dc85bb075a33a46b28d6f0eca29441c784c914ae0f245ca8c4d0f8e0ea43fd84f0875b1a1431785a5098a1ccc04e82150697385c3958de083eb07cc05c80b5015602dc0218d711a7237ac67a8da91bf2294426481f4842b10bc2598b8083eb367431b869f0c721a840c693bf1bba42e46aa852b06222b3c0a38af883e702e405b8043162206ac6b840c18b4e0302069cbb30ef903069ce8b1081733384317895d19a5028639991d717b60272038c1391a61010e0248685016602b405c804319ae32f43b28a5119c6332c0a48cd5071e17640388cc10142330c06b80c1079211c49d040c1829233542658ce081431a140a48cd5071e2c7465f8ce109960ebc41d40718166010c05c8cd70eca338c0568cbd14a2332c0a48cd50bb2028401d80c100e1028634285b90b7600bc050895e80e3010c05980b9015a32f45288ccb19ae1d94671814919aa176431c86a10b76330c0388cd106922d9c1988cd28143170c664407180e200b464a8043016602e40568cbd14a2332c66b876519c6052466a85d90d0a1dcc66485c30c5e18e435085b90b76)) (q (ReplayFast.packedGroup 6 0x14dc1a6836711ca03d41e493a31c56252c2e2c1690ab63b8a29bd321116a0d6c493802d005e417a093c3c5077614dc49081270752064c2e28891118e17cc91b836f11ca0de41aa80311fe517ce83788b48b8b064c49083a90a6e00b401780310b8a21ec425887f246e0d9c43c83251de63eac1768fdc8b8b14dc46189211096171491b88de8b8b24841d488b1005e00c419285c4824f0eec490853703e6259446083ab246e049c456888d064a00b4015808d01ea38ba2e2c1cb1f55170e46f8127111d14de490805b00b2015c02e80bf0b8617cc29b89450aa20f14365805b00b2015c02e80bf03e61bfc41588030fd21714456954b01ea236ca5a9105125d171602d805900ae017405f882b10061fa440291490d5a0ea432386e10b8a3c542f580f5260a22ba29bc1f312ca22d44a586b70752126c415853710061fa495d45c38dda15442e146ed83e615642f9860f12ca22d483782ef1121183e1d983c48b87170c2f9c36f0291170e0f98193005600c42e1887912e622b22e1c02d0062170c1d492f68b8700b4015888d011a03d471c43bb93160eec1e245818aea463a01ac0350e9114a612482072865144615d833a89e30dbc17c44eb8b6244d226ec1cb1cc913267698e5d02c23d3a25ac36503e911c6325879688cf3dbc1768f78889f4ddc28b442f9daa546c7a844278aa6542a1e4c35b028e4e8a1e3c6bf24310f1633a8984875f38c4767815b1d790eb61e190c287570a94425836b91b607cc47342a5918207cc464412786d6049a13fc02f0062190c2ea927484f709ec0d584f70b5509ee05f9395211a50cc31f8581092a353205fc0bf020e248403540bf820e01ac004867527be4f8413d8115017e0a9417d83d9218209fc48a895b0ad2253a13fc27f127a15c448342a5822a44140d58197054a055a1c7c6b723450cae1ec84e0854b045400490c105f60f6205fc27b220a4f7c9f080a520fa0a9405f8156854b09ec052907d054a44149ef93e1014a19dc24a936502ad0a9613d810700d6441408a93df27c20a940529487220241f41958609071e0c741c8c6970de90e3e286955f02ad0cae01780310ca60caa152c10700d609ec08a800905f60f6415242fb840e0c82152c11509c21a8c86b427f8ad615dc484427b820e01ac13d827f1266002433a82a5120623d42ba857911e223acae180a507b64c1410385eb0c1e50cc14f914b046a08fc12482a9114a220c17d88d0854b041c035827f126619d4152810700d6002420b9487047a141498282070c1e0c6c1a4c6970ded0bee94f834f0f1509fe13d810700d619d40f9827f127623bc49c86532a721afc1c7427f820e01ac0f9827b001209fc2b7857905f619c4a1f93ff014a1034a4e81af11fd0bee004802f00620bec35f85d50c56194c11e88ea85f700bc018860d0692174432988ea84ff07cc004802f006219d448186532a72174435f860d0d7e50fca43844e84f7041c03580090cea4f7c9f0827f03e609ec17d8421047a4ffc4c281af12f90bee17d8932871f1cdc49b42fb8cea261400380090af2061a13dc67504f60bec4a7892b0af2241a17dc2fb0aea15cc48a42fb85f624ea13dc1f30cea0e3c49d827b12710e3e33a898503e615d44a6827b84f60d26004802f006208f4315832baa72174435f860c84ff041c0358675130a09fc499857512890bee2bb890484ff041c035827f00120f6cae189330cea041c03582a5930a15e4486427f8852002433a93050ce240ac103943f08ce0294a198d4d053e08d43168249261a5084a8c831b035604f434b82bb0d460e1437b834d09c61684291955722e60a9413f894f299223a2152c92b2992235213fc5750daa126449f894d0d6e153ca78427ba7fe06ba10ac11d059e2e620fac2af295d07ce361943a83e30b3c4f541b189ee4a1a0c9c371024d052608e82cf2ab1049e11f86592775041e01f803d06410416061956281a7031406940ff845a0fdc97e40fb87e20e42075c14b05be333a069c3f308c6123a060d2dd023a4f7205fd057022a557c05290bc815f1b6cad040498aca575c2b040478c521a4c0574045808a18bc6a08733013a1cac69a40458c6e1a7c3148693008a011c02480c1275a16942d38523098a36dc349869f0dee13749cd8c0b1bea316a057c717011d022e31486930e2e02f2024c08b009202a4050c7fd279e0672024c045015e04e402383ff01424a9434f808f0a1a141423681f5009102be05092a5008e011404586a10b7216fc349939d162202bc0478e0b1be236cc05f826d0eca0bec37c8e1b27560eb460340bf808a4a94050808f015e011c04580a9009218a431c827b00561a8434980bf05fa09fa05fd3e7026a4edca0b8e01176a11fc05f40af808e4e7458880a10d0a4a94022808b04e202e405e8daf1c1637c40578db319f64f9c21480d3096a348409a836d230d034e3428c0318021f042b48e16817b109c3ad8c1081731a7c31b852281434a940238cb7011501266d780af19f5011e02486a10d2616fc04585b9008e09b417f8045005616ec1bf8dc91a1e11b43028d4f19fe02c4703404780920114045802b1b92011a024c08b008a012406d80a90026424495286290c6e1a141ce8093089216e42dd86930142168c37b860501fd028634f86a10d26475c2b04049826a1a842dc85bf0d26028407d804704da) (q (ReplayFast.packedGroup 6 0xe8c03681af0dbe20e410585d70bea20a43dd804d01e60bd40e282c30e85022600288c303e222c404482a5035d022602c8853210e000c44b80051186017446f93fd111e12c44b181af0006001c017803100b620e410586bf0bf2174a02ec37b2525016600288c30d6606bc8a588b100b2153c32592430e22223c1a993fd11bd01660d780051186452c45882a511f216c43228059257e223a02cc003112e19a437f802b00624ff432d88df04760dec949835324761ed42968819080a1142002c1af0006225c334837d000a1b5c016802f00b2214c81890870e5a012c162929318d6477c458405980b20d343598553257e1c444478645078e258a02cc02d005e154c95f888f078e258c32291d505f222c202bc02d005e04741b1906c800b25140028057057a22c202bc005116214e424d87370dae1acc37f80572486095c44783c712c616c432291f480af0c1436b86ff10b2498c92085770aea000c003890d126655544b440058d66001402b864d00b2018437685391295016602e836300b1017608e802d005e41b402cc73711c9015e08e802d005e095c030805720da237a02bc36d06c621fa002c6d7060a1acc001802d005e462415d82d105f20d341b68553000a21d443f888722b608ec24d86132b150016359864d0dda237a001c3c51242000c35980ef000a223c044802b005e08fc32d81ce800b12d40028127078a22c402b86d50dae1b4c02c893d117e24ac128894080b30f1400189210a72490c42987ff2a9a0f1436986d5011212d44aa893312d249944864057800622c41ae80890852001449083c50dfe016402b805b00ba251421b849b0a7216c437081cb24862164429879b09d61ffc38782bf1186237c05f954125a502262e18921000609ec27888f90b8a0d343ad81f51056200c1e280890dae126c37f83bb10f217ce15e84ea8b872484001827b09e223e41b085c48113022446184f104f6000c49085c311f2171629c86b30c9646c441545c380060d340fa93f9225a237a278c005128909ee02d805900ae017400280030e1a049c1e289450aee15d448689330ac609ea25ac0030e720f12128c4f72baa1bda002c251000a09fc49044b18752153c370427f81ea22c2128c92100061acc1e280ef805a00bc08e923705f20db4044888f11be09fc2a986ec8113049c8a588c2800b0224077800500060d5c1968921024e09448a585530006193449086b3078a1bb4461425184a2000c3868375096217cc21b40ef80062484015802f111e08fc0fa836d039e190c32d84b512660eec47c88b10aa6126407744b5805e000c386802b047e073c32d862b055e049c25285230a561594975819126e10226044888f03ea0d9446f43bb824e171435f8962811300141dd81cb011210da258c02d005602347184437824e0a964b188f90d7e1c7a044c003005a00ac044808d1c75064e36b860e800b00b401783c51dba1cac772400392fa1de4001832d0b86248491b84b506ce049c35e87190cae0014458906f12410016016802f114a4184441400392420f1437f800506d6239c2d886b7032613c443f88a10396000c45d86d7057a0d6c07a906f05ea23443cc83ab0ebe126c46b4005800a25f2004c1150641001621b8193000a000c43d4005886e13c44908003054a227435b80f520de0f2445e83ab117d000e09386bd03e6016400280030012016c02e92870dea182481594d305f61a8c26b943f0a0a54648cc8156886f0f141bc87450ece223c49087790d6e16c43ad83c50dae00b401782390eea22dc1a781cb086e1d242588eda8eeb1d6c4908127005e00c435e87190cae22c447c834f03960ea47d947678ece1dd43bcc97d03e6258a3bac34d078a04843d982c50dae248437f85b10d6e210424d897d124213c44a283ab116241bc47c4767878a0de43a2888e8ec7126c1d0475b805a00bc17c4749912622dc0909579208d1d164908127005a00ac0178031047e064c0fa82af078e259c1b6827d116e03d432d88ff07523c2238fc02f0062194c2ea470f8d761bfc36b82bd0ebe12c417a43c7805e00c41e346ed86f20d5c65a46e1a486451c823460f847210da278c02d005e13c22e2c02f0062258c2ea8655111d0eee46f92371161052623a8e4c824f049c0d783c4824f05241dd812703262242093c3bb0292049c0c988851106171443c836f0e1d17160c988850cae0f1436586ff0b8a09241b3910c8b8b0eac443954b10fd05260a4897c8a6f1b5c21b43ab8cae00ac01885c4829307cc09383c50dfe00ac0188537123a259447a86cb0cae052445683ab06ce236caa5893f0b8b106c2ad84508757049c29b81f311ea418c0f9860f12c905261b7923702920eaa29bc5370b8a1b84376860f20c62294387d2370292230c42588de8ddb23b499088a68dc31714016802f0bc203d449045c58b8a0dbc2f9c1cb116117161b788b106ce14dc46f834d0d5619241e28061057e171447688bd01ea1c7cab285eb260a23da2e2c367069a1aac1e2802b000a000c01780310cae17cc2e286ed08a21b8420d817b02ca055c72046ed8aba0eca370c02b000a000c017803108a2399c20d816102ae3d622e2c02d005600bc1e493a31c56171448b45f38d560f1436586ff005a00ac01780f52a964e8c71581691dc6156c4a24537805a00ac017892711fa1adc99088b50396) (ReplayFast.packedGroup 6 0xfbc24d852d0f6e143c33d88a30d021d541d086870dae0c545a68ad52056081c94384d706410c561a6833504720dc418a48a38afa158233dc57d0a1e1584435889f0ad61cec12b83ef093614b4340953710061fa40a3867a8d03051c59d43ef8afa143c2b083b30ad6126c2968fd10ed61f94340836707dd227e2be850f21ed0fbe444886b0ece2d9c296873b07de095c33dca250cd20dbc3968a6f0cf603d425e84e3250d0fbe12b834d0a5a0dbc1b88a6f039e4a7407a83ee91131ce45b543b38a1e15f42b0857d20e60eca440ca2516762b548808b4c85df0bbc57d47678cc24722340c56b0a5a3f443f2849b10d61edc43e834d1102187419e868105760afc39c873b093614b43b3825711122b1a3b3c73b093615ac82d83b304ae195c4448abb0ece29fa444d24b29ea46b2440c52d093615ac43587b710fa0d342be850f0e5a1a1c19e82390ac2416c2b583b30cb2195c4fd8767138921f622783390d0e4a8a1dec7e50d7603d499384bc81f703ec9e683bd09b121de1b39062902f53a4a5847d98a72103c07994b10c2e50aa377c7310ad61bbc656479f813e069c0cd46ef8dde15ac3c7c56917f91bbe2b5856707aa317a32ed15d2106028c4484423946222421eac66f2a0a19741ea8115040a108c42684e08d571aac40b86ee804b069c0d1806a8047008c0138029004a3b8c71584471dbd1db61dd86bb118d0c6602c802700521db4467889f10fa1aec45a83188edb01640138029004a1e3c35d82bf116a0bd43cf87ed03e61f543b68023005200940c487d91112232444047d9804a008c3b68189004e00a418c859d11e51e3e011802700520094451887711520c6411c87e9209607cc3c7876f0fb20624464c59b0865231e24c94ee918721643df48b5804e009445a41a9834a06a403548c18cc20f0c2bc8c36917f1bdc34b86fb03560e248ae80810b5d22f627186fa91771ad42c047c786fa1f1a45cc1eb063522de17a904904b922d63f4879b29fe1a3417a400380062332458c00312e922be00191d2915b000c8ee45c980061722453c0032699074e00181d2821f000c087430f80060c3a067c003019d2296001955c9143000c90f489d800655b244bc00327b1224e001953a9123000ca6f488f80064222193c003064d22360019462910f000ca7b488580064da2441c00326a121fe001908090f7000c89548798006502243ac003281921ce00193d48103000c040486380064dfa42bc0032709215600192e2909b000c8c0483b80064692418c003230520b600190e09053000c5d047fb8006450a3f1c00321dd1f8600190de8f9f000c42b47cd800642523e5c0031c8d007e001801e80d7000c03547c98cd21dda3e3c1ef0f511f1650e837d06f62b5a3dfc6b121491eee38386a48f533e8c86987548f4f16c435c82bd107d1e5e0d291668f1712ac25283de8f0b000c1ff91188a2710a428947838dfa51da2e9c11d0ba51e06380914e8ddb1934376405d8472017205fc2bf017d1dfe0d78c2c8ef315cc8ca435386a648ea28ec6d50a391b062be86c084ab09543f147778daa50a23bac7011f211d9e29792ac8eb71acc7a347498c923a1a1ddc54707751a6e34d80c08e8b1c2c90947278c9a366238fc5bf10c51c3e3348b348d8f105c36346c98d6e3c52354c37723790bc635d82f089770d3c25d46478c8e4cc2082c29b020919fe25393bc8c4b04749064301823a0c0217ec11d05f9183e08e86c883f70ac40fd829e8beb1944a6e45d3859e51aa2e2c6fd23e9170e38092628a9f14fc95c44f1a05e48a2277c6fd0e4d0bc615f82f089831aec87c44bb8d724e8a25ac6af265512c629d94da886f154c8f543c98006100c11991308607047418143c7845e0e0a1e2cacb0b5228242f08ca487771aec96843b38e761c6435e82568757150c1d49018874f3cfc22b8f4085ff047417f43a38c9e051c11c8eec86d70c84941831c86bb029433b91ca85df000c33b83d50bd2501c211820321de460408984e0854b1aa435a885484ff4d3c9f340c1826e030213dc28b05123f32128cead1d560a1c757423f8aaa152c64b402f857a0c940174017802e006c0ab41f580061a8c0d993bd003d07ce260867f097507c6001806b04661bd20e8c00301021bd20e7c67127fe52049b19162824f0c2c9e040f38d6614e48d8946e81df4b34a428386817f1ad41a9959680b7105c02d40898942146a02bd323039632a2018c6bd251100be35c9276805b03d42a384ef1e2d000e3988003130900163808624800700144be80030dfe223c32c837316820dc402c82ef277622c436582430766248446f85592a962512001c1f312c62484001802d005e1adc47c9321075622c413f89450bc20f241b388de805714ecaa64003800608dc0f9805706f6258c1aa808d005600c402e88b106de0744490405d86aa072c94d932280af0234002805700ba22c4015802f039641bc732836711a501760f9802d005624741b588ad01ea0d9c02e406d81ea01761ad8e3080af015c46f40038006225a02dc65b0899016635e92a6809b03d4a5a4005800a2482010c5552b15001e35985771e8d001602c8853210e21643cd885b0f1a452400188970cd2001446188730d661bfc010800700b607c4458805d11be4ff4447864d046e0d7404485b103964a7c8239177103209743bb8225074e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ee2360c6f70baa138c1ce81f28af72dec2bd802f166115ee3aa86670ae21cb447d8b31172e1b5c3ae8ae0898f01644e2449fa5c22372129cbcd04a512760a387228037006c00e82e0882b4f7c9f0815684a7131c3608c6c838b08e43278004810f198436985b30e060afc99186bb01ea1ed43d987b7222e209c3cd88410ede21b4a3682f5038a127424f84990ece15ec2c7857125ae0624043841504a515ee33085b30e1a319c3a0919d10de2e9440588ab0af51c7656d82bd14e51bbe2f587488da3051c3c0914c8bdb360c2f646cd86420bec1168608874b1aec1d246ab9f623f6c1758efa8ccb0dbc1c24647a5923bea2f6d307214612d22d4c2d303c5153e11d837b0671109621288ac896b0b3c17f442b86b626ea017d0c928b200bc5644413ab4e078a16fc2df02960d121e2c6652a9d00be1b3905b005d0b9676881731c6509360bc8e54805f093401780590f96432417289f306ce306435e919320de2e8a179c8a907050b96179824d219200bc02c89e303960d9c35e9193171e0b8c9ad807505c90bce1b3802f0d7a1c64316871b2326016417187cb2192157c9ad834703ce04f42a78a06849b4324651402fa86e1f2c8648c8111aa432412682bd005e329419286d121920d9c1ad8c251b6a104a172c1e71cc900be46a81cb0d7216c412682bd0e020b8c86488db093600bc19284b50f321704179402f91aa236c8648701049a126c017842b0936072c35c85b1057a1c0417190c90b520d6c17a87490f3217ac3ff875f2a6e1b7436d8bff18be4a84658402fa19221dca3985b1096a1e641ad802e849b432412684a109362bdc8828c0e849b236c46a864721920d9c1e28b15049a21dc8378ae4849b2c540e58b250d761c0429682e3013a1c1458595e305ca2c6c2f68ae50cae0d6c1d28aef082e426c3a2824d2aaa079c2818fb68bdb0ea48d09270878b23541b390c90c8e4b0499f824d05c6079c09e854f0e3a10ac35d87010a5a2d2c1e295e305ca1bbc28b88030fd2170425e42e58c92072c2d886bb0d9a17b4a6586ab102a20743af87ed05c91c761718ca52bc62d2c1ad80f51e024414281454f85c643241b38877169641845d8835b01ea02342a7464791aa432465188df11a604f40e5836721921c7461786570c8e2ee246fc7cb21923202469c36720cd1f2e1b387cb11a60b8c86491910e361c745a086970c5a53ec78d8c2f140e233c5dc47cb8f96236e8648c2e8f971f2c864919b1945235e78d8f048f97156c8648bb911a603d42ad855906ce235c32c80590f961a5c95947cb875214b43e581c324e220743f681f32bc6095a46bc8d320de23568648a0691a707348648ac891a3156499448cf811a03d42a88e388bbf449426585de919b019c90e48c984620bfa05fc377017d080611e863f0fc60804a19489f857e13aa123c207048d2206330925c87fb09049fd439587fa0e541dc487d8bd217c41698208906314d4a1741c7838e414a3fdc5b90d7e1a923aec2d70d7a20c499f4723821e15ac8f346c58d7a40fa343c3630d89187609e88368c331954a0c45e9859e17c21f7c31109a5092e2109057276a251a123c66f0bd20f4405282a70496091c448801f02224ac21eac37b258d0ece205853f0a290bbe1c1822f0be1075e36b810f0ea215ac37f852f0936145430d861f0e5a4354432410f8ad615f439086ff0f6e21ac3b3873b0e724c7412b810f0e5a2aac30e86190cbe19a4a8281d714b22fec1778b6b246e14a45638b1f057a47a465086b90fa2126c61642ef85de0d3419a833d163d0cd698283850bfe17f4aea87fb07050bbe19a90c70576534c58f41d787661cec12b86bd0e36555c32c91d1103a4ca41b388c90ad60ecc39d82570d7a1c6c29a887c821f15ac435873b0e72095c2be87670e424c741d987b7103a1a1c36b86d5021e0bbc58f83d518b9043e087856b10d61c8c36b86870d061cec39c82570afa1d9c390931d07661edc37f81d707de29645fd83e5081e54dc40291e919420da450293fd16d6051c83a43ef87661cec12b86870f6e2074177c6bd23a2555c38d865905de19ec17186f506ce17ac45a42ef869a051c19b41d7963e2bac50d9557081e2d0432189a7046e1d72087c56b10d61c8c36a86d70e761ce412b857d0ece1c8498e83b30f6e2074177810f163e2bac35e91d1081e2d04994871b161e269c1b390e71191043e3db856b10d60ecc39c857d0ece1c8498e873b04ae1b5c36a82ef0ce2541440e9305040e40ac9ff85fd03ae0f4c087831b049622420ebd3050bd631740eb8c4f13ce4ca494f8aa485df19c4a82828508aa0bbc2949101110231745a083ef13cd0cf6162814706790fbe0a383d687670fbc3e186bd0766227c46686571bce2d0a466c57d0a1e157a464d1551169231e5528a0d0daa4b1a45aca6f136a4a7c5b048a98d7a455c37b83c90709227e3e1857d07de143c44f805929660c4a44fc56b0a5a1a0243ec34d0d03051c43587b7066e1a3443e43ef87660f9639c8c2c87670ecc18ac86b0afa143c18a83ef0ac215ac39d82570afa1d9c390931d0b76143c38287130e2a19ec171836706e2157c06e89b5213603d43408247039e079c1f28b608d031d9c390931d144a19a439686d70daa2b541ea8b4c8cf70d9c1b78a6e87df051c1f7431590d6227c2b5873b04ae15f43b38721263a) (ReplayFast.packedGroup 6 0x3ec2528b9900361c7c9ac951e81f706c42af40dd89ee1bda00dc01b03c20ed41a7406d80620dbc47e403180b207a4018899d00da00c402c89dc80db03ec02c905b006227ec35c86bd0e360bcc2ac88f10a5a0ea407a80dd02aa01b434684bf09621faa0aac6bd0e360bcc2ac803111e2016482d89fb0dfe1c0c017815480db037407a86bd0e360bcc2ac803111e2016482d89fb07521ae42d8852d00da279c36a888a80db037407a86bd0e360bcc2ac803111e2016482d89fb075203ec0f487190c52464c382802f02aa0d440364155936226ec8f190431359037607a86bd0e360bcc2ac803111e2016482d89fb075207a438c862b0c52464c382905d01ba3bf41a890f3136903ee02c80310d7a1c6c179855913e901b682e80dd1df900c603682f30312055401886bd0e3615648c981d700ba23fa018c6bd03d2464c53f815503121af438d82f30ab207a403687190c8618ac313905b23260164537849f15360c4c04683a9092200c439483350ade15c45528a8d207603ec1258e7a866b178435b8239116616c43108647151a1d9c98e8335038e299455284990a6d191e11c85b10e42188454685e10ece231c0e3931c8bc321a4258d14922aa409224fcab520de30720aac6bd05e607a403687190c5a464c02c8f1b065a012c0aa80950c8d06260f4905b15761af438c81890c5a07a478d806d20b6016446f947f1845062635e871b03d201b4296905b2326016455d8b6111be2eb461182392646023407a87b50f6e1e343b78f5f22520622179c2f320b631c446d84b105e6127c47d81e900da1af482d919300b201745a8930f03ce178496e86f691b70bcc02c89ec91171264a778a1285e723ec35e87190c5a0d1c179849f0962222c46d88ffa0de2d0a46dc2f31116416c5b0488b80da12c499187b70ea2127c82d805d29a2308a179c6bd0e3614b403684b1093e102c47f890305e61a060a3835128ae1a02179c56b11b6016444582f2920701644da48ff80b21af438c862711fe1ccc4dd48ff8062127c02c905b13f6278c1d481e900da1af48c9905d21c63fca258c4b103d223f602c899c896307a455688fb0d7a1c643168347093e07a40368059153629bc11c831329d5127e0f486bd232629fc38286bd20b61c6431481e911fa037402c88ff093e23ec036862d0e3614b48c98903137e126c1a389ab06a212c41de490386b61784a3f8b868bc30d6c0e585e11eae4d5c0ac92cd1ee123fe99686fa893f23f447d81e900da1af438c862d20b6464c02c8a79173a270c24f8b2d17064c3c78d895291fb23ec35e9193173e07a435e919300b223f447f890309ee4b744828147135629ac5948b2b06b603d42ba8f04920b1af438c862d068d240e0f4806d0d7a464c0eb8a7e91ff00bc35e87190c4e464c3998147166d23f60f486bd0e32189c82d919300b223f4017873315022ec44e48b37185e03d425d48fd83d201b435e871b0a5a464c47e81d714f61c8c24d8a7691fb07a435e871b232601642d184f70a02461c53f88fd0aea3d4c7b3816f1d8923f64e08b8106b603d475e48fb8d7a1c6c8c9855f0d7a1c6c94393e323260164a2a806d0b460b920ddc1bb03cd23e607386a523e6055a47bc9ed18e223745a848f5a0621cb2479c2392b2523c60f4806d0d7a464c02c81d7132923be0bc81731dad23b60c6838691d7121c242806a91af18ac313803b008211ca454c6b70d762af2323d0ed1e190b961728e591f0205e476842e58c8e05bc172481b8b3e167480e41e98d7a1c64314905b00b21c143a9881b03d20bf240dc2d3219e455a3a9c2f903d30304925406d8d7a1c64314870503d201b417c80c10ded03be3a9882080db1af438c86270e6622a4564805920b61af438c86270e66464c4548c2f103603bc46b89fb1762023403648d780b21af438c86270e66464c4548c2f103607a446b9061098d235e503906f185d22a635e87190c5a1c6c8c995af0abe545c1c188a911ae23a6537837914c9235e35e87190c5a1c6c8c995af0abe545c1c188a903d20164077905b23820de446b8b6091cf3a04782816d1f1122a602c86bd0dea22a41798233009e0ae2472c9a306f226ba46fc9fb06b62aea46dc6bd0e364a1c2d1838491af26d453784dd1661235606a8d9291a7018c03482b8915b4d5424a43c7a6aa467a0f4d05b00b222b41e381e8915b416c02c8383070a08bc0f180190376426417e41c586aa0712455c02f16d922a682d86bd0dea471c179803d0d99202e4058b5d16160ddc526480b9016288c1be8ad290170dec1bc8a168f971f2c800858f1f051f2e2c5859f1f111d7684281c08af70d9c59842a1a6c607a415882a083af01640eb8865209a15ec99189c48af701644e281d716620d9c82d8bad20621af436041d783ae15ec8218bb88eaf159c250844e8d8b3c8495581f2869f06ec2ea41d7898e075c1a78ba68d8319243ab434fa6461ecc3cd87e917120d3c15f86bd0a8e03d479081c303962eb432886c083af131c17186bd03ae2cc41b387190c5a012c5c4835b01ea235a0ebcb3106ce1b145cf8b310d7a1c64316933f15c2075c5c446c5898e0b8c02c8b2f06ce416c5d281cb0d8a0b740f3835b1f6115ee2bd8ba68e1b051c7a2457b8af62dea2fad3eb0be915ee263857b0d7a1c3439085710ece060437a91ef0bd623745d6470d8e62)) (q (ReplayFast.packedGroup 6 0x1aec07a86ff00b226d41a68b670b6608d415d831916c24dec837850523562cc218cc6bd0dea17ac94384e323a214b425e87eb104e22e442442358d761d243af8b610fca474429684bc80af006c018836f06ce0d3402c86bd245e015c4558b430cf62d344da86ff0dae03d435d8499046a2d9c2d9875f0f321f9479081c303962d8432891d10baa14b4a634235a3d2455c3778b6080af00c41b3836f245e006c1a680590e06015c54d8ac9133a2a941bc82390242126440387b3222e2ab44368235157e47a494e8abb0b6214da11ac49924821d9c35b856f1246156455a405780620d9c1b7922f00360d3402c86bd0632015c4f38c5f062a03d41bc86d70f66445c3f4879b10da3c840e181cb189e19448e891e90baa14b462a839d0b661d9c0f987810b0e30ec2ac8c4680af0164018834d00360d9c1b7922f0632015c50385c1047208d465691e922ae1bbc65142358dba126435d87030b6649043af86d10f661f94640833b077604f464985590a4d015e36e805900620d3400d836706de48bc18c84990d760de4a94882310ca1d5402b832f0b661d9c29b8575046a08e411d89ed13a22634210913c865f0de424c89fd263a201c11c8c770a6e15642d891d11931015e36e86bb09320de430987030d7a47a48ab85eb00ae27ec40385b111ee1d7c8ce8815204a271202bc37909321af40908057210e201c1de8c710aa246745d643198d7a30244ee8c2f047204841bc87b5222e421c8c5882710da2f1418c8c2723d21b04611431986f2302436e85d70cc21d9c2b785df0aea30740f78c15233228d421084ab2b1d0c564f3812118bd0bee0a3833b223620da179cebf1e9a05b4724424b8aea20aa0f4c7ed0775071e07a81cb1dc506c60af81591e3904ee15f82c514d103ee0b0815b1da103760d1813a810f030c035406d80da3a6c71d81651c9d01b60368f6d02f63b12036c16102d23c7200dc6bd01ba1cc400d8c2f0036307435e86f709fa455c2f591c7010e01b4214801b00620dbc1b3834d00b2277454d8925011a152c07d883b07124b340d3806b0c0608c461181cb11ba1cac73440fb95360afc4ee8429036228d41bd805d184619441a7406d803601b45c486bd038e03ec94386f5022a13ec27e86cd05f60c84301803f049503ee0e380fb010e0afc32b95570a5a1af48ce801b00620d9c1a68059182a051c0f48bc50aee1c3420788090d02445c90588e483d3501420b9395014a19dc6a694070082455c85f8081188506c660a8a35183651140d841c781f6006c04382bf0cae555c29686bd233a5014018834d182a051c51a8c1b03630dec387844e81f7006c07d9043185d03eea02801b01f61cc461040fb810e0afc35e919d003600c41a680590e62278c60c8bc90472051ca159374810f006c0188367168501b600d803106de2a6a00dc0fb010e00c41b78a7f010e06c407d806d00620dbc02c86bd0c9e150c00d905d038e1adc1d481e9011a0bcc21992bd155a414ca2a858b1d250bce3ea881122aa53ca0f4c57d091a0ea434287050cf62a340468703047211dc1978e8f0756197c04a871527a1071e043803106de2aea043c01b05e606c407d806d00620d3435e854702aa021c5cf906f18e1021e018834d01f60bcc15f806d0d7a006c07a8087175a45543a440878d7a00c41a682f3036203ec2a3806d0036055411c857d06de0d9c18c870300b21b7c837873119460c540e381e9263a47041bc8086862b193c2be848d17da15c423b907b0cce101c339401b836215f407d803106de0d9c02c86bd0e0a16e432891d10b9a47a42af84a51732006c94386f50e3e13f430181e10022092a179c2f300da00c41b3831501f615ec0184315a0de2d82179c1b10afa03ec018836f06ce016435e85b90ca247442e691e90abe2e6400d92870dea13f447182f2836303ec018836f06ce016435e8335036229b44ab88d90b7219448e885cd23d20c542af43358d7a037419a434f894a1af438285cd0ff6006c2fa90c0866b03ec036803106de0d9c1a680590d7a2ad44ac8ba720de154464481550b7219442e691e918d20c565cc801b250e1bd427e82f38c06092a07dc03106de0d9c1a686bd280a467432b95570a5a03ec6348ab502aa2d620f4c6bd250e1bd408a84fb09fa0c843cf8189807e08b403540fb81f61af4018836f0cae555c296919d00da0d9c1a68aad14de126c11c81470e622b242b587230a2e23a440490d7222e144207dc6572aae03ec0c481e90d7a46744a482bf01ea195caab852d00da00c41a69157238e1bdc2f584e309fa1d2463885f90c06092c580958d0f661fa43cd86c4849701ac0d38115071220ec1b541e980620d9c35e919d16a10626018834d0a5a03d42b586bd02aa126c37f86bb06ce1bdc27184bd0fca1fb43ff83150a2a187c0c487250ebd062615d82bd21ae2b5207dc0fb0e6222aa07dc6572aae14b435e919d00620d340aa8731190101b603686bd00b200c41b380fb13f61bd42f589b5069a07a43f59149204a06220f4c06d01ea1af402c803106ce03ec4fd928709c626d41a681e90313131c8ce86572aae14b40c441e98aa20ea40f940fb80620d9c02c80fb1369075e9128f2081f71af407d919d23a214b4018806d00b20d340c4c9ed02ab0afc24d8147272e0ef207dd1d10ca217342dc803106de0d9c02c86bd0e0a) (ReplayFast.packedGroup 6 0x9a632d82690c8119ee359878282bf2114128815f02ea389a339d3b3105a521232bc82d06e910be1389484875f0ffc24a41f1818607c2146d1e9211d09461d7842e82ff05fc128828d1fad05de0b8817702be3af20dec2d9037a0c6a323d0cd042115ee2bd8f1f02da3a722f0d46706e916de2f085b68bab1754763816d1ca118f63148637089118ee314863708a116a617e85a905f118c631c896e851b0a347e0416382c63d42097c87505f9036606c812e8c434d6c00f46138d4209ba227c069089d1836031805f0a1117d6201860d089f019428442238266131a110c27322a5087e10f82231f4e08847ea43af908a3b0c0ad8e3882cf113c1d781672a7a3ada2f3ce4502da3aea2f0d48f1d0605b478345d786a20d7c56c45d582b2056c71e427b8466021a0bfc27b04a105ce0b985d50bae38a40bf8ed482e717840b9816f02ee38e22f0d4a702e205d471845d782fa528472f45d59cae528476745b79f163b640bc8e628b2b3b6473181611ea909de1fa83dc84cf099c13b457b82e205d471e446782f6398a176c5b10b663272175cf331fb60c447e241bf837e0842173c4671d923b341738ece85d30ba41768eff05d63ed2174c2ed05d20b9c77042ed9f5a3bd41768fde843f088c10f454386160c447e3451d86160c447b945118c5a179a112c3091e45088e112821d044608247d7421f8412087a0ddc1bb03ce16fc352420984264dbc104421f843e089c7d444f1807e08ac035446788ce0ba41758f708177163c40d40b790f24502055c4cf1075021e01d8086815302a4055803b00d502ce11782f8815b1f8c84540ab815a02ac05b80b11c3d02ae72d80ab1d5102b605980bb015a3892267c6712a090fc602083f100d5131e070811684330a1c1458e9e842f195435f90688137086404d87090e0a15f42b08216897f04e49f442178b2a085a258c70b0e0a222204dc09b0d3a18ec31884b108de063c18e44b19c0a15f45f5809b0d3a435a04dce050e121c1c04d818f1bbe34ec26384bf0ad215c42588b04898f026c0c68d57031e34ec6ef8e050e121c1c31d8d4d098e133c25881471609133e70284c71a761c1c38584b115b5131e384870b0ad6131c568837d1441131e1bc837b1429026e70287090c7618c4385846f098e062c6ab8ddf0136133c2b58ae906f22ce2267c7090e0e1c2c5f28147167d026e2638ddf0316355c702857d0c7618c42378beb19ee1c24383863d0e1611642b485711bda2d5458284d706620ddc6fd809b14920dfc15144c79c0a18ec318846f19ee1c24383863d0e161c1425f85690ae22d5464383591b9a0dfc6d582a31bbe0a2c52444bf9c0a15f43848705097e1ce48af44bf8e0e2bbc69d8ddf09630c2c6e042198962167c10c44b19c0a163c6b943298c5218dc22642198b1635ea10bc58b1c3108261048219044a085c7e4421984123efc10d8fd48413086411382231f85049e14d822b0411046e08d830b024e1eb4194440d881a307224fc04b0369113e1d78173108510ce1b895a4880f40aca1f90b3003a51720b3c16302ce38a21d7d151075d037608680dc876b055c7ce801e87571f841cd801e874712848dd94e0871f13dc2d7400380061d121a7c6bb25750cd629c9523217646ba197c0d10802123a18cc1390a090bde032927e846b0afc07a8c4b1e41006e398801a83d313fc018405991d616b202bc1470a3900c6280802790761eba00dc01b00620dbc1a680590d7a015c11a802715e6302454d89dd185e4a1c37a82bf0472100c2f58319184647448f486030a5a309c17d8c15233a15645c484f1183a141417b813303d22f1218cc239057e19240e586c10e924a7c843881f06761e440b0825c804f08d402b801b00620dbc1a680590d7a009c5328ac9133a2a9494386f50472126427184030bd60c641978a7f280a467455a8505155a151c17d82bb22b90cbe2a8838e86331af437a85eb250e138c018836f00362a9424c8059133a08e4381834d0e0a2aec491832f0b7247a455f85b30cc223045468319155a0e8c17d8a7f057642c4a558ffe863347a435e86f50c064a1c201801b233a15642788505026607a6a7c836a804f08d4381801b00b21af415f86bb06320cbc0138a0713ce27ec36a849923d20ef4a4989fc804f1af418c832f0d7608d415f870300ae006c018834d0472009c5908afb161e1b5424c82fb23a247a45808b170ab216cc584810383d21f42013c23504721af418c832f01ea1aec15f8057003600c41b7834d00b24a1c37a84e325ba100c0aa81030932009c1de84bd1946320484387eb23a247a4301919d0ab20cec3eb8bb91926141409e907b027204cc1b5945f17f9040e2018c4f187647448ce8559172e13c4282902f188e023409c80971c6a167c7144027847203d435d82bf0e06126436a83bd097a421c3f8875f0fde4c8c19d94ad0b6a16dc68687a1028604fc3958f21099e447401380018002040a197c52d0aa21c5c8e8865717590c6611a82bf0e06006c018834d00b21af407a86f50bd61d2450380f50b621aec3a489e709321b543c387d122921fb481283bb138a50144fa423580ae006c018836f06ce016435e88ab16862b5433d8b4d136a1bd42f5823523d22d8445a906f103a2cc43f6940507762d6211ac6bd0dea17ac943840309c600c41b3801b169a1b545a184990cf6))) (q (q (ReplayFast.packedGroup 6 0x14ca12cc07d0e160d8c060825902fa30ba12cc07d0e1603041b1807706fe0d3412c86bf02fa32e46408bfd24ea15a20bec73902f9096627e84fb03e213520aac147102d01f6398801b00fa0f94617407d80ee01f415584fd09f60d341bf883b105a0964911811502aa1514359873916da296c5038b210476193416294bc82ab32e440a815484b30dfc15584fd09f620440e84155a6e62fec2b88f8f0b3e404a03ec07d19021ce463f407d80ee0dfc29782a909fa13ec1a684e3260220ec416807d07ce055435981d1023a1afc93a871110b6214c3c687ff206a1ce43118a070e5209620e8d30109fa13ec0f881d10f21055627d84fd06fe4c0441d852f197220540aa8b6a87cf4c04297849b07ce15ac65c8a5b140e1acc8d7885910a61fa484384b920fe0e74590867f022a0496211831c80fb01dc27d84fd06fe4c04416883b0a5e1b7c1a693730b96488c04d84d7022a14dc09e819903e2021c03e86a7023a1afc9af8643263a16cc092849d0eb62cea092ccb9102a04945b545378b9614bc24d86170e7214dc24e881c8c2f32e440a87228bc346fc43245db8f7e19143ba885a8b97172c2b5857717cd172e3c78c928a6f1a0c345867a893b126c359849d0eb62ff44e886ed15d5127630b864d134e14dc50343e796b20f9c5b640778e6201da1c9c553257e1efc4fd418586fa1d8a0aac49b0939048682783d480ef138c0aa818502420e4c38580c125320d9492283630e16006c2b2834d0d66154c38888590fd21ce455a89f5174e03d483788cf097a322404a849709361fec03b85e118d10e4e0908155030a006c17a836d0bb50bd696e9299003615942a98739156a03d41c98f1c824305540c281210e16030419b4121803630b427e84fb069a07cc1b6812083e7006c6168c910a8e2edc2b284fb25ba2b1c07a81f31daa503c17a8f1320ae4d0a0f9cc910b1e3c720c2c01b0aca0d342718a2d197230bc5dc86b30c961c4442d885910a61f5c3f487ff030a3204a68849b16da12f41b185c0830b2ee46178c930e12415c060848d17fa41ec99a85cb08ee281c1ce8ca31e2647942e0415580360d34271818502aa1c2c1b1836501820cdc1c4808f0e722ad460e89f50d6a490c07a88590fd21e6c0f984bd073a1a3479081c30ed64ada3b8c2bd09810cde1b1801b02fb2b1c61680f51922151c4c0832702f905560c2801b02aa0db419b85db8712023c94a92990d661ce44fa86ed0bde2c221f3c56b16a10cde0aa836d030a006c27e84fb069a30b4090ca050712006c4c08c9116d6047437a85eb0dfe069c2f7806b163e1b8438785ff058a0484650931d0f6a1ecc88b86b72482209c436849b0bb61eac3b38c7f077e29642b895c317f505560c2834d02aa0e2494c801b011e067c94a926b0e7203d41f3813d028e4cec634415580364b7427e84fb069a32445638c2d01ea151c1c4819f02aa1a5c17a8b6b2676435c09e8b1f0dc2060c9d4922a85eb3244616854701ea05f62b083b71e3905560cf80f500362dac0aa8c7f02fa1edc3b7933d030505f600d8b6b057e006c5b5933b034e04f40c5817d0dc20cda0c2c01b069a138c5168cb9185e1acc0c2836306ca17045648a07248621643f4879b03e612f41ce868d05ea070c394876b8ca64a320c2c01b197230bc3598a2d09f60d342718b6d0ed61dc408e836d0dea281c11c91af10b2214c42e83890fd2421c3b7819f067620840c281830d1a0aec590808501da12e45cc831d11920e742b0887b08a51dc600d8cb9145a0d342e08ac90712067c1f3476b828e4cf464043e7857e060c3b58771210e217c1f34125821e1fb43a8852f093654dca7f8bf113aa2a445fb8913024a1d9a40ec81d16b915a62b4875a903b2d5459f8b49137615a4326875a90372d441bc8b008dc32dac1bc8b1e8a6732046498ac9194632e450385330dc120565b5837b14b11bbe4ac89890e72260203ec08700fa4d7c33c44d58336066498084d5022a1bbc47c41f1807607c2408c11d0cad1fc62c58f9483a313f40e847eb803614323f0c7152b091f1600d87ad8aca4cec2b0479980ee40ea3c8d14508d51e1e342839d261618ec246478391220c7238ec8a520a50b760a582dc827704ec38e46318c5e18c220cc4192ae11d7e15588ae83b7180c0ed467f883e19fa3a4c6b5193d1d168d5848e871b1ad41c64725823a221a38fc06b10ea232238dc19b2602038400f470f8d7e180c37a4707846207021cac7070dea180c1ca936709c11c1e34a903309c1087e31b862f08dd0826104821e8ddf1c2c19f88b10d491b4618583091e5d1b361448e6a823f3b547948f7d01aa147408f41b18c7e07043f1417d8642062437a41778f8a05dc5b78377164905de3e28a5e82d716f42dd86370c5e571a0b1c891063505760d8816302d63b540ae8ec282d705dc0b58eb682c706c40be816f02c506c60d88ecf02ee3c0a0d8c17d1f0e05647b241658d9a06c47a981651dad06c60d881711d891b367b68f1d02b23e7a128c22f26c647b418d417b90c635f20afc25102be1b3471f817b1d6d1b360b481651c51076e0ed86188d8b41ac90383468d83100c83845cf96b60d4455b411b8b9e046a2bdd2f90329119e2bd8fa108ce3b622f3c5e702b6056471746bd85720e1a340c68107090b760a782dd003d1a06aa2838882fb05f40bb81651e95) (ReplayFast.packedGroup 6 0x19e403f85211f1a45943958c928c67030c0c886cd014d18ae296862a8b8f4f9c81044bf8a5a1e0a22bc5cb0f050cc60388388850304ccab98280824b4c040924281826619741b583d12a5908fe350885723ad04e674c8ab480e301c409c418383fe4f4a09cc7310c66140c198818303a20a04441813908ae062c11f445780360cc40c181d10502220c271906b058e324c6238c69192227d455a86d50a82128435a924310b2170c3fa82bd0f122c24080935c8663060c0e8828111061c8a140c50303060a041a6837f102256041988c93188e2d6452586d520a20dec11d83d518d22194978904d0b8d0cc60c1881103a2069c19892f10e450a060c181d1034e0a04198c18d01d22272140c1831022006c36f81d1034e03a40478049113a063c06b81a10b9d060e28183310306054c129818b027208fe00d86df25f6023c2b09017204e3fbc7a188d51e39060e0c18502833f2f5c11f8555172615e45bc418380361b7c198818b08ae04e497d81830342173c7fd900b1fc63cec46a8f0483070c641fa801b011e12fc198813925f60a040c5813d08ae067c1298bd7029a0544354838310220ed400e878f025e18ac40582af0d1a30748d7885d0ede060c2c580f5151215e455c46a98b9e1aa417e812f0e4a1a8c8a0458b8de2300a1a3d317022e16fc31b80130f9d0cc622b813907060cc428382df068e045c03d819c8663140c22b801b1022023c024852504a6401c80b8f6d06622d6222bc58b103a062c22b935d02a60d941b18253192631a46238c91161227d455a854109421b5415e86b50b86490a22bc81d031a492418c8281097e023c1fa881f04a61584759901f08ae406a40fc18b011e20441a6814d02a20ed43c78782903b4d4c2c5881d20d60b1c4538c69188e32445f38ab513ea1504ab494e0903b140c0478811009214941298c6916b2051c7b648118d2a1bd23f8c3c307451ede7b08efb02c239e222bc45717cd1e761bc925a81af40247fc8f651fc2035c79c47839926311c6488c1d161225fc5ac463388060c62315cc4719222d64584950b1839166e85c83748b17006c28141b1836239ba2c3cc69149632442a0817e86531c2431586330836522a174c1070f050b9e342839d065106f6173859b05d1019e033805f092502ee0de80bb0b0d06f605d8f9b0b163e4a0dcc1b90ed101fe03f8641037a007a3c7c2d906391e1e190831d031254423bac2cf05f916669b292f108d619bc25593ed2a39161e2cc85871f2d1dae6c181968ec721943aa4723836a324a378c0f515451b3614d8320876712841d9440d803610322ebc5d706be0d844cd46a98d520d841ac89b28d5327dc1aa8b5a8d330df43e445cf8b9e0d641af8a6c8d1b27e44d28379136518ee2fe83cd23e1185eabd85e8847f08fc5d545d793ee0d6c55b45cb970a2ea42a88c1e8b3f4d9c0e79038887b032ca0e92070879035e06b8d928b3b1a7418e458986f641d2187c30f04ad160e068941105725444115831a8aff31ec5398359159915a62eb8a628a93020437d453981964be229bc11d26490c7e448831e8a6715249548c348a5f1acc35886b51531135e1fc83f3073513563ce8cba89730d844c9449d8b3a382a1dbc703113d0cde19b83b688932bc4607842389da139461943b7a0063e1c2c49006866f0edc19b43e787ce161c2c78f9887cf408c2ce8f9e87cb14c43a8810e876f15fc2c18f84866f3e242c99004861f27c461742f580c2212c617428b8c721a8445890b8851329848998b70850f3dac78681611d1505968b287fd02c901f639d807c84b339b4775816d1eed09567858f6902c23a2210cc54d0a6a31fa03ec73d00f907ce12a8c9282fb05f476b8e6102c23d4a0f2c58f0fe106ee5dc847717f906c60d881bb050e0a2c71041bb8d9a388a0d8c1b102c206ec143828b1d4906ee75382891eb506c610c8ee905123a820bec17d1d8a056c71d417d82da0564727407d96e22b345308b2719660c943544077803601f403b869f0d3216e4349836306ca06ec96e817d183a2ad495b80f51a0d05f603b807d0c5e1ccc04e836325ba1ce419b407d80ee18bc399807700fa13ec9c686370c5202740d8911120ae1e1c9f1844902fa0db417a81f282fb1a84349817d06e906c603b856500fa0aac2df85bd061d05f617f81e50de901f627d8077271a16e41a684e300fa30746488c8916b231a43598645093614e438888590fd212f460e8c9118d214e42dc8c890d0a0ea45d385610c7a18ec07a8147156a356c1b6947880fb01dc398809d0ac202f470b8739076d01de00d81b100fa01dc27e84fb183a32440be8b590aa6307464882ab0e6220ec4168c93149627d485b837b027a51f20d8c01b0e6201f40d89105161201dc27e84fb192631a460e8c910a7225643858363107615840608ab5149603d41be8f0a83a300ec020846a8363006c03e8c9100fa30743598c690a762d640a3895900ee13f427d8731107620b46498a4b13ea0dec3269196823f126cac1407d803601f408f817daab6054c3d6411f80fa43d403e836500fa01dc27e84fb04b2047c1ae803f1075047e03b807d04b2441438586df06fe0d8c0e880c10ac202f437891fd210a05f49e78f8d22ca057c233858f0322047a0bec1d10d7e45f434b86952602066c0cc914502260d040a781b10382007c1cd839d02fa)) (q (ReplayFast.packedGroup 6 0x126460a8bc516864634333857906f22e2439685550bc115a6917852f0dba15a45a18a6f16c20e6e2a9839a8ad31b741bc83032a521d8c5e24089880a117c30a80888a432a4c55e85730d621482291c7a70ec5128e2ba90da85f306ac2dd82f9094604741c2924b23b20d341c48501056e07c40558ad915da2c9c2928a1f0af21b548288b02894706ac15b91e915ea2b645768b2714ce2c4c24c86b70e0644dc2bc86d506a216c4090868f143e1e8479081cb07120abc4d442f985f2128c24c82b715e50be60d585bb023a0e14925836d23b20d348f483890a020adc0f880ab0a4a0be42918ad48a4b1c2498b819a8a471b545798aeb14360e4c2bc886107a9128e15b91e909462b5429186d51641148e5798a65161e154c1db88c285f32c145778b150a820be4aca45218b861efa288c6b725b113067908a6103960e241578a0a89470d642b442b783560e141c4810723d2128c1ba82b7056a20a437b86fb0d2e17f418d915d09e1128e85583b30bd9127e36c93070fee42aa238c4a10d9e15cc1e1910f0746201441386e7109d11462da84a31081017e398805e884f0ddc21344378dba1712202c6b506be1c442e288530c3e531202fc05f19250a2e35a8470827323d4429407182024b7a02fc40d00e2017c09c82d1241e130209ccc4700e21c2c19686d50a42175c4ac8c91183a127c55a89f5051619342a98499248610dc429839d0ffe148c2b08c690272548c33d9035027a0aec20290b90c5a18d4288843d08a1148e4ac88828a4301c436a832d1d2a483c15d8c91183a127c55a8c6906be19ea260c2d124921bec1b192370be24a3c1c18231097f069c15c446d82a64d4c44143bd96ae0ef2038c40d00e11196250845f106d118e15f86af08bf1c0cae04457828e3a5a1cdc5b10c8a17121cbc5eb072e216a181c55320890b7637386e91fc901c603892488327026414f40718736064c6488b5906b201c20c9c05f24961bec37b85eb0d2e1a9c18d831d03d60c0c5fa8c9305ba1bfc6238b59263a30740c985b30cc2177424c92fe842f42cc10b4453911e4bc21cdc39b00be492c2e7807088970124292439b80be0e6c37b86fb0d2e17f418d915d0312069c85a81988737017c1cd86f724961a5c1ba831d03160e121cdc05f07350ece1b685d28737041c37b86fb0d2e17f418e915d031620b41c4405f80be140a0b7c5e702dd0c8e167832285f708e415f82fa86631b74162884085f31d4442e87be85e73c446bb42dd8daa1b4c622412186f6048441e41398272214c3ff8c6907662e9a09cc139174d0a760f78258825f04bc3aa428187aa413c2c4405f8e62017a11fcd791a4605b467040fb85e603ec72c81591c65067e34f823e83270afc1628ab5096a2c220b7cecd1caa05847a44165857a0c2c26040b7816e239a097d04f0a9d01ee074807a81ef070438d40b791de39840b78e3a80ff1b1c035407ba05e14142e490f080e3324460e85530f05017e03f8071070a0cc411984032602006c23680b700be04cc09b819703361a0403d937308be1194ab982b906ca09cc131822101ee1c2440585611f1901ee0388133032e1a0409b805f070a0d34119930100f655cc15c836504e6098c07b880b097e3e3207bc36b0cba4d1c2ce909b04f2005a03dc071032e1a040cd8385069a08cc980922300f201ec14e829b01ee220c09740f788ae03dc097c2530a4103de2018709083619043298793097e112a06dc5b10d6e064a05bc07f014f100c282407f814e01fc19880712602006c05b83ff261a105c06d8133026e066cab9846308ca0bdc07b812f05164272097c80b02ca0bf417c869d0c2503de23682210d221bd206dcd31016f01fc1988071016e036c099957324660bda06dc0b700fe0cc403880db033241ac05288d30a09036e0389301016e029c03f83310446052cab9879f01d214142e482b907f60d94907935b0d460b743f1839a816f01fc053833100e202dc0998137032e55cc1c2880b00360d34aa2862b1f1902de03f80a7066201c405b81970332036405180da816f029c03f833100e24c0400d82231462066cab9879f101603a428292fb057217241fd80f702ca0bf409786a3016d05962e78ffb1e6e3bec7fa84cb0b1503deaa282732a7e171a053c07100fe0594698807f00e2029c0cc80a30662065c088816501f2036e1c2801b0122204407b40a780fe01c40b280a701b64d720b2d30100ca0a02053c07f00e2029c00b812501b740bc07481910b9211aa053c07f066201c4980801b070a551440881a104f2195c1ba865b07f654fa03fc33100fe0ffc9b9407f866201c400d807f01b6065c0cc8133022e0364061801301ca029c15793cf01ef01240af40db80fe0cc4038801b044628c40cd922301860abc3fe819f04a6036c94780f70ac2059206dc15701b614820cfc071070a0d34408833100fe088c0cd80c324460abc3fe82b12602006c4418453010e04dc25f852302ca106c0cf878288a7006c1a683fb0f0614b422985ca80ff01fc1988071033201ec88581970266006c1c286f510220684854804906ea1494138825302f901fe19880792106006c038807f04a61a0437a90a90a4315848b2407980f218ca03fc33100e24c0400d8709110605340a888570c66066c84180c1070a1a0440881a10cae0dd41fa83fb04e60abc1da801d2632) (q (ReplayFast.packedGroup 6 0x224564838506da0e2450388d305520bdc95f850910b616bc3c684811ebe2ee20ffc1ab2602029433b81ff03f6420c475936487db0adc0d742a5856e0d6437e805f006206bc1d182a518be30bc12b85c11592154ca5a80890fd249321eec22106e907fe0d593012a3255cc00b80e10401058e04f80a307a20f3432e816303fe01aa1d1c1ab26020b3c98390ab22ba08140ff88eb02221f8c45042b780be085e1ee82b7035656bc1c49301117e140427f8216848f133c1234071a05601c495842f98d121a0c345845f0a3509de618806115e9086e50f806114b904be0308c6082431cdc5ea40b186f604ba044c2bf05f100c639880b118be02c462e80b10112017c0d78b4d00620d6461d8bd318aa15042bb86d30e1a41443a88a3d10d60f743b3837915f500c65a6835918aa16cc3698bd318121acc2a9803115f60b141bc86ed092e3122058c0b1024232e20f6cc3508f222f425e412180be0224058812104ae2db41ac8cad0b662ff437e8c2f061e154c0f692bf0f7e281c65193391592170415f958883db30bc274849907861b6442d8859104e1fa43fa8fa3296a13440f585c102020c8a090cc2f0932154c35986df16da0d645fe8cad0786198c36c85b30dfa00c439f8b2110e20b1473e87bd296e1f4441f926d062221643fc882303da13443df884f09ce17da058c08900be1b540908b6b17f632ac2bc83c30162095c10d8c7f0942081c4028803104e1fd442786e70999086e12b8bfb19560f0c2bc81ab04ee1dfc24c84e911821ba47f440b197f632ac1e185790cce2dac4bd86d500be1b7c1d18c7f0942103c103880510061f7441387f508ba116c4278fa3099a134c1f680b104361d64438874087472fec65583c30af206ac01882770dc2403a183c499057a1aeca2d41df86f2015a060d24b01824a420c9c36d03be1d4a090c1af011204845b38193060d0cce1f78fa2860f1b545a88b3b0a8215d41e1959507462014271882725c2213a0c9c08902421bfc02f803115aa2d9c59d83c3009606ac13b8b43201e1acc24c945b060e3fa2090c08900be0ccc09083590872199c24f84c10a82565492d88050ea20de44139113162e3e8c4d383c303d60abc0c98778898315e43338c771602206c1e187a90eaa07ac43488650fba413488a90c713da188c157819308b9127e2bc83590daa127c2a0905124b6128e1bc8a1a893f31dc58087c7148910e61ac8bdf15d615043ce412186b21b540d583dd0712220415483df0af204845228a53146a128433d83c3057e127c506412186f608ec82881211d962ab40f5930687bf2f7c5e28a2f06f6201a1eec1ab070a0e2408382b385620acc157882924960dd2199c031087215e43338359035609dc1ee86b30aa625fc58b85b30786406c2ab8ae10c961c4442d885909de52dc199900e87bb15e45798c2706f20f0c807427784ee0f7c81483dd0f16135c2d7443995d62f141bc8e7c806306ac1c28389260222fc28084ff0062085e2f186568113017c044843918be317461d8b4d17a615040a3857706b21c3483c87510a9e06bc42e9113147a1efc4f38c4f262a17e410b90ea8873317c21c8c5c88af17fc4084439969a2f4c1ac845715f60b141bc86d718121acc2a986ed189210e424bc9e7092e06ac8c68b972bbe28f4157838888af0adc0d740898112017a213c1df073d0cbe35986b51505081e2b98456804308ec3258020815715e4090408981560c140448207065e13521d9c4a1028e15cc2318456865f2dac0308256840f022405581af060a0c3a055c32f015632e45b586d503562fec2bc8b1f260e07ac1038389102a296415492ce81570cbc65c832f16d61b5419781ab17f615e41d980ab163d0ece5639227024229620d6c351024102ae982902b262a0fdc1ba8387035a02aa197c08903560cbc0d78b6d164230bc16790ab260e360c10383b307120bfc52d8a070552070c11d92bf10b61e34928432f811206bc5b68089035e1bf461785c11592095c2a982bf296a56243f494d885f303d4ac44089835616ec17c830501120cbc08e924b23b247a41c4850103e202ac29291731972375436e92f32242109c59e8b4714522d4c1be853b0741109e6ea86dd058a0de402b872d182e144463a432f81120be436e8305035647a4197813b16e2329c5668c350e0616c435c8c7b0932210434787b30f4241fc260432fa3d21b740d586ff065e2cf45b18a71168e199c2bc85b10d720af424c88410d1e219c3d0872d06fa28a4213834d06b656944dc44279e42072c1c482af13710cbe37f91e90dba0b141bc8057065e375463a8ab10a462f8a197c42703564c0434a918d0b160cbc2d744278b76476437b83050ad1022617c8305035616ec044811d070a492c1b691d9069a47a41c4850124ea02ac0f885250946109c5a48b3f16aa15cc3ad4427858a109c2a081470a42542c3ec8377146514865e48c25147216c42ed44279832109c52444a387362d0c59d800716a10e6e16283790606128c60a408985f247a42aa80890b3a4b9a044c2f923d2155436e808914e62d941cd8b4881130be418291e90aaa04ec29786dd06b216746408541028e0224290459d835616742d785ab0aae0cbe1c4832f0df516760d593010b17140427f8589870a195c1c445698a0206ac29281f10711155629786dd245e489c2b484970942) (ReplayFast.packedGroup 6 0x69436581d103be00040588147187502c61bd823b102e30ea000c6ad0d9601841bd8499016215e42748755028604fc43388650fd21fd4a9494b529fe211c92994ad059603c41e0800083bf0dec11d83df03bd07f607a883d29aa52d20efcbcb29d62dd20e8c19f288a06a61bd854f0162445c600886d1555067e1bd8bc1033e2efa0d2c01b04ad063651f8a0f0daa0afc232416b987a2f844f7918b155d008e5dd8b9b0cca008a0b1c37b04761f2440b8bd4825f15640d5801b0ef502ae36783b281272f7c52280ab155900c633e82f880471b3c5bf8ba307662a02010c02116d6008c821803080b752647464023804200c402f802300b6024c0d5812e81df19dca8280ee825f521c0978563014a16ac28081f8825f570c02081ab056503be33b863b03fa06a204cc1ab22ce07e202dc0310046017c02bc24703fd008e0108057012600c402f8023090200840d2805f0356017c01880230042016c52c837b1971016e1c4838500b60d3413f813d14b208ec19c87b50f2a026433494a2813308ec242930107120aa4147829303d6026419090831b0623ac2c4822f0969016e21087090b7619bc1d183dc8047015c010805b00460a5c1bb84d5028e086c13b86690a760a943bb812e8047017c0d5805f0062008402b85af089e016c2d6856302c606348d3802326260fec077841c8047017c02d8031004216b42b1805702c616bc0c691a70cbe17d4296845502d6111c9e78023102a319465d8c87186a1b3ca8482991599008e214838504ea0db4a8192dd293231fc80690111e1e051c01187c10eee11e2011c27504e20db4a8192dd29323c3c011901520223eec7ec80f1043a0f8a0c6c44f07ea571412f946482fb065c6c180fa82d7066c0cc811129ad03bea3280ef2ac2082a0b1c1d10cde0694a4e8163234d016e02b802100b6024e58f82f504ad016e02f81ab00be00c401080570b5e016c0c6920302d6024c978827f03321a6c9f38cb902bb1cac0be40938c1a04f497c93e30126205465c409385ca29641c4834d089e18340b584210e120aa415c82210cbe08ec19c87b50f2a434414981eb013251941fa846a80b710840e8866f23b64d94234810b01460f4418f81ec80af017c018802100b60c542438481053a2e342b1821706ee0a9416281df00ae08ec89c81ef2b7e169c280825902ba03e400c801304223d747bb815b012639b20aec15d02be0d349f3944d22490966ab0853925f6084412c429d80be06ac010805f00620c5410b837700b60a7437d916d0bd64bc41c28a59069a04f411d83390f6a209c58f87ab19550dde8978288853b16843a788110b4253f428092fb090214e40b98151288e12142438189053a074c38f837704820dd214ec899119624a44b689010aa20a721bbc4870a0212140c485a10e9e1a8c0e9870710e50d4e0c5831c80af3164659805718f10c5602f81ab062906362d194fd288e0634ae2846a84ff06640cb8d8304fe03ea0fbc74f03a61a8c0fb831a862b00c402f831525ea16bc27f8797034207442c4431580be00c42d78797042e0744414809f03f10c0e1a88355133d0ade3379505030606a4134c3cd0bfa54b20fcc19b098e06620f6c88f0f9d060e2ff818280b719bca8281ab042e07e402d8481171a158c15285ab03be21cc2ff86f50d4e04741c2834d20fe1ecc3f4826918ca4b9c0f6426986ee30b462e880718fd016e0d5866f2a0a16ec2d685af0ac613fc20b86c7234e20a41e891e90bfe0ee437a8691023a0e141ba826900b507e60d5866f0b761c2421081f90606492c15b95ae860719bca8285a110e6115c3a741f9884206ac337950508de16bc234809f10520f442ff881127a607e422941fd83fa17fc2f24297852e320a0d2ca5918fe32e40a3837b18ba06945db4297852e321a0efc2c514c229040ef8a46854b2bfc5938a1f16060dec0cf41a58a7e1f220cfc1470f9100860189043004103be08581a5032d0086018805f054a00845b683591642317c6178e7d06ee296ca4395b92a322ee4503813d0f5e0aa411c80ef1ebd064e2d786fb28220e22010c2a50062017c0d5802115aa2d3436e8193144a0294a4395b903362cc44da810106c22d0c3598499257e160442c8b510fea012c96f95c283272d3436e81ab0cd20df45a186b30aa612640c98b510aea1f24396847d10ce219459887e910021d3424085150b5e18542718a970e21064e5a185530d66238c0d5870900961cb4434886522921d3495f89b506060d34913811d033e06bc902875303262cc40e1927116c10c0e388864b240a2cc2010c1ab06b2008457d83790dae0c0c51e94872b722e5c1c489e7062a0aa411c95b086070b141ac81ab0476302435985531892562c916864b187648145cb4021804206ac98081af05671ebc159838480430d641f781af060600841cd8af3100e2c02181c3ef0daa1acc358929715e628d4611823b20fe47a43da9117184e209c43681ef0bbe1cb2010c1ab240a0fbc1ac8303058a39f451a802117110c0e0d59205035e0fbc1ac8a1b15e62b8411d85530606192c1a982bb232e299409e92f129fa12b4408916d2792548420185010b4223240ca809f112d0fbe1bd84a287db1b2c57e42b786ea08841c442a5854a0fb45b642a58062017c15b82a5035e0d6437e81ab03fe32b462f8c2f04ae296c2d985530476))))) (q (q (q (ReplayFast.packedGroup 6 0x48602f80f100de067c01581a90242150454289cd2486216435a81c515ce1b5c15e81d1179e2a1415e8701177e073c24d924117a1074692188590b621e045df41a98a8206a44e892431519071616b9161025d06a62ba86d50942214c3ff8837027a333c15d832f0b85067e015805f031b06aca1a406f8056017c09f80f1005601bc62f85410e0212845fe95950ea22b240b1c85d2486281c9fe920f16420aec36e8090828719a41be82bd2482551a037c0f10056017c0378bd3035648cc054caa50aee0d7c4f3864d0eb63022037c4a10daa050c0379595100a1d4442e85410742103c38081af015205a44ce8163141905a642e85410e02143c38591d52486024493a82bd0b721afca5589a7255e42c425740a9a7fa483c15d8091141a0df4532409190ba1ad48ea86110fa101be2ba86d5094215040b48a8d145e2444487890b13a21ad433482372486216c42985c30f2a1ffc15d82c3057a0b0441b851515d60514208824f0e8e1d840d5915d063656bc1c481eb04560aa4469809110fe0a44054806e82d34ff4835813d145e1a6457541438a821c040a1840f2b2a20143a8885d02d1058e3268163144d05ae1e1833282d345ec922922123aa1c444ce8a0d02c719f481e41438aea050c5468b7b244222ea0aac1ab0e16223416b824f22ba02549eb856322c9050e835813d151a2dec1af828a81e300ac078814281271aec1ad8092828711b463f40f181e200ac02f813f83564a3a078c02b01e211b464040f18056017c078813f035611b491986fd035e30ec52289ed129204bc5808143155a0af42bc86d510b2214c818875502aa31dc1838c1482ab2ab460a81cf093213ac638413f88da30ec23681ab246604fc58089ed06fa1d54432874d02874afc60a413f88da01740d581af155a27b441c8389182a08dc0f582a9257e216c3c6882722ee3e8c63891e918ed04be0f488be81e300ac2368bde81c31b5c1f640b1959a0d6c505405d86c20d7c4cc40578ce20a8a015c001208600860588b6d01622d3402f8021000200ac33b80a50e0a06aca8c80572ae618c411180e10b560e142ac87e08057017c0108001016206ac8da801b0dfe03c4015809700ba2d445128b43166226d42ba840b049619a411b808d0c9e337c865405d835646d4468804b00b903c61b895ae816300048218001004202c402f4031881607141aa80308163006c05880f104ae04bc62f80230d9e5424564412f8036095c29d81470d9654240978023154904be0d591b5025e006c12b884b106e008c404831314ca445c2a78057141904be00d8257254e0dcc3618aa514fe0b3455d40f1816230bc00d8257035646d40a386cb01e248b45c48023123e2a6c189846281e356e45a08a35252e14b4604837b0eed02c60d591b5003603c40588c8118762e7c12b855105ea2c0402b8023148a2ab41bd835103f902c62ac84210e9e53f4a60928b0162054432c8095298215640d5801b11a256b412b934705ea269c53288cf15c103c660a8559084253049459443185e15648e88c230036234402e825715361cacabe40b18d3e4fdc34d85aa805718348e140018e6200045b68001169a017c0108001003602c45a18b3b0056200c3f4853b04ae52d407a8a6f297e323459882cd16c101762ac8527274e0172058c12f16a101760d58b4128aa4592000c7310042017c000802383561992002cb7b059a2fb2000c001025e006c00292e500462f646078c6318822aa4a3895090a7656a407a88030fd21e6c25e86e505e1008e97280ab004610cc8718c81028e14ecad4840f05f2202488b8ac90e060afc044833b04722822002c12f003601740028c091876051c24d95a901622a941a882bf0d76117a058c6cb04ad0176000812f003601742198a9b155a14ec0a3883710061fd42ba8257151a0c4c03086ad2372211c532813f02020f0c15d92b1157d0176000812f00360d4415f80f10d7604fc24c80f50daa1c0c219805d23a202c40a182bf06a227b463882390c92072c25d8169116d050e27495891a3e4b74704405d86a20afc07886bb027e2f7c219852d0aba0d4415f86bb027e03d438189ed04ae2e7c8c5958920de206c2d98c7100ba31da09fc6d5028e14ec23240f1857e0d4436a8433178a30540a38207076620244ef8239212d02ae5508c3318322f241a880aa816327bc63980938b62072c0eb405d8ca21b0c2034005977e2a145ea80b117950006097800114b628d40d5801b145e291401580050cca2832002c49b0a76051c1718351057e1aec22f86cb031900060978001185e00142ae9405088a418c8e892e5069a008c5a0866b04761c0c64081472b52103c29d880510120be440c91172ace0afc4d086491579008e5ec805d17c90016617823b17fa19ac0d588131902051c00d802329921a2c15f80050c864a14564405d97fe2a4c3679508800304bc02e94050aba0dec5a0844520c60d34000813f01e214ec0b586cb1876418c1a6855d088a024a09fc37b17be051c29d854f055a2efa000c37b047604fc078815502d6000461d413f86f6067c5ef8147100e058c54280b18d96542202ec12f016214b48e8837b00362d04994805d027e0c4c078413f8a7656f42a88b912316270a078c37b20ee06a40a38c01152a462c4ed405d80ba14ec2a88b7680bb2a0c5e189cb00ba2dca058c12f1026) (ReplayFast.packedGroup 6 0x1ec23f80ba8243041c03f857d0aca1d3c0fb80a3102245b430081d8815f03c408f95b900fe15f44c48a2d017e076c107812100fe03c4adc81410afa28b405f81db0d7e2624041814d08421c2404e851f015e04e4170888f076210647d2936d07964c6c012838b0176118413740af81e2020c28f811f2b7201fc0a0857d145a02fc35f8989027602740a1845303aa18642f58c2f093202bc5b88acd14c20a241de40af8dfa1acc52d8b21015e06020a1c4210e120ec420c8fa504ce09d42309312828356e4041807f0a66028c05f812f8caa173208fc0830cde09a4a82811f014701fc2be85330aca4e9c13c80a307ce40bc1d792f903ca4592051c31922d9020e21095b900fe15f4602852b29fa1a54255852d025e020c05186f5268e029c37b40a38a561a8c4c480bf0f9e076c10783fc8107028c04140f5986a32cc24c86d901e904fe0a8857d0aca09e4a2386a3268e0ba41a9819100f60cda09cc24103aa4842097c65b08421c24337909b2a0a091412081ec82431d3c0e986a307f9047e32d8151029a1084384866f213609040e9888f0a3e0f441da843f08d102fe65c8d6d16da32e45648a5b017e2c8207acb71159a30d438182bf01e904460818acd154252dc56141038fd20eec5a48c2518521b641db40f1a49e03c207ac6bb020503c603f8e95023e03d407d80f120d604f49c888030fd20444564411f9d2a0d9403f80fb1902317c2b388a3200d04461af83bb186903ee2a68535190d03d6632835f155103c6643835f156503be5f98a9316fe275c8378bc881c326f44e989cb132e273420586af09d203d42ba811e812f01c41b3802a812b0254a728096815302a477b8f7d02da39d2054d50702e205d4717407f8056017c09f805f00e201fc015409f82ba03ea049ce711dde3de203fc1ab005e0d9c43b9437169601d404f407180b2410c037405980be00ac09f806f0056017c038807f01c2017c037802b08da01c403f93fd197201643d781ab18ba31fc50284a10aea0bdc469918508ea12047268bb680ff11b40d5807f290e03bcacf407f997211b48b9809300fe2b1a04fc0b70e560b9203fd17314b201fc3348c7f04ae2c7c62e86af057a0df425085750e5a378c8e6409388da06ac980917b015214040fc809f10520e24115823327a6024c5538a6714222ac4560857521fd024e5f484e30126290450f8a4714aa28dc25082bd0b6614ec07a80f08127024c916809918b9024e61f8b0318f2305c6ea809281c314a407040f18d76449a054c1ab0325026637f8b1f195630b4049c6bb022101c6037802b00be01c402c81af18be11b402c81af1902150437e84a104ae2b240b187ed015101669fe846d03564c0409788bf0712016441c84ff04560414105887308d600741ed407180be00ac03881af18be11b40d78c810356128412b8ac916421b3c1929233057a0d7c2a08a070c9a1714202838d0e9204f40b08199279e3312038c05f005601bc23686fd22f603c4910809318762a9457d89e70a821ad415e864d248621640388c55245a4902038c6d708da30ec2a08aa5035601c451e922d18120df42e2840501ea344c09e8bf5032d024e8bd846d0daa024c5568a65133a15042ba84a1024204e405294870132052453f4139957e19842ba8a65141a0df40f787771f9e04f4323412180e2283454d866906fa04e495f40938daa45ec0d586b5012615d42c084a10a821ad409082bd15c22bcc240816901ea322c2d741218d6a19ec2e1924313b9024e35a86d522f611b437e8b0113da0af40498c7702420d74a4380ef03d62e7c37d83971d3104865229255022307bc1be86610b660af436a8143107e49b43d284cb062d024e37e8c150932024c8f48c7081e3017c015917b0dbe11b437e873f1902317c4c38ac91306281c590886f0a82128435a864d24861b7415e885910a6566c2028451028a05043a140e183564c0407040ef83565464111957281c303ac05290d90cee08041589083083e23ac23740ad8fc6088203fc6d501c101c6337950500e10166337950504d20b5c8ae818300fe19bca8282d7056e45740c1856300b102a62e094b5185d01c607580a506ba03bc1018199029e1c6c1e880ac80df1cc40378cb9005602a491b806f18ba01bc078811101e201bc2879121005602a402f818d17f6538440187f50f36128436a83a102422b1c910825708e232ac0388b1f064a1dc46164121a9c2200c2508701038a2b1c58f85f3194230b48f48307195501c616b8070815300ac02f813f00de32e40378c5d01e201bc05481118a7630b2054c6d501e21284037850f0e0200ac02f80a90242103ca7083a1100a200c3f48111158e095c026877e82231fd43f4882722421c2c0b58a5906fa0da458f8ca105ae4d740aa86bf29561fec08884ae82d71b544cf898f112a0df44d482d7049e0c6c9ae815503d6278408081111f4603d435d834f097a134c4ff839d09c60efc102916d075504860378bfa81531b5407884a100de00ac5fd83a127fa2964048c37d163d01be015806f246e00ac03780f100be02445fe8c5f0a821c0425095950ea221740c6816313424afc550409181e201bc0cf802b00be048405485770a821c0425086d52b2a0e8440288030ea2209c3fa81af10ba48843df81c510ba02449218a65157647a40b58abe8123269c4ce82bd0121)) (q (ReplayFast.packedGroup 6 0x95c0268b8913ba1374611407b80de025c82d805f20c600ac0e4943713da2e7c638906f18290016037809720b6017c831802b0392000ca1b80ef0036441c296807b01c2020c0028bc481072fbc5e3906f16f901ee4e78bc116ee41bc5ee406f8e6201ec563800300f601bc39c8ac880f701ec00180f100dd01ee048807b0006026203dc09100f6000c037873901062dac15f856f0daa1bfc2be80bd0ac230b470a876c8107000c037807b01221ce4057800300de020c04a8c2c810701bc2b786d516d606b452c80bf14fa28148c586e120560efc0418c2c817f01bc36a8b6b057e1bfc2be848d176e11dc5db854b0afa30b42b28dfd0ed902be001806f01221ce45fd40918122317a056cb4916aa13941d240919972000c037807b01221bf45b682bf0afa4c7461785b30db21db2048c00300de024461786b50a9a0eec50387e910b2289a048c00300de01ec2bf86b50a9a2db461784e509320eec11a87e9038621641cf87bf194501ee001809100f6026605f806e812b15bc36a8083078632aa03dc095015a02640378c7f043201eca7040ad80de02643338e95012a4884616856f0daa0eec3f987e50fde040481887a126ba1cb40b28b1e81332fec04ac73900dd024662f8cb9000601bc2a686fd185e12641dd87ed02c5020e1dd87e720b1000e8218003010601fc3e18ac88107000c03f80830f86317a041c00300fe1f0c001809101060d6c04a80fb00fe00bc04c86cf0d5e02246408535015d026664285350159020e04a80fb00fe1f0c017809913e628244dd85350105025607d807f0afa11b428180f50f8653042118065011200742e08bb91a36023404a8cd881eb01fc2be850313b2281c37f873b0daa15bc4ef89b71c1a03d207dc07f01e315f492440eb86b212e2056cc8516de02b450440af89420afc0a3810a8133438c2154091800601fc3e1800300fe15f49248c5f16820dc428184490a5a2b2404483511b9e0072044c57d11564922041c4a10ace051c36784630a2d01962a3854b171d00763818257011230ba001c01d00fe03c40418065003a01fc04c801b0e72281463f8ac724420864048800305f62daa001c677003601fc10c8ac7140a105c2be8003049203ac32982a101fa158461681c71941024600d8c7f043248845638a59015e30b400d856f0daa0eec3f987ed0202043c9ae8090813301fc00e856f0daa020c032865b003656e439c8c7f158e296425081ad09622dac12193fd21360262078c01b017d020e03294c10106006c078807f003a15bc36a86ff08da0dd49108dd30e722dac6168ac701eb0afc3b640f180ca530403f801d0ade1b5474a95b90e7229645b581ad158d03a6058830314e102c61ad835106be26e2032c01b00c902be63f881524b62daa032c07f003a02fc032807f003a02bc39c8c7f176e14c403dc8030fd20eec6164065803a01ec00d807f0afa301409e815306ea02c403280bf8e723172032c065015d02c6ae183c729f101ee00d801d00fe01ec057c739158d01ee00e807b0107317400e873900fd01eeadc807f0afa30140a9813d00cb1b542b7873916d6296415f8280803b019403f801d00f6317c00d80fb010632040578a73159a02c44d040af8036320403480fb015e2db450380b1a226051c3a89390815f2dc450580ad857e08e40a3833b22364e42041c01b01f645cc64084a119722b24503864d02c61d4441993910c3e04f421b8507164101ee62f8c8100360dd403f80fb22e6128465c8ac902c61fb41dd8c2e80d302c41b0835f134100760328c5f003611b41ba807f0afa01a405286772b8653e402083f3115a1b1c00e908303f601aa00ec0692b8601fc2be801b08da0dd4a7c83f3115a167c04e86770e1210f44078421027601ec9d38083047a0074a2384412a3e30bc176849901ea044442c8392810753e4ae1804107a2020cabf888e80f7570c02080a508421c24295945f033a1a540d1834680d3006c236880f06ea01fc2be807b015a02bc05f93a701d201a4469836b03160e1a074c57d01d2069c0d1818b06321e1a074c57d070e094417b85050b06161423d81bd154102fe057810708421c2429586950d464d1c18d831d017e018c03488d308fe0e1c0c7889d0b3102fe1cc85050df20624241944e815f041c337826903061b1c01286bc815b006c236880f06ea15f409f8c0480f7006c236880f06ea01fc2be807b145a262405f80a3015a0c6401289e9070502b62be838b0f960bdc282854881471afc05140838cde5414134874f010605ca051c601239d020e34a8319004a17fc37c407b88da006c4c4807f0afa3014a2a8375145a028c2b28279274e02fc031806911a6180434a817311da227437940658036317c03f80f10afe01ec07d95b9013a020c0568065025e4b9c61782ed115203d46b687111592040c42c4065810603ec2be80af00ca1584074410b88be4e42074c57d0a0a461c61784e50b823c5a057c10706d600940858588815b041c3378269030600941c483850b1209ac131915d28921a7416d80ac810703ec2bf813b01062db46408a5b164241fc0a3856720f1020e07d8b71190e051c5b882890eae321a03dcc5f084203c4adc807f0afa020c0a8811f015e041c090807b0d2e224416c86f50dee203481780e9064245a4351914100d501ee083857d22ba0c741a981910b12) (ReplayFast.packedGroup 6 0x69c1bf8009003601bc088846d00c9002603e801706fe069c0d181ab00061cc492493ab011e0054377801f04260ad41588233045608bc3878009009a062c1ca805b08da053c078856100ba146202dd22700b501ce08082eb1e6e0c347e5405b80b61aac61c8aba80b70404058404d8006005c0d58731249201f40d181a70dde007c11986f50d2e08ac00486fb05620ad400a808f27561b7c1bf87ad068a489c02680d726be044c9b5401f8132007a00ac017000606ac3989249011e01f41bf81a70346016c0509361282a04540899159002a1eb436282e12846489c8038dd11ff23ee439587fb0e51016e15a8265003e02649a982ab00e606ca00fd4030f9a1bea00bc07d000601e408d805b04ae01e4001808709f213d403e811b00b6007c04883712602025c00b85a10102041c054401780fa000c03c811b010e13d427c805b003e02441b88097013e4c0441d83670e6216b42ac855d0e261c54ab08017017e0784a0f830f010602b43748e8d06fa02c2056c07b0e5639ca04fc16f03321ba413d80ea812f1a04a544091a0b6418ca0f86730b6e1ba40484087800601f403c811b00b6007c39880dd0b5e16ac2ae8087013e0d9c98080970102095c1878fed0e560b74746409f800601f403c811b00b6007c06e85af0b561574043905b284202446ec85b6810f2da433992a707e603a202dc4f7071e02bc37d80dd007a020200fc09f000601f403c811b070a551498080ad09f2007c2d680a901023764233401f80fa0e1498080790006027c05684f909ea162444185630b4214b40a7814b06820cfc882883b105a55141a6813d02361cc412b80b724ca1e448428191010e08bc0e0801f0cfe0ec405e86c100b502f65908ac90b8203ea02dc1af0efa016ca4c8a05158e072c7de40b7816e32e46178bfd140e3204326840f01e502de12b877f035e1b2c5fd8a59163e061463f40ad815a16aa04fc00300fa01e408d8731017a13dc27a84f92602538c0cc882d04f604149e780eb016e05bc0be809f06121ba459240bd8e6203742d785ab021202f40b786eb2602538c0cc817d013e020437d8b25061202dc093829b219a05da03cc07d00061cc4064801b01a248c49ed80e1070a0d9c1b8930105720444067806f00f2420a070c01b0e620e141b38197022a0442068c0c90036000c398838506ce025c08840c980061cc492480c900ee0e12064c0030e62492403e811b22de500c37d86f701ba00f411983f70d2e1afc3e6827b0c1220b48be80ff01920f4c06883850b120d040a780f681a31eb40af405b835e1cac02d40ad83564c049d387310b5e037406880ad0e16220c19f83411162052c0a785630902122421d844110fe13c441d8641045e070433c888526bd02b69d380dd03564c042d780810df6025caa283750b120abc131827304d612241f983f90ba2158c853860f094a05340a887df015a0ed2032d0e50abe464c34b806503160d12032c0e100ca20d208dcbf5274e065a03ec0030e620e240d581a3034e01f400d838306ce01bc088407d8712069c0d181ab00061cc41c1811b00ee01f48ac94030df6023c0c5818f08961f343e2822d053e05fc2c38a5b0e72296208dc3890356024a05ec0bd0991044612b81f302171cec187410988860a0c3cc856281d717542ca408984ae0c3c0d7808881271cc4924405d81d6017404941078dd2119a057c4f722dd01f603b916e809b06ac0018731015e1edc405807d02ee1f14047804c81f70c9407d41038c42055a080c2eb06160c2479640fd8a861b4479a40939e3a05e474d40918126522404840fb9d6a3b9c1888ef080f701ec77c409181223de2034c3091e6101762eb806922d615ac02e40f58c6e0ca205bc0b71ca503c69ad82df01df007c42695d281d73c0c7f0811b1e7101be08a806e81d31a5426c40e18d2a136a026ce7f009a3d92039c6a3095201ca05fc115024902ae9808115015502f605e8e3702b63b0205ec16d02b2392a05bc0b71c5a056c75c40b782da056472140b195aa0fbc59040ab946202aa057c0e9016203aa037d0d7012e1a8c03740ad8eba09f2055d56110aa044c0ab409989fa13ec0354097822a55ba04ac2251e4902461268ecc8113122c6164083944a28d44258a1a80f73dfc0b68e7680e701cc1a1815680eb461c07e92dd021101be2708065a4621722026c1611e0500b60989316803b0fcca0740058db20eb2001c00500de000c00e805f0002466c43b9437154a2e5c96d8c08803b007439880050e76317a002c005003b069403740058d9e0014276801d00de006c026856d0afa00b4397850300ea019455687f1157d01d627694c10a2629fa016c005003a00b2032c5350a8e2a52016c73b15910076398806f003601340028003003a095c2be801b0a0615b427686cf1c221cec01780ad057e01ec055401d80de006c12b806f003600142be85030006020c00e855b00ea00b4617401d89da15f42468065037637dc00e808881071cec002407b89ca38343b6404d8e62013203ad3a701fa12b4832404d800601bc002801b0f862ff2002c06f0006017c015804d012e50dc00281c920c6416c03d81ab005e15e403a8b4b016d01ee5498a8714ea2a0c545801b059a2a3a026c02b219201ba002c02b00be01bc04b943720c6416c002807b00364d6c883807503ce14b4a7088030fd2))) (q (q (ReplayFast.packedGroup 6 0x2442050c73b081900a62d5804f014e028438b88d7005102a601f803d0645028602880550141029e02780552aae501446b848e81430b24284408d878625aa041c6db078901c608e887500e1016e2b3805a80d70b1436b828080c70e9c751406186f21b5c08787511062188c30d87b90679016e0a38535271d002600485aa806308ac018404d807a45c2021c5ef000500ce167924b034245740534031a63e21f2013c6970635008606c82fc80131cc40048027000615f42f78020804f2144001400980c61564004806b01060132004c7310006018c1b980630aba020c2be80210012009c018849b0006006c2f78c8d00b62ccc4e38ae3175e0d5406d40318afa0084001801b0bde2382013c003171e2ca400d85ef1716018456e40098006018c1b980090106018c2ae852d000616bc23a941d08164a141b78c8d0c86009c3ea87d30fd21ffca4894d1027a00cc3648b60804f10c421a83a9011a27ea004c06300d614b42ac855d010615f4010800306e616bca0e836f0012059c6c1819501a6137a004c003191a0dbc2be80210bde16bc1b99561082600c4a188027001257746c183f3214e0c02018cc2f252e010c018408380c65164001406b8036018a018cb450062277a031c7310106018c035855718fd020e031806b0aae02dc0d78c808013137c004819a80d702b42b180b72abe220c0444027890a55cc086802680c701ac287857d0006016493380630111007e00f8082805b007c016409d803e030204cc01f0a6d025e00f87ba8123007c10a408b803e2e62043c01f0c4901de00f80e680eb007c9ee4071803e1a92035c57d00d60162037c2ef05710136026825680d71a1c00140638156538a018c147006101760e1849080b72b840308b30809b3204580806116a1011e1638363029e040a022c57d00e1010e57982f5168500e62109514802f005c745403584c206e2019c0ed02cd00a61ff8744803f007c0198047005100ce00f862f0e6602ba014c01f01421a141ce85b90b7616fc019802900a600fc0208091006a35dc52b8d7d12a225843d181e3254a15344b640358052021c014805100aa00cc00f80a10a1a00e403b80a90b26246a014c01f006600a4045801f017100a600f8d770086011401980a10d0a0e7428193db2462130c014806b07fe18f402d40298d0a007c0268e1b07d600a42dd85bf023204dc0998d211b8a34fc06a8227006a0c14186820d1b41016e01980a10b7616e400f9231009a386c04c93db00ba415405e404d81421f6a022c01f006602842dd85b9008a031404c4045817e007c0bd40399abe02840488041007e00f400f85bb1c3636846f88e85012d00ce00f8b4f017e018c01c8045003e1a141ce86370c5216ec2de806f221201343178733013a0284342869f00b612dc03a81370066506a03ac0a10b7216ec0748d2480df18bc399809d01421a142dc805b01a20372022c62f0e66011404e4063803e16b202ec01f05e64be4037405b81421dfa022c0a10b7616e4302801f01d2386a01cc01f0b5500ce6c184e0803f007c2df8033254a16e4314928503ce16ec3178733263a028412b8605013a226c39d8381256e3642019c0a10c5e1ccc924401f80c618a4349801f0e320324058401f8162018c00f87650b4216942be877300724e6c6c1876501421a1401485bb008a4e749c48b111a2200cc262882518ae544c974401f80c602c42d285a1003e02d405085bb0b7218142be868500520e74314869301924a146c1803927364e9c03a8209162201749cf84c509e6016a064c5a10c5e1ccc05085bb0b72181404e80c90aae1204a008cae8193168431786370d3e360c2b1939d0a562c4458e92fb08e656ca00fc38b16d2032c221836d17ea007a058c0630b4218bc399809d0c52032405081af0b7616e430286850efe52640584063a666018c06b86a10d261a7c9f191d705ce18bc399809d014216e431485bb0c0a038496e836f0ac5038638c80e101d306bca4c40e185ce02843428e0719c610b406ec1af176d035e031862f26661ccc2d1809d047e1cac68a4063a666168c03193e30ed5018e314869300c61c643178733013a028435085b90b7e035c13683011a1e06bc56340d780c64ccc2d1838a80c74ccc050869f0b7616f406b81371b064b741b693cf18fa087c031832b0c19035e31c86a101ae1dcc217954504e20bfc2ae859a81af4ccc2d1838881a30ea43be40c98d261c641b78002817f028448c4077817e1a1201bc4f700ed00ce0198a51006d03160628d750b2235da062c597093902d60218d65016a331a05fc4b3096e3472058c9791c25017602e8684807302c40948d74806700e40198cf2817b385c6ff858d1aed02863a580bd016e04dc20180a10d4216e42dd80bf0a0a01dc2f8823103b102fe96e80b6817b02dc35085b90b76000c46481d8816f492c00140b1825a04ac6b340af86960272050c01b014218bc39984f7015b15f402c40a99d2235d2050c6930ded027e02a804f092902669d28c8e810f003404340978bb224c2048c05500a6182a043c05101f1020e08e82cf262d01f61b7924880f30db4001406f99ba35fa032cf7b061a3dd202ec3e107d237ba02dcd751ab2056c66d404da13e0f6200fd3e70af5005e786816d1f1d005640581770e761cf41444009818a2792001c0030e6201f400b81ab0346) (ReplayFast.packedGroup 6 0x1a405286770072007446681f8802b00bc001875510d21f5c3ee907b0c0e00b4026842700de478c01140058e62016418287310026095c032805d00ea1b742b7802309ca00140368015003e1ecc433958d07aa00b4adc8068802b15f439883050026095c001806f0ca6028c02a800d804a0022002c3790eaa219c3fa801f000a01bc8f4804c8013002401a400b80f600d2004c3890e62029c01880790012066c0cb9545002a04141908017001a163c9f1800a802f2c8439c8072802b00c4004819b00f2029c05d80170055002601b8009004e000c08e86f70029009e111800300660052004c079014e00c40cc8009026602ec00bc09b00cd002601b8009022e036407280170062066401893cf0092057a00bc2af0152005a004c0310332030c0538037014200a400b84f1004e027428580bb00124dca050c031033202a414d80a0815301e446940a7806e017a050c027002a027618d809d03e1026e05282f6805700ac37d8014806f005404d8036813f30bc94c8022813b0d2420183908137047400140198afa000c00c80588013410c00a82f711a614240188008803f16c400f409580860162014c0290711024e1b680348037017416280728027004c00d408f8026025201fc013007d0116009804480b3004c02c408d80263012044c0130dc1012600980488103004ca12407d8026324203ac01318b901ce0098b1e80df004c650406d80262fea034c01314b101960098cb880bb004c5b54057802631fa026c013195500be0098bb6805b004c5024023802630b2010c0130111007e24c86b70099004e00980230005006604880188037576465c40198e6211b400d84f70031006e03880088033000c4688088802b4924009c1a5014200540098065140d004e0098015005e006c5b68355061e30bc001836f191a17a402e8ca28027004c00ac6e30005004e5dc93210005003e0d580310316063c016800f053e004c08a80350e62000c163836f00f60052009c0130346000c00f801901b20bfa00cc1a30006007c007831a802701a40c581ab0346069c00c8003022e039400980d90042424c1b7804900d90066001818b0346045c07180d90356063c018800f005a00648d68731058e017c14f810b02ed00660c581a3022e03940d5805f06de1cc400c92f100c500660c587310346045c07281ab0896094a007c18f031606ac01881a3034e00d40348731000604741b6807101b2045c00f801900260bfc114931f036e423c0f180af004a4dc402b85fb20d218fc1f883fb001e11cc129806e80e300d4038800280d3000c0d58035022a00cc1b780928043007c010402d806a000c034802d0836069c07a81ab03160dbc2b28d83015900b60d5818b06de01a43988709023a40ec0168033249101a639881a300e2007c0d5805f06da063c0c5803100e600cc06c811705fe004c05780c7053e06c4034828680e706ac03e407183561cc41b7811d006e4922034c0690ade28ea037cfed04ad007600e8473091901a652485671485018627b8068809b1c0c19840418ad6018200fc69d003d00d61c180310709004600881f48063000c0d5837f00620b3c17790d70e62017c020924906e600d2020c775026a0274026809a806b0dfc01885e9023a416c9428617006a189c0c7804080630474053803103561cc458482570e762c82020c37f20b608bc85182a7013d00c603781ab008204d4001837f060a0abc01883730156360c04780f90102037c024406f80de0104001830506fe01c400d80a90be202bc046807280e302c403a82b10356010409a800306fe01c492440b18cea01d2057c28d214501d603a84be80e7360c039407586fe010409a8003023a0bbc34e807480df0334001837f246e4824168806e81574ec4020404d8056013437d404183560dfc00180b3008202ac04940ad811e0952055d05b06e616a2020c1a10082492a053c0a70ded02a61a48697014f010437a408181fa020204fd2a7097d01c682d8070812b1dfc61740718b5203e400c876900e10236046835906aa2812046c9b506c22daa040cfcd01fa3cf41868fe6806f00dc37b407b806e492a038c2d50be101a60d5800880cb0dcc00140638afa06d4640856718bd00fe252803f0aca431202ac60303ba5062000c00100e10026000800880a7000434340478002011a028c00101dd00960008024809f0004193404d80021e12020c001079100fe0008424807b0004067403b80021c72015c001010100a6000883a802f0004416401180021f8a007c0010f9d0036006851d00c9003604a8f268017005c03d830b00d1000601d8041005211ac006800b001e00440c3802b000202b402f4001800200fc2b6803c807f00ac49a4001800200ac056805f0036013412b403d80760104014846b122200f40318003005600fc12d80a9011a23147e983111d610006001803b008200a4235802b009e000492f8058809f15f439886ee805702b4015404d8e762622015c2ab00560144027800300a601549a9841506c642b439a86ee8057013402880550fd500a6028804f00a60154055802b0052124c04f892d26a6029c20a4029805602ac05780290b420132057c02b0b4e0132015c0ab000600ac990809e8057000c2be9459005502ae05580ad83564c02055c04f00aa124c82186ee814f010401d8003282647ea046c935011a)) (q (ReplayFast.packedGroup 4 0x43af8091009e04f4584840916b1003e00089f5257e214c843828500be1cc4001800f094a1d7c0488087027a202c1eb8b58801f1cc46498003000231a40078b5906f614f2007c0870952129c02340058aa60006000873100c900060028001001e0172000c01100fa000402b80050082010c03940118022000c2f780048023001403082570e62004c002800f80a6000a000c001000a12943848003023a0264039800f00ca073404486d700ba006c3af808b027a0b4c1408069007601b4333872d10ca4134479922b005a0d340389258801f1c2400284a50132047400081230cea1d7c04b807701020544169800f0cda224a007c06900e601340df90fc8003012c00280010cea01a411d904300da19ac19684a50e12000c3af8099027a01cc040882f0f6a1e54413872f009a07bc04184590529000600284a50e12019400c807d0ae201b4829905702a20534001811d011600041698011007e0f3c028843f032211aa004c059064215f40078008800b001403980032156003c0228008800b005403290f5000900560028075002a015c00b807d003a01a41be810f0ea2000c29a861d058d007600292370005005e390857d00b10056236800580ea0c1402e873100ca004c1bc8257000a00bc022807d0ade0f9402b801500da0234210813d00d6) (q (ReplayFast.packedGroup 3 0x1c0298c5e800f281c00280010986001c5b681cd058e018c640813d06c20cd2003c00509860004503864d023a15142be86b306ae08e4393885b10b2214c3c687e90ffe49a43d880ed073a016c6408007001212d411490a30386412c12e8bb9010a106c3299501089a1004006400780021acc00285450e4e21643f4926910a6421c42d878d04720d5c19684990c9a15f437e8b21061e0b1400f92411042328c98e8161284e458a002c0050e62000c02c809500a6000c9338731004100160028079006900160078a4b000227d41b0864d000a1acc02f87310006324c0088c69000e2f9c01e8b090dda014c5ac40118006) (ReplayFast.packedGroup 1 0x30afa01fc00180010e620184047400380021cc404f40018e62000400287390006024c0038c5f0bde0024005830e8013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32343 : (runProg 6 (evenMask 217) (s32343,get4 s32343 0) p32343).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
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
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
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
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5969 := (m.poolC false [5, 15] [48] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6017 := (m.poolC false [5, 46] [48] 0 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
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
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h14 h56 h64 h78 h79 h92 h95 h96 h106 h111 h120 h123
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s32343 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3735,(R Z7756 u111 111),(R u1 Z18 1)⟩,⟨Z954,Z5186,Z954,Z954⟩,⟨(R u68 Z1863 68),(R Z5753 u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2706,(R Z6661 u111 111),Z2706,Z2706⟩⟩,⟨⟨(R u65 Z219 65),Z4141,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1127,Z5362,Z1127,Z1127⟩,⟨Z2058,(R (R Z5834 u56 56) u120 120),Z2058,Z2058⟩,⟨(R u57 Z2918 57),(R Z6845 u111 111),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z493,Z4508,Z493,Z493⟩,⟨Z1339,(R (R Z5484 u56 56) u120 120),Z1339,Z1339⟩,⟨Z2287,Z6102,Z2287,Z2287⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7132,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u14 Z674 14),(R (R Z4716 u56 56) u120 120),(R u14 Z674 14),(R u14 Z674 14)⟩,⟨(R u96 (R (R Z1653 u92 92) u95 95) 96),(R Z5663 u106 106),(R u96 (R (R Z1653 u92 92) u95 95) 96),(R u96 (R (R Z1653 u92 92) u95 95) 96)⟩,⟨(R u64 Z2457 64),(R Z6358 u92 92),(R u64 Z2457 64),(R u64 Z2457 64)⟩,⟨Z3500,(R Z7444 u95 95),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z35,Z3784,(R Z7840 u111 111),Z35⟩,⟨(R u4 Z986 4),Z5227,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1911 117),(R Z5773 u106 106),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2732 53),Z6718,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u79 Z321 79),Z4258,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨(R Z1177 u95 95),(R Z5381 u106 106),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u57 Z2095 57),(R (R Z5858 u56 56) u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2943 121),(R Z6892 u95 95),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z555 4),(R (R (R Z4574 u56 56) u106 106) u120 120),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R (R Z1392 u92 92) u95 95) u123 123),(R (R Z5505 u56 56) u120 120),(R (R (R Z1392 u92 92) u95 95) u123 123),(R (R (R Z1392 u92 92) u95 95) u123 123)⟩,⟨Z2330,Z6154,Z2330,Z2330⟩,⟨Z3211,(R Z7170 u111 111),Z3211,Z3211⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z5087,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1718,Z5685,Z1718,Z1718⟩,⟨Z2491,Z6434,Z2491,Z2491⟩,⟨Z3570,Z7484,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3837,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1056 117),Z5283,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1964,Z5795,Z1964,Z1964⟩,⟨(R u117 Z2752 117),Z6765,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z365 68),Z4346,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u57 Z1244 57),Z5410,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2162,Z5962,Z2162,Z2162⟩,⟨(R u121 Z2976 121),Z7063,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u14 Z606 14),Z4630,(R u14 Z606 14),(R u14 Z606 14)⟩,⟨Z1481,(R Z5544 u106 106),Z1481,Z1481⟩,⟨(R u14 Z2358 14),(R Z6222 u111 111),(R u14 Z2358 14),(R u14 Z2358 14)⟩,⟨(R u64 (R (R Z3290 u32 32) u56 56) 64),(R Z7280 u111 111),(R u64 (R (R Z3290 u32 32) u56 56) 64),(R u64 (R (R Z3290 u32 32) u56 56) 64)⟩⟩,⟨⟨Z859,Z5129,Z859,Z859⟩,⟨Z1776,(R Z5709 u106 106),Z1776,Z1776⟩,⟨Z2560,(R Z6512 u92 92),Z2560,Z2560⟩,⟨Z3633,Z7574,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3880,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1103,Z5312,Z1103,Z1103⟩,⟨Z2009,Z5814,Z2009,Z2009⟩,⟨(R u53 Z2817 53),(R Z6790 u111 111),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4407 u56 56) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1282,(R (R Z5450 u56 56) u120 120),Z1282,Z1282⟩,⟨(R (R Z2241 u111 111) u123 123),(R Z6018 u111 111),(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,⟨(R u64 Z3058 64),Z7089,(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩,⟨⟨(R u14 Z657 14),Z4676,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u14 Z1520 14),(R (R Z5573 u56 56) u120 120),(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨(R (R Z2397 u78 78) u106 106),Z6294,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨Z3385,(R Z7353 u95 95),Z3385,Z3385⟩⟩,⟨⟨Z911,(R Z5155 u106 106),Z911,Z911⟩,⟨(R u4 Z1822 4),Z5729,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2649,(R Z6586 u95 95),Z2649,Z2649⟩,⟨Z3691,(R Z7693 u92 92),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3741,Z7764,(R u65 Z23 65)⟩,⟨Z964,Z5191,Z964,Z964⟩,⟨(R u53 Z1877 53),(R (R (R Z5757 u56 56) u106 106) u120 120),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R Z2715 u120 120),Z6673,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R u14 Z237 14),Z4161,(R u14 Z237 14),(R u14 Z237 14)⟩,⟨Z1135,Z5366,Z1135,Z1135⟩,⟨Z2067,(R (R Z5839 u56 56) u120 120),Z2067,Z2067⟩,⟨(R u57 Z2926 57),(R Z6852 u95 95),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z523,Z4526,Z523,Z523⟩,⟨Z1346,(R (R Z5490 u56 56) u120 120),Z1346,Z1346⟩,⟨(R Z2292 u106 106),Z6118,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7137 u95 95),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u14 Z678 14),(R (R Z4720 u56 56) u120 120),(R u14 Z678 14),(R u14 Z678 14)⟩,⟨(R (R u96 (R (R Z1657 u92 92) u95 95) 96) u128 128),(R (R (R Z5668 u56 56) u106 106) u120 120),(R (R u96 (R (R Z1657 u92 92) u95 95) 96) u128 128),(R (R u96 (R (R Z1657 u92 92) u95 95) 96) u128 128)⟩,⟨Z2461,Z6378,Z2461,Z2461⟩,⟨Z3527,(R Z7450 u111 111),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3793,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z999 68),Z5233,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1924,(R Z5782 u106 106),Z1924,Z1924⟩,⟨(R u117 Z2738 117),Z6733,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z334,Z4285,Z334,Z334⟩,⟨Z1182,Z5389,Z1182,Z1182⟩,⟨(R u121 Z2125 121),(R (R Z5863 u56 56) u120 120),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2947 57),Z6940,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4584 u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1415 u32 32),(R Z5522 u106 106),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2346,Z6174,Z2346,Z2346⟩,⟨(R u64 Z3220 64),Z7198,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u79 Z793 79),Z5100,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1729,Z5691,Z1729,Z1729⟩,⟨(R Z2502 u111 111),Z6470,(R Z2502 u111 111),(R Z2502 u111 111)⟩,⟨Z3581,Z7510,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3854,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1064 117),Z5291,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1971,Z5800,Z1971,Z1971⟩,⟨(R u53 Z2760 53),(R Z6770 u95 95),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z372 68),Z4362,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u57 Z1251 57),(R (R Z5414 u56 56) u120 120),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2198,Z5974,Z2198,Z2198⟩,⟨(R Z2998 u106 106),Z7068,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨Z619,(R (R Z4636 u56 56) u120 120),Z619,Z619⟩,⟨Z1498,(R Z5550 u106 106),Z1498,Z1498⟩,⟨Z2362,Z6242,Z2362,Z2362⟩,⟨Z3323,(R Z7296 u92 92),Z3323,Z3323⟩⟩,⟨⟨Z873,Z5137,Z873,Z873⟩,⟨Z1789,(R Z5716 u106 106),Z1789,Z1789⟩,⟨Z2585,(R Z6526 u92 92),Z2585,Z2585⟩,⟨Z3644,(R Z7586 u92 92),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3884,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1110,Z5326,Z1110,Z1110⟩,⟨(R Z2024 u111 111),(R (R Z5819 u56 56) u120 120),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u53 Z2821 53),(R Z6803 u111 111),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z431 65),Z4418,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1300,Z5456,Z1300,Z1300⟩,⟨Z2245,Z6042,Z2245,Z2245⟩,⟨(R u64 Z3070 64),(R Z7098 u95 95),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u14 Z661 14),(R (R Z4694 u56 56) u120 120),(R u14 Z661 14),(R u14 Z661 14)⟩,⟨Z1531,(R (R Z5581 u56 56) u120 120),Z1531,Z1531⟩,⟨Z2403,Z6310,Z2403,Z2403⟩,⟨Z3430,(R Z7366 u95 95),Z3430,Z3430⟩⟩,⟨⟨Z916,Z5162,Z916,Z916⟩,⟨(R u4 Z1833 4),Z5736,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2665 u123 123),(R Z6618 u111 111),(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3710,(R (R Z7715 u92 92) u111 111),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3756,(R Z7780 u95 95),(R u65 Z27 65)⟩,⟨Z969,Z5206,Z969,Z969⟩,⟨(R u53 Z1888 53),(R Z5761 u106 106),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2722 53),(R Z6679 u111 111),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z275 u78 78),Z4178,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1152,Z5371,Z1152,Z1152⟩,⟨(R Z2080 u120 120),(R (R Z5848 u56 56) u120 120),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 Z2931 121),Z6859,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u79 Z531 79),(R (R Z4540 u56 56) u120 120),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1358,Z5496,Z1358,Z1358⟩,⟨Z2299,Z6130,Z2299,Z2299⟩,⟨Z3183,Z7148,Z3183,Z3183⟩⟩,⟨⟨(R u79 Z742 79),Z5072,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u65 Z1689 65),Z5672,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u64 Z2466 64),Z6394,(R u64 Z2466 64),(R u64 Z2466 64)⟩,⟨Z3534,(R Z7459 u95 95),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3801,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1012 68),Z5266,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1945,(R Z5786 u106 106),Z1945,Z1945⟩,⟨(R u117 Z2743 117),Z6738,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4298 u56 56) u120 120),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u96 Z1213 96),Z5395,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2145,Z5867,Z2145,Z2145⟩,⟨(R u57 Z2951 57),(R (R Z7006 u95 95) u111 111),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4604,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1450,(R (R Z5528 u56 56) u120 120),Z1450,Z1450⟩,⟨Z2350,(R Z6190 u92 92),Z2350,Z2350⟩,⟨(R (R (R (R Z3260 u95 95) u111 111) u123 123) u128 128),(R Z7224 u111 111),(R (R (R (R Z3260 u95 95) u111 111) u123 123) u128 128),(R (R (R (R Z3260 u95 95) u111 111) u123 123) u128 128)⟩⟩,⟨⟨(R u1 Z814 1),Z5106,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1744,Z5697,Z1744,Z1744⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6482 u111 111),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3591,(R Z7522 u95 95),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3868,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1076,Z5302,Z1076,Z1076⟩,⟨Z1975,Z5804,Z1975,Z1975⟩,⟨(R u117 Z2784 117),Z6777,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z379 68),Z4374,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u121 Z1268 121),Z5423,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2213,Z5990,Z2213,Z2213⟩,⟨(R u57 Z3003 57),(R Z7073 u95 95),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u79 Z640 79),Z4656,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u14 Z1506 14),(R (R Z5562 u56 56) u120 120),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R u14 Z2366 14),(R Z6258 u95 95),(R u14 Z2366 14),(R u14 Z2366 14)⟩,⟨Z3337,Z7303,Z3337,Z3337⟩⟩,⟨⟨Z888,(R (R Z5144 u56 56) u120 120),Z888,Z888⟩,⟨Z1803,Z5720,Z1803,Z1803⟩,⟨Z2609,Z6556,Z2609,Z2609⟩,⟨Z3665,(R Z7603 u95 95),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3889,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1116,Z5338,Z1116,Z1116⟩,⟨(R Z2028 u111 111),(R (R Z5824 u56 56) u120 120),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u117 Z2845 117),(R Z6829 u92 92),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u14 Z453 14),Z4482,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1311,(R Z5466 u106 106),Z1311,Z1311⟩,⟨Z2264,(R Z6058 u92 92),Z2264,Z2264⟩,⟨Z3092,(R (R Z7119 u92 92) u95 95),Z3092,Z3092⟩⟩,⟨⟨(R u14 Z665 14),Z4708,(R u14 Z665 14),(R u14 Z665 14)⟩,⟨(R u96 Z1541 96),Z5586,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2409,Z6326,Z2409,Z2409⟩,⟨Z3458,Z7401,Z3458,Z3458⟩⟩,⟨⟨Z938,Z5170,Z938,Z938⟩,⟨(R u68 Z1848 68),Z5741,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2681,Z6638,Z2681,Z2681⟩,⟨Z3716,(R (R Z7730 u92 92) u111 111),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3778,Z7804,(R u65 Z31 65)⟩,⟨(R u4 Z978 4),Z5217,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1903 117),(R Z5767 u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2726 53),(R Z6692 u111 111),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z281,Z4248,Z281,Z281⟩,⟨Z1158,(R Z5376 u106 106),Z1158,Z1158⟩,⟨(R u57 Z2086 57),(R (R Z5853 u56 56) u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2939 121),Z6876,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z546,(R Z4562 u106 106),Z546,Z546⟩,⟨Z1381,Z5500,Z1381,Z1381⟩,⟨Z2319,Z6146,Z2319,Z2319⟩,⟨(R Z3206 u128 128),(R Z7164 u111 111),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R (R (R u79 Z755 79) u95 95) u111 111),Z5080,(R (R (R u79 Z755 79) u95 95) u111 111),(R (R (R u79 Z755 79) u95 95) u111 111)⟩,⟨(R u65 Z1700 65),Z5678,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u64 Z2471 64),Z6418,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3563,Z7479,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3823,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1032 53),(R Z5276 u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1950,Z5790,Z1950,Z1950⟩,⟨(R u117 Z2748 117),Z6744,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z351 4),Z4310,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1231 u120 120),Z5402,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2157,(R (R Z5871 u56 56) u120 120),Z2157,Z2157⟩,⟨(R u57 Z2955 57),Z7055,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4614,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1471,Z5534,Z1471,Z1471⟩,⟨Z2354,Z6210,Z2354,Z2354⟩,⟨(R u64 Z3267 64),Z7253,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R u65 Z843 65),Z5113,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1762 u106 106),(R (R Z5704 u56 56) u120 120),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6498 u92 92) u95 95),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3596,Z7527,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3876,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1098,(R (R Z5308 u56 56) u120 120),Z1098,Z1098⟩,⟨Z1995,Z5809,Z1995,Z1995⟩,⟨(R u117 Z2788 117),(R Z6784 u95 95),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z415 65),Z4396,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1276 121),Z5429,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2236 u111 111) u123 123),Z6009,(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,⟨(R u57 Z3013 57),Z7080,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u14 Z653 14),(R (R Z4660 u56 56) u120 120),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u14 Z1510 14),(R (R Z5568 u56 56) u120 120),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨Z2377,Z6274,Z2377,Z2377⟩,⟨Z3353,Z7316,Z3353,Z3353⟩⟩,⟨⟨Z901,(R Z5148 u106 106),Z901,Z901⟩,⟨Z1814,Z5724,Z1814,Z1814⟩,⟨Z2623,(R Z6570 u95 95),Z2623,Z2623⟩,⟨Z3677,(R Z7658 u95 95),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z212 65),Z4126,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1123,Z5355,Z1123,Z1123⟩,⟨(R Z2051 u56 56),Z5830,(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R Z2857 u120 120),(R Z6839 u95 95),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z4498 u56 56) u120 120),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R Z1335 u92 92),Z5473,(R Z1335 u92 92),(R Z1335 u92 92)⟩,⟨Z2275,Z6082,Z2275,Z2275⟩,⟨(R (R Z3102 u92 92) u123 123),(R (R Z7125 u92 92) u111 111),(R (R Z3102 u92 92) u123 123),(R (R Z3102 u92 92) u123 123)⟩⟩,⟨⟨(R u14 Z669 14),(R (R Z4712 u56 56) u120 120),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨Z1566,Z5656,Z1566,Z1566⟩,⟨Z2418,(R Z6338 u111 111),Z2418,Z2418⟩,⟨Z3488,(R Z7434 u92 92),Z3488,Z3488⟩⟩,⟨⟨Z947,Z5177,Z947,Z947⟩,⟨(R u68 Z1857 68),(R (R Z5747 u56 56) u120 120),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2694,Z6654,Z2694,Z2694⟩,⟨Z3722,(R Z7737 u95 95),Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3737,Z7759,(R u65 Z20 65)⟩,⟨Z956,(R (R Z5187 u56 56) u120 120),Z956,Z956⟩,⟨(R u68 Z1864 68),(R Z5754 u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2707,(R Z6662 u111 111),Z2707,Z2707⟩⟩,⟨⟨Z225,Z4142,Z225,Z225⟩,⟨Z1128,(R Z5363 u106 106),Z1128,Z1128⟩,⟨Z2060,Z5835,Z2060,Z2060⟩,⟨(R u57 Z2920 57),Z6846,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z514 u15 15),Z4510,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R Z1340 u92 92),Z5486,(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R Z2289 u106 106),Z6106,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7133,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u14 Z675 14),(R (R Z4717 u56 56) u120 120),(R u14 Z675 14),(R u14 Z675 14)⟩,⟨(R (R u96 (R (R Z1654 u92 92) u95 95) 96) u128 128),(R Z5664 u106 106),(R (R u96 (R (R Z1654 u92 92) u95 95) 96) u128 128),(R (R u96 (R (R Z1654 u92 92) u95 95) 96) u128 128)⟩,⟨Z2458,Z6362,Z2458,Z2458⟩,⟨Z3503,Z7447,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3786,(R Z7843 u111 111),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z987 4),Z5228,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1913 117),(R (R (R Z5775 u56 56) u106 106) u120 120),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2735 53),(R Z6722 u95 95),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u79 Z322 79),Z4265,(R u79 Z322 79),(R u79 Z322 79)⟩,⟨(R Z1179 u95 95),Z5383,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R u57 Z2097 57),(R (R Z5859 u56 56) u120 120),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2944 121),(R Z6914 u111 111),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z557 4),(R (R (R Z4575 u56 56) u106 106) u120 120),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R Z1393 u95 95) u123 123),Z5506,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R Z2342 u111 111),(R Z6158 u111 111),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u64 Z3216 64),Z7189,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R Z5092 u106 106),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z1720,Z5686,Z1720,Z1720⟩,⟨Z2493,(R Z6438 u111 111),Z2493,Z2493⟩,⟨Z3572,(R Z7486 u111 111),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3839,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u117 Z1058 117),Z5284,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1965,Z5796,Z1965,Z1965⟩,⟨Z2753,Z6766,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4354 u56 56) u120 120),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u57 Z1245 57),Z5411,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2189,Z5966,Z2189,Z2189⟩,⟨(R u121 Z2977 121),Z7064,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u14 Z607 14),(R (R Z4633 u56 56) u120 120),(R u14 Z607 14),(R u14 Z607 14)⟩,⟨(R Z1495 u95 95),(R (R (R Z5547 u56 56) u106 106) u120 120),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2359,Z6226,Z2359,Z2359⟩,⟨Z3317,(R Z7287 u111 111),Z3317,Z3317⟩⟩,⟨⟨Z864,Z5130,Z864,Z864⟩,⟨Z1782,(R Z5711 u106 106),Z1782,Z1782⟩,⟨Z2576,(R Z6514 u92 92),Z2576,Z2576⟩,⟨Z3637,Z7576,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3881,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1104,Z5313,Z1104,Z1104⟩,⟨Z2010,Z5815,Z2010,Z2010⟩,⟨(R u53 Z2818 53),Z6791,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4408 u56 56) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1288,Z5451,Z1288,Z1288⟩,⟨Z2242,Z6022,Z2242,Z2242⟩,⟨(R u64 Z3059 64),Z7091,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨(R u14 Z658 14),(R (R Z4678 u56 56) u120 120),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R u96 Z1527 96),Z5575,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R (R Z2399 u78 78) u106 106),Z6298,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨Z3422,Z7357,Z3422,Z3422⟩⟩,⟨⟨Z913,(R Z5156 u106 106),Z913,Z913⟩,⟨(R u4 Z1825 4),Z5730,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2660 u123 123),(R (R Z6589 u95 95) u111 111),(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨Z3696,(R (R Z7694 u92 92) u111 111),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3750,(R Z7766 u111 111),(R u65 Z24 65)⟩,⟨Z966,Z5192,Z966,Z966⟩,⟨(R u53 Z1879 53),(R Z5758 u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2716,Z6674,Z2716,Z2716⟩⟩,⟨⟨(R u14 Z243 14),Z4164,(R u14 Z243 14),(R u14 Z243 14)⟩,⟨Z1137,Z5367,Z1137,Z1137⟩,⟨Z2071,Z5842,Z2071,Z2071⟩,⟨(R u57 Z2927 57),(R (R Z6853 u95 95) u111 111),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u79 Z525 79),(R (R Z4537 u56 56) u120 120),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1347,Z5493,Z1347,Z1347⟩,⟨Z2293,Z6122,Z2293,Z2293⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7141 u95 95),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u79 Z732 79),Z4722,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R (R u96 (R Z1658 u92 92) 96) u128 128),(R Z5669 u106 106),(R (R u96 (R Z1658 u92 92) 96) u128 128),(R (R u96 (R Z1658 u92 92) 96) u128 128)⟩,⟨(R u64 Z2462 64),Z6382,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3530,Z7451,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3795,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1002 68),Z5234,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1931,(R (R (R Z5783 u56 56) u106 106) u120 120),Z1931,Z1931⟩,⟨(R u117 Z2740 117),Z6734,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z335 4),Z4286,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1183,Z5391,Z1183,Z1183⟩,⟨(R u121 Z2126 121),(R (R Z5864 u56 56) u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2948 57),Z6967,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4590,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1419 u32 32),Z5523,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R Z2347 u111 111),Z6178,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u64 Z3221 64),Z7205,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z5103,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1734,Z5692,Z1734,Z1734⟩,⟨(R (R Z2503 u111 111) u128 128),Z6472,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,⟨Z3585,(R Z7514 u92 92),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3859,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u117 Z1065 117),(R (R Z5294 u56 56) u120 120),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1972,Z5801,Z1972,Z1972⟩,⟨(R u53 Z2761 53),Z6774,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z373 68),Z4364,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u57 Z1253 57),Z5416,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2207,Z5978,Z2207,Z2207⟩,⟨(R u57 Z3000 57),Z7069,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u79 Z637 79),Z4638,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R Z1499 u95 95),Z5552,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u14 Z2363 14),Z6246,(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨Z3325,Z7297,Z3325,Z3325⟩⟩,⟨⟨Z882,(R Z5138 u106 106),Z882,Z882⟩,⟨Z1792,Z5717,Z1792,Z1792⟩,⟨Z2601,Z6546,Z2601,Z2601⟩,⟨Z3647,(R Z7588 u95 95),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3885,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1113,Z5328,Z1113,Z1113⟩,⟨(R Z2025 u111 111),Z5821,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u53 Z2822 53),(R Z6809 u95 95),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z436,Z4470,Z436,Z436⟩,⟨Z1302,(R (R Z5460 u56 56) u120 120),Z1302,Z1302⟩,⟨Z2246,Z6046,Z2246,Z2246⟩,⟨(R u64 Z3071 64),Z7103,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u14 Z662 14),(R (R Z4696 u56 56) u120 120),(R u14 Z662 14),(R u14 Z662 14)⟩,⟨Z1535,(R (R Z5582 u56 56) u120 120),Z1535,Z1535⟩,⟨Z2404,(R Z6314 u95 95),Z2404,Z2404⟩,⟨Z3451,(R (R Z7367 u95 95) u111 111),Z3451,Z3451⟩⟩,⟨⟨Z917,Z5163,Z917,Z917⟩,⟨(R u4 Z1834 4),Z5737,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2666,Z6630,Z2666,Z2666⟩,⟨Z3712,(R (R Z7720 u92 92) u111 111),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3763,(R (R Z7784 u95 95) u111 111),(R u65 Z28 65)⟩,⟨Z970,Z5207,Z970,Z970⟩,⟨(R u53 Z1891 53),(R Z5762 u106 106),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2723 53),Z6682,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R Z276 u78 78),Z4182,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1153,Z5372,Z1153,Z1153⟩,⟨(R Z2081 u120 120),(R (R Z5849 u56 56) u120 120),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z2932 121),(R Z6860 u111 111),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u79 Z532 79),Z4547,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1363,Z5497,Z1363,Z1363⟩,⟨Z2306,(R Z6133 u95 95),Z2306,Z2306⟩,⟨Z3203,Z7159,Z3203,Z3203⟩⟩,⟨⟨(R (R u79 Z752 79) u95 95),Z5074,(R (R u79 Z752 79) u95 95),(R (R u79 Z752 79) u95 95)⟩,⟨(R u65 Z1692 65),Z5673,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2467,Z6402,Z2467,Z2467⟩,⟨Z3536,Z7474,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3806,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1015 68),Z5267,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1946,(R Z5787 u106 106),Z1946,Z1946⟩,⟨(R u117 Z2744 117),(R Z6739 u95 95),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4300 u56 56) u120 120),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u96 Z1216 96),Z5396,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2147,Z5868,Z2147,Z2147⟩,⟨(R u57 Z2952 57),(R Z7031 u111 111),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4606 u56 56) u120 120),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1458,Z5529,Z1458,Z1458⟩,⟨Z2351,Z6194,Z2351,Z2351⟩,⟨(R (R (R Z3261 u95 95) u111 111) u128 128),(R Z7238 u92 92),(R (R (R Z3261 u95 95) u111 111) u128 128),(R (R (R Z3261 u95 95) u111 111) u128 128)⟩⟩,⟨⟨(R u1 Z819 1),Z5108,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1750,(R (R Z5698 u56 56) u120 120),Z1750,Z1750⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6486,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3593,Z7523,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3873,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1082,(R (R Z5303 u56 56) u120 120),Z1082,Z1082⟩,⟨Z1976,Z5806,Z1976,Z1976⟩,⟨(R u117 Z2785 117),Z6780,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z387,(R Z4382 u106 106),Z387,Z387⟩,⟨(R u121 Z1270 121),Z5424,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2215,(R Z5994 u95 95),Z2215,Z2215⟩,⟨(R u57 Z3010 57),Z7077,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u79 Z641 79),(R (R Z4657 u56 56) u120 120),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1507,Z5564,Z1507,Z1507⟩,⟨(R u14 Z2367 14),Z6266,(R u14 Z2367 14),(R u14 Z2367 14)⟩,⟨Z3341,(R Z7304 u111 111),Z3341,Z3341⟩⟩,⟨⟨Z895,Z5145,Z895,Z895⟩,⟨Z1805,(R (R Z5721 u56 56) u120 120),Z1805,Z1805⟩,⟨Z2610,(R Z6557 u111 111),Z2610,Z2610⟩,⟨Z3671,(R Z7615 u111 111),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z3959 u56 56) u120 120),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1117,Z5339,Z1117,Z1117⟩,⟨(R Z2029 u111 111),Z5825,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u117 Z2846 117),(R (R Z6830 u92 92) u95 95),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z456,Z4485,Z456,Z456⟩,⟨Z1312,(R (R (R Z5469 u56 56) u106 106) u120 120),Z1312,Z1312⟩,⟨Z2267,Z6074,Z2267,Z2267⟩,⟨(R (R Z3099 u123 123) u128 128),(R Z7120 u92 92),(R (R Z3099 u123 123) u128 128),(R (R Z3099 u123 123) u128 128)⟩⟩,⟨⟨(R u14 Z666 14),(R (R Z4709 u56 56) u120 120),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨Z1544,(R Z5653 u106 106),Z1544,Z1544⟩,⟨Z2412,Z6328,Z2412,Z2412⟩,⟨Z3469,(R Z7412 u92 92),Z3469,Z3469⟩⟩,⟨⟨Z940,Z5171,Z940,Z940⟩,⟨(R u68 Z1851 68),Z5742,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2690,(R Z6642 u111 111),Z2690,Z2690⟩,⟨Z3718,(R Z7733 u95 95),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3780,(R Z7827 u111 111),(R u65 Z32 65)⟩,⟨(R u4 Z980 4),(R (R Z5218 u56 56) u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1905 117),(R Z5768 u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2728 53),Z6694,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z303 u15 15),Z4252,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1161,(R (R (R Z5378 u56 56) u106 106) u120 120),Z1161,Z1161⟩,⟨(R u57 Z2089 57),Z5854,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2940 121),(R Z6878 u111 111),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4564 u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R (R Z1389 u92 92) u95 95) u123 123),Z5502,(R (R (R Z1389 u92 92) u95 95) u123 123),(R (R (R Z1389 u92 92) u95 95) u123 123)⟩,⟨Z2320,Z6149,Z2320,Z2320⟩,⟨(R Z3207 u128 128),Z7165,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R (R (R u79 Z756 79) u95 95) u111 111),Z5081,(R (R (R u79 Z756 79) u95 95) u111 111),(R (R (R u79 Z756 79) u95 95) u111 111)⟩,⟨Z1706,Z5679,Z1706,Z1706⟩,⟨Z2472,Z6422,Z2472,Z2472⟩,⟨Z3566,(R Z7480 u111 111),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3830,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1038 53),Z5277,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1952,(R (R Z5792 u56 56) u120 120),Z1952,Z1952⟩,⟨(R u117 Z2749 117),(R Z6745 u111 111),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z352 4),Z4314,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1235,(R (R Z5404 u56 56) u120 120),Z1235,Z1235⟩,⟨Z2158,Z5872,Z2158,Z2158⟩,⟨(R u57 Z2956 57),(R Z7057 u92 92),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z595 u92 92),Z4618,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1472,(R (R Z5538 u56 56) u120 120),Z1472,Z1472⟩,⟨(R u14 Z2355 14),Z6212,(R u14 Z2355 14),(R u14 Z2355 14)⟩,⟨(R u64 Z3270 64),(R Z7254 u111 111),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R u65 Z845 65),Z5114,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1763 u106 106),Z5706,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6502 u92 92),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3613,(R Z7537 u95 95),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3877,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1100,(R (R Z5309 u56 56) u120 120),Z1100,Z1100⟩,⟨Z1998,(R (R Z5811 u56 56) u120 120),Z1998,Z1998⟩,⟨(R u117 Z2789 117),Z6787,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z418 65),Z4398,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1277 121),Z5430,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2238 u111 111) u123 123),Z6010,(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,⟨(R u57 Z3014 57),Z7085,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u14 Z654 14),Z4670,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u14 Z1517 14),Z5570,(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨Z2382,Z6278,Z2382,Z2382⟩,⟨Z3355,(R Z7323 u95 95),Z3355,Z3355⟩⟩,⟨⟨Z903,(R Z5149 u106 106),Z903,Z903⟩,⟨Z1815,Z5725,Z1815,Z1815⟩,⟨Z2634,(R Z6574 u95 95),Z2634,Z2634⟩,⟨Z3683,(R (R Z7688 u92 92) u95 95),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z213 65),Z4130,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1124,Z5356,Z1124,Z1124⟩,⟨(R Z2054 u56 56),Z5831,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z2914 57),Z6840,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4500 u56 56) u120 120),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R Z1336 u92 92),(R (R Z5477 u56 56) u120 120),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2276,Z6086,Z2276,Z2276⟩,⟨(R (R (R Z3103 u92 92) u123 123) u128 128),(R Z7128 u95 95),(R (R (R Z3103 u92 92) u123 123) u128 128),(R (R (R Z3103 u92 92) u123 123) u128 128)⟩⟩,⟨⟨(R u14 Z670 14),(R (R Z4713 u56 56) u120 120),(R u14 Z670 14),(R u14 Z670 14)⟩,⟨Z1568,(R (R Z5659 u56 56) u120 120),Z1568,Z1568⟩,⟨(R Z2423 u15 15),(R Z6340 u111 111),(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3489,(R (R Z7435 u92 92) u95 95),Z3489,Z3489⟩⟩,⟨⟨Z948,(R (R Z5179 u56 56) u120 120),Z948,Z948⟩,⟨(R u68 Z1859 68),(R (R Z5748 u56 56) u120 120),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2695,Z6656,Z2695,Z2695⟩,⟨Z3725,(R (R Z7738 u95 95) u111 111),Z3725,Z3725⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3738,(R Z7760 u111 111),(R u65 Z21 65)⟩,⟨Z958,(R (R Z5188 u56 56) u120 120),Z958,Z958⟩,⟨Z1871,(R Z5755 u106 106),Z1871,Z1871⟩,⟨(R Z2713 u120 120),(R Z6664 u111 111),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨Z228,(R Z4150 u106 106),Z228,Z228⟩,⟨Z1129,Z5364,Z1129,Z1129⟩,⟨Z2061,Z5836,Z2061,Z2061⟩,⟨(R u57 Z2921 57),(R Z6850 u95 95),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z515 u15 15),Z4518,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1341,Z5487,Z1341,Z1341⟩,⟨(R Z2290 u106 106),Z6110,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7134 u111 111),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u14 Z676 14),(R (R Z4718 u56 56) u120 120),(R u14 Z676 14),(R u14 Z676 14)⟩,⟨(R (R u96 (R (R Z1655 u92 92) u95 95) 96) u128 128),(R Z5665 u106 106),(R (R u96 (R (R Z1655 u92 92) u95 95) 96) u128 128),(R (R u96 (R (R Z1655 u92 92) u95 95) 96) u128 128)⟩,⟨Z2459,(R Z6366 u95 95),Z2459,Z2459⟩,⟨Z3505,Z7448,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3787,(R Z7846 u111 111),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z989 4),(R (R Z5231 u56 56) u120 120),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1914 117),(R Z5778 u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2736 53),Z6725,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u79 Z327 79),Z4266,(R u79 Z327 79),(R u79 Z327 79)⟩,⟨(R Z1180 u95 95),(R (R Z5386 u56 56) u120 120),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R u121 Z2121 121),Z5861,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R u121 Z2945 121) u123 123),Z6919,(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨(R u4 Z560 4),(R (R (R Z4576 u56 56) u106 106) u120 120),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1398,Z5507,Z1398,Z1398⟩,⟨(R Z2344 u111 111),Z6162,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u64 Z3218 64),(R Z7191 u92 92),(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩,⟨⟨(R u79 Z791 79),Z5095,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1723,Z5687,Z1723,Z1723⟩,⟨Z2495,Z6442,Z2495,Z2495⟩,⟨Z3574,Z7491,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3840,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1059 117),(R (R Z5288 u56 56) u120 120),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1966,Z5797,Z1966,Z1966⟩,⟨(R u53 Z2758 53),(R Z6768 u92 92),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4356 u56 56) u120 120),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u57 Z1248 57),(R (R Z5412 u56 56) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2194,Z5969,Z2194,Z2194⟩,⟨(R u121 Z2979 121),(R Z7065 u111 111),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u14 Z608 14),(R (R Z4634 u56 56) u120 120),(R u14 Z608 14),(R u14 Z608 14)⟩,⟨(R Z1496 u95 95),(R Z5548 u106 106),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2360,Z6234,Z2360,Z2360⟩,⟨Z3319,(R Z7290 u111 111),Z3319,Z3319⟩⟩,⟨⟨Z869,(R (R Z5134 u56 56) u120 120),Z869,Z869⟩,⟨Z1787,(R (R (R Z5713 u56 56) u106 106) u120 120),Z1787,Z1787⟩,⟨Z2581,(R Z6518 u92 92),Z2581,Z2581⟩,⟨Z3639,(R Z7578 u92 92),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3882,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1105,(R (R Z5323 u56 56) u120 120),Z1105,Z1105⟩,⟨Z2013,Z5816,Z2013,Z2013⟩,⟨(R u53 Z2819 53),Z6796,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z428 65),Z4410,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1291,Z5453,Z1291,Z1291⟩,⟨Z2243,Z6030,Z2243,Z2243⟩,⟨Z3062,(R Z7092 u111 111),Z3062,Z3062⟩⟩,⟨⟨(R u14 Z659 14),Z4682,(R u14 Z659 14),(R u14 Z659 14)⟩,⟨(R u96 Z1528 96),Z5576,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R (R Z2400 u78 78) u106 106),Z6302,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3427,Z7358,Z3427,Z3427⟩⟩,⟨⟨Z914,Z5158,Z914,Z914⟩,⟨(R u4 Z1827 4),Z5731,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2661 u123 123),(R Z6594 u95 95),(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3707,(R (R Z7700 u92 92) u95 95),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3753,(R Z7774 u95 95),(R u65 Z25 65)⟩,⟨Z967,(R (R Z5204 u56 56) u120 120),Z967,Z967⟩,⟨(R u53 Z1881 53),(R Z5759 u106 106),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R Z2717 u120 120),(R Z6677 u111 111),(R Z2717 u120 120),(R Z2717 u120 120)⟩⟩,⟨⟨(R u14 Z248 14),Z4166,(R u14 Z248 14),(R u14 Z248 14)⟩,⟨Z1146,(R (R Z5369 u56 56) u120 120),Z1146,Z1146⟩,⟨(R Z2077 u120 120),(R (R Z5843 u56 56) u120 120),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u57 Z2928 57),(R Z6854 u95 95),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u79 Z526 79),(R (R Z4538 u56 56) u120 120),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1349,Z5494,Z1349,Z1349⟩,⟨(R Z2294 u106 106),(R Z6125 u92 92),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3158,(R (R Z7142 u95 95) u111 111),Z3158,Z3158⟩⟩,⟨⟨(R u79 Z733 79),(R (R Z5069 u56 56) u120 120),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1659,(R Z5670 u106 106),Z1659,Z1659⟩,⟨Z2463,Z6386,Z2463,Z2463⟩,⟨Z3531,(R Z7457 u95 95),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3799,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1006 68),Z5256,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1937,(R (R (R Z5784 u56 56) u106 106) u120 120),Z1937,Z1937⟩,⟨(R u117 Z2741 117),Z6735,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z339 4),Z4290,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R (R Z1207 u32 32) u56 56),(R (R Z5393 u56 56) u120 120),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R u121 Z2128 121),(R (R Z5865 u56 56) u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2949 57),Z6978,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4594,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1447,Z5524,Z1447,Z1447⟩,⟨Z2348,Z6182,Z2348,Z2348⟩,⟨Z3237,Z7217,Z3237,Z3237⟩⟩,⟨⟨(R u96 Z803 96),Z5104,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1735,(R (R Z5694 u56 56) u120 120),Z1735,Z1735⟩,⟨(R (R Z2504 u111 111) u128 128),Z6474,(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩,⟨Z3586,(R Z7516 u92 92),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3861,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 Z1067 117),Z5297,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1973,Z5802,Z1973,Z1973⟩,⟨(R u53 Z2762 53),Z6775,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z377 68),Z4368,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u57 Z1254 57),Z5417,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2210,Z5982,Z2210,Z2210⟩,⟨(R u57 Z3001 57),(R Z7071 u92 92),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u79 Z638 79),Z4642,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1500,(R (R Z5555 u56 56) u120 120),Z1500,Z1500⟩,⟨(R u14 Z2364 14),Z6253,(R u14 Z2364 14),(R u14 Z2364 14)⟩,⟨Z3331,(R Z7298 u95 95),Z3331,Z3331⟩⟩,⟨⟨Z885,Z5139,Z885,Z885⟩,⟨Z1797,Z5718,Z1797,Z1797⟩,⟨Z2607,Z6548,Z2607,Z2607⟩,⟨Z3649,(R Z7601 u95 95),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z182 1),Z3886,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1114,Z5333,Z1114,Z1114⟩,⟨Z2026,Z5822,Z2026,Z2026⟩,⟨(R u117 Z2843 117),Z6814,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z440,(R Z4474 u106 106),Z440,Z440⟩,⟨Z1305,Z5462,Z1305,Z1305⟩,⟨Z2248,Z6050,Z2248,Z2248⟩,⟨Z3072,(R Z7109 u95 95),Z3072,Z3072⟩⟩,⟨⟨(R u14 Z663 14),Z4704,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u96 Z1537 96),(R (R Z5583 u56 56) u120 120),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2406,Z6318,Z2406,Z2406⟩,⟨Z3454,(R Z7392 u111 111),Z3454,Z3454⟩⟩,⟨⟨Z926,(R (R Z5168 u56 56) u120 120),Z926,Z926⟩,⟨(R u4 Z1837 4),(R (R Z5739 u56 56) u120 120),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2668,Z6632,Z2668,Z2668⟩,⟨Z3713,(R (R Z7724 u92 92) u111 111),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3775,(R Z7785 u95 95),(R u65 Z29 65)⟩,⟨(R u4 Z973 4),Z5214,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1893,(R (R (R Z5764 u56 56) u106 106) u120 120),Z1893,Z1893⟩,⟨(R u53 Z2724 53),(R Z6689 u111 111),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R Z279 u78 78),Z4184,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1155,(R Z5374 u106 106),Z1155,Z1155⟩,⟨(R Z2082 u120 120),Z5851,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z2933 121),Z6870,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u79 Z538 79),Z4550,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1364,Z5498,Z1364,Z1364⟩,⟨Z2316,(R Z6134 u95 95),Z2316,Z2316⟩,⟨Z3204,(R Z7160 u111 111),Z3204,Z3204⟩⟩,⟨⟨(R (R u79 Z753 79) u111 111),Z5076,(R (R u79 Z753 79) u111 111),(R (R u79 Z753 79) u111 111)⟩,⟨(R u65 Z1694 65),Z5675,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u64 Z2468 64),(R Z6406 u92 92),(R u64 Z2468 64),(R u64 Z2468 64)⟩,⟨Z3540,Z7475,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3808,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1023,(R (R (R Z5273 u56 56) u106 106) u120 120),Z1023,Z1023⟩,⟨Z1948,(R Z5788 u106 106),Z1948,Z1948⟩,⟨(R u117 Z2745 117),Z6742,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z346 4),Z4302,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u96 Z1219 96),(R (R Z5399 u56 56) u120 120),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2151,(R (R Z5869 u56 56) u120 120),Z2151,Z2151⟩,⟨(R u57 Z2953 57),(R Z7042 u92 92),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4608 u56 56) u120 120),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1469,Z5530,Z1469,Z1469⟩,⟨(R u14 Z2352 14),(R Z6198 u95 95),(R u14 Z2352 14),(R u14 Z2352 14)⟩,⟨(R (R (R Z3263 u95 95) u111 111) u123 123),(R Z7244 u92 92),(R (R (R Z3263 u95 95) u111 111) u123 123),(R (R (R Z3263 u95 95) u111 111) u123 123)⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z5111 u56 56) u120 120),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1760 u106 106),(R (R Z5702 u56 56) u120 120),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6493 u92 92),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3594,Z7525,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3874,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1095,Z5305,Z1095,Z1095⟩,⟨Z1977,(R (R Z5807 u56 56) u120 120),Z1977,Z1977⟩,⟨(R u117 Z2786 117),(R Z6782 u92 92),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u1 Z389 1),Z4386,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1271 121),(R (R Z5427 u56 56) u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2219,Z6002,Z2219,Z2219⟩,⟨(R u57 Z3011 57),Z7078,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z645,(R (R Z4658 u56 56) u120 120),Z645,Z645⟩,⟨(R u14 Z1508 14),Z5565,(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨(R u14 Z2368 14),Z6270,(R u14 Z2368 14),(R u14 Z2368 14)⟩,⟨Z3351,Z7305,Z3351,Z3351⟩⟩,⟨⟨Z897,Z5146,Z897,Z897⟩,⟨Z1808,Z5722,Z1808,Z1808⟩,⟨Z2611,(R Z6560 u111 111),Z2611,Z2611⟩,⟨Z3674,(R Z7641 u92 92),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z4122,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1119,Z5352,Z1119,Z1119⟩,⟨Z2030,Z5826,Z2030,Z2030⟩,⟨(R u117 Z2847 117),(R Z6835 u92 92),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u14 Z459 14),Z4490,(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1313,(R Z5471 u106 106),Z1313,Z1313⟩,⟨Z2273,Z6078,Z2273,Z2273⟩,⟨(R (R (R Z3100 u92 92) u123 123) u128 128),(R Z7122 u92 92),(R (R (R Z3100 u92 92) u123 123) u128 128),(R (R (R Z3100 u92 92) u123 123) u128 128)⟩⟩,⟨⟨(R u14 Z667 14),(R (R Z4710 u56 56) u120 120),(R u14 Z667 14),(R u14 Z667 14)⟩,⟨(R Z1551 u78 78),Z5654,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2413,Z6330,Z2413,Z2413⟩,⟨Z3471,(R Z7414 u95 95),Z3471,Z3471⟩⟩,⟨⟨Z941,(R (R Z5174 u56 56) u120 120),Z941,Z941⟩,⟨(R u68 Z1853 68),(R (R Z5743 u56 56) u120 120),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2691 u56 56),Z6646,(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3719,(R Z7734 u95 95),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3782,(R Z7834 u111 111),(R u65 Z33 65)⟩,⟨(R u4 Z982 4),Z5219,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1907 117),(R (R (R Z5770 u56 56) u106 106) u120 120),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2729 53),(R Z6702 u111 111),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u79 Z315 79),Z4254,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1165,(R Z5379 u106 106),Z1165,Z1165⟩,⟨(R u57 Z2091 57),Z5856,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2941 121),Z6879,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4566 u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R (R Z1390 u92 92) u95 95) u123 123),(R (R Z5503 u56 56) u120 120),(R (R (R Z1390 u92 92) u95 95) u123 123),(R (R (R Z1390 u92 92) u95 95) u123 123)⟩,⟨Z2321,Z6150,Z2321,Z2321⟩,⟨(R Z3208 u128 128),(R Z7167 u111 111),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),(R (R Z5084 u56 56) u120 120),(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨Z1712,Z5681,Z1712,Z1712⟩,⟨(R u64 Z2473 64),Z6426,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3568,Z7481,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3833,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1044,(R (R Z5281 u56 56) u120 120),Z1044,Z1044⟩,⟨Z1954,Z5793,Z1954,Z1954⟩,⟨(R u117 Z2750 117),Z6746,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z353 4),Z4322,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u57 Z1239 57),Z5407,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2159,Z5954,Z2159,Z2159⟩,⟨(R u121 Z2973 121),Z7058,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z599,Z4622,Z599,Z599⟩,⟨Z1473,Z5540,Z1473,Z1473⟩,⟨Z2356,Z6214,Z2356,Z2356⟩,⟨(R u64 Z3276 64),(R Z7261 u95 95),(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨(R u65 Z849 65),Z5127,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1764 u106 106),Z5707,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6506 u92 92),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3620,(R Z7564 u111 111),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3878,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1101,Z5310,Z1101,Z1101⟩,⟨Z2003,(R (R Z5812 u56 56) u120 120),Z2003,Z2003⟩,⟨(R Z2805 u120 120),Z6788,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4405 u56 56) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1279 121),(R Z5444 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2239 u123 123),Z6014,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u57 Z3015 57),(R Z7086 u95 95),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u14 Z655 14),Z4672,(R u14 Z655 14),(R u14 Z655 14)⟩,⟨Z1518,Z5571,Z1518,Z1518⟩,⟨Z2388,(R Z6282 u111 111),Z2388,Z2388⟩,⟨Z3357,Z7328,Z3357,Z3357⟩⟩,⟨⟨Z905,(R (R (R Z5153 u56 56) u106 106) u120 120),Z905,Z905⟩,⟨Z1816,Z5726,Z1816,Z1816⟩,⟨Z2635,(R Z6578 u95 95),Z2635,Z2635⟩,⟨Z3684,(R Z7689 u92 92),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z214 65),Z4133,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1125,Z5357,Z1125,Z1125⟩,⟨(R Z2055 u56 56),(R (R Z5832 u56 56) u120 120),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z2916 57),Z6843,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4502,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R Z1337 u92 92),Z5478,(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2278,(R Z6090 u111 111),Z2278,Z2278⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7129,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u14 Z671 14),(R (R Z4714 u56 56) u120 120),(R u14 Z671 14),(R u14 Z671 14)⟩,⟨Z1571,Z5660,Z1571,Z1571⟩,⟨Z2454,Z6342,Z2454,Z2454⟩,⟨Z3491,(R Z7440 u92 92),Z3491,Z3491⟩⟩,⟨⟨Z950,(R (R Z5183 u56 56) u120 120),Z950,Z950⟩,⟨(R u68 Z1860 68),(R (R Z5749 u56 56) u120 120),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2700,Z6657,Z2700,Z2700⟩,⟨Z3729,(R Z7739 u95 95),Z3729,Z3729⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3739,(R Z7763 u111 111),(R u65 Z22 65)⟩,⟨Z961,(R (R Z5189 u56 56) u120 120),Z961,Z961⟩,⟨(R u53 Z1874 53),(R Z5756 u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R Z2714 u120 120),Z6666,(R Z2714 u120 120),(R Z2714 u120 120)⟩⟩,⟨⟨(R u14 Z236 14),Z4158,(R u14 Z236 14),(R u14 Z236 14)⟩,⟨Z1134,Z5365,Z1134,Z1134⟩,⟨Z2065,Z5837,Z2065,Z2065⟩,⟨(R u57 Z2922 57),(R Z6851 u95 95),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z517,Z4522,Z517,Z517⟩,⟨Z1342,Z5488,Z1342,Z1342⟩,⟨(R Z2291 u106 106),Z6114,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7135,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u14 Z677 14),(R (R Z4719 u56 56) u120 120),(R u14 Z677 14),(R u14 Z677 14)⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),(R Z5666 u106 106),(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨(R u64 Z2460 64),Z6374,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3524,Z7449,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3789,(R Z7849 u111 111),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z990 4),Z5232,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1917 117),(R (R (R Z5779 u56 56) u106 106) u120 120),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2737 117),Z6732,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z330,(R Z4274 u106 106),Z330,Z330⟩,⟨(R Z1181 u95 95),Z5388,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u121 Z2123 121),Z5862,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2946,(R Z6923 u95 95),Z2946,Z2946⟩⟩,⟨⟨(R u4 Z561 4),(R Z4578 u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1410,Z5508,Z1410,Z1410⟩,⟨(R Z2345 u111 111),Z6170,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u64 Z3219 64),(R Z7193 u95 95),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R (R Z5098 u56 56) u120 120),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1726,(R (R Z5689 u56 56) u120 120),Z1726,Z1726⟩,⟨Z2498,Z6466,Z2498,Z2498⟩,⟨Z3575,(R Z7501 u92 92),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3841,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 Z1062 117),Z5290,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1968,(R (R Z5798 u56 56) u120 120),Z1968,Z1968⟩,⟨(R u53 Z2759 53),Z6769,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z371 68),Z4358,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u57 Z1250 57),(R (R Z5413 u56 56) u120 120),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2196,Z5970,Z2196,Z2196⟩,⟨(R u121 Z2981 121),Z7066,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u14 Z609 14),(R (R Z4635 u56 56) u120 120),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R Z1497 u95 95),(R Z5549 u106 106),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u14 Z2361 14),Z6238,(R u14 Z2361 14),(R u14 Z2361 14)⟩,⟨Z3321,Z7294,Z3321,Z3321⟩⟩,⟨⟨Z871,Z5135,Z871,Z871⟩,⟨Z1788,(R Z5714 u106 106),Z1788,Z1788⟩,⟨Z2582,(R (R Z6522 u92 92) u111 111),Z2582,Z2582⟩,⟨Z3642,(R Z7584 u92 92),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3883,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1107,Z5325,Z1107,Z1107⟩,⟨Z2016,Z5817,Z2016,Z2016⟩,⟨(R u53 Z2820 53),Z6802,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z430 65),Z4414,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1299,Z5455,Z1299,Z1299⟩,⟨Z2244,Z6034,Z2244,Z2244⟩,⟨(R u64 Z3069 64),(R Z7096 u92 92),(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u14 Z660 14),Z4686,(R u14 Z660 14),(R u14 Z660 14)⟩,⟨(R u96 Z1530 96),(R (R Z5577 u56 56) u120 120),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2402,(R Z6306 u92 92),Z2402,Z2402⟩,⟨Z3428,(R Z7359 u111 111),Z3428,Z3428⟩⟩,⟨⟨Z915,(R (R Z5161 u56 56) u120 120),Z915,Z915⟩,⟨(R u4 Z1828 4),(R (R Z5734 u56 56) u120 120),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2663 u123 123),Z6602,(R Z2663 u123 123),(R Z2663 u123 123)⟩,⟨Z3708,(R (R Z7701 u92 92) u95 95),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3754,(R (R Z7779 u95 95) u111 111),(R u65 Z26 65)⟩,⟨Z968,Z5205,Z968,Z968⟩,⟨(R u53 Z1885 53),(R Z5760 u106 106),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R Z2718 u120 120),(R Z6678 u111 111),(R Z2718 u120 120),(R Z2718 u120 120)⟩⟩,⟨⟨Z264,(R (R Z4174 u56 56) u120 120),Z264,Z264⟩,⟨Z1151,Z5370,Z1151,Z1151⟩,⟨(R Z2079 u120 120),(R (R Z5847 u56 56) u120 120),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z2929 57),Z6857,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z529,(R (R Z4539 u56 56) u120 120),Z529,Z529⟩,⟨Z1353,(R (R Z5495 u56 56) u120 120),Z1353,Z1353⟩,⟨Z2295,(R Z6126 u92 92),Z2295,Z2295⟩,⟨(R u64 Z3174 64),(R Z7143 u95 95),(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨(R u79 Z736 79),Z5071,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u1 Z1663 1),(R Z5671 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u64 Z2464 64),(R Z6390 u111 111),(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3533,(R (R Z7458 u95 95) u111 111),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3800,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1008 68),(R (R Z5264 u56 56) u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1942,(R (R (R Z5785 u56 56) u106 106) u120 120),Z1942,Z1942⟩,⟨(R u117 Z2742 117),(R Z6737 u92 92),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4294,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u96 Z1210 96),Z5394,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R Z2131 u106 106),Z5866,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2950 57),(R Z7005 u95 95),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4598,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1448,Z5525,Z1448,Z1448⟩,⟨Z2349,Z6186,Z2349,Z2349⟩,⟨(R (R (R Z3259 u95 95) u123 123) u128 128),Z7223,(R (R (R Z3259 u95 95) u123 123) u128 128),(R (R (R Z3259 u95 95) u123 123) u128 128)⟩⟩,⟨⟨Z811,(R Z5105 u106 106),Z811,Z811⟩,⟨Z1736,Z5695,Z1736,Z1736⟩,⟨(R (R Z2505 u111 111) u128 128),Z6478,(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,⟨Z3589,(R Z7520 u92 92),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3866,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 Z1069 117),Z5298,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1974,(R (R Z5803 u56 56) u120 120),Z1974,Z1974⟩,⟨(R u53 Z2763 53),(R Z6776 u111 111),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z378 68),Z4373,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 Z1265 121),Z5422,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2212,Z5989,Z2212,Z2212⟩,⟨(R u57 Z3002 57),Z7072,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u79 Z639 79),Z4646,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1505,Z5557,Z1505,Z1505⟩,⟨Z2365,Z6254,Z2365,Z2365⟩,⟨Z3333,Z7302,Z3333,Z3333⟩⟩,⟨⟨Z887,Z5140,Z887,Z887⟩,⟨Z1802,Z5719,Z1802,Z1802⟩,⟨Z2608,Z6549,Z2608,Z2608⟩,⟨Z3651,(R (R Z7602 u95 95) u111 111),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3887,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1115,(R (R Z5336 u56 56) u120 120),Z1115,Z1115⟩,⟨(R Z2027 u111 111),Z5823,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u117 Z2844 117),(R Z6820 u95 95),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u14 Z447 14),Z4478,(R u14 Z447 14),(R u14 Z447 14)⟩,⟨Z1310,Z5463,Z1310,Z1310⟩,⟨Z2254,Z6054,Z2254,Z2254⟩,⟨Z3076,(R Z7118 u92 92),Z3076,Z3076⟩⟩,⟨⟨(R u14 Z664 14),Z4706,(R u14 Z664 14),(R u14 Z664 14)⟩,⟨(R u96 Z1539 96),Z5585,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2407,Z6322,Z2407,Z2407⟩,⟨Z3456,(R Z7400 u92 92),Z3456,Z3456⟩⟩,⟨⟨Z935,Z5169,Z935,Z935⟩,⟨(R u4 Z1838 4),Z5740,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2680,Z6634,Z2680,Z2680⟩,⟨Z3715,(R (R Z7727 u92 92) u111 111),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3776,(R (R Z7791 u95 95) u111 111),(R u65 Z30 65)⟩,⟨(R u4 Z976 4),Z5215,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1900 117),(R Z5766 u106 106),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2725 53),(R Z6690 u111 111),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z280 u78 78),(R (R Z4238 u56 56) u120 120),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1156,(R Z5375 u106 106),Z1156,Z1156⟩,⟨Z2083,Z5852,Z2083,Z2083⟩,⟨(R u121 Z2934 121),(R Z6871 u111 111),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z543,(R Z4558 u106 106),Z543,Z543⟩,⟨Z1367,(R (R Z5499 u56 56) u120 120),Z1367,Z1367⟩,⟨Z2318,Z6142,Z2318,Z2318⟩,⟨(R Z3205 u128 128),Z7163,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R (R (R u79 Z754 79) u95 95) u111 111),Z5077,(R (R (R u79 Z754 79) u95 95) u111 111),(R (R (R u79 Z754 79) u95 95) u111 111)⟩,⟨(R u65 Z1698 65),(R (R Z5676 u56 56) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u64 Z2470 64),(R Z6414 u95 95),(R u64 Z2470 64),(R u64 Z2470 64)⟩,⟨Z3550,(R Z7476 u111 111),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3809,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1027 53),(R Z5275 u106 106),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1949,Z5789,Z1949,Z1949⟩,⟨(R u117 Z2747 117),Z6743,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z347 4),Z4306,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u96 Z1222 96),Z5401,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2154,(R (R Z5870 u56 56) u120 120),Z2154,Z2154⟩,⟨(R u57 Z2954 57),Z7053,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4610,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1470,Z5531,Z1470,Z1470⟩,⟨Z2353,Z6206,Z2353,Z2353⟩,⟨(R u64 Z3265 64),(R Z7248 u95 95),(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨(R u65 Z840 65),Z5112,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1761,(R (R Z5703 u56 56) u120 120),Z1761,Z1761⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6494 u92 92),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3595,Z7526,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3875,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1097,(R (R Z5307 u56 56) u120 120),Z1097,Z1097⟩,⟨Z1984,Z5808,Z1984,Z1984⟩,⟨(R u117 Z2787 117),Z6783,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u1 Z398 1),Z4390,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1274 121),Z5428,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2224,Z6006,Z2224,Z2224⟩,⟨(R u57 Z3012 57),(R Z7079 u111 111),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z4659 u56 56) u120 120),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1509,Z5566,Z1509,Z1509⟩,⟨Z2376,Z6272,Z2376,Z2376⟩,⟨Z3352,Z7310,Z3352,Z3352⟩⟩,⟨⟨Z899,Z5147,Z899,Z899⟩,⟨Z1813,Z5723,Z1813,Z1813⟩,⟨Z2613,Z6562,Z2613,Z2613⟩,⟨Z3675,(R Z7656 u95 95),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),Z4125,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1120,(R Z5353 u106 106),Z1120,Z1120⟩,⟨Z2032,(R (R Z5828 u56 56) u120 120),Z2032,Z2032⟩,⟨(R u117 Z2848 117),(R (R Z6836 u92 92) u111 111),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R Z487 u78 78),Z4494,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1314,(R Z5472 u106 106),Z1314,Z1314⟩,⟨Z2274,Z6080,Z2274,Z2274⟩,⟨(R (R (R Z3101 u92 92) u123 123) u128 128),(R Z7124 u92 92),(R (R (R Z3101 u92 92) u123 123) u128 128),(R (R (R Z3101 u92 92) u123 123) u128 128)⟩⟩,⟨⟨(R u14 Z668 14),(R (R Z4711 u56 56) u120 120),(R u14 Z668 14),(R u14 Z668 14)⟩,⟨Z1564,Z5655,Z1564,Z1564⟩,⟨Z2415,Z6334,Z2415,Z2415⟩,⟨Z3475,Z7419,Z3475,Z3475⟩⟩,⟨⟨Z945,Z5176,Z945,Z945⟩,⟨(R u68 Z1854 68),Z5745,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2692 u56 56),Z6653,(R Z2692 u56 56),(R Z2692 u56 56)⟩,⟨Z3721,(R Z7736 u95 95),Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3783,(R Z7837 u111 111),(R u65 Z34 65)⟩,⟨(R u4 Z984 4),Z5220,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1909 117),(R Z5772 u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2731 53),Z6716,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u79 Z316 79),Z4257,(R u79 Z316 79),(R u79 Z316 79)⟩,⟨(R Z1176 u95 95),(R Z5380 u106 106),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u57 Z2093 57),(R (R Z5857 u56 56) u120 120),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2942 121),Z6888,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z554 4),(R (R (R Z4573 u56 56) u106 106) u120 120),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R Z1391 u92 92) u123 123),(R (R Z5504 u56 56) u120 120),(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩,⟨Z2328,Z6153,Z2328,Z2328⟩,⟨Z3209,Z7168,Z3209,Z3209⟩⟩,⟨⟨Z758,Z5086,Z758,Z758⟩,⟨Z1717,(R (R Z5683 u56 56) u120 120),Z1717,Z1717⟩,⟨(R u64 Z2474 64),Z6430,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3569,(R Z7483 u111 111),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3835,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1053 117),Z5282,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1961,Z5794,Z1961,Z1961⟩,⟨(R u117 Z2751 117),Z6764,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z361 68),Z4338,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u57 Z1242 57),(R (R Z5408 u56 56) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2161,Z5958,Z2161,Z2161⟩,⟨(R u121 Z2974 121),(R Z7059 u95 95),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u14 Z605 14),Z4626,(R u14 Z605 14),(R u14 Z605 14)⟩,⟨Z1479,Z5541,Z1479,Z1479⟩,⟨(R u14 Z2357 14),Z6218,(R u14 Z2357 14),(R u14 Z2357 14)⟩,⟨(R u64 (R (R Z3289 u32 32) u56 56) 64),(R Z7275 u111 111),(R u64 (R (R Z3289 u32 32) u56 56) 64),(R u64 (R (R Z3289 u32 32) u56 56) 64)⟩⟩,⟨⟨(R u65 Z851 65),(R Z5128 u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1765,(R Z5708 u106 106),Z1765,Z1765⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6510 u92 92),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3632,(R Z7567 u92 92),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3879,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1102,Z5311,Z1102,Z1102⟩,⟨Z2007,(R (R Z5813 u56 56) u120 120),Z2007,Z2007⟩,⟨Z2806,Z6789,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4406 u56 56) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1280 121),Z5449,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2240 u111 111) u123 123),(R Z6017 u111 111),(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,⟨Z3052,Z7087,Z3052,Z3052⟩⟩,⟨⟨(R u14 Z656 14),Z4674,(R u14 Z656 14),(R u14 Z656 14)⟩,⟨(R u14 Z1519 14),Z5572,(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R (R Z2396 u78 78) u106 106),Z6286,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3359,(R Z7334 u95 95),Z3359,Z3359⟩⟩,⟨⟨Z908,(R Z5154 u106 106),Z908,Z908⟩,⟨Z1817,(R (R Z5728 u56 56) u120 120),Z1817,Z1817⟩,⟨Z2639,(R Z6580 u95 95),Z2639,Z2639⟩,⟨Z3689,(R Z7691 u92 92),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z218 65),Z4134,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1126,(R (R Z5359 u56 56) u120 120),Z1126,Z1126⟩,⟨Z2057,(R (R Z5833 u56 56) u120 120),Z2057,Z2057⟩,⟨(R u57 Z2917 57),Z6844,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4506,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R Z1338 u92 92),Z5479,(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2285,Z6094,Z2285,Z2285⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7131,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u14 Z672 14),(R (R Z4715 u56 56) u120 120),(R u14 Z672 14),(R u14 Z672 14)⟩,⟨(R u96 Z1646 96),Z5662,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2455,Z6350,Z2455,Z2455⟩,⟨Z3495,(R (R Z7441 u92 92) u111 111),Z3495,Z3495⟩⟩,⟨⟨Z952,Z5185,Z952,Z952⟩,⟨(R u68 Z1862 68),Z5751,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2701,Z6658,Z2701,Z2701⟩,⟨Z3733,Z7754,Z3733,Z3733⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32343 ok32343)
