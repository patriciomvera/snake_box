import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s27630 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 524295) (lf 155653) (lf 155653)) (node (lf 3825541157) (lf 16643981424) (lf 3825541157) (lf 3825541157)) (node (lf 4899528773) (lf 7231790286609372577804) (lf 4899528773) (lf 4899528773)) (lf 1859763)) (node (node (lf 7379454317793767374980) (lf 963865986695086126) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 91277957943850287122137102) (lf 8322285632) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 62128917192777) (lf 7010591491709087449108) (lf 62128917192777) (lf 62128917192777)) (lf 141304358756543)) (node (node (lf 12013723795) (lf 126452763508832) (lf 12013723795) (lf 12013723795)) (node (lf 846777897163571348) (lf 846758100450377748) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 14967038159) (lf 1153035864822644772) (lf 14967038159) (lf 14967038159)) (lf 3227943)) (node (node (lf 34636696838159) (lf 125356405981236) (lf 34636696838159) (lf 34636696838159)) (node (lf 68723570810925) (lf 936845487771353136) (lf 68723570810925) (lf 68723570810925)) (node (lf 909421) (lf 1153035867104346182) (lf 909421) (lf 909421)) (lf 3473761))) (node (node (node (lf 1204359) (lf 1089648) (lf 1204359) (lf 1204359)) (node (lf 3959791659) (lf 86867861667870) (lf 3959791659) (lf 3959791659)) (node (lf 14564335817) (lf 1153043559793541132) (lf 14564335817) (lf 14564335817)) (lf 16712130791)) (node (node (lf 9887797105876965343236) (lf 98964972896308) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 62125695688749) (lf 1144039658134208608) (lf 62125695688749) (lf 62125695688749)) (node (lf 52232775720983) (lf 8559982887014198624278) (lf 52232775720983) (lf 52232775720983)) (lf 3514795)) (node (node (lf 10256777031044749778950) (lf 139646903238768) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 12819161239) (lf 1022425977131155478) (lf 12819161239) (lf 12819161239)) (node (lf 843875) (lf 1153024870511509552) (lf 843875) (lf 843875)) (lf 3227961)) (node (node (lf 999903581552427150) (lf 139650460008506) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 69823216705567) (lf 855787289937690684) (lf 69823216705567) (lf 69823216705567)) (lf 1859755) (lf 3457387))) (node (node (node (lf 1613957) (lf 86870344597534) (lf 1613957) (lf 1613957)) (node (lf 90673421238059478307651620) (lf 1035922480617537580) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1695823) (lf 7674584203072756809742) (lf 1695823) (lf 1695823)) (lf 141303956299961)) (node (node (lf 113811198828687) (lf 125353251864640) (lf 113811198828687) (lf 113811198828687)) (node (lf 797232803100295312) (lf 846753702403866636) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1108007568553853078) (lf 7674737329858134196246) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3211535)) (node (node (lf 5973155865) (lf 139648580960286) (lf 5973155865) (lf 5973155865)) (node (lf 11511308769138242289688) (lf 140752723329050) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 8707908163813707907236) (lf 1153049059767681072) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3227973)) (node (node (lf 12013838499) (lf 1015884) (lf 12013838499) (lf 12013838499)) (node (lf 4362592313) (lf 936853182742134846) (lf 4362592313) (lf 4362592313)) (lf 1957999) (lf 3473785))) (node (node (node (lf 598057) (lf 810742499852582956) (lf 598057) (lf 598057)) (node (lf 8707709976289488486564) (lf 1144009971320225838) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 122609573945487) (lf 1153025967741452302) (lf 122609573945487) (lf 122609573945487)) (lf 1711436586065756268)) (node (node (lf 5436219409) (lf 963883578881130574) (lf 5436219409) (lf 5436219409)) (node (lf 33538930286629) (lf 1022418280012775438) (lf 33538930286629) (lf 33538930286629)) (node (lf 1827019) (lf 8560289133987883630618) (lf 1827019) (lf 1827019)) (lf 3326231)) (node (node (lf 12550660251) (lf 11677564974) (lf 12550660251) (lf 12550660251)) (node (lf 105015911276699) (lf 846767996055027750) (lf 105015911276699) (lf 105015911276699)) (node (lf 66527500755045) (lf 8191291220809935880252) (lf 66527500755045) (lf 66527500755045)) (lf 3457359)) (node (node (lf 8412526040113757855876) (lf 139652339056726) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 47834058006599) (lf 972891875365814352) (lf 47834058006599) (lf 47834058006599)) (lf 16040714415) (lf 3506559)))) (node (node (node (node (lf 155659) (lf 13825531982) (lf 155659) (lf 155659)) (node (lf 7046897705) (lf 139654620758136) (lf 7046897705) (lf 7046897705)) (node (lf 5436416069) (lf 7674584201973245181964) (lf 5436416069) (lf 5436416069)) (lf 8121131061)) (node (node (lf 2885787659) (lf 95666438012974) (lf 2885787659) (lf 2885787659)) (node (lf 105015240155279) (lf 1144040757645852736) (lf 105015240155279) (lf 105015240155279)) (node (lf 114912791167120) (lf 1153024868632461332) (lf 114912791167120) (lf 114912791167120)) (lf 1153061708849987774)) (node (node (lf 10182836929063844724740) (lf 139646433230855) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12819308723) (lf 936830092997951508) (lf 12819308723) (lf 12819308723)) (node (lf 14966972575) (lf 7674674288259443916838) (lf 14966972575) (lf 14966972575)) (lf 3375405)) (node (node (lf 122606218076311) (lf 12080611380) (lf 122606218076311) (lf 122606218076311)) (node (lf 12685099188) (lf 140749300523056) (lf 12685099188) (lf 12685099188)) (node (lf 909355) (lf 1153040265822011472) (lf 909355) (lf 909355)) (lf 3424613))) (node (node (node (lf 1597579) (lf 16643981319) (lf 1597579) (lf 1597579)) (node (lf 11745452195) (lf 8486430102297896402974) (lf 11745452195) (lf 11745452195)) (node (lf 5302231115) (lf 6493929531958414721038) (lf 5302231115) (lf 5302231115)) (lf 17114783959)) (node (node (lf 774698310208405636) (lf 102263507386426) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 62125695672361) (lf 9150621013826612281444) (lf 62125695672361) (lf 62125695672361)) (node (lf 122610110881991) (lf 7674638250666331865110) (lf 122610110881991) (lf 122610110881991)) (lf 3211529)) (node (node (lf 14429708439) (lf 98966650126366) (lf 14429708439) (lf 14429708439)) (node (lf 1107989974287270054) (lf 1044959918186889238) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1892579) (lf 1153025970023153712) (lf 1892579) (lf 1892579)) (lf 3391803)) (node (node (lf 6510092313) (lf 786496) (lf 6510092313) (lf 6510092313)) (node (lf 17114325179) (lf 891816086956720188) (lf 17114325179) (lf 17114325179)) (lf 7584194661) (lf 3408241))) (node (node (node (lf 581639) (lf 963857190602063902) (lf 581639) (lf 581639)) (node (lf 103915728511147) (lf 837765194645454894) (lf 103915728511147) (lf 103915728511147)) (node (lf 52232238784527) (lf 7010555459613533536270) (lf 52232238784527) (lf 52232238784527)) (lf 141303956185305)) (node (node (lf 7600842271574581174406) (lf 136348368306240) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 1466419) (lf 1022425976460066828) (lf 1466419) (lf 1466419)) (node (lf 53332287348761) (lf 1153043560464629782) (lf 53332287348761) (lf 53332287348761)) (lf 3326223)) (node (node (lf 12416393365) (lf 11543347244) (lf 12416393365) (lf 12416393365)) (node (lf 16711622825) (lf 846766896543399972) (lf 16711622825) (lf 16711622825)) (node (lf 57731273252903) (lf 1153025970560024632) (lf 57731273252903) (lf 57731273252903)) (lf 3162439)) (node (node (lf 55528894308389) (lf 125358150811726) (lf 55528894308389) (lf 55528894308389)) (node (lf 4362575921) (lf 140752723623998) (lf 4362575921) (lf 4362575921)) (lf 7584210991) (lf 3375485))) (node (node (node (lf 1384583) (lf 94566926090284) (lf 1384583) (lf 1384583)) (node (lf 8707709976289488437388) (lf 1144013269854847028) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8191291231262545068174) (lf 1153030365788028942) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 14020088513050675347516)) (node (node (lf 11879456909) (lf 113258624057422) (lf 11879456909) (lf 11879456909)) (node (lf 64324987297813) (lf 1022424877082640398) (lf 64324987297813) (lf 64324987297813)) (node (lf 1826911) (lf 6789194542823244169252) (lf 1826911) (lf 1826911)) (lf 3277083)) (node (node (lf 2080595983) (lf 125356003328046) (lf 2080595983) (lf 2080595983)) (node (lf 846779546229620890) (lf 1022425978204897318) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 66528037642341) (lf 1153040264479834172) (lf 66528037642341) (lf 66528037642341)) (lf 3260753)) (node (node (lf 10847144904496058220550) (lf 16643981408) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 98531217785703672605851654) (lf 140751447810128) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 13577312605488510992432) (lf 10604290078)))) (node (node (node (node (lf 548883) (lf 786437) (lf 548883) (lf 548883)) (node (lf 15637749927) (lf 6862999530218191224862) (lf 15637749927) (lf 15637749927)) (node (lf 7047094345) (lf 1153018271025725452) (lf 7047094345) (lf 7047094345)) (lf 2023543)) (node (node (lf 11476770955) (lf 837768495663366196) (lf 11476770955) (lf 11476770955)) (node (lf 7010555477762724118670) (lf 1144027563506270286) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14027391120) (lf 8191291198819703324692) (lf 14027391120) (lf 14027391120)) (lf 17249059064)) (node (node (lf 1243022086067363844) (lf 125353251962980) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 12819308695) (lf 1044959918052671508) (lf 12819308695) (lf 12819308695)) (node (lf 140202699579551) (lf 8191291208715307974694) (lf 140202699579551) (lf 140202699579551)) (lf 3359023)) (node (node (lf 105014031999119) (lf 113262180548666) (lf 105014031999119) (lf 105014031999119)) (node (lf 35738356244527) (lf 1022424879901212728) (lf 35738356244527) (lf 35738356244527)) (node (lf 1958125) (lf 1153049062854688862) (lf 1958125) (lf 1958125)) (lf 3408231))) (node (node (node (lf 1089541) (lf 1106044) (lf 1089541) (lf 1089541)) (node (lf 26941055131661) (lf 8412679154799943008286) (lf 26941055131661) (lf 26941055131661)) (node (lf 1663171) (lf 7674521152677973508110) (lf 1663171) (lf 1663171)) (lf 2023639)) (node (node (lf 1171471) (lf 102263507779642) (lf 1171471) (lf 1171471)) (node (lf 62126769446929) (lf 1022395190134030348) (lf 62126769446929) (lf 62126769446929)) (node (lf 119311441649815) (lf 1153022669743390742) (lf 119311441649815) (lf 119311441649815)) (lf 3326217)) (node (node (lf 204823) (lf 113260301500446) (lf 204823) (lf 204823)) (node (lf 1107989973884518550) (lf 1022418280818081818) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 57731139018789) (lf 7674737344151785357360) (lf 57731139018789) (lf 57731139018789)) (lf 3309885)) (node (node (lf 1297089473536049176) (lf 16643981376) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 12819226783) (lf 1022435875286089788) (lf 12819226783) (lf 12819226783)) (lf 8389501029) (lf 3506545))) (node (node (node (lf 1630343) (lf 1026907585385365534) (lf 1630343) (lf 1630343)) (node (lf 97318390243469) (lf 1144009971319963694) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232104501263) (lf 8560081961807954444302) (lf 52232104501263) (lf 52232104501263)) (lf 1153058410315186392)) (node (node (lf 139279) (lf 117656670355532) (lf 139279) (lf 139279)) (node (lf 12148170915) (lf 1044959917515800588) (lf 12148170915) (lf 12148170915)) (node (lf 103972048137830297584074776) (lf 1153018271965249562) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3277077)) (node (node (lf 10404224882845061103626) (lf 125355869110316) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 34638710399003) (lf 1022425978070679588) (lf 34638710399003) (lf 34638710399003)) (node (lf 131407277777095) (lf 1153035866164822072) (lf 131407277777095) (lf 131407277777095)) (lf 3293511)) (node (node (lf 88255274414891845003001860) (lf 13825441870) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13356277955) (lf 1022439174357893188) (lf 13356277955) (lf 13356277955)) (lf 8523735119) (lf 3473789))) (node (node (node (lf 1384581) (lf 94566926385196) (lf 1384581) (lf 1384581)) (node (lf 26941189349391) (lf 102261024358458) (lf 26941189349391) (lf 26941189349391)) (node (lf 8781650092016033906830) (lf 1153049057485979662) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 14093884496544902529086)) (node (node (lf 1204243) (lf 117656670437462) (lf 1204243) (lf 1204243)) (node (lf 103915996995749) (lf 1022435872199081998) (lf 103915996995749) (lf 103915996995749)) (node (lf 69825498701903) (lf 7674674287159932289060) (lf 69825498701903) (lf 69825498701903)) (lf 3277089)) (node (node (lf 4228112407) (lf 11677958190) (lf 4228112407) (lf 4228112407)) (node (lf 35738222026797) (lf 140752723427366) (lf 35738222026797) (lf 35738222026797)) (node (lf 108807751456828358694338600) (lf 1153043563148984382) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3227993)) (node (node (lf 15503581351) (lf 15301738596) (lf 15503581351) (lf 15503581351)) (node (lf 127008023044291) (lf 1044959922616074328) (lf 127008023044291) (lf 127008023044291)) (lf 958515) (lf 11678031918)))) (node (node (node (node (lf 1204357) (lf 15301910628) (lf 1204357) (lf 1204357)) (node (lf 12416589993) (lf 927828389891932190) (lf 12416589993) (lf 12416589993)) (node (lf 14564270279) (lf 1153024868095590412) (lf 14564270279) (lf 14564270279)) (lf 8523800679)) (node (node (lf 13624270987) (lf 963869285229969460) (lf 13624270987) (lf 13624270987)) (node (lf 8781505959783715618958) (lf 9150611998930776129622) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1613973) (lf 6936669408524805292054) (lf 1613973) (lf 1613973)) (lf 3162371)) (node (node (lf 1237015) (lf 126452763590758) (lf 1237015) (lf 1237015)) (node (lf 16577405079) (lf 1022408384944848918) (lf 16577405079) (lf 16577405079)) (node (lf 6510338129) (lf 8560118009296671146032) (lf 6510338129) (lf 6510338129)) (lf 3244337)) (node (node (lf 855771350710796430) (lf 126456320278586) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 69823350956079) (lf 1022435875017654328) (lf 69823350956079) (lf 69823350956079)) (lf 1958115) (lf 3260777))) (node (node (node (lf 565253) (lf 17046757502) (lf 565253) (lf 565253)) (node (lf 33538393350157) (lf 9150611968144450551838) (lf 33538393350157) (lf 33538393350157)) (node (lf 44535388872717) (lf 7010456380421731205134) (lf 44535388872717) (lf 44535388872717)) (lf 13872496543863466164312)) (node (node (lf 81605370723237347941498886) (lf 113258757996608) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 97318524526761) (lf 1022407284762116108) (lf 97318524526761) (lf 97318524526761)) (node (lf 135804653068439) (lf 7674701301061115166742) (lf 135804653068439) (lf 135804653068439)) (lf 3260685)) (node (node (lf 3825410069) (lf 126454441230366) (lf 3825410069) (lf 3825410069)) (node (lf 66524279119913) (lf 1022425977399590938) (lf 66524279119913) (lf 66524279119913)) (node (lf 130307766132901) (lf 8560226095687728234544) (lf 130307766132901) (lf 130307766132901)) (lf 3522881)) (node (node (lf 2885984291) (lf 14362001484) (lf 2885984291) (lf 2885984291)) (node (lf 35738356260921) (lf 140750105632828) (lf 35738356260921) (lf 35738356260921)) (lf 8389500973) (lf 3375481))) (node (node (node (lf 335889) (lf 86870345089054) (lf 335889) (lf 335889)) (node (lf 130304007577741) (lf 7896134300734210031662) (lf 130304007577741) (lf 130304007577741)) (node (lf 100949364644900102929465358) (lf 1153022669206519822) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1153058409375531192)) (node (node (lf 3288473613) (lf 8926396492) (lf 3288473613) (lf 3288473613)) (node (lf 1466515) (lf 1022401787338113038) (lf 1466515) (lf 1466515)) (node (lf 14564384921) (lf 7674701303260138422298) (lf 14564384921) (lf 14564384921)) (lf 3211543)) (node (node (lf 102815008776339) (lf 139649520484396) (lf 102815008776339) (lf 102815008776339)) (node (lf 94905178115550791936065562) (lf 1022435873675477028) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 9076843046387410583718) (lf 8560172059089269456956) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3490125)) (node (node (lf 6641602578041397330052) (lf 126458199326806) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 11953832472922519257092) (lf 1022435875957178438) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 16040911055) (lf 3383707))) (node (node (node (lf 1646737) (lf 837765197128482862) (lf 1646737) (lf 1646737)) (node (lf 34637770743823) (lf 113254932774976) (lf 34637770743823) (lf 34637770743823)) (node (lf 62128917192783) (lf 6789194534027151147028) (lf 62128917192783) (lf 62128917192783)) (lf 141304358953183)) (node (node (lf 10134659219) (lf 117656670666838) (lf 10134659219) (lf 10134659219)) (node (lf 103916265447573) (lf 1022407285298987028) (lf 103916265447573) (lf 103916265447573)) (node (lf 52232641437727) (lf 7674701308757696561188) (lf 52232641437727) (lf 52232641437727)) (lf 3260709)) (node (node (lf 6375858207) (lf 12080218164) (lf 6375858207) (lf 6375858207)) (node (lf 68723570860077) (lf 855780692867924016) (lf 68723570860077) (lf 68723570860077)) (node (lf 1049465172316979368) (lf 8560226106682844512324) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3277151)) (node (node (lf 3288670247) (lf 15435956326) (lf 3288670247) (lf 3288670247)) (node (lf 8486466154191170060422) (lf 6493893502061884063756) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 811059) (lf 12483338298))))) (node (node (node (node (node (lf 90119) (lf 1105984) (lf 90119) (lf 90119)) (node (lf 7046766629) (lf 1015920) (lf 7046766629) (lf 7046766629)) (node (lf 5436416071) (lf 7674512144379207122956) (lf 5436416071) (lf 5436416071)) (lf 16510632114)) (node (node (lf 1138699) (lf 95666437881902) (lf 1138699) (lf 1138699)) (node (lf 97318524510351) (lf 139646433230912) (lf 97318524510351) (lf 97318524510351)) (node (lf 101553310987325458780586000) (lf 7674674278363839266836) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 140203773386943)) (node (node (lf 12013756563) (lf 8926396512) (lf 12013756563) (lf 12013756563)) (node (lf 828761849185206420) (lf 1022420479438716948) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 17114587351) (lf 6789194543922755797030) (lf 17114587351) (lf 17114587351)) (lf 3260711)) (node (node (lf 52228882882575) (lf 126455917625396) (lf 52228882882575) (lf 52228882882575)) (node (lf 11658900736126696718380) (lf 1044959919931719728) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 893027) (lf 1153043563685855302) (lf 893027) (lf 893027)) (lf 3490145))) (node (node (node (lf 1335431) (lf 917511) (lf 1335431) (lf 1335431)) (node (lf 3959808043) (lf 7896134291938117009438) (lf 3959808043) (lf 3959808043)) (node (lf 15638077641) (lf 1153049057351761932) (lf 15638077641) (lf 15638077641)) (lf 16712130775)) (node (node (lf 81000834017446539126980612) (lf 1116991672560844852) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 62126769446959) (lf 126451354222688) (lf 62126769446959) (lf 62126769446959)) (node (lf 65426915254343) (lf 1153006177068728342) (lf 65426915254343) (lf 65426915254343)) (lf 3547567)) (node (node (lf 10671546515) (lf 139646903238780) (lf 10671546515) (lf 10671546515)) (node (lf 16577454231) (lf 1022431474689376278) (lf 16577454231) (lf 16577454231)) (node (lf 811075) (lf 7674701315354766327856) (lf 811075) (lf 811075)) (lf 3277113)) (node (node (lf 4362330137) (lf 622656) (lf 4362330137) (lf 4362330137)) (node (lf 69823216607263) (lf 1022421581634715708) (lf 69823216607263) (lf 69823216607263)) (lf 1663147) (lf 3506539))) (node (node (node (lf 122887) (lf 86870344695838) (lf 122887) (lf 122887)) (node (lf 90673421238059478307651596) (lf 810743595539005486) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535523139599) (lf 7305658328797149446158) (lf 44535523139599) (lf 44535523139599)) (lf 136905775456473)) (node (node (lf 6420178585566483398790) (lf 126452763508800) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 97318457409680) (lf 1022420478901846028) (lf 97318457409680) (lf 97318457409680)) (node (lf 1777753) (lf 8191291199919214952470) (lf 1777753) (lf 1777753)) (lf 3244303)) (node (node (lf 10268893333) (lf 98967589650476) (lf 10268893333) (lf 10268893333)) (node (lf 94300641436780481642561560) (lf 1022408385884373028) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 1044961022799544484) (lf 7674692312553558081592) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3260741)) (node (node (lf 12013854883) (lf 17046683724) (lf 12013854883) (lf 12013854883)) (node (lf 4362592305) (lf 1022431477373730878) (lf 4362592305) (lf 4362592305)) (lf 7584211047) (lf 3506553))) (node (node (node (lf 79791760605869320014184452) (lf 810742494416699399) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 8707655931444491223180) (lf 8486529190285791756334) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 122609439695047) (lf 7305793436785970806798) (lf 122609439695047) (lf 122609439695047)) (lf 14020088513050675347516)) (node (node (lf 9731956877) (lf 963883579015348302) (lf 9731956877) (lf 9731956877)) (node (lf 33538930286613) (lf 846754801915494414) (lf 33538930286613) (lf 33538930286613)) (node (lf 1826971) (lf 1153043560733065242) (lf 1826971) (lf 1826971)) (lf 3162395)) (node (node (lf 837756402512576650) (lf 113261375242286) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 855787295844221098) (lf 1022420480646676518) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 57731273498665) (lf 8560226102284798001212) (lf 57731273498665) (lf 57731273498665)) (lf 3490127)) (node (node (lf 1368103) (lf 15301640288) (lf 1368103) (lf 1368103)) (node (lf 56630687899719) (lf 1022435876628267088) (lf 56630687899719) (lf 56630687899719)) (lf 1144045712428351662) (lf 3539327)))) (node (node (node (node (lf 286731) (lf 14362001413) (lf 286731) (lf 286731)) (node (lf 11342766245) (lf 17046683772) (lf 11342766245) (lf 11342766245)) (node (lf 5973286981) (lf 1153011673955860492) (lf 5973286981) (lf 5973286981)) (lf 8389566565)) (node (node (lf 1812062219) (lf 1116988374025961518) (lf 1812062219) (lf 1812062219)) (node (lf 105015105904783) (lf 1026933971449659468) (lf 105015105904783) (lf 105015105904783)) (node (lf 114912791167120) (lf 7674728321559367811092) (lf 114912791167120) (lf 114912791167120)) (lf 1153061708313116862)) (node (node (lf 1243006692703223812) (lf 139647037456480) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 12416606375) (lf 1022431474555158548) (lf 12416606375) (lf 12416606375)) (node (lf 17114587295) (lf 8560118003799113007142) (lf 17114587295) (lf 17114587295)) (lf 3391789)) (node (node (lf 105014032031887) (lf 139650057355316) (lf 105014032031887) (lf 105014032031887)) (node (lf 12685099180) (lf 846777891659677752) (lf 12685099180) (lf 12685099180)) (node (lf 811051) (lf 1153043564356943952) (lf 811051) (lf 811051)) (lf 3457381))) (node (node (node (lf 1597587) (lf 16644104312) (lf 1597587) (lf 1597587)) (node (lf 12550791339) (lf 9150512888952648220702) (lf 12550791339) (lf 12550791339)) (node (lf 13893198019) (lf 6789077437138304417806) (lf 13893198019) (lf 13893198019)) (lf 2089207)) (node (node (lf 79174300680324) (lf 102263507484730) (lf 79174300680324) (lf 79174300680324)) (node (lf 62126769446957) (lf 9371981942711529554020) (lf 62126769446957) (lf 62126769446957)) (node (lf 135804653084887) (lf 8191147084731138834454) (lf 135804653084887) (lf 135804653084887)) (lf 3227913)) (node (node (lf 7895918115861830975622) (lf 102265185058846) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1107989974287270038) (lf 140752723296278) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1859779) (lf 7674728336952530599984) (lf 1859779) (lf 1859779)) (lf 3440955)) (node (node (lf 6510092305) (lf 15301640256) (lf 6510092305) (lf 6510092305)) (node (lf 105015911243935) (lf 936852083230507068) (lf 105015911243935) (lf 105015911243935)) (lf 8389533805) (lf 3441009))) (node (node (node (lf 1171591) (lf 963857190736281630) (lf 1171591) (lf 1171591)) (node (lf 97318390292621) (lf 9371783754641110941742) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232104534087) (lf 7305703364793423233038) (lf 52232104534087) (lf 52232104534087)) (lf 141303956185273)) (node (node (lf 7600842271574514024582) (lf 8926494784) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 3959857203) (lf 1022431474018287628) (lf 3959857203) (lf 3959857203)) (node (lf 66526963769417) (lf 1153049058022850582) (lf 66526963769417) (lf 66526963769417)) (lf 3178773)) (node (node (lf 14563877013) (lf 113261241024556) (lf 14563877013) (lf 14563877013)) (node (lf 16711622809) (lf 1022420480512458788) (lf 16711622809) (lf 16711622809)) (node (lf 108203214782563847118798918) (lf 7674728341350577111096) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3211591)) (node (node (lf 55528894341157) (lf 126457662455886) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362543153) (lf 1022425980218163268) (lf 4362543153) (lf 4362543153)) (lf 8523735143) (lf 3391869))) (node (node (node (lf 1646727) (lf 963864887183458348) (lf 1646727) (lf 1646727)) (node (lf 1433647) (lf 98964368785460) (lf 1433647) (lf 1433647)) (node (lf 8781587041621250719886) (lf 1153035863346249742) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 2089087)) (node (node (lf 14026940557) (lf 113258624155726) (lf 14026940557) (lf 14026940557)) (node (lf 103916265447603) (lf 1022425976594284558) (lf 103916265447603) (lf 103916265447603)) (node (lf 53332690001999) (lf 7674638258362913259556) (lf 53332690001999) (lf 53332690001999)) (lf 3178785)) (node (node (lf 4228112411) (lf 126455514972206) (lf 4228112411) (lf 4228112411)) (node (lf 855786745484361882) (lf 936839988602601510) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 62129454227529) (lf 1153043563014766652) (lf 62129454227529) (lf 62129454227529)) (lf 3342673)) (node (node (lf 10847144907794660253702) (lf 1015904) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 98531217821732469624815622) (lf 140752723771472) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 13577312605488510795824) (lf 10603446279)))) (node (node (node (node (lf 548899) (lf 1089632) (lf 548899) (lf 548899)) (node (lf 11879653541) (lf 810734798640676894) (lf 11879653541) (lf 11879653541)) (node (lf 7047159881) (lf 7674674273965792755724) (lf 7047159881) (lf 7047159881)) (lf 8523817079)) (node (node (lf 13624254603) (lf 98964972503092) (lf 13624254603) (lf 13624254603)) (node (lf 8781505959783715651750) (lf 9150611994532729618510) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1777861) (lf 1153035863748902932) (lf 1777861) (lf 1777861)) (lf 17249059064)) (node (node (lf 12147925139) (lf 1117018059967332357) (lf 12147925139) (lf 12147925139)) (node (lf 16577454265) (lf 140752723279892) (lf 16577454265) (lf 16577454265)) (node (lf 140202699514015) (lf 1153035864956862502) (lf 140202699514015) (lf 140202699514015)) (lf 3408175)) (node (node (lf 122606218043535) (lf 117660227125306) (lf 122606218043535) (lf 122606218043535)) (node (lf 35738356244511) (lf 1022425979412856888) (lf 35738356244511) (lf 35738356244511)) (lf 1941731) (lf 3424615))) (node (node (node (lf 106501) (lf 17046683653) (lf 106501) (lf 106501)) (node (lf 24741897609229) (lf 9150548917749667250206) (lf 24741897609229) (lf 24741897609229)) (node (lf 1663115) (lf 8191029986742780477454) (lf 1663115) (lf 1663115)) (lf 2039929)) (node (node (lf 43433863667727) (lf 1116994971095728186) (lf 43433863667727) (lf 43433863667727)) (node (lf 91880723694654925561987088) (lf 1022398488668962828) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 135804250415255) (lf 7010609507207108591638) (lf 135804250415255) (lf 135804250415255)) (lf 3178765)) (node (node (lf 3825410071) (lf 117658348077086) (lf 3825410071) (lf 3825410071)) (node (lf 1515577) (lf 846761398985261082) (lf 1515577) (lf 1515577)) (node (lf 64328208785445) (lf 8191246178216592326704) (lf 64328208785445) (lf 64328208785445)) (lf 3350935)) (node (node (lf 10625756967207314849808) (lf 1015872) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 17114325167) (lf 999902478013808700) (lf 17114325167) (lf 17114325167)) (lf 7315693645) (lf 3359091))) (node (node (node (lf 139271) (lf 1035914784640122910) (lf 139271) (lf 139271)) (node (lf 130304007577765) (lf 927837185985052718) (lf 130304007577765) (lf 130304007577765)) (node (lf 61028197523471) (lf 1153018271159943182) (lf 61028197523471) (lf 61028197523471)) (lf 1153058410315186360)) (node (node (lf 3288473615) (lf 8926265420) (lf 3288473615) (lf 3288473615)) (node (lf 12148170899) (lf 140752723214348) (lf 12148170899) (lf 12148170899)) (node (lf 12691900407449987383320) (lf 1153022670011826202) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3293461)) (node (node (lf 1270031589404983306) (lf 126455380754476) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 94905178124558541550665770) (lf 936838889090973732) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 128108608413863) (lf 1153043562746331192) (lf 128108608413863) (lf 128108608413863)) (lf 3342663)) (node (node (lf 99517413531813) (lf 139651802185806) (lf 99517413531813) (lf 99517413531813)) (node (lf 13624729795) (lf 1044959921273897028) (lf 13624729795) (lf 13624729795)) (lf 8523735087) (lf 3506557))) (node (node (node (lf 1646725) (lf 1116987274514333740) (lf 1646725) (lf 1646725)) (node (lf 34637904994343) (lf 1144016568389730362) (lf 34637904994343) (lf 34637904994343)) (node (lf 1712209) (lf 6789077440436839301140) (lf 1712209) (lf 1712209)) (lf 14093884496544902398014)) (node (node (lf 1543675923) (lf 1026938371710943318) (lf 1543675923) (lf 1543675923)) (node (lf 103915996995733) (lf 1044959917650018318) (lf 103915996995733) (lf 103915996995733)) (node (lf 53332689936415) (lf 8560118002699601379364) (lf 53332689936415) (lf 53332689936415)) (lf 3178789)) (node (node (lf 6375596055) (lf 139649654702126) (lf 6375596055) (lf 6375596055)) (node (lf 68723839311931) (lf 1022418282294476848) (lf 68723839311931) (lf 68723839311931)) (node (lf 136904835916005) (lf 7674737355146901635140) (lf 136904835916005) (lf 136904835916005)) (lf 3277145)) (node (node (lf 8486285992611741450374) (lf 136354743648356) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127008023109831) (lf 140752723837016) (lf 127008023109831) (lf 127008023109831)) (lf 974947) (lf 11678048302)))) (node (node (node (node (lf 1335429) (lf 15301927012) (lf 1335429) (lf 1335429)) (node (lf 15637815465) (lf 86867861569566) (lf 15637815465) (lf 15637815465)) (node (lf 15638012103) (lf 7674701295563557027852) (lf 15638012103) (lf 15638012103)) (lf 8523800663)) (node (node (lf 7453250302387237781643) (lf 98964972765236) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781505959233624260750) (lf 9150621006130030886998) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14497120404) (lf 7010456384819777716246) (lf 14497120404) (lf 14497120404)) (lf 3195139)) (node (node (lf 10256524826167014998022) (lf 1117019159478976517) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12819259559) (lf 1022418280549646358) (lf 12819259559) (lf 12819259559)) (node (lf 6510288977) (lf 1153022671488221232) (lf 6510288977) (lf 6510288977)) (lf 3260721)) (node (node (lf 999886538786652302) (lf 12483166266) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 69823350956063) (lf 1022439173552586808) (lf 69823350956063) (lf 69823350956063)) (lf 1958091) (lf 3342697))) (node (node (node (lf 1155205) (lf 783713205506916382) (lf 1155205) (lf 1155205)) (node (lf 59926672416781) (lf 9150620975343705309214) (lf 59926672416781) (lf 59926672416781)) (node (lf 12249124497688531386436) (lf 8191048001141289992206) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 13872496543863466164280)) (node (node (lf 81605370723245044590043142) (lf 117656670355520) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 97318524526737) (lf 1022408384273760268) (lf 97318524526737) (lf 97318524526737)) (node (lf 1108007568621101254) (lf 8560145016600784257046) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 3293453)) (node (node (lf 5972893717) (lf 10604118046) (lf 5972893717) (lf 5972893717)) (node (lf 66524816023593) (lf 1022431474957811738) (lf 66524816023593) (lf 66524816023593)) (node (lf 128108474179749) (lf 1153035865627951152) (lf 128108474179749) (lf 128108474179749)) (lf 3547567)) (node (node (lf 3422855203) (lf 786508) (lf 3422855203) (lf 3422855203)) (node (lf 35738356260913) (lf 140752723607612) (lf 35738356260913) (lf 35738356260913)) (lf 7315497005) (lf 3408249))) (node (node (node (lf 598033) (lf 1144001175697211422) (lf 598033) (lf 598033)) (node (lf 103915460010125) (lf 927837187193028654) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912858300559) (lf 8191201123528620867598) (lf 114912858300559) (lf 114912858300559)) (lf 1024123)) (node (node (lf 5435957261) (lf 136348368306252) (lf 5435957261) (lf 5435957261)) (node (lf 12550824099) (lf 1022407284896333838) (lf 12550824099) (lf 12550824099)) (node (lf 16711885001) (lf 8560145018799807512602) (lf 16711885001) (lf 16711885001)) (lf 3227927)) (node (node (lf 10671579283) (lf 98967723868206) (lf 10671579283) (lf 10671579283)) (node (lf 105016045559987) (lf 1044959919126413348) (lf 105016045559987) (lf 105016045559987)) (node (lf 9076870067985174806694) (lf 1153029269363392572) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3359055)) (node (node (lf 8412490009117514285188) (lf 14362214486) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11953940559313576148996) (lf 1022439174492110918) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 16040911023) (lf 3408255))) (node (node (node (lf 1384601) (lf 95666437619758) (lf 1384601) (lf 1384601)) (node (lf 34637770711055) (lf 6443073600) (lf 34637770711055) (lf 34637770711055)) (node (lf 62127843418185) (lf 7010555462912068419604) (lf 62127843418185) (lf 62127843418185)) (lf 141304358953151)) (node (node (lf 10403094675) (lf 1144031962022789206) (lf 10403094675) (lf 10403094675)) (node (lf 101716973625493) (lf 1022408384810631188) (lf 101716973625493) (lf 101716973625493)) (node (lf 69825364418591) (lf 7674728330355460833316) (lf 69825364418591) (lf 69825364418591)) (lf 3309861)) (node (node (lf 17044242358287) (lf 113261777895476) (lf 17044242358287) (lf 17044242358287)) (node (lf 35738221977645) (lf 1022424879364341808) (lf 35738221977645) (lf 35738221977645)) (node (lf 9150634525732254580904) (lf 1153035866970128452) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3318163)) (node (node (lf 3825541159) (lf 136354877866086) (lf 3825541159) (lf 3825541159)) (node (lf 8486466157489772093574) (lf 7674485122781442850828) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 111830139851395718072385586) (lf 12483354682))))) (node (node (node (node (node (lf 155655) (lf 13825064965) (lf 155655) (lf 155655)) (node (lf 3825606697) (lf 17046683760) (lf 3825606697) (lf 3825606697)) (node (lf 5973286983) (lf 1153002877862707212) (lf 5973286983) (lf 5973286983)) (lf 8389599349)) (node (node (lf 1006739467) (lf 1026916381478387758) (lf 1006739467) (lf 1006739467)) (node (lf 105015240155303) (lf 1035953265466703936) (lf 105015240155303) (lf 105015240155303)) (node (lf 101553901350691461298454544) (lf 1153022669609173012) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 1153061708850118878)) (node (node (lf 801725406134829203) (lf 8926494816) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 846776247694688404) (lf 1022424877485293588) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 14967038111) (lf 8560081975002093977638) (lf 14967038111) (lf 14967038111)) (lf 3309863)) (node (node (lf 87421577519247) (lf 12080513076) (lf 87421577519247) (lf 87421577519247)) (node (lf 103916399665325) (lf 140749300326448) (lf 103916399665325) (lf 103916399665325)) (node (lf 892971) (lf 1153049061244076102) (lf 892971) (lf 892971)) (lf 3514795))) (node (node (node (lf 1204363) (lf 1106032) (lf 1204363) (lf 1204363)) (node (lf 11745468587) (lf 927828391100006430) (lf 11745468587) (lf 11745468587)) (node (lf 15638143177) (lf 7674512145478718750734) (lf 15638143177) (lf 15638143177)) (lf 2040055)) (node (node (lf 9887797121270329483268) (lf 98964972994612) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 62125695688721) (lf 1144040757645852768) (lf 62125695688721) (lf 62125695688721)) (node (lf 48934106488855) (lf 7674584207470803320854) (lf 48934106488855) (lf 48934106488855)) (lf 3383707)) (node (node (lf 118208171532435) (lf 94568603549726) (lf 118208171532435) (lf 118208171532435)) (node (lf 16577257623) (lf 1022435872735952918) (lf 16577257623) (lf 16577257623)) (node (lf 811043) (lf 8191210149419573297200) (lf 811043) (lf 811043)) (lf 3309881)) (node (node (lf 4362330129) (lf 13825065024) (lf 4362330129) (lf 4362330129)) (node (lf 12819325103) (lf 882808887701962812) (lf 12819325103) (lf 12819325103)) (lf 1071986468854513834) (lf 3285391))) (node (node (node (lf 188423) (lf 927828393583034398) (lf 188423) (lf 188423)) (node (lf 90673421238059478307602444) (lf 7896017207143898185774) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 52232238784583) (lf 7674593210272011567118) (lf 52232238784583) (lf 52232238784583)) (lf 136905775456441)) (node (node (lf 7600770206283894702214) (lf 8926396480) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 97318457376912) (lf 1022421578413490188) (lf 97318457376912) (lf 97318457376912)) (node (lf 53332287348809) (lf 1153035863883120662) (lf 53332287348809) (lf 53332287348809)) (lf 3260687)) (node (node (lf 12416393367) (lf 102266124582956) (lf 12416393367) (lf 12416393367)) (node (lf 12416622761) (lf 1022413883442593828) (lf 12416622761) (lf 12416622761)) (node (lf 1062975421309026468) (lf 1153024871048380472) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3293509)) (node (node (lf 8338730055520019054755) (lf 117661569302606) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 35738222010417) (lf 1022435875420307518) (lf 35738222010417) (lf 35738222010417)) (lf 8523751535) (lf 3187075))) (node (node (node (lf 1187975) (lf 837764097616855084) (lf 1187975) (lf 1187975)) (node (lf 8707709976289488486540) (lf 8412553066105004310580) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 122609439662223) (lf 7674728318260832927758) (lf 122609439662223) (lf 122609439662223)) (lf 1711436586065756220)) (node (node (lf 11879456911) (lf 113258623926350) (lf 11879456911) (lf 11879456911)) (node (lf 31339638464533) (lf 1022420479036063758) (lf 31339638464533) (lf 31339638464533)) (node (lf 1663131) (lf 1153049058291286042) (lf 1663131) (lf 1663131)) (lf 3195163)) (node (node (lf 1302559) (lf 117659421818926) (lf 1302559) (lf 1302559)) (node (lf 855787295844221082) (lf 1022421580158320678) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 66528037642343) (lf 1153035866433257532) (lf 66528037642343) (lf 66528037642343)) (lf 3178833)) (node (node (lf 10846892702916925472774) (lf 15435874400) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 56630687948871) (lf 1022439175163199568) (lf 56630687948871) (lf 56630687948871)) (lf 62129454063665) (lf 8926265351)))) (node (node (node (node (lf 548875) (lf 14362001415) (lf 548875) (lf 548875)) (node (lf 11879653543) (lf 7600842271570151194654) (lf 11879653543) (lf 11879653543)) (node (lf 7047028805) (lf 7674593209172499939340) (lf 7047028805) (lf 7047028805)) (lf 8389566517)) (node (node (lf 9597722763) (lf 95666438111278) (lf 9597722763) (lf 9597722763)) (node (lf 105015105872015) (lf 125352647884876) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027440272) (lf 1153029266679037972) (lf 14027440272) (lf 14027440272)) (lf 1148553160883421374)) (node (node (lf 10182836929063844724740) (lf 1035953267547095140) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12416606359) (lf 1022435872601735188) (lf 12416606359) (lf 12416606359)) (node (lf 140202699579599) (lf 1153024869840420902) (lf 140202699579599) (lf 140202699579599)) (lf 3457325)) (node (node (lf 122606218076303) (lf 12482773050) (lf 122606218076303) (lf 122606218076303)) (node (lf 12685050028) (lf 1022420481854636088) (lf 12685050028) (lf 12685050028)) (node (lf 614443) (lf 1153049061915164752) (lf 614443) (lf 614443)) (lf 3506533))) (node (node (node (lf 1597603) (lf 1089660) (lf 1597603) (lf 1597603)) (node (lf 11745452171) (lf 927828392979054622) (lf 11745452171) (lf 11745452171)) (node (lf 1695947) (lf 6936651389728249266190) (lf 1695947) (lf 1695947)) (lf 16577781975)) (node (node (lf 94567463469188) (lf 102263507648570) (lf 94567463469188) (lf 94567463469188)) (node (lf 62125695672337) (lf 9372063007504822370404) (lf 62125695672337) (lf 62125695672337)) (node (lf 122610110881943) (lf 1153018271696814102) (lf 122610110881943) (lf 122610110881943)) (lf 3260681)) (node (node (lf 1253401) (lf 10603724830) (lf 1253401) (lf 1253401)) (node (lf 1107986675349635222) (lf 1022408385213284378) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1859747) (lf 8560172052492199690288) (lf 1859747) (lf 1859747)) (lf 3473723)) (node (node (lf 1297071879068254224) (lf 15435874368) (lf 1297071879068254224) (lf 1297071879068254224)) (node (lf 140200551866543) (lf 1022431477239513148) (lf 140200551866543) (lf 140200551866543)) (lf 7584194637) (lf 3457393))) (node (node (node (lf 1237127) (lf 86870344859678) (lf 1237127) (lf 1237127)) (node (lf 103915460059277) (lf 95663954591790) (lf 103915460059277) (lf 103915460059277)) (node (lf 43435743043599) (lf 7674638246268285353998) (lf 43435743043599) (lf 43435743043599)) (lf 141303956054201)) (node (node (lf 1187857) (lf 139646903238720) (lf 1187857) (lf 1187857)) (node (lf 1482931) (lf 1022435872064864268) (lf 1482931) (lf 1482931)) (node (lf 12691792317210438467608) (lf 7010555466210603302938) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3195157)) (node (node (lf 14564139161) (lf 117659287601196) (lf 14564139161) (lf 14564139161)) (node (lf 1116994424494424216) (lf 1022421580024102948) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 108203214782563847118798886) (lf 7674737348549831868472) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3227975)) (node (node (lf 88253503491431971867082756) (lf 13825343566) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 11806208975238779568176) (lf 1022431477776384068) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 7449927759) (lf 3416479))) (node (node (node (lf 1187973) (lf 94566926254124) (lf 1187973) (lf 1187973)) (node (lf 26941189349415) (lf 1144013269855109172) (lf 26941189349415) (lf 26941189349415)) (node (lf 8781650092566125297806) (lf 1153040261392826382) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 69826975096895)) (node (node (lf 14027202705) (lf 1144027563976278094) (lf 14027202705) (lf 14027202705)) (node (lf 101716973740197) (lf 936826794463068174) (lf 101716973740197) (lf 101716973740197)) (node (lf 69825498701911) (lf 8560081973902582349860) (lf 69825498701911) (lf 69825498701911)) (lf 3211553)) (node (node (lf 6375596059) (lf 11677859886) (lf 6375596059) (lf 6375596059)) (node (lf 1548349) (lf 1022431475763118118) (lf 1548349) (lf 1548349)) (node (lf 66527500738633) (lf 1153049060572987452) (lf 66527500738633) (lf 66527500738633)) (lf 3178841)) (node (node (lf 127005338427555) (lf 17046683744) (lf 127005338427555) (lf 127005338427555)) (node (lf 118211393151171) (lf 140751448006736) (lf 118211393151171) (lf 118211393151171)) (lf 974965) (lf 10604306462)))) (node (node (node (node (lf 77978150488493595035746308) (lf 786439) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416524453) (lf 8412526032412612132894) (lf 12416524453) (lf 12416524453)) (node (lf 13490512069) (lf 1153022669072302092) (lf 13490512069) (lf 13490512069)) (lf 8121147495)) (node (node (lf 10403045515) (lf 98964972601396) (lf 10403045515) (lf 10403045515)) (node (lf 8781442908838841073806) (lf 1035941171509903438) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1777813) (lf 1153049057888632852) (lf 1777813) (lf 1777813)) (lf 2105598)) (node (node (lf 12147957909) (lf 1117018060839911524) (lf 12147957909) (lf 12147957909)) (node (lf 12416508055) (lf 1022401787874983958) (lf 12416508055) (lf 12416508055)) (node (lf 53332690018385) (lf 1153043561538371622) (lf 53332690018385) (lf 53332690018385)) (lf 3457327)) (node (node (lf 122608365592727) (lf 12483035194) (lf 122608365592727) (lf 122608365592727)) (node (lf 69823350956091) (lf 936849884207251512) (lf 69823350956091) (lf 69823350956091)) (lf 1941707) (lf 3457383))) (node (node (node (lf 172037) (lf 17046741118) (lf 172037) (lf 172037)) (node (lf 33538393350181) (lf 1144001175227203614) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535388921869) (lf 1153003977508569102) (lf 44535388921869) (lf 44535388921869)) (lf 66528306077785)) (node (node (lf 81604190059559036492267526) (lf 8926101568) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 91882494582086001678942224) (lf 1022399588180606988) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 135804653068487) (lf 8191201127926667378710) (lf 135804653068487) (lf 135804653068487)) (lf 3195149)) (node (node (lf 5972893719) (lf 10603986974) (lf 5972893719) (lf 5972893719)) (node (lf 35737953542185) (lf 1022420479841370138) (lf 35737953542185) (lf 35737953542185)) (node (lf 107598678076773038304280644) (lf 1153030368069730352) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3375425)) (node (node (lf 1297089473536000016) (lf 17046683712) (lf 1297089473536000016) (lf 1297089473536000016)) (node (lf 17114325151) (lf 1044938474623098940) (lf 17114325151) (lf 17114325151)) (lf 7315693613) (lf 3424627))) (node (node (node (lf 335879) (lf 86870344990750) (lf 335879) (lf 335879)) (node (lf 103915728511117) (lf 95663954690094) (lf 103915728511117) (lf 103915728511117)) (node (lf 100949364644900102929465414) (lf 7674674275065304383502) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1153058410315055288)) (node (node (lf 5435957263) (lf 125353251864652) (lf 5435957263) (lf 5435957263)) (node (lf 1532083) (lf 1022398488803180558) (lf 1532083) (lf 1532083)) (node (lf 14564384969) (lf 7010609509406131847194) (lf 14564384969) (lf 14564384969)) (lf 3326229)) (node (node (lf 1270046982769172498) (lf 11543642156) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 94905178124558541550665754) (lf 1022431475628900388) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9076870068535266394310) (lf 7674701321951836094524) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3391821)) (node (node (lf 125905692598437) (lf 14362083414) (lf 125905692598437) (lf 125905692598437)) (node (lf 1017924579749298371) (lf 140752723673156) (lf 1017924579749298371) (lf 1017924579749298371)) (lf 7449731119) (lf 3539325))) (node (node (node (lf 1253521) (lf 94566926483500) (lf 1253521) (lf 1253521)) (node (lf 26941189316623) (lf 102262903668794) (lf 26941189316623) (lf 26941189316623)) (node (lf 53331750412365) (lf 1153003977911222292) (lf 53331750412365) (lf 53331750412365)) (lf 14093884496544365527102)) (node (node (lf 1812111379) (lf 1035945570965700694) (lf 1812111379) (lf 1812111379)) (node (lf 99517816152213) (lf 140752723230734) (lf 99517816152213) (lf 99517816152213)) (node (lf 69825498701855) (lf 7674692301558441803812) (lf 69825498701855) (lf 69825498701855)) (lf 3195173)) (node (node (lf 4228112399) (lf 102266661453876) (lf 4228112399) (lf 4228112399)) (node (lf 33539064504365) (lf 846773493613166640) (lf 33539064504365) (lf 33539064504365)) (node (lf 1117020816129425608) (lf 8191246189211708604484) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3293529)) (node (node (lf 1384489) (lf 15301836900) (lf 1384489) (lf 1384489)) (node (lf 7896134315035445444742) (lf 140752723886174) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 974899) (lf 12080021511)))) (node (node (node (node (lf 1597573) (lf 15435874311) (lf 1597573) (lf 1597573)) (node (lf 15637881001) (lf 1116979577060065310) (lf 15637881001) (lf 15637881001)) (node (lf 14027399365) (lf 1153035863212032012) (lf 14027399365) (lf 14027399365)) (lf 7986798679)) (node (node (lf 1155085) (lf 1026919680013271092) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 1035953265466703968) (lf 1450033) (lf 1450033)) (node (lf 1761367) (lf 7674539171474529533974) (lf 1761367) (lf 1761367)) (lf 3260675)) (node (node (lf 84023517438318590189256710) (lf 126452763689062) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12819259543) (lf 846759199962005526) (lf 12819259543) (lf 12819259543)) (node (lf 1585320401457315920) (lf 7010609521500759752752) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3309873)) (node (node (lf 999903581552459926) (lf 136351925076026) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 34638576082975) (lf 1044959920468590648) (lf 34638576082975) (lf 34638576082975)) (lf 1958059) (lf 3359083))) (node (node (node (lf 1220741) (lf 810734803271188510) (lf 1220741) (lf 1220741)) (node (lf 33538124849165) (lf 783720899605282860) (lf 33538124849165) (lf 33538124849165)) (node (lf 100344827885064449117683724) (lf 8559982882616152113166) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 13872496543863466033208)) (node (node (lf 96217938911371) (lf 6442975239) (lf 96217938911371) (lf 96217938911371)) (node (lf 797232803100295312) (lf 1022413881831981068) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1108007568621101206) (lf 1153025968278323222) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 3326221)) (node (node (lf 466969) (lf 136350046027806) (lf 466969) (lf 466969)) (node (lf 11511056563710483300376) (lf 1022435873004388378) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1062977070778040516) (lf 1153040263674527792) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3178821)) (node (node (lf 11208532131) (lf 15301640268) (lf 11208532131) (lf 11208532131)) (node (lf 4362592317) (lf 140750105829436) (lf 4362592317) (lf 4362592317)) (lf 15906676909) (lf 3424633))) (node (node (node (lf 335897) (lf 1144001175831429150) (lf 335897) (lf 335897)) (node (lf 130304812884109) (lf 8486430111093989425198) (lf 130304812884109) (lf 130304812884109)) (node (lf 122609573945543) (lf 1153024868229808142) (lf 122609573945543) (lf 122609573945543)) (lf 1040507)) (node (node (lf 401425) (lf 8926494796) (lf 401425) (lf 401425)) (node (lf 12550824083) (lf 1022408384407977998) (lf 12550824083) (lf 12550824083)) (node (lf 16711884953) (lf 8191291202118238208026) (lf 16711884953) (lf 16711884953)) (lf 3277079)) (node (node (lf 102815008776331) (lf 102266258800686) (lf 102815008776331) (lf 102815008776331)) (node (lf 105016045559963) (lf 140752723410980) (lf 105016045559963) (lf 105016045559963)) (node (lf 1908841) (lf 1153030368875036732) (lf 1908841) (lf 1908841)) (lf 3408207)) (node (node (lf 8412526037914533249156) (lf 136353804124246) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1026930679425286276) (lf 1044959921408114758) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 17114718415) (lf 3441023))) (node (node (node (lf 1646745) (lf 95666437718062) (lf 1646745) (lf 1646745)) (node (lf 91277957943850287122169894) (lf 113256140750912) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 62128917192781) (lf 7674638249566820237332) (lf 62128917192781) (lf 62128917192781)) (lf 141304358887647)) (node (node (lf 12013707411) (lf 1144031962157006934) (lf 12013707411) (lf 12013707411)) (node (lf 103915996881045) (lf 1022413882368851988) (lf 103915996881045) (lf 103915996881045)) (node (lf 69825364353055) (lf 7674737337554715590692) (lf 69825364353055) (lf 69825364353055)) (lf 3162407)) (node (node (lf 34636696870927) (lf 117659824472116) (lf 34636696870927) (lf 34636696870927)) (node (lf 68723839311925) (lf 936845486160740400) (lf 68723839311925) (lf 68723839311925)) (node (lf 1117020816129196200) (lf 1153043563551637572) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3375457)) (node (node (lf 7046766631) (lf 15436054630) (lf 7046766631) (lf 7046766631)) (node (lf 8486466157489704943750) (lf 1152999579327774732) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 2023651) (lf 524293))))) (node (node (node (node (node (lf 548871) (lf 13825064967) (lf 548871) (lf 548871)) (node (lf 7046832169) (lf 16644014200) (lf 7046832169) (lf 7046832169)) (node (lf 7047028807) (lf 1153003977374351372) (lf 7047028807) (lf 7047028807)) (lf 8121131109)) (node (node (lf 1812045835) (lf 1035923580733145134) (lf 1812045835) (lf 1812045835)) (node (lf 97318524477583) (lf 1144039658134208576) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027440328) (lf 7674692292762348781588) (lf 14027440328) (lf 14027440328)) (lf 1153061708850118846)) (node (node (lf 1220629) (lf 139646903238752) (lf 1220629) (lf 1220629)) (node (lf 846777897163456660) (lf 1022425976996937748) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 17114587343) (lf 1153018272770555942) (lf 17114587343) (lf 17114587343)) (lf 3326247)) (node (node (lf 105014032031895) (lf 136351522422836) (lf 105014032031895) (lf 105014032031895)) (node (lf 103916332548268) (lf 140752723509296) (lf 103916332548268) (lf 103916332548268)) (node (lf 909387) (lf 8191327260602071187536) (lf 909387) (lf 909387)) (lf 3391845))) (node (node (node (lf 1335435) (lf 16643981317) (lf 1335435) (lf 1335435)) (node (lf 12550774955) (lf 8412643126002923978782) (lf 12550774955) (lf 12550774955)) (node (lf 8560262142083443769540) (lf 5682272792713718054926) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 17114783975)) (node (node (lf 95117487743115) (lf 1144013270325116980) (lf 95117487743115) (lf 95117487743115)) (node (lf 35737416605737) (lf 139646433460320) (lf 35737416605737) (lf 35737416605737)) (node (lf 52232641372183) (lf 7010555464011580047382) (lf 52232641372183) (lf 52232641372183)) (lf 3178761)) (node (node (lf 14429642899) (lf 95668115193886) (lf 14429642899) (lf 14429642899)) (node (lf 855785096216887446) (lf 1022439171270885398) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1876195) (lf 8560145030894435418160) (lf 1876195) (lf 1876195)) (lf 3359035)) (node (node (lf 6510092319) (lf 14362001472) (lf 6510092319) (lf 6510092319)) (node (lf 12819325087) (lf 1022424880169648188) (lf 12819325087) (lf 12819325087)) (lf 1941613) (lf 3375473))) (node (node (node (lf 319495) (lf 927828393717252126) (lf 319495) (lf 319495)) (node (lf 97318390292645) (lf 837765192497971246) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535523106831) (lf 1153012773601722382) (lf 44535523106831) (lf 44535523106831)) (lf 136905775325369)) (node (node (lf 7600842263877932630150) (lf 136347495432197) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 97318323159184) (lf 1022424876948422668) (lf 97318323159184) (lf 97318323159184)) (node (lf 66526963769431) (lf 8560289131788860375062) (lf 66526963769431) (lf 66526963769431)) (lf 3293455)) (node (node (lf 14563877015) (lf 11543248940) (lf 14563877015) (lf 14563877015)) (node (lf 16711622837) (lf 1022418281489170468) (lf 16711622837) (lf 16711622837)) (node (lf 1892455) (lf 7674701319752812838968) (lf 1892455) (lf 1892455)) (lf 3342661)) (node (node (lf 1351717) (lf 13825212494) (lf 1351717) (lf 1351717)) (node (lf 4362575929) (lf 1044959920871243838) (lf 4362575929) (lf 4362575929)) (lf 7584211023) (lf 3219847))) (node (node (node (lf 1253511) (lf 94566925991980) (lf 1253511) (lf 1253511)) (node (lf 8707709974640019669132) (lf 98962489475124) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8781650092566125297862) (lf 8191237152325639897102) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1711436586065690684)) (node (node (lf 14026940559) (lf 1026933971449659397) (lf 14026940559) (lf 14026940559)) (node (lf 33538661720085) (lf 1022421578547707918) (lf 33538661720085) (lf 33538661720085)) (node (lf 14899822746) (lf 7674593222366639472676) (lf 14899822746) (lf 14899822746)) (lf 3244315)) (node (node (lf 2080595991) (lf 11677728814) (lf 2080595991) (lf 2080595991)) (node (lf 855787295844155546) (lf 1022424878693253158) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 62129454243881) (lf 8191327249606954909756) (lf 62129454243881) (lf 62129454243881)) (lf 3244369)) (node (node (lf 88859811084653856798556166) (lf 917600) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98530627489893313900199942) (lf 1044959922079203408) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 13577312605488510992464) (lf 10603446277)))) (node (node (node (node (lf 286739) (lf 14362402902) (lf 286739) (lf 286739)) (node (lf 12416524455) (lf 7895990176750040891422) (lf 12416524455) (lf 12416524455)) (node (lf 5973352521) (lf 7674638245168773726220) (lf 5973352521) (lf 5973352521)) (lf 7852564533)) (node (node (lf 10403029131) (lf 1144009971790233646) (lf 10403029131) (lf 10403029131)) (node (lf 131404458745999) (lf 963883576398102606) (lf 131404458745999) (lf 131404458745999)) (node (lf 114912791167120) (lf 7674737328758622568468) (lf 114912791167120) (lf 114912791167120)) (lf 17249059064)) (node (node (lf 1243022085866012676) (lf 1035953267681312868) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 12819308711) (lf 1022439171136667668) (lf 12819308711) (lf 12819308711)) (node (lf 122609976598687) (lf 7674728331454972461094) (lf 122609976598687) (lf 122609976598687)) (lf 3522861)) (node (node (lf 122608365592731) (lf 12482871354) (lf 122608365592731) (lf 122608365592731)) (node (lf 1564735) (lf 1022421581366280248) (lf 1564735) (lf 1564735)) (node (lf 109412288176133264657432618) (lf 1153043564893814872) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3359079))) (node (node (node (lf 7158066364012550996100) (lf 1015815) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1417261) (lf 963857188119035934) (lf 1417261) (lf 1417261)) (node (lf 13893197963) (lf 7010438366023221690382) (lf 13893197963) (lf 13893197963)) (lf 2023655)) (node (node (lf 94567664820356) (lf 1026922978548154426) (lf 94567664820356) (lf 94567664820356)) (node (lf 62126769446953) (lf 9372063008604333998182) (lf 62126769446953) (lf 62126769446953)) (node (lf 135804250415303) (lf 8191183113528157863958) (lf 135804250415303) (lf 135804250415303)) (lf 3293449)) (node (node (lf 1677910037) (lf 10603823134) (lf 1677910037) (lf 1677910037)) (node (lf 1107989974287171734) (lf 1022413882771505178) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1876069) (lf 1153029268558086192) (lf 1876069) (lf 1876069)) (lf 3522875)) (node (node (lf 1297089471254298640) (lf 917568) (lf 1297089471254298640) (lf 1297089471254298640)) (node (lf 140200551866527) (lf 972880880249536572) (lf 140200551866527) (lf 140200551866527)) (lf 7584194605) (lf 3482023))) (node (node (node (lf 1368199) (lf 86867861291015) (lf 1368199) (lf 1368199)) (node (lf 103915728511141) (lf 1035923578652459054) (lf 103915728511141) (lf 103915728511141)) (node (lf 52232104534031) (lf 8191147080333092323342) (lf 52232104534031) (lf 52232104534031)) (lf 136904835801273)) (node (node (lf 1140973581) (lf 113258623778892) (lf 1140973581) (lf 1140973581)) (node (lf 12550840499) (lf 1022439170599796748) (lf 12550840499) (lf 12550840499)) (node (lf 12691900403601495359512) (lf 8191147086930162090010) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3227925)) (node (node (lf 1269787) (lf 11543511084) (lf 1269787) (lf 1269787)) (node (lf 1531963) (lf 1022424878559035428) (lf 1531963) (lf 1531963)) (node (lf 108203214782563297027211302) (lf 8191291218610912624696) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3260743)) (node (node (lf 88255274378863047984037892) (lf 136353267253326) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4765294659) (lf 1022435875822960708) (lf 4765294659) (lf 4765294659)) (lf 7449927727) (lf 3441021))) (node (node (node (lf 1253509) (lf 1026915281966759980) (lf 1253509) (lf 1253509)) (node (lf 34637904994347) (lf 1026919679409291316) (lf 34637904994347) (lf 34637904994347)) (node (lf 8781650092566125265038) (lf 1153043559927758862) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 14093884496544902529118)) (node (node (lf 936845489248256140) (lf 1144027564110495822) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 101716973740181) (lf 1022431474152505358) (lf 101716973740181) (lf 101716973740181)) (node (lf 53332690001951) (lf 1153018272636338212) (lf 53332690001951) (lf 53332690001951)) (lf 3244321)) (node (node (lf 2080563215) (lf 136351119769646) (lf 2080563215) (lf 2080563215)) (node (lf 35738222026805) (lf 1044959919260631078) (lf 35738222026805) (lf 35738222026805)) (node (lf 66528037642313) (lf 1153035866567475262) (lf 66528037642313) (lf 66528037642313)) (lf 3211609)) (node (node (lf 15503515811) (lf 126459138850916) (lf 15503515811) (lf 15503515811)) (node (lf 127007486173379) (lf 1022439175700070488) (lf 127007486173379) (lf 127007486173379)) (lf 958563) (lf 11543830572)))) (node (node (node (node (lf 1138821) (lf 1106016) (lf 1138821) (lf 1138821)) (node (lf 15637749925) (lf 86866519392286) (lf 15637749925) (lf 15637749925)) (node (lf 14027399367) (lf 8560136003903971360780) (lf 14027399367) (lf 14027399367)) (lf 8121147479)) (node (node (lf 11476787339) (lf 927840488210939956) (lf 11476787339) (lf 11476787339)) (node (lf 8781505959783715651726) (lf 1144031961552781398) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14564237461) (lf 6493947550754970746902) (lf 14564237461) (lf 14564237461)) (lf 2105592)) (node (node (lf 810731505810817156) (lf 125353252061284) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16577405095) (lf 1022407285433204758) (lf 16577405095) (lf 16577405095)) (node (lf 6510338137) (lf 7674674293757002055728) (lf 6510338137) (lf 6510338137)) (lf 3211569)) (node (node (lf 122608365592719) (lf 125356808634426) (lf 122608365592719) (lf 122608365592719)) (node (lf 35738356146207) (lf 1022431476971077688) (lf 35738356146207) (lf 35738356146207)) (lf 1941675) (lf 3211625))) (node (node (node (lf 303109) (lf 17046683655) (lf 303109) (lf 303109)) (node (lf 26941055082509) (lf 8486529181489698734110) (lf 26941055082509) (lf 26941055082509)) (node (lf 42336231399437) (lf 6493947546356924235790) (lf 42336231399437) (lf 42336231399437)) (lf 66527500640313)) (node (node (lf 81605370651179753903570950) (lf 113258623778880) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 91882494649641645491159056) (lf 1022401787203895308) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 122609976533143) (lf 1153024868766679062) (lf 122609976533143) (lf 122609976533143)) (lf 3244301)) (node (node (lf 204821) (lf 125354929586206) (lf 204821) (lf 204821)) (node (lf 66524816023605) (lf 1022424877887946778) (lf 66524816023605) (lf 66524816023605)) (node (lf 107598678076773038304280612) (lf 8191291214212866113584) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3408193)) (node (node (lf 2617548835) (lf 13825065036) (lf 2617548835) (lf 2617548835)) (node (lf 140200551768223) (lf 1044959920737026108) (lf 140200551768223) (lf 140200551768223)) (lf 8389501005) (lf 3252619))) (node (node (node (lf 204817) (lf 1116979577932939294) (lf 204817) (lf 204817)) (node (lf 130304812916909) (lf 1026916379263598638) (lf 130304812916909) (lf 130304812916909)) (node (lf 100949364581849158054887438) (lf 8191183109130111352846) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 1121531562716496056)) (node (node (lf 139277) (lf 126452763508812) (lf 139277) (lf 139277)) (node (lf 1466531) (lf 1022399588314824718) (lf 1466531) (lf 1466531)) (node (lf 16711885015) (lf 1153024869035114522) (lf 16711885015) (lf 16711885015)) (lf 3162391)) (node (node (lf 1270046982769172490) (lf 11543740460) (lf 1270046982769172490) (lf 1270046982769172490)) (node (lf 94905178124558541550600218) (lf 936838890701586468) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9076870068535266394278) (lf 1153025970828460092) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3457357)) (node (node (lf 125906229502117) (lf 125358687682646) (lf 125906229502117) (lf 125906229502117)) (node (lf 1613893) (lf 1022431477910601798) (lf 1613893) (lf 1613893)) (lf 17114718439) (lf 3359103))) (node (node (node (lf 1384593) (lf 810743599364210734) (lf 1384593) (lf 1384593)) (node (lf 34637904994319) (lf 1144016568389992506) (lf 34637904994319) (lf 34637904994319)) (node (lf 62127843434573) (lf 7674584206371291693076) (lf 62127843434573) (lf 62127843434573)) (lf 115457101795695841518534718)) (node (node (lf 1812127763) (lf 117656670568534) (lf 1812127763) (lf 1812127763)) (node (lf 103916265447589) (lf 1022401787740766228) (lf 103916265447589) (lf 103916265447589)) (node (lf 69825364418639) (lf 1153024869706203172) (lf 69825364418639) (lf 69825364418639)) (lf 3227941)) (node (node (lf 6375596047) (lf 12080119860) (lf 6375596047) (lf 6375596047)) (node (lf 68723570860085) (lf 1022420481317765168) (lf 68723570860085) (lf 68723570860085)) (node (lf 1117020816129425576) (lf 8191291225207982391364) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3342681)) (node (node (lf 2751782949) (lf 139653278580836) (lf 2751782949) (lf 2751782949)) (node (lf 8486430125394151096454) (lf 140753059471464) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 811091) (lf 12080701492)))) (node (node (node (node (lf 1138823) (lf 15436144742) (lf 1138823) (lf 1138823)) (node (lf 3154485291) (lf 927828389892030494) (lf 3154485291) (lf 3154485291)) (node (lf 15638012101) (lf 1153040261258608652) (lf 15638012101) (lf 15638012101)) (lf 17114800375)) (node (node (lf 9887652990688889487364) (lf 1035926879268028468) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 35737416622125) (lf 125351842578528) (lf 35737416622125) (lf 35737416622125)) (node (lf 52232775721031) (lf 8191048005539336503318) (lf 52232775721031) (lf 52232775721031)) (lf 3416479)) (node (node (lf 10256777027746147745798) (lf 8926494832) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12013854871) (lf 1022424877619511318) (lf 12013854871) (lf 12013854871)) (node (lf 827491) (lf 7674692308155511570480) (lf 827491) (lf 827491)) (lf 3178809)) (node (node (lf 999903581552459918) (lf 12483264570) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 69823216705583) (lf 140752723574840) (lf 69823216705583) (lf 69823216705583)) (lf 1859787) (lf 3391851))) (node (node (node (lf 1351813) (lf 837756401035460638) (lf 1351813) (lf 1351813)) (node (lf 90671650296583557193433100) (lf 94565516967980) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 12249124497688531386380) (lf 1153006176531857422) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 141303956299993)) (node (node (lf 113810124955787) (lf 9060483136) (lf 113810124955787) (lf 113810124955787)) (node (lf 97318457409704) (lf 1022418279878557708) (lf 97318457409704) (lf 97318457409704)) (node (lf 1108004270018969750) (lf 1153029266813255702) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3162383)) (node (node (lf 729113) (lf 10604216350) (lf 729113) (lf 729113)) (node (lf 11511308765289616048152) (lf 1044959918455324698) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1062977070778040484) (lf 1153043562209460272) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3195205)) (node (node (lf 11476967587) (lf 917580) (lf 11476967587) (lf 11476967587)) (node (lf 35738356228145) (lf 1022424880303865918) (lf 35738356228145) (lf 35738356228145)) (lf 15906668716) (lf 3449251))) (node (node (node (lf 598041) (lf 783720902088310828) (lf 598041) (lf 598041)) (node (lf 6936768500368374268044) (lf 95665028595758) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912858267791) (lf 7674701296663068655630) (lf 114912858267791) (lf 114912858267791)) (lf 1007675)) (node (node (lf 663569) (lf 139646903238732) (lf 663569) (lf 663569)) (node (lf 1482805) (lf 1022413881966198798) (lf 1482805) (lf 1482805)) (node (lf 1117012018962432152) (lf 1153035864151556122) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3293463)) (node (node (lf 10671579275) (lf 11677466670) (lf 10671579275) (lf 10671579275)) (node (lf 103916399648923) (lf 1022413883576811558) (lf 103916399648923) (lf 103916399648923)) (node (lf 62129454243941) (lf 7969930291925018607676) (lf 62129454243941) (lf 62129454243941)) (lf 3440975)) (node (node (lf 8412526040113556504708) (lf 14362312790) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630279) (lf 140752723689542) (lf 1630279) (lf 1630279)) (lf 17114718383) (lf 3473791))) (node (node (node (lf 1646761) (lf 927837189676056622) (lf 1646761) (lf 1646761)) (node (lf 91277957943850287122169870) (lf 117654187327552) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62127843418129) (lf 1153018271562596372) (lf 62127843418129) (lf 62127843418129)) (lf 141304358887615)) (node (node (lf 10403111059) (lf 125353251864672) (lf 10403111059) (lf 10403111059)) (node (lf 846777897163571364) (lf 1022418280415428628) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 12913153249393488019486) (lf 8191291207615796346916) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3211559)) (node (node (lf 52231030431771) (lf 12080382004) (lf 52231030431771) (lf 52231030431771)) (node (lf 68723839311917) (lf 1022431476434206768) (lf 68723839311917) (lf 68723839311917)) (node (lf 1117020815994978472) (lf 1153049061109858372) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3408225)) (node (node (lf 3288670245) (lf 139653412798566) (lf 3288670245) (lf 3288670245)) (node (lf 1646665) (lf 5682263784414951669772) (lf 1646665) (lf 1646665)) (lf 2023603) (lf 1089600))))))
set_option maxRecDepth 524288 in
private def p27630 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x149c2a045458a4e1512011c03f004538960278e24981708e411a8c0a8d331a6400a476781c2100c3b34eed81321692775cd411a7a18dc68d4ee987f214ac3014ee78c06041404d4ee59aca146c6b4409b8b42167c04d8e1a9dc735141e58d209dc3172c2a64edf8bfa194276ec5b50396090276dc52d0b4207741314ed9885211d422c434b8796354a1a4c34b06913b5e31184d70ca93b560a381450ca90d261a48080804701a401181dc9ccf26cc49f81a713d51a9632d86a48f97399c3e547d78cb61f5a769c60b0b62198e32d86629da3089c1314e2f873638ba386c7af0e193b3e41d81a7110537c60d3889a8ccb196c3324dad844636b23ebc6631be21f5a3b0c7af0ec13b363f48727834e204a352c6a50e4d3b2e3ea86a3079938be32d8e2f0cc53b263128dba9d8f3b1416a83889d8b189430143098612180a761c859034e2412760c03d007e3afe1668ebe8e231f643884ebf868e0c0a75ec53117ed3aee0fb8b6e9d373a6c0314eb980c63a6c0524eb780da01c415e4eb59b921cd23c9c7930f7e1d7a759c2d506513ac626b84ba8f171ebc3c54eaf8b96152a355c7b70d56018a3b3c4850ece018a741c0631d060732756c60b0b62147c1818301038e0db429b86631d571e243df87ce8ee31edc3b884d29d5305140404ea7850a07ca752c4a909620682751c76d0daf1f1436b4ea1835e3a2e74586da9d3f1dbc366c7c70d993a7674681b49d373a243544e998dde06d274bc13d1bd91ad6079811c82af055c35a4e95809a013c1984e938f6e1dc2748c6eb0d7f1f1435f4e8f835e3a363b88e8b8f6e1bba744c7c70d693a1e210865094cb0df41b98a649d0b1ad43e386d89d071bd43544e8189a61ab603186ad0ee539fe17c83888ecf1aac3db87668def1edc37b4e7d81ce02026cdcd9b079939ee0a680809cf3135c25e4e7786620ca407f8145025539d62dc837f0ccd38a62ef8e289ce7189c2eb86868f3f35ec2988d008b1f171c23b858f0f3e11523b1c7850ec539c607680808e5f1cec3974e4f8b22393a3cac7af0f291f5e3eb87270ce3197433885f506a539be6e487c89cdb17a414e82929cd70ed46ca4e698c021692733c7cd0efd39963e4875b8fb21d6a6fdc5211bf5398e30c85cb0cdd398607280c49cbf0f942a54e03875608ac7014e5d84320d3272dc4b706611b8e3e286e29cb31bc472bc6ad00c5395637787218f6e1c82729c2170af91e7e3cf87cd0eb939463ba87258ef61c92727c62b0d0939361d6868a9c97171433747a18f42163a724c6290d090b762d184e685b70b6c16e8e239c46139a34fc69f0f95391e23b85ea8d4b1a943e486629c8b030423646758cba19d2721c3f31b2d39062e886748f071f2c3e68736891b12343ad46a18d421e0a71ace351c7f0e9c2d18e029c330e9c70c4e3d85aa0e9c1b24e3b875e1a3271cc63109810b0e6f88710857f0b0c03b82be9c6f0ea46ca4e3582c2139a719c1611c2d10be217842b005d38c632e86611c5f3814716c65d0c32172c338454f8a42153a715c5290bb20fcc316855a9c530eb43434e2787661a1a712c5290a5a07ca3cec6a50f3a163a711c433086200ba710c2850589387e2af854c9c3b38043ee4e1b8a5614b40174e1985aa0daa70bc50509cd385630d84f70cdd1d5e3d787569c2717a4708c7cb0f9a1ea2707cd990f4d38362d78dfd0bd21c443ec87a69c171714704c65d0ce1381e15585ea9c0b37c43eb4e0385aa37ca700c7bf0f2537fe111827c9bfb087c150827c9b47368c2c74dfb87ca153a6fcc4730bd516362c2858d0bd609c422c4df78c6214146fac129098119be32e866e9be705841b54df18fb21f2238ac7af0e2937be06580c9004a01d40954ded8682018c39186ad8f4a1ab26f5c2d90c0537a61e883f6836300fc10581bd03b902a601d82550151042609b80f5021206c46f3c6cd02af1f1c376415582ae00240aa4de581ae06b26f1c0fd0c050d8e16783629bc318c40954ddf859a0caa6eec03d059a0b6408b4d978c5e365a6edc4ab0c05376601e81490101118e0de81da87a7118c1e983f49baf013c10780809bab03ec08b4dd381f6052408b44b5896a180a6e8c41708ba123a6e7c051083602023dac255058d1ece29486270c051d261ae81628e5700ec05446f58f8e1bd2334c7c50e9117ee113826704c20da404780e90155162e21180808b07160c33487c90d4a1c9c3d983530b1617ea2c1c5830b0a17ec1a987b50f7e1caa3d1c7590b1e1a843d14dcd8bc211c26e5c15b02be00ba6e4c7d90e4d371e6de851c891b1f643be4487890e01e42464dc588ea10a421f4dc387da00ba6e0c129097914f6293853c9b7f1b6c3db86c28e7318c430146a38d461ce26decd990ef936ee16a86029b73199c2c283529b6f14046d24db58c1a16e41c086629b5f0b541b14da98cba36d2394c65d1b5e1a943e48da90e521a7c3ed8db58ce619d42f685810cc536a61aa85f11b5136ce3ed8db18f9a1ca26d7c65d0e4e1f5c1aa85f50ce536b616583529b570b5411583629b530d5c2c286629b4f107c2be47658d7e1f143b24da5885a139a6d1c7cd0f3d368630285b70cc5367e30483370c79367614f85d307320f343388d9b8e6a36663ec87d69b2f14a42ed81f10ab53656315868c9b2713ac21483e508a915de03a807b058d15d62ba807f0aed) (q (ReplayFast.packedGroup 6 0x1840e686fb0da61aec7f2c10d1fc7002404f4fe186320c343014fdf863e180a7eec0f50215028e7ea80a28ef31b143bc4fdb88ba12dc1fa4fd9811e02aa7ebc085016e02847eace890d813f4e0868f9302393f4616c802e8173021405c4fcf81ee054c08e86db0dcd3f3604680e3018919c66cc8dc90ce13f2e30085fd06593f2632f8fc90f121cb43ef86709f9317cc2fc8fc79c1236ce6d983529f8b10b428484e69b8712f425d81251b853f0e10981dc9c27384c3304fc1842a076a7dfc62506513ef60b781311f6a03dc36186db0239359e3bb863a9abf359c28c8d5e9f7717d41a94fb981ee046a7dbc14905f20d327dac08b016d07ae0fc81ea9f6718bc2ad4fb1881e2f9a7d7c1b703d13eb630c8e2d1c3a1eb27d5c22304fd36b620a8dac9f5306dc0e64fa784a2076a7d2cb1105ce2d6a7d1cfa306de0dd44a34fa3928a0dec4c64fa186fe25da7cfc37d128d3e762dc86669f370b5439c4f999c0a199a7c1c2d51f053e5e2ec81ef0ab53e560868f938d9a1b627c8c0e3015d3e3e2e986769f1b0b541954f8b8406395a7c4c6050cc93dd616a83a91eea3dda7c3c6b90da10d56165836f06a93e1603a82c49f070e947c0c22b06d53dfe72b8773099d3df60f883309ef703fc0954f79868e3da27bbc62b07521a1a7bac59d06d53d9e3128f669ebb184c7ae4f738bb218b41f985549ee3072c30785369edf0e8c7b54f6d86ee1eba7b5c5d30ce93da616683009c4f18ac2ef8e269ecf0d1c32a4f65859a0d1c17f4f63844a0a5a7b0c35f0c053d7e0d389ae9ebb198470286729eb718b43014f358bb23cd27acc61f0d113d5e046802e9eab16e43304f5383ae14fa6dcc5d51b71396672c81ac9ea31aac3614f4f8166175476c4f4d8c0a3b827a5c5a304c93d2603c83dc9e8f19ec3014f45859e0c027a1c4f50ba239040ba8ed89e83075c79fc5bd0a893cf61b8822106ad3cee16786029e7316c430586608197025c0654f37844e0d8a79ac3f308cd3cce31385d70d093cc62dc837f0cc51dfe3bf877d0d3e366433085810cdd3cbe2ae83df0aa93cb626186389e5738143314f298bb61552793c1c103b13c9607382969e470f441fa4eaf9dc211d475787d29e43198c78fce6f06a93c762eb8627083210942aa4f1b8ab61554108857e9e33378c17781169e2f0f6439980628f731ef431c87850f713c5619982fe9e2702540614f118d3e1eea787c21d0af13c3630385610c753c2e35486fd03c93c2638286a89e0f07f43554f058292045a781c09501953c066f181169dff1aa438282b69dfb08240fd87b49df71a6c3604ef9812a398277bc09501893bd62ef8ef38c3e1a12778c5df1c913bbe2ef868a9dc316dc33047b788ea1eda76dc0e701913ae62ee8e489d5f1a8428e4ead82e230d2753c21303c139de10d85789ceb131c31c4e5f843615f2706c61f1bfb17743424def81ca03226dcc21f0f1111a62cd84689b5b0f441fc476780921d9a6cec0331d71364e32d8eac8b1f10a42c7458d8baa16322c1c65b0b051f6632d8db88f9b149c76d47c79d2a39da3e2c2a11c191efe32e8d9c8f7b187472f47b78b9a364a3dac5211dc11ebe32f8dac8d6b011435a47ad8a423aba3d2c04f1d4d1e8632d8e748f3717246fe4799809a37ba3a4c08f0e911e3e07487b486af197c1ab45358a3e14d22a5c5210a95073e01b81ce83a300dc0e841cd806e07321ecc03907b10f6e01c83da814700cc051409f8066027a050c0330141029601980a4823f011408f411d808a0472090c0450241046e022811a821b00d408640b5808602d205cc043017102de02180b68177010c05d41e7808e079a0f4c04703d1079602381e4822300d408841eb808e07aa087c035021d042e01a810a87d301241f443eb80920faa1f3c04907cd19ce32e86728a9b14842a6470b8f9a1c2a3aac7cd0ea91e1e3e687868f0b1f643c740158f4a00523a1c7a50e851c0e3d287028df31e9437c46b98f4a1ae23b4c7a50f311c6e3d2871a8d8b1e94362474f8f4a1da23a6c7a50e9d1d063db87408e031edc38046db8f6e1b6a367c7b70d9d1cee3db874c8e1f1cec38747598f0a1d623c4c7af0f411dee3d787ac8eef1efc3de47478f7e1e22399c7330e8d1dae399879a8ea71ccc3bb473f8e661daa398c7330ea51c763bd87308e0b1dec38e46fd8ef61c1237dc77b0df51a6e3e3869a8dcb1f1c39f46b18f8e1b9234cc7c50d311abe3e286fc80c71ac403146a98d5e018a353c6a900c51a763538062802b1a7400a469b8d36005270fc5c30a42387a720c65d1c810d4e32f835286ab197c1aa43598cbe0d62330c65b0cc1199e32d86669b43196c6d046778cba19da29bc51f0a6d39860258e609c9b177c7264de1809a3782054c0e9015137a60288de89c2b174470a43d380a20f4a231c20b08c5374e01e8dd29bab00f46ea41f3809e07ca1fcc05107f10ff602883fc87ef01441fb43f580a20fd21fdc05107f5076e01f81da815b00ec05640ab807602aa0e2c52d03890f5629583d4822f00f408b40c78096031a065c04b0195156e294855a8257013409540c980960322061c04b0185031602580c4815f00ec057453f8a4e14fa2a1c5270a85156629485588aaf14a42ab45558a5215520ecc03f03b1078601f81e083bb00fc0ee41df807e077a1eec04107b936d632d8db48a83) (ReplayFast.packedGroup 6 0x584827c927209b069c4af46478c8e259a74cc6ab1d31412e2948dbaa09315742f350479c6605842d1836aa08b15a431c46478c8e18644b5861b208a2592323c5c5208e19bc3ed869f0c8e25c2823c4f109ea258c8218926a08b14a47cd504382c23f123c3c7870a6d410610982bc8e2f0364159809f1d121c5a81fc63b0eee1eaa81ec2ab048140ee2d782ab0bd11e3629a843b0eb21e323f8c7f112cd40e62b98656a06f0f9470a84f70fbe1d8422a496987ae10ea3f8c9710fe225cc30589690a4e1834818895aa06b141c2435033834e249a75aceb5079940c63158ff0a05f0aac1e647f18fe225c2815c5c50b5a11f42f34dc384420d4a3f8c7f10fb61a7c81547f18c1625a4293860d12b618144b787f11cc625ac3108ff08fe31fc43f984e909da13d42788965124e258c31184d71b4a057c30182d11b8540b62ae829d0bd140ae323896ca0530b343d94f158fbe1f743c587770a6e18ec0e38f14a04b36f43ef502383ae16f41304d679ace1f72323c5ab0c8e18143304ddf8ad214dc3c3863a8c8f191c4b747878f0e1eea323c6472046256a6dec77b0bd1191e323866b0d2a3d9a52bc5270c05290e31283471bbd191e3238a4312ba0e544af4a458c1a0ddc3314a438c8e135c26185ab2046290c8128666948717145228a430c3613b452b8dbd0cdd409e707866ea04b0b3c1c7836d06c6168476250239ffa257a810c5271d89295e23e851c8c8f408426b85ab0b8a199c33085ed0c16183470487e10d420db424a84c3204611f452b8a430a4e0b3c3018647060140862d590210ccd408e28e84ed12c940864ae837312bd3d4e2de8f52a03f383c2f3501d876a04aa80dc4870922039c23846438c86180a80cc27b03c9405606883c702d206b2808c1010c05403e046900981c602aa802c7310d91400e0a18de11bbb37743014f858bb60a4a74ec147096204aa6c7c10d067a35f639286d29aa715240f34d158b7a14fa689c6d70d5e046c0f2816504d6030a610c0d7006601140798bed8d4e1b340854a0f88461242506c64b06991bde030805d00b23a7426646bd884a400a354c6e50d9a018402e810b022200440e483da88df1cc4370446988d211ba15ac5d70d19028e35487050569022604481a701461af469f460f8a36363a051c0a300fe01e4142ce270589028e04480a31e66183c37b8d8b0a36363c2e084df1b22402403d8075029a34fc16282c71aa6177c104868b050a345237bc0890dee34fc076900b091d1bde04481a70d7b0a8c1e18d711c4e4012307c089034e028c799861f1c1a3bd434483fb1b06183c7ff8d3f05464012307c1ab1b1611f428d84811b1e183c69f82bf045e124c8088d7d18420f3c05283d90e661af2307d0090c9e0d2a2e0c57d0acf01ec26f4089814602241518e270c5637f434483b5141a13cc50684eb141d116e31583b50d110226044847908b6389c80c445b811211040518f3307f6116c24780ed01ce34d42288c5288b7022423c8441014634ec6c081ab0a2e114463580e5201e031c16282bf1f0a020c0fa821b042608341178c1d013e36346808d130dee1ada044c0a31e66116c23e85ad1c4e406480a8d3b17d22fb40d481ab0a2e0afc6c48f85045e30740198c6d09be1254249861f1c1a324c6bd868507f610dc2e08d810bd601241e784010f561ea43a38da30112027c35b873b0d9e1d0435583e902220f6c2b3860f039214da80ac487202e383480a501980f201fc1628d3b0a2e108469e501781da124280acd3b0a2e124469e901380ea137a22dc0a308b6146428b8e271f0b3e14809807900fe10841628d3aa027404c03d8075058a124469d4f859a7a3e146c4501389be187c70690111a7603ac247501181d20b1410d82190ca53e1607482c514b301fc248445b8356116c52c4c6d80f63e1260fc11b001e079222dc45b034e146428b8c1f1fae31ac7098c6c983f307460f8e1381da15de210849088b7039480782bf058a08642bb8c1515a60f1c28c8c19183a095c1248fff08b617742d246f78dee1c040db8e128aef039480782c50432086c03f80a31e6606a428c8517201615dc30f8652a01f177c144868a8aef397c24783fb1b1236346c084df0092101c0a685771aa208bc1048d9c94b330440d385190a2e34ec69e84211fae314c0738490941b29642778a0ca01b18ac344500b8c5637f2804cd8b200f17946c840a38146069c15186290d123bc4802c3b5124d400e327857c81473ae42438ef11d723ccc0514e13839e157c0f446b38b56384a051c0a31a7e146469d40a3835606a40d382bf045e028c162807f03ea086410d8213041a345428c8d511b1a340468983c7006e011c6b282550d663074063802901060fdc04f8d810d6e400620386aa9a2b08bc0d581a91b16354c68a847d09020f1c0238d9d1ad6095461040a381d203943598d8b184231bc23c847d010a028c05b46b3893a146428b8c1d18d63624042809f0d6e1acc36d86bf016e11446c084b1198a1ad424a8c929fff03b4247807f05893ff62d5860d06fa198a7dfc2cd1f7d37d63188df49ff718bc2ed81f10aad0cbe1008037008a04cc72b4327865e17fc1934ff9843a1094327857e9fef04ec07984a5023d3fd608186029fe703cc0854ff1859a180a7f7c1c103b93fb60e086029fd70bd408b4fe98a7615fa7f3c05f00b6))) (q (q (ReplayFast.packedGroup 6 0x45ae24e811ea2d311bc1f54ff78c5e15ea3a1c3cf1fee1d0c1ed5167a22a0f6a8b2c14d2285458e20d83f8a2c3109426f515f83b241a40ee515d81b610e4050515b810e0282286c6290a1a444a8acc40307cd455e09881671d4204728aac21d0101431e099820902360d0436fc7250dbd418e0979063218d454e0429151819e02da8a7d011025545360d68e550681452e18e83230c05452620c83f4a28f03cc87c5145830a3dea42ec4a707cd0c4e07c819102550c26189830890b7217442d80808d1717743455143843a0d328a0c42109bd40060249000a27f00640108080a27b005c00f8080a2770bb43015125831244927f2ce891fc935f66be8110a27301140b38e58a26f4044884513580120282899c2ed03b944c610e857aa25f05cc853512d8bb2155a895c2f91e0944a609b8fdca24f0be46e940918122024c2d25125895a3dea891c035036a1bb437786cd0d5600140855121889205dc05b511f84f602d20dec20b0379447622380b697db00d45f6511b806a04ec2078beca2330f3c2a483e8a22f062c7894f7b828e3dea88ac6e50e95444e2ee868c8f5f0dbc1c887aea22318143314671872a08843384eb98a1a3ae2887c1891ef54436252811ca21703d4172810c848b07ec19e423f847e16141224fe9883e3fa2746c1af1d1a1332884c147095a04aa883c6fd03d1441601b8135008a104c7c551038276042c74f84cca20311941fa50ff83ee06dc0e850fd88ca3bda87dc4d70935418e7c9810a850703748314097812e0a0c06350f9835e379c08550f7882a1194791458b81da162a87ac0390816395a879c08b01692e8e5c783c1174542267af81a7211143c6130826701d202aa877c5a10a4e14b487080ab00ee03a40ee8260a1db129459450e9a1d22ddc1e58b8ca1d72b2c28d8acca1d30f1c1e48b72971f0f1c1de8b8ea1cf025470d507fa0fe278a7dec0d11f79439659e851b167543862d090e0973726544f289ed13aa26a44e3839507ca3eb2581cb03168e2e341738afe8ecf16642cf846716be2dcc5ce8b9717262e6c2f285190ecd438e0688aeea1c3099c7e18264a1bf0d1c54f50dd87ae126a052c43901b6029286dc12f218f03cc08d50c3a1862f4c2048be69d77431c75d8b5aa1b30b9c7d450d7827e04dc58650d581c6023406150d3807e00ec13350cd8b421804293852d04ca098483a90cca1a3035c867c087013d3f0e293852d1f85433618081dc9607433458182e115f1433617182e51695432e391833ea1932eb428d8bb0a18f080c0fe8b42a18b00e401b8b4ea18710442068bcc9d0706dc74150c181ae037c56550bf953a27a27f2c6cd1fc942f63668110a177421483e8421093542e601a8039160942de072828905892c3e00f806501552bf62cc859f08ce2bf458750b585f62a7a859cbe70a362fc2858c08d018d424e2f2909296bf2d7c5c181f916dd2d7e10381fd16bd2fbe5f78be30a2e2f925f7c51b0a322fba851cb0d0a362c2a54ac6dd02391d9e22280350a522a545af81370ecd2bf62948b1116162bf457d85e5160e2a562228549152942365fb90778a4e14a483b4ea3823a3a8c2665077a11a42848514fdf82863f7a551c0d7010e059c04f815782ae06ba54fc5270a5a41da54ec527153a15842b28a9e953b149c2948a9d0ad22a8a857c633213942b65cb8b9108722afa855c45f07ed42a60d88fcaa14f04c408e47438e861b72852c049008a2c82851c5270a5227e42b089f0a14315942b489ee9ebf3d7c49d509f8bfa1804294852d03e60ecc195509d8a4e14a42ba509b8a4e14b410b81dca13311847e6509780da01dc07580ed0f99425629385291e1e39dc5ed509384ea028a848cbf30a362faa847c41d07b941d601e9074a11b149c294908b93e628042af89faa113149c29489390abe24da843c5270a5226144c1855f1301421620e907ca107149c294806b00d215e2840cb9d07962e0a83fc9e50abe279a83ec0eb0921418e35590629e133c241594e878bfa108c743507b89ee28920adc15f02b541e627e8a8ea0ef08540ee415b82b6386a5edcb9f07962e1a593cbdb17de1294593507581f6023c70d50738a4e14a403e807b0af141c621180ed091d41be2ee85131b2941b62e286131c11311e0228c4718691ab635684cc9ca30d0472884cea0d706c40de90698b7a14f27efc0f9022d311e0238c4715ea3f7a833c42d08d9419662983cb18b1418e37781b29fbf0c947ef4de19bc23f7a0dec1bd03b14186074872aa0bf07740d882170aad41762a282170a79294e23e847914a5414e0b082db05b9414616a82dd82c20b741b5504f89ae19427adc5291eb54136312832aa0973cac33746478c8e25b23dec5210f793c467988e11207525be3308f110c711ee63158dba8c8f191c82989650c221874825896a8c8f191c4b987b90f87142c3e0c927209a259a3dcc9670c8e25cc3dc896f0c3e1f042cd905109cd1f064b38647209e25ca3dcc96720a6259432389730fe218cc26387b912c6177421684e702c2249c277905b12d6170c2b286390f821f0c3ca86a10a9614741ef847308cd416e34b8f328f73259c8298965098e191c4b987f10f7225ac31385d7209f38ec82747b98b8e14842b287b8a0b31e143e4505385aa191c4b985030c52414c82bc4e70b3e180a82ac7d10ef6179a829c96720a3) (ReplayFast.packedGroup 6 0xb7628583af05b949662858e6a947b0aac1518a3ca4af0664340819a9f2b03cc0978f948a27144c8895255924e47544b145558bae1552929c2a323f91e8e3d1843a9d2b18a42ef8e94a4a31dec3c0524d85464932927c33723993a562888e94a49b17242f5524b808200fc2a252498bbe3a561db868c9c3317f416a83a71c32057474a81591c35491e70c8e3d248b089c1c64e2385a2388a824d0490cad490e2ae9240a3c7157491f41ed83da478a920c625068e195a1b3c36b06ce0b3c1c6523f8666195a91ec1611c3148ee39286ba8503011c0218280a47317fc32b523788521e2291ac4450a9548967da813d244948ce0a78354a463013c028855a8a831504442470383ca1c0c36e522f854617241ab81691f55481e2e19206a40b0584902522d8b86159430a854ca45718a425d502f87523cda3c1cf310f0640ba2a0c5bd0a81161e23f80d70bd6161c21f52299d2206ba0abc08701ae055a7cacf950235489e2b286150c75481616a9204a05f0dfc81751cf844e473a912c4111ea1488e0f187c4a44311dc21d521f885a391290ec3b11ef90d5e1c8822306ad486e094819aa433171c75a52178bc210b42d252158b5215a42f34eb588ee179a6e1c3711d6a370a909c3911a39155e2eb86270aad48462ca85a304cd483e01f803b04bd36562ef83b31b2910d621a85eaa41b0dc44ab4cb5805200ac0b14a8d8b5a16a45464caf870a36aa62dc36d1b55315e2dd8788985b0f1c62b8cb502ee30b262bc17302de316a615cc57195e05dc615520b844e0b3c1c283689e6f0e1479b4e478b8e391a904c1771851481e2b285e8a40b0ea41b5859d1c6d3e061d68f809bbf16a46ef5203812202aa900d0f1011e099a8ffc0e9015d47f62e485e89b570e946d551fb80a20fc401751f9841e07ca8fbc59b09cd47d6075918a8f0b1e143d34f8583e23e128f9c21b058d3df63178f7c9557159455551f184ca403c7b151ef809a012c0d051ed81da0b1a730c2931cc20a6a8f5d05d0afa14f26d3c5af048514fe29f8da70a8939162f08e44875708ac1d5836aa3d3023c05651e7a07647963ce87a68a6f1e2c3bd8537046a17a28f1c5db052640b42ab51e18aba17a28efc22b06c5477607c812aa3b315a48cb50258c2640941e291d8a3b716c430585369c470b4c71151978b92465a8ecc5691acf359c83650258b8a16a48368569204939b62ed8ffb03e2157473651cb8f9216248e54daf844e36ba81fcd971ff6106c1fa4edda07e17a2387c381043e0a846da8edd0e1e1f52795cf2b1c11451e5228e6f1ed9370e16583751b85005600a86e902a5448e09b9122a27304c489c4e518282394274fc131228d04ee09d8e9ea19b164c86650f9826e43e26c7c1391b1d3ba60288ee88b1f16b42c751c5828247128dac4132369466e2d5919aa32f16ac8cb467186e219c28abc0f722ad1d0e2028742a097184c825426981ee09a28b8c13122e143be2c990ee984304c46105015827a4052801c0f9200540de2e890368d7b087435e45c1884a17023e6c5930f991f162e487c4821300d408443d988260f628d6c1392359442e09c910aa2f703548bd511d81aa4472890c0d5224144662069118a21b04d488650d983ee4362551c13115452e8e1998ba2a3af04dc0854fd7819e3f5a6a9c1fd1aa53e7e1c08f9e9e1b18547864f4f89e63d3a76dc4611db546f620d91bca2670854899431382860c4a7f4c2171fd13ea60fb8fa8a12f164c84b50e18b26438287ec18d21f93efe1a38fbe8f7b17343de4fdb882e3f6a7cbc62f1f2d02e606780b89f4f084c7d34efd8c323bf23dac6190f691ad609786b48f5b18643d647a5841a1e923c7c2190f1d2576323895c812f039404b4c478086311a858c0e3216147561da906e856b189c15a4f23882a3c8a6f4c4151bd1118e01f8462a3a71784060829aa39b0dbc15191cc98af05bc0b98c56a3a30df41518ecb1ff9473e1d48daea34b0b4c8d251cd87223ad43d751cb9b920d4a7e3c62b0d0d16062c085851f8d396e6cb81f11cb539ee10c8e7aa393105c22e83faa38f061477b51c58c6e0d028e1c07f00f20b1276dc1931db5470629e81daa37f07f429881b7039d3bb607280c7012e3bb28dec55307ed46ee07384612373063477b51b78bc211aa8dac2092367050435543d9828218dc269400780721d04355800707b146c6074918a8ecb03947894483819e0214224851922421d9424151af8b3a168c2384fe3821608bc7f151ad85ca04428d5c0eb1fb146a60b490f2a34f16442ce82608b17086c2c551a585a200ba8d1c6ed035d4686230919f81ce12228cec5df076e1a1a21dc4290875466e1558f31233338442f55197854617a28cac52b0a5217f425d9013882e0fda14cc07920250a4614c859d0521464e2e4827ea32315cc7fd518f8fc619d28c6c3791329462e047872aa097181482551898a161a228c3c1530dc61b2a831c0f320c5217620483cf088a21728c2c12f1fe5460e25b812a89a3395c3b984d0a30308bc0ef512d87ea44b41fc517f810a033c050415782ae02828bec419010145ee045911c84d300cc06f813102ce01141345099832642628bcc41708be0fd274fc10b1d3e133a8bbce570de206ba8bac0eb015545ce31f9010a2e3059c0d742699cae1b7408d425f84be165c134516f80922fb28b6c45f091d)) (q (ReplayFast.packedGroup 6 0x29a49abcb5d173e0b945895355842238929a9c5270a524d4603c80770af13c462e18f10a51b14a4295928c9557170c30586b2951314a45554a878a4e14a4543855f15112ab65568a04955f149c4fb4aad8d2a17f4294865317ee2aae55585690abe2aba555c5270a522aac556534f8bca2e1a9a6c6950ca54d2e2fe860105120a1c19453498a4e14b412793478426076a967cac7166e035c09b92cea68b00248eb53438caa109473b50e781fe439a9a0c4250af14cfe210848ea67b069c4a0533b8a4e3e6a2bdc4230af54ce650489f70ac227fa99bc0d7266b04dc0d64e7d884239f2972c5b92221491669d8d01046e30721b2d24506c940de14f82ab111138fe1b986668e730b5c39c4dbd8f6e1e4c3de4d838b6e18142b290551dc1359e6358c1b88a236024b7c60512dd304e6c58d83088e31ba1e2c429206d0efe2e892e48777175c3139230877318142d585c50c260efc1e283b907763b721e2c3bf0c0a16ac2e2861320da359c3ef83c51b790efe2d58605077e4442606cc0d18360c3c6094e339c7e38ca999c04d00a21302823c2d5208d3bee77d80b6a6633d7c4f3532f87920f0c6ab517d80a245f2996c44109d611d42438d86a657175c92c4e5b85aa07c47c18f7d1cb60ca4994c145221d4c9e2ed81f11efa061414d532586f208841cf93238ba61f5a990c5ed1c114c7e20b83f88cef186c27d86769bf718746fd531d8d2e389a8f3c2a11c8d1a961c88d288bf3039416245f78b5e479a1acc6a506b1160e2fb85ef0be617e42c1530981d6283a396c7af0e5a494a2bdc5290a4e15ea72ace55036936ce1ca87d78fae4c242f88db2a61338242f687d6a5874b0c98491d2a63716ac3315319872a162298bc21703b54a8e65b816f18b937ee2e68dfaa47b089c91e50238ef6408a8e5c08f005d16061ca85812546472c33152b9a572268298ac03f007a0c0a989ce6b0b3240c2737ce6f25753a0e0238e82a52b0ecc9394e758c2e39d275ac5c71d694a3620d83f68b9f173c2a5456b8cbe4a52161c5c90ad6010c161526181ca0a1c9304fbb86e60e5479543bf8b8a184c3e887cf0f921dec3bb8d990bd218ec1df906c9f2f174c9464eb58ad23ad27b5c3991ed53cd61f9927f1e6a3e5c093842e8b1319d433985891f754c462859248a61f1f7c7b752f79fb2139a7d5c55f14753d462e286748587088c1b982a31da60b0c13f4dffa5ee3b822b5c2a30b92196c2d4851f06e60e441118ed30fa21f243ea87150ef61e246e486a31bfe3eac926925306ae0f340fe80d5088615ac7da813d1ea148d691a85e6a61b496428591f68a9f0124023854e92df18542d5856512dd4c2e2d5922d20b21982984c3df03c6153a983ce570e460cf2982c7d10ef6465a981d29108fa371a980c5dd08cd4bfe20c83f8a5fb0a8c72352fb8c46195a97ccf8723094bde708924ca5eb0e6c27e8e40a2ab108c8aa52f398de05bc66452f1866e182431d52ef885a4b0a976c4ed25d7186c72552e98c4a195a973c4790b5614743e58660a5cb184c33752e3818204a428792e18762068296fc61f0d194b761cd89a09d0707dc7414c1f8db61c0460f52db810a02d296cc25523614b5e0238e56a2e305bc06891711d2243ca6a4c3c31a914b5607482c6a5a7131c7574eaba3b63aac79c52d18f021472967ce9b21a11cb63bd872ca59b40b400086aca597379c08852c981e62fb2947c527251d48361b9920ca38b08248e2525f8a4e3cea2a7c6190a9d487e314925e9c33168470c4a8d8b562a327b8c509243d16d62da8f70a26707048994f158c0e3c52963c13717d9499e93380e5034115563138554a58b0e3c939458781ba161a961c0c11b991e8e21487a2a58313cc75752bf8b8e11e42f352bd8b86179a7e9c0f31fa54aee11183529c8f16b472352158b8e11e490a4f1f86e63c7c33252b986e6282a93fc62d24fd4ade7558660a56b0dbc4c452b387a20f72958c4790bd54abe23e85ad0bd54ab62e285e6a55716dc2d889bca05b04d475150239ea640b481152378b6e48da822c60720892a2e23c847d15153d8e2f08f62a553131c28e52a79bd2126a952c5650f7949fe1f984c084a7089414a4247848e094c2d24e49a4fe3922951c5811e554a862838da4a53f1a941a9529da3f6156a94dc5ab0cc10fb61f683d4a533013402581989e5f10a42f38f2f08a907b611481eca52f108c244529584461e7262bc42918ad4a4e2b2854aa523184c725528f8a5215d45fb528d87463822945c2a10bd14a260b48e588f3b1754214879c9d173a2c09052878b3a09922a7c5cb0a9d4a161ce9146a50718c4094850509793f462818d9485af0b5c7e84729872a1ca2940cd691ada18dc6a2527f8b3649e293ec6290c051c26338870885e30bc4301527b8d2e1a2293cc50309cd49de01f803d060949d62858d94a4e7141c88951dd82864772938c39920f53126653816f189128fe938894e947b28f451f829f14bd496e92d89eaa4e30dfc4f543ab82c20eaa937c5af1c0d41ee2e98e08a0f341e427d907aa0f341e4517526d8b8a16ac795526b93d63ce44f1525da4ba2652524c399149149a62e2904aa4cf06840ce8095018d49960bb8c5ca4c70e541c88a60a4c3083415e51898c560ed48c4525f8a221a2292ec36f12fd39262818e489f8f0ed47e3525b86fa25fa922d24506d5) (ReplayFast.packedGroup 6 0x14ac88b809500da00bc07891d681472f340f581810d561b0c051822f17462b1c7c88ae9235247a459b427383f2011c13983c31dfe07ae0f58bd49747149c296822f046e3f045a745f98bf22ba47748ac7010a079437a80bb16ce0f8c0238181179a3a2401a813717462d3c8bf81f70d561bbc3618f0f02ea3c2c5df4f0f816e11d40d74f0ba70a0c4458f4ee98bf22ba410c81e50dea02ec5b383e3008e060401a85270a5a3e9c0748b4f03ee3ba412a92d9057a2cdc135808b026e05a435586c301693ba629685271f4e2d3c05d8b6703ca1bd43668ba705ce43641179061011e2cdc087c0f5021d17e60f286f501762d9c1f186cd009615ec5a781370bf200ec0468e1b01e245445d38d5385ce04322fcc0bb16ce079437a83e30af6060409b86cd1d122b1c7f18b4f03ee039410c82bd04d615b22bdc04b0432079474485270a5a00fc54f81db1f4e0b7c1178ac71fca433c0978b3721ce2c7a1f1cbcd0a4e14b407080d501b62dec5748ac722a23e9c9bb8ba7169e08bc86c40bb83022f341078e250176038406a8b7b050e2ba20c0c3ff07c502ee05d8315163e04bc1878bbf270200d472b86dd0af502ee1078e2504d60c3c5df8315163e149c29685f90dba1b146a98b7b050e2ba40c092db01762b1c22084471f4e2f2c5a7928d04062f4a6a9c5270a5207fc1038b4f17a6437c2ba41e58db207942fcc315061e2c7c5df857b82e2436a009cd530a92004c1f543e38a4e14a45e6840f21862f3c327913083d7149c29485e526ea2f4a0f2cb670dfe17f42cc81eb06220f8c3468bd526f62f4c0fe857b03ca06dc5a790df0d2515ee5df826b04f609cc5748b7b043217e21f1c13706222efc37f80350a4e14b41f18ee90af62f4c9af93831e1606dc5a7803f153e08540ed82f71e6e2e9c87e8ae901a6033c78750fd809a14a429590e7166e0d444cc85491796119425b83fc9e1740640f481e515d215241358193019211945e5457b87c60c445df8145009a011c37f821d0af62d3c0db901903ca2ba413582730326030c5bd8017011a44f456383ff1e161a9a2bdc21d0a4e14b401f90df010215ec1ff8bcd0d4e036c0708f0f958e3e9c5bd4ee983fa4dec5e943e38a4e14a403c83e303fa3c3c5e943e3819a01e41888bbf008e1bfc29385290d4e4d7c5e9913121be193c5a78bcf036e103c80c8bcd01ce2ba20f5cb67008e1bfc36c80350bfa18042948b1f066204bc07990db023e12749c28b7b03f24e1c5e890fd00f203349be8ee90d4e2ba45e5827507c607aa87ed0fd02de2ba29bec5fd0c0214a403c80cd01ce3ba49bf86a6a1fb03740b386a7166e46ec5e690fd26f94e1e24e85290a5612842538bcf25fe2f2a9c2c16f15d20394144911702ce2cda9c1c04703fa1a9a9c0c047008a2d9c18a8b1ea6f7149c2948bd526eb192c2ba4f0b81b6033c5e68ae90096162a02fc13d0666078c02f8fca8adb011c785405f80be15b401e81fb008e013407c8e1b01064dd49bd8f0b969e43140db8f0aa6f7149c2968fa7158e00cc74d8ba2a6eb078c30085fd06664dec194405f83f6149c29483ff1cee4dd458f805f00b60ffc5e990c3080e03b45e5848f1ba2110422f8bd115d2060c05d8c1f0d8515b619990b90ad94dfe5e6937d88062f2a9bdc0d101ae2ba456381910512023406680c2a6f315845e953758a4e14a41ff935f1cee2f4a9afc3ff26be101c9aecaa7179542e6300934906023f0a2b6cb05027242e40fd81e3008e2d3c0db82e503ca1bfc35786f50e3e4d7419e833f26ea42bc34e856d17a54dd606e937516f54dde0469060a6eb0f1c06880d7174e2ba48a88ac6a6e70ccc0f181191f95454604680a8a12b42d454f8b0505be043a5d1d095045e027a5c7c0850a5214ac8909151179a1104228901317952b7e06880dd15bd2e365c78ba317194dc62b0855f14014dbe0b3816915ad4db62f48e1126354d0e2fe85270a524d0c329536b807a14b4295809501f600ba9b4c60d0cc54d9e0c88104a3e74d4c8f953658dd606b29b1cb19165215245905361a6c22f5a7d8cfb1082610445f14fb19f622fc2847c5270a56423a9b0cbe70a922db25b8cb7117ed4d7e2068413179d4d765a790ff16cd4d6e294852b07f214041fb4bdf979614c45a84b7196e215245ef51ed843247b20aecbf717aa14c45ae415982b2057470d5347a57226d295bc5270a52108c78750958a4e14b49a34ecb96aa146c5ac4bf395862e9c21c8bac97932b445948aa3167d2d0e0ed82f704c92cbe59783cb16612abe58a816f15b11d1e10881f28b6b16d43a387cf1b692ab6100820516892a9e294852b09620fe2552cb430a622d9a550cecb1da52a2699e89ec950f17f430085290a5a0cac3d28fca94db18742a64a6983264422484c0bf08d914d695b853489a31ea4158c69f1e71072634a8a690a4e14a454485751e1e193c211909114d214a42938a890aea437c787841f218a106c1ff83470c66193c2ae8a87140a2a844848aa514da16a42e18bf316ba2f7c0e48aa71ffa1f443bd85e9056204fc1e184d1179212941888b2a951329a45028bf715123b7c5028aaf1512437c5ae853109262f52543ca69140a2a1c5fb8a830a4e14a42ba8f0f0c9e108c8484a698bfa149c2948aad0aea1a5432a84250af2085c84a8a68a6b32d745c3823715a529a630084950606)))) (q (q (q (ReplayFast.packedGroup 6 0x3ec24a8bcf027e028c083876d0d7e1b5c02f804d21ce386c57480832241017e5e7813f17a2017c0908b1e850f2f345e88023160a14540f2c495179d041e5e68bd100462c1420784cd270e028c07c8b1e81472f440118b05007a16642cf85290a5612749c3849f163e2f2c02691dd07fa242470d405f80462c1401e817302ee2c7c574804d21cd008e01180a31722041c102820116f642e45a7402380462f340518b910272017c58f80f3050e2b1c14a810d03ca03845438b7a852b028c5c885270a5a0b7c17282e3169e2e9c12d81de850f017c58f80f300462f340518b910272149c06d81e5021a0b7c17290a9169d07960798045179a028c5c88139006a14a429586cb0da21b5c72b83ff08062f2c8b583f880bf008c5e680a3172204e408380350c0214a402f81e50e461b4406f828715d2010c35386f5052a2d3c18182e5021a003c0e88983067e42bc9bc42b38a5a14ac01d91ca852b008c5e680df006a017c0518b9102720a1c57480430d4e3a240f286d1009a041c2cc85a10a4e14b4295803f21722dec15982df021a03c400480f5005e2cdc0478ac7013e08bc98b846317a62d9c14a85e504ea25b2159c0a3020e42e45bd8043172204e401a85270a5a06c484d81df16ce2f4c1179092850f008c5e680df03ca1b4402f804d01462e4409c80350a4e14b41438b7b05662d3c01f90e7166e03d408682df05c606c484d81df174e2d9c5e9822f04b64e0c5638e8902590ace0f286d1050e2dec0118bcd01be017c02680a3172204e401a82e52216043459b8005001e439c353803b0dea2b1c11b81cc850f028c5c8810721722d3c8858b37030a4d2c3b241e580462f3437c81e501c203541f18b7b15d22d9c139c20d050e38920f2c023179a017c0518b91027200d42fe8e570092011c0218bcb16ce2ba40f2807f0832106c7128bcf17a6195c143863716f6179450041e5806a008c5e6805f01462e4409c8e5700862ba40248bcb00061ae43a785290a560fdc553844108ca2f3c5e88515090a0794139809f201e2b1a139c04315d2011c5b3822f055649845bd41e5808e2d9c00280a31722149c0f281b1169e0b943fa41e585be363a02fc3ff081e100c9ae8bce8047028c083860100460c0c85c8b7b17220f2c02f8b3701ea028c5c8802305be0aca011c05f166e03d40518b910302008c0f28b7b0796363a0f2c05f166e03d40518b910272008c08686d10df2041c85c8b4f0ada09cc574808b03c915b6051805f166e03d45c88023056706046c742738a5214b41e08bbf0f4a0a2415f8b67045e3ea20f2c05f166e03d40518b910272008c08686cb0d7e03448d4816904d602dc2208ffe825b021c06c809e8047017c59b80a31722060409c8107006a17f430085270a5214b429582e505c62d3c5d3803f2172077484d802303be06c412d8b7b00fe2f4c1178b67158e036402390cf0d6e1aac800935f179642ac773405f81462e4409c810700be037406b80d116f62b1c57490b900764b6402591bb21ce2c0c5e88b1f270e05cc7e9405f81462e4409c80350a5214b409683c707820f2c5d38bbf16f64d2496c87a5169e2b1c5b382e5036e017c13582bf045e3f9c741412d81462e440c085270a5a04b416f82e505c62d3c5d3803f0046077c0d8825b045e2d9c56381e5013e020c70d80ff26e62c7a0f2c6b70d761c142b641818a4e14a40fa820917a6108c2bc412d81462e4409c8181035a04b45df8165006a14a4296852b03ca1adc38c8273169e0acc3d28b6700be09ac3b28ae902ee05bc5e88b1f224a3f6c5e78bcb080a3a0c11782be8567028c083860106062d3c5c8813916f60acc2bd91f5158d15ee01a8237013e3f94431800b1fce1a9a159c5a10b2646ac13142738146041c293852d21722dec13981df036208bc84b8b67056609ac13a8f1315d109ce0518107172204e401a86010a4e14b4180833d1b1e1c8c0788005001203cc72b8749163e4d7c5638bd3013e08bc98b41e5814607945c8418181462e4437786f10e3606045a7856d05be09ca2b6c0a31722041c85c8b7b040a04e401a85270a5214b4295909b03be06c40ee8bd3045e2d9c03f900105662f2c13a83f708be2ba2139c0a31722041c0c08b4f21722dec10286ef03cb1c8409c833c83031bbc390813904020b9419e412d82f205d45e891bb15d1028e0968b7b01ba04dc0c080a303ca1b3474485a10b2646ac5638ba3013e3f9400482df212a2d3c13182e7071a2e9a0f5c085013d04b60c081e50d9a149c296812d158e00ec0478fa725b22d3c5d382e7026e043407880f31c36013458f412d8146079474480d7025a2ba404281eb013d04b606b812d01464adc5e9818103ca1b34025857b012a2d3c10181371fca043411780f101e6386c58f8eb726be4984135856d16cd04b606b82df03ca3a24139809f001204b472e85f90c9a2f52774c289222d17e6083849a825b0794366812d021509ce05181eb845e47b20c0cb3703ca02ee36691288147079437a8107006a1804296852b179a060405d8b67008e0f8c2fc8b7b03f204dc1398bbf014609ac13a8ae9009607ac774803b01c60234017936701853ba60f580bb16ce17e45bd81f9008e060401a8ac717464b3a0f5c5f916f602ec5b38035008e079437a83e303f204dc5e6818104e62efc051827515d2012c13586cd0a5a) (ReplayFast.packedGroup 6 0x3f64872446b8046423c489846b0a360f64011908f1f621dd458d813f0a4e14ac25180350d4e018c366873107ba01e424f8b6f21ca134c7ec8aca89a72f5c8eb8c2100222c8c1f5831526c1128e2358023211e126485144858d4e3a248ad446b87b2008c8478fb10eea15b448d846b163604fc1998b27153a3a02235c023211e3ec41ec87750a56149c24c891b16ce0f7403e8079163615b409f83330b32167c159900f015611ac0128083090a00d45b786ab0d5a2ce456c86c3093a129488e8b1502ca04aa242c13f0a4e2c1c57b8ad5088e2c7c36186c91d261aac39f84cd09a600dc4738485094618d46ef4b67963604fc011908f093e2c2c01a86ac96634d140504b27806a00dc0198b2715652c6e53483152149127e24e813f0046423c5eb8049093e12945f28b23028a443c59d8b6f09322c2a48dc023211e244e06688632182023405547758046149c29587748adb008c293852b0ada1dd620a83dc8adb04fc011908f216615b45688be701be3ec45ee804900661aac37781af02ca1a9c36683d909321ab4588849d0f1a475c0a280f1025515b65ee80490046423c5f380df216604fc7d88499162200d448943d98046423c7d885270a5628cc3ba856d07b22fc45f38ad12166037c24c8b1107ba00d420a8bdd0092244e35686a70f1a1b340d59129167d0f6601187750ada28cc8478fb10a4e14ac24c83d917322e5c55f8aff0a36037c01a83dd082a2e4c02486ad0d4e12943668b1b225206ac59843d98046423c24c89130eea15b42fe865714663ec41ec804312362d9c28d8acb201e2bba1ecc0230932423c5bd8be3161a2b3406f82b307b21a9c05d90e496f7008c24c908f0c6e27a428d90a315960acc80790e510c62dbe07a8bec922717f432b85270a5200d458686371225246e01187750ada17f432b804312362d9e566900f15e10f6601186a700c61b343a983d9161a2b3489482b316791dd65b382070412080c5b98775168d2d9e5ce820504022e0c3ba8b5a8adb15b406b80330bfa195c5198023211e3ec4294852d16f62fc45ce849916ce2c4489183c121020cdc5e381110f4a1b4496b8b6e96f715b42fe8657217d2d9e4148e808adb28cc011908f1f6214a45f790b3169e428c2b68b9904122d9c5ec8dad096e30845924b678412035c01985270a5a012480086a70d6e1b348eb8111235a002416f8b592302027a2b6c023211e42cc5a790a317de28cc7d8851b172e08242718023211e2fbc06b809d0a5243945b38bd71bd211942b64b6781ea45ba5a7c4990045246e31b89e89227246c9b88912966f16642d085290a5a083c0f98dd7061e03b47924b27957242d455f4463809a118a590c5270a5215e258fc16922f52c161e58e9895d3059c3bc4ac781ba035c55e4aa7827e04c45924a8f894a1ab2534c049008e2da2519c13f027a2e62513c1f51c4a3aea484c169245246a2431c0df21c51fd62cc859f2162030c0cb84668f1b2fc48768bdc8ef303dc8164775893242e23b6c21d1bb11d3e17e909a8e9304bc7e94719825e4b22363c6fd0d8d1c1629385291ced1ae620291b28af72fdc9a78bea8adb423c02085990b3e180429480511bd236b404d846d093212dc0824535894a40b2213c39f03910ff630585b10a690f8e59383e3093e128459043e397b2129c59242b38a4e14ac0478f49015506ae02680ff056506067ea809e81471064553405f80963d5a011c05f09c62cdc1f1863300462c1429380a3179e04fc0d58b1f1fbe0b7c0c0849d096e0ff45e5816b068e10145df8b91099e0c843ba8b670e4a07ec19f418180462c140d58b1f1fbe028c1f1863300be4774285819524820d1c7b381c9177e2e441e0818087fb14142808935126e24c449f892f0a364904955860b085215743c641ab81462f3c09f805f09c62cdc2b683fd03564d6c5e584a513aa3f3c28d8083010e2f348ba8ac687fb127435c8fcf01162ba20d5c56d00be138c59b80f701462f3c1f18023160a17f41fe841708462f2c5e98657094a443485a89d5134e1b745a781ab22090ff61ff856d01462f3c02f84e3166e14a42958bcd0a3624d42bd850907fa109a35cc49d0a0a14047e78fcd010e2b1a2fcc263071915ee09f856d01ee3a8c294852b093a12948b18bca85070f2c14144ff829645021f1c3e309fe2f522b6c023160a059c0b78b37052a2ba227fc05f0a0614a40118b050a16477458f8681177e05c449c805f0a06142c2838681177e008c58291dd163e05c449985290a560ff45e584ff00462c148ee8b1f0a4e12941f28bcf144e052c26f8561084a2f4a27fca3b14660f94515446381f2386a1f1c69317a9060602f84e90a5219243258bcf172205040c08bcd081e037c28d881510223a644f28efd1c3a398a143c0f914d106060a0907326a6420c02f8023160a00f42938529084637442c58181091e15e45e58b7b08c2085c024840515d243140698dec83cb0b7c7ef405f80462c1424a805f17a2145c5e7405f97a2017c0518bcf050e008c58285fd0c02415c8d58ac7052a0794574429580964daa143c49d093e041c5e541e597a214a429581e5232a2a3c1fe8451179507965e8844102ee2e3c3bc84fe820f14a4295931e8147008c24a8b0480bf2f4402f8b3702da0a1c0118b0503ca2f3406f813f1d1e041a02fc287179a2f440118b05007a)) (q (ReplayFast.packedGroup 6 0x18d4568873f1592152402580cd0022149c29480bf26922ae42988015121a1b2470d8ac502d6048c51b401580ae035c26980d1156209cc55d8ab9036e00448608ab301ea1cfc56483cf00a600e40418107158a05ac00a4107802218d45688ab90a622acc30085270512064476d8311159e2afc181816d05ca285205fcab704e62aec31a8ad10b4218045618369020e02fc562828903223b6c1888acf21720bfc581816d125102fe294835102d626644958549017e1c0c564410784e62aec31a8ad1009614a43648ac506a205ac3fc89991256386c2a48125020e2b2202bc4d301be015c06680110b42180429385290a5a00ec7d381ab10c645445aa804b011a09cc5d68e1b16da03c41ba853117ce1bcc3ba8b3b06d21be423186c90e860c145858bc30da60b9c1de835102d61c940848a11048a064c5cb86bd17dd1dd629685271f4e2d5483a8b0b21b208bc8d846f981be06ac26980110a5a149c7d38b5506ea14c45f3886304e6012c01d808d1c3603342fe8601020a0cc410d808d007617f4294852b0512030c3fa819722c6373c0a584bc8de7037c0d5852d09a6149c7d38b5510c609cc5b681b7009600ec0468e1b01e2454402b8059019a1bcc37c86d10e86344c5914743975a00ec3ba437581be14b426985271f4e06ac5aa886304e62db40db804b0076023470d80f122a22eb402b83750de61be4368874316461dd62318d5316151d0e02b8059019a344a1bac1b700b2073c1179060835714b426985271f4e034400885fd0a5218d424f8af315b614c43c68aeb06ea1dd45788797009e1e94573874303560c5456c865715c2239c0b58637152628e41f2812915311d0e5738af115d600442fe852715ae12fc252874302e22b54518907503311e5e068849f0eea1e34575801109a618d4579852d0a4e3e9c56d853100b601640668add0a92239c48785710f2e1bd48f6822f237d243e10c85990b4218cc57a82c505360ecc34848e795e22bcc2fe85270a52195c570863715511dd6068849f0f1a2bac00884d30c6a2bcc29685271f4e2b6c298803b019a14a4210891311ce2b742a4890f0ee9244e210801101a2127c3c68aeb079e134c31a8af30a5a149c7d38adb0a6200ec02d80cd009a051c040820d15ba15243a8874507b51d460db8059220d0dd600880d1093e1e3457583cf09a618d4579852d0a4e3e9c56d85310076016c06684410ea201341ba8421028e02041ed820d0e7a2b74334911886eb00ec24f852d09a6149c7d380d115b61e343a881ab08822bac008863515e614c42d086010a52244c18a878f15ba2b941b491190a921d2c4cc86f521fe0dd48df491381a2127c578801109a618d4579852d0a4e3e9c56d85310bfa195c570863713e51d4622080d115d60044269863515e614c42fe852715ae1d442108af1097e12944eb475181a22b5c00883cf09a618d4579853100b61d4457884a522ce0f9a3a8c0d10022134c02c80cd11ce2b7488c85490ea21bf47d748e7809e1dd23c6c41720f91dd673d8a868e7f117c381473180220f5c5ef854915491c0e294852b20251b260c88289018518d621187048adb0f3c1f345358e06046a269c0dd01be2b7c5638b7f093f02348ba446b83ea081c10482030ada2dca1eece890d9a2cc2011c0dd03690046011849300210f6606b91291f0e456a159c16f1d3d01762018e568023008c293852b0022107c1ee401187b2004402e8bf1093e11aa02ecb4f002207d41ec8023211e3ec42cc85a10a4e164c294852d0a560acc101805d07ba1054269830f03e60c5429a8a9f03b63e9c17b91f08a6b2be45aa8b4d162e2d4428d80f302e214d2269c5270a5a2d7c7d38eba80bb004415981fd169e0f64011908f09a62db428d805c89a72d3c00882b304060f640fa82070ada016418a84d28adb168429385930a5a2d145a18a9e89a714a429681f304d60c3c139849f15f22ae45a68b1715b605c496d8dbf21b5127e86f907680bb127c02e805903ea149c2968afb16be2aec75d8b19153e076c16f822f1fca2a8c3768b2d035e05bc0b88add09462d9224fc05d00b207d4293852d062a2bec55d8ebb153e076c16f822f16be3f9437681b5062a3aec9a48b63077a0c445b242b3969e004402e805903ea0f64011908f0b42149c2c9852d21662c441598a9f03b60b7c17b822f176e127c56882651fca1bb40d781b5077a2f1c1888b29179205bc57984a381ca3ba224fcb4f16220f640088023211e42cc1598a9f05ee2edc293852d0a563e9c1ee8b8316be10541e486f7062a1e32159c05900463aec5138b5b061e09ac0ff8315178e2e0c594817104e6436c57986dd22e21b1459f92db05662b42235cbf104062d62008c023093211ac58690d707b21dd458d8023211e2f8c06f8fb116de2cf400882b3159900462358023211e3ec486b8b0d17c6037c1ec877516362dbc59e803517e22f6480086ef0022010461081af164a0134873831115e205d45e2401188d6008c8478fb10a522fbc24f8acd002236b425b8499164a3084851401187b20ccc24f8b2708d62b34011908f1f622c6c5ec8023211e2fbc5f180df0a4e14ac1ee849900fa435c85186a700c630845b78e890e622fb459290e50012004488780a1093a11d48ac449f8046423c2358be301be0f647d885270a56126486b90a307ba01e420a8b1b16de) (ReplayFast.packedGroup 6 0x366c33a45b58b8a17a22d9c22b074a3e1229bc5c5207508ce01f80411e7d00c60188727007a010487d823311f2186c29b87df0ef616cc482891f0b8a16a42da855d0abe1e5a2dac5e708fa23722d9c2330e4e0104018803d21f623e430d85370fbe1dec01f8917123e150c2a285c50aba169c2de85e910ea0aac465453780e201bc0368073060a1c9c33785c5123d08ce0188041007a43ec76082330b6a16cc2d585370cc2199c306836d10c2227411285bd21a516d61198031008200f487d85b11e7214de038806f00da01cc18287270fa21f243bd8d991cc614dc2da85c525d63d44435838f044a39b22dac01d207e01c4037806d00e60c1439388f70c3619cc462838f072a0ab445845378b6a1c9a119c031008200f487d807100de01b403983050e4e14dc1198e630b6b23d4975891884670104018803d21f614dc7608727007e1f7c3ed877b0d3e36d444f85cb046622742a1855d114240ec44942338b7200c4760860b1da6316c11945378b7200c4760807100de01b403983050e4e46447fd855d0b6a1f7c3ed869f1b6a228444e85c50c1614dc76945b58c7616d445092eb113118ee48892eb11e516ce01f8041122215142de88708ac3011438c446f8c163b82158c4ed09f62132154d043115908ce6da866306f22242018c07100e600c4297857f055200c411986070e4e184c037806d007a01040388073060a3fec46b85611cc611bc3ee42a98b661c9c119803100de01b40388073060a0aa4038806f00da01cc1828727006214bc2bf8ffb13f2247c1588e628b6700c411986070e4e184c037806d00e201cc4828ee10f9236641828e4b12050ac615887da855b08ac7c182d51c8607c431791d30f8d0aa62d985c50ad211f480f929084671c9c335803113d2236c297806d007e01040388073140215fc248868f08fa1e7c6c640318fd21c9c335865d00da00ec01f804100e600c44f4891511b6151434785a70b7a2804248823310e500c63f487270cd601b401d8031007e010403986130ff21f9447f88d30a8a1a3c48285950b7a240c248860510da17143598f55053a0aa415687cf0f9249143bb8d9908ee11ec31c863b252223940a086ad09d213ec722884c8ff31c9c30987e90cd601b401d803f008201cc40c85450d1e169c2de84910ff2237443488d90c0a3d542e286b30f9e1f2414e87771b32491431c851525211fe632e803b007e01043fc84d3123e08ce2e2847d183a34046bd8be90bce10dc11991e489a7184c01e80410c0a134c7a647f990ea21c47a685c50feb11f482a47e98aba010401f854310310efe27883be8f2f3fec48e478d8aba15a42b088f71ee627e2393c8350e4e00f4020849b00de01cc7e884de8eeb169c2d885ab24962442393c61f0e4e4c443f447278e4e1ffa3a1c5ab0ccd1cfe1b992b48e4b11f469d46f9818246bc8e944c187160c4a213c2cd26290dd62d885b910dd060604280cf03024b6a182c30501020dd426086f901820ec400e84e925de0fe40f8842723a51be61ba84c101820ec427486f382520682260c4e9060a020400e83750762130409486f30d9237dc1fb85291ff61b4c37c44c189820c1404087038e06238427688e48e0713c427b88f089830c1404084e91b2a23b426088fb09d6241a260c305010213a46ca81c906ea0ec401e801d008204a431890fb0de613041fb8ffb0df310548a146f38c620c9c0f883f709811b4e7fd81f10c9e0c9a364c6311b81109e1488225058d0dd6182808109d2365489e913f06ea216c213842d007a01042748843109a139c42c84ed1092058c72190fb2676214c42b88510c323d34302856109a71f3c237c7771e5a126a213c84509e2213220ac6311fe10dd6182808109d2365441a84e91b2a0c140408375007a010427d84f511e2390c87d890113d2234c48286050b6e05e4718437586ea13f427a88e486eb23b4279890686270b3493b430589d23654025805106ea0c1418988ee860b01442748d9506ea0c1442d8df511fa13ac4854375809601342748375082a4b84213884b09ee211a213c4fb09fa238a20ac051009a13a471c437580a2012c2748313885a3732182c051009a13a427c8e3911f906ae07381aa848b105495941ab882e45b20bec17d21e504960848a510726292a084c3a10736291a083c92b034e263205fc0bf1aee111c6ba40bf88a211246b9405f8c6e394202bc03b0a5a14ac02f4053a1ba004200ac05b019a004406b80d109a6015c8608ab10c6a09cc5688abb0e7e2b241e78549002a2ad40298ab701ee059c05f83eb08de429a05fc73f1592129c2528acf159a118499f405380221cfc56483cf052a46ec5598acf02e6129c8b486b4802b035c02b84d3218218d456880d1156209cc55d873f15921524029804b21ce0052029c0110a4e14a401f80bf1219005602b80d709a6034455882731576430431a8ad10e7e2b242a4804b002217f42d086010a4e14a455b8015007a050c0298ac306d226641a88ac5051206441898edb09762b3c73e816d042628dc05fc5311571014e00a803d08c6015c06b84d301a22ac41398abb218218d4568873f1592152400885270a524d2455c853100a6064451b81a51509014e55b85fd0b32168430085270a522b141b5816b133228dc0c980bd0d1a109c531401581ae015c55b84d301a22ac41398abb2182))) (q (q (ReplayFast.packedGroup 6 0x343c2a48d72817f01043408d7a802f00c401d888908ee01b403980190916151c195806f007a00fc0208071058202fc15a801719f6322c1728d4b069a192c1878556802f0ba42a380bf056a00c401d888908ee171c44685b700da01cc00c848b002e031c195803f0a821f443bd85e70aba115c2ab8c4106420ed46528183107515062db860d0cc1115e018803f00821574298854085d300c401d888908ee171c44685b70656183403680730032122c01e803f008235dc64882e919fd02fe018803b111211dc2e3888d0b6e0cac306806d00e600642458017018e00f400d801d007e010403881f307ee221c05f84570ff211446488cff0fd234423fcc0310076222423b85c7111a16dc195860d00da01cc00c848b002e031c01e803f1882309462287e985ce198c2a4905488af00c444685b70c1a00f401f8c8f19fa0ba617386630fa21dec11985e70a622212160c0310076222423b806d00e600642458547003a3ccc1fb82c11836362a160c031002e01b400c80c718d500ee22b881300da00c403887e9058201cc00c848b002e031c195803b05d20a843fc8237107a2fea174c5bb043e01b401880710fd20b042ea842900e60064245832b007a00fc5c08c7d19d62df417482e71b46315c3d487d10bd6198c48f44578fd221c422b8874902711dc409483d807a00ec01f8c031812303c172827704ea3032409c47512051fa63f488208ff3247c2db832b0c1a196c2ea806d00e600642458547002e00c4063803f16a6310405988551dc21f443e492370ad609e445883af19f11fa603680730032122c2a380170062031c01f847708ae1fa45a98b57188202cc42c87f9076a33e23fcc5ad04ee09e4723879d0f4d1fa63f4803100da00f403882c511960a8c63e47e9865600c4036807105ca1fa416288cb0546345a3f4c7e9006201bc0368071058a232c1a682a3046634ec48b864b0a6234e23f4c03100da010403882c511960a8c69544578b5a0cac32d860d0cc211dc2d685d5085201b403980190916151c00b8031018e0cac00d80710fa21f243b0877b0bd6179c2ae87e908ae2bb41ef879d0aaa09b40f98c448fd311dc2d6803d007e09dc13882750f3a2dac5e08b0916a60c3c1728b948fcb183494d40198032151e13788cd1242248c018888f06563ff43e8877b0b564934483826f124211f446f4019806200642a3888b0c3e49cc01885470ff221ec3f4829d007600fc3c6825f07520e222a3c7e90ff20a8c3ff4019a3aa204c018887b0ff220f440987e9053a1774150863300de01c4039834d10ce1f942de862b0a8e230c00c8f1a907b204c3fc832b00624754465887b1152210440cc5ab2509204e3fc87e9054647540188ece8ff31fe446247e98fd22314409881906561fa4018887b0b560e3c8a383a91151206631592729027232c3f4d1d51d8617741958031003601c41be87e90c3e1fe42d58ffd0fa21f543bd86a310260f3419991d5107a069c4419147232e2064456483d9ffa1f443bd85ab0062006c038883b228e465c41f88198aba1e7c00c855503e5204e3f4861f25891fe648191d5034e21523f4c32b006201b403882c500de0d343f487f914011fa6038806f069a0cac018806d058a1fa444587f9866e1fe23f4c32b1ffa1f246e4807100de0d34018806d058a1ebc3f487f98d2e346a3f4c5dd06560cdc45986971eed0cae13788a706564754450803110ee224c151806d00e20b142e488a50b56196c13788a7007a005c00e804100e6031c44b889b091e11e49268c4d1a762df43d4869721f622641fa84eb1a6234dc22686811b4609e4691432b8fd220f200cc06f00320caa3f4cdf111251f9601d803f1da10cae1d48e3705aa460c19545478062006c038854703e61e7a3ebc391228d1e7e31583a91d651e5e6908c11047a33ba3c6c031206e0a8c42f47039ce6155c187842689a700c4111822110bd02fe05f8c6518ce111463142b18ef600fc020924b0a86169c8f0426f84de20b2154c39f0fad09be2698031007a010413782a90f92366443e88d325da234487d88db0c2641b47cb839f108638cc45542a984de134c2d585c525363ce430682a90fbe1dec018803f008221f446a88950a863d042ae928b10d10aa6020803d04de134c94d860511b643ec15492ed11a109be26985ab0cd601b401d803f008201cc248881308fa1c0c3478d01183a09bc3e88f4d1dc211bc333879f122a08f47a0887284df01b403984d3092200ec409847d0cd61c0c3478c1d008235ec21b803f1a022fa42e282b10b561974018877b0f12179c2f5855d0a62150c48a888504de41b2381c81309a6171415892ed08fa16ac018803d008243ec4408ec1113218346ff88ba856311f42d58031007e01043ef87db0ef61a7c2f385eb08de199c2ae829d06da150c9078885054221ba154c8f10c3600c444184d31c96382c38182b1073e0aa2269c4d31142183401888890ba623644818ee10f9236646e4872711621e3447b861b0f2d1e360188889007a010487d8e3314021f9442a44d39d8228043028613006222242e988d9007e01044818ee109a61f242ae8d990a8619bc1df891109da1e3447447e58c263e5a3ebc22326451f1e1bc87d68f3f181430688a28f2f13b43374727873e3db238cce4b0d67381494d46738a9e15c22c4cdc91b3213d41d085888c77) (ReplayFast.packedGroup 6 0x814582463b853a18ea284c50910d9224630f9310886b171411082ab072a0dc433884711f921e9c21a42ad8bb608ac1d281f11f060ab473080950535223e1bf82211b65223610b821d0605222e2d6847d257922262dd8e06910f102c1ed46b38d664bb2442c6950ca1048e0f8812291070be47ef4881846e4342438c08702a121a601980d91cad20d606d915a8b1f14841f2858e86a70ddc1a945138a0207ba1abc5c708f20d5a286c50d0a2604aa2ecc0f702f6054a221c6130c36186422185d910d23b222ecc619127114d616682fe801707e460f86c3016a0024005853487df033c914883a824717647d983ef01820ec414d822d04520b5c017812324391c261cf8f8e8b0718842b9865288e308842e282ab0e12369a221ca3b1c662a6a217c5f1263507be7b98e2b042207bc1f9862f0bb248c443884bb24fe049c0a3842f10ea11c21abc51d24a2179a13ec5830446196c2d585c90546199c3e887c90faa1c543bd87891b921a8c8c9827d249a494c1ab8835079a035422181fd244921fe15091fc90fb16ac7cc92ec847f00cc01b82ab047d1f6604781628ccb0dcc1ca8e090fb636c434f86650be21f6221ec033007210a42d68477087921ee199865890f316f411383852416075c90048779e9a39947a7412d81b207e474d812c802f005c59b4463802e118a43ac0171cf9056600b815890e7005c8be4739802e1ce2438c0171e6921be00b929c90db005c82942d7802e0b5a435c0171b9521a600b8e1890cf005c8fd4865802e388a431c0172349218600b8e7a8b17005c2c5415b802e056a16dc01705b51f3600b87cc90bf005c773409b802e026a1a4c017069110be00b842e90b7005c70d4859802e375a42bc0171b9d17ee00b85fa805f005c0174081802e020242ac135151d214e91d834290a3306411b8cf6909b0d741c4484b853215da424c017084239c2423c1751d590b0e1c882c28b0f16b42c3405d809201721eec0d707b91ae602486b8908b16a475a42e988ee0ba2084c3a30211210e2118b209083181498544b581ce12d22b6c4010ad90ac616782b0907f0dfc97242ad874a0ab241ec0d1235120ee06792da906b0e74917482d8b5e40f2141c607204900c62d69220801b081414140078872001c35b80a100060034018482184a246c202ec0df00b90f9e21c832a8307060c09780f3094e0f9c54a4813902635c40ba8c6e902705e40bb8c608b0b0f046a243538d3e36c41658a450b0a0d4a2c0c61b0b011ffe315812909ae144425e47f986c2058a3f4c16f19891e4e1668ec4863b0c74301403f802e01441fa842f007d1e360ca812a8eeb0e2c1c6835f06051d8e045816d230d1d363b187b08e07005c8aa448580661212362c1670239198606889088aff3e7c7d0894287cf1b143a680b7001a0f9a2a3c3cf08020f6a2a0c4090072037c09e86a689a705dc0d744c18066033c34e44b588be0312245c3370221115e2328fcc884f188c758407980f201dc2be43758c2e171c1f28565069b152c3c984548657035c8ad43138c2e131c82242eb8b8e1dec3b084771e5d0ba621485c708a90b06311904e848316bc10f82a104810ac61c282fe84df0f2c6a44233806e3e2a05fc7fd1cb101ce6f381b480e304d408e406f86ba03fc198406d802e020473d821b0ca5010600b80ed0b1639ec329403f87ea44b41fc855108d900f600b804d1d5100ee01980d7227100c601c843908123c5a00cc5910b3a099a00bc017084e005c189836d105a00c430585b10cc61f3c3bb8019002e0c4c17583330076232413788cd00623c343d988c2806300ec01e88a90076005c02080311e822302018c03b10ce08cc00b8ec1105a0de4018803b105a23044648605118a198c2e482a105621f42018c03110f600ee416803d006202fc43c8373002e0b3498a83331d82222c01d88851da61f3c3bb8f0d110e01b403880730afe1a5c381403b905a0b0401e8031017e21e41b98017007e01042a28f410b4e00ec269806f22210b0601e8031017e21e40368017007e01041c9883b1d820b0444285450b221a5c7e342c1905a02fc0188017007a21e4760888b059a4c54199806d06e63b4c3e787771e1a1ecc4434233905a00fc02085a70a8a0dd205fc8210466005c189836d1d8220b43ba80bf007a010443288b111663d0488888af0fa21dec8ec423385460e44416837304461dd40378666817f08bc01e84c1002d01be00b87c90faa37243518353079a0b24199931480db09bc41a403d84de20d43ff8ecd002e0b3c16e403b806240dc3c6887080333b0400bc01711ba005c00c88cf11b222d4018887d0b560cac7fe87d10ef6493423c88d2803b4c147fe401b98a2349c13d8d04802f006400b88b7003200c400b887f11d2172447585b706563ff415187d10ef617ac23e88e4802f00ec01888890b8e0cac446860d08ee005c42f919b10f5005e018803b111211dc2e3888d0b6e10a403680730032122c2a3832b003600fc038801709d200742a087d10ec21dec22a85e707be157422b855503e6221c2a48ce6803b151c195803d007e0104038807319f6322c1728d4b017e00740378e73046615e2037c06f00e2283200ec54700820cac01f8cfb007a322c1728d4b0022006400e80731af20b042aa855707ea0c2c25a42c18062006c00e804100e201cc0f983f7110e)) (q (ReplayFast.packedGroup 6 0x23bc46782df0a1619e4274836d045e130c7f88e670cce1f4c35088ab15962dfc5f38b970a3a000a1b2c69709c61a041c483650c022b3a179c2f30c05298e295859f14c5293e2de91ea85e70bcc5274ae1843622d256fc52b0a52167c1fc8ada8587278c4f582c312cd2b764b0847d12cd2b6e2ee901b26012b660b5817119412b5e497847d12692b564d489a7134a26cc4bb84eb15a318349734acfa0623b1a563c303158d245e48b8d3718fa31346078d31019e32a2564cdd5158d0b8645582e0958f0d941c442678b2616841334ac5860e0b8617088c8957f290c45f8388957b164c2d082649577052c6f18feb0c052ae67ef931323b92ade2ca8f4a956b16449434ab3875e0682558ce6b1ef522ae45488ab08f226da54cd0a121150fee20c83fa91e7051c4794a4f82963c0226fcc6d2386137a3c3c3b502c5181e8188388852f16a43038787208908a61488297009e168c114822d005d22fe1d48f8c917322e423c88be8ffb1ff454c8ab11d2e31546a68d090a9209d45274ab1881a101c6b94a8f951e351c1de8d42955319245494271846209c40c04a9ba66a289e6f3912885c30b8454d8c8705ca33d250fca27143d0b8654d82e305c231da552c13716dd2a8e306931a953b04f48a64a9b99e2320c1738d4295330124023804318852a5612782be952710947294a5b806a00e40198c00941b457c7f78a0c86170c2c30185a114b52a3e1e083c71aa92a160b8816f18bd29f653e816b02ce329a53ecccd02e2325a510c90f144129e602480451981030e07288b50572030c06480290132298e1fc930093af27cc4eb491181ba2442473c8e702ce05b466348e7994205cc67048638516218c4738a5f8bca28ea52ec4690832291252ac01104be2af45bb8b83047a2d1251cc47908fa29e251bca551472159451b4a5b852e389252ac5691f55294e04588e494a3120423d8a20820b041442d48e791ce30f2476c0e3011a23b47e64a3b9476059c0b68cc2836306f483481b0949705dc61349cd939a350c1e48d16948f30c40ba8cb8948b1774236846908560fe251dccdd02e63272480c0dd120128c664b816d1955289e1e583c31901242609b8908944704c474581ac943f31ec1e08c78942b03d487c4a118cf60d6c30149f3840e07fc10288d319e5245e4f9891693af234c4eb48b19162077c506c52d0c05234e0fa906b11a527ce20484111a59275e100820919d927361e383cb1a3d02e626086bf0171250e7e182131fda457a491c04f041a0202490cc2d1855247e11583ad05352476629816f1959227e0b38cac908f211c630816f1979183e44f860e923716643434905970e180a431c8630d02241248cc40907b515be63e8d391a56345c2b78ca8916b012c45a43e799a230441f38d2e922f34e42068d2a8adf08242b748cf8c921a5a466c8cd119e05d40b88c26922b24546c684071b01245620884031b09244e6298fd71821244606b80df181d243e23e8479143d243606b80df01a22fea009c407002522563128894921705bc0b98c4e8fd31fa46354909827a04c46394907876e0682482c28b116d240e095862b1bd5240606880df189923fe09b92cb035901ce09b80730221219e06b80d117f1218e46688b687ef31fc6568c11118a021462943d58b5618149b64245883e0f44122857307ed0b4e16882d310c6219c1ea48e9990a32c460a88e918b123f614e88fc8273081409c48fd87923b8a47dc5db246123e62d5835691ef337c0b38cc486870f2c6a84139827235f41a148f588ee29f2456ca53115a2952479d01d0cf64042478c16922a5229611b88a4823f03cc08f48ef8c9a1a5a476d249018d2156022885491d7332c0b78c7091d3021446248e782ee05bc66348e5816e1afc9b248a7992a237c665456f881a1582011d1730255000e019813d0796037410388a7004615bc3768e991d12000c04f45418d9a1502471c16720c523860b988df89be127446ec6b51f26461246dc419096223660a384de91af1b5c86d48d581b61a7435586bf0d6e454c23a80a085eb0bd430148d391a6235410381f91a1523564698d0303fa3462469c1fb0412081468240b5835a3a4405a46df825e436c36f833c91a33e8c4ba894306e225da467cc9b02de30e2466c16b02d2059c617400b84ea002a145c16902ce05b461940cb8516032a465c9351276022449648c992ee24a40d3897e918b4be404f48c382f6418a067c451019d230662984471a6922ee6098449088a31a2428c201040a33ba003c409000d1e5e3cb8c0b10a1124620e8490805f0f5401748758a5218bc7f847c7844a149c2de85a48ef308843e345818b724c920c1c04b10e9033e0678182837f06fc0ec450d881e1de2009c6af0cd2004a198c13f1d190ca6079912e80df36ac7c182d504560ecc31585df06520cc4149829b00de0514072850d238d10ce165836f0c1a1602218c43108660b5a45bcc3702de325a45ac0e5010122ce02782110101003609e800c916307040ef48af8b92171c2e18a5c8c1f183c6c548ad94be11dc52d48ab88fa11d44e648a993ce26ec23b89c6914f082409e8e55068508f611e88a58a622542451c6231cf122866688cdf0bca339244fc5190a2e362243dc55d10f5227683c84f509e213b4511489b993e05bc61d489989ea3d4244bc2d103b522561a386529127) (ReplayFast.packedGroup 6 0x22840b388f7033e179466540cb8af613a428384e1049a1a0c0658fcd06b6092a065c25f049616fc1ad80cb0b490bb6834854305da15e610a8f26849b093434385910a7a092a2b7d2a1090d0ed66088c230bca3072064c0c9076a0a162b382990509155e2ab8c7e876b03242b382991096000c261850b0a0e0ed40ed88ab11ed155e64a85e519250fde54d8c92849b228453e824d02d617946b740c9892a03221eec2051cb10f6612a91fe86b70d6c61f816f19450ede7138798876b000c8848147003244fc212857a850b000c142436781ea0f6439290f886b705a40b38c34863722dc0b48167185101b6072806c81934a8406480030636187c15f8e2907150c6e00184870192136c30f82f3871a0e2c92f8f3b059e14a417942e1879632120cfc89f19a104ce1fb83cb11d1032695080c88203285c23e8a1a8193142c099868309b6187c00180c92212006418881011eee14a4293865305c20e22064c0030a1604cc30f80c91c52067a183c8f704950bce2bd82e1911a15e2125c937126224bc49a893f0c163aba0cfc38905be121c4558cc5192623dc7ca40c9890e092c0cf80c91bde4d4c2bd419f890e2fac0cf81c28497187c301835b0c0d067e9b78b408267187c00186870b32006430f86870bba177c0998fcd1bde2b2c7ba83888267121c46681c3198a31ac64988c319bd040e5528c7e801b0d9c1c54003892a04cc081842105e6092c00685dd0006233c47786970c7e4b7c123819f196a10b456f8adb0c060c6c896419f86c23d143018a571162067a081c13305e6092c00685dd0d2e18fc26d92df05c2025418381030ff10c1e30187b314c50bce1258da500190b862ee9066849b2b6466d81671975092e283800c82674754006400b8266002a114c1871ef503be459828d01dd07ce1ee91a283b7070449a893309d624c20e0c93f126a24c449e892f0c0a3aba006c00d0d2d067e58188c8804f009c18041078afe255c1bd8988815b041c4ca4027912e0c1a006c4dd0c7e19343248003090e07048f480af1f2202b48ff80770052009c0129149033e125c08b81db1572066c43181c3125a29e44e682f305fa430c5f38b9716fe4224862800c83b7125c32485550d0219f411481f31f7d067e3248003038202b40128027015e01dc8ff8f9123d2121c26e863f0c9a0b840cf901d0336218c0e1892d139a0e2c1c6835b0606295c0ed419f85c2000c0e080ad004a47fc7c891e9090e137431f864d0c92092c0cf812b10c60932170c003038202b401291ff1f2247a4243863f0c9a1a04125850b22122334126c1c3139a24b20e0c4950381091e1ae838a8383121c326864900060704126824705c219fc55884931156365415f8911139a15bc4a382a112bd0b8612681c1090e18fc32684c325be166430188ab151e0b3456a4247849a0704243863f0c9a192400184c305c2124c27390570b2a167c29e88f311560ed44e682bf076e0a2456282471d4d0ed6401886515a90d9615182a1128d0936001838b0752000c1c6838b059e18fc0e092df0b32180a0e0c4870c7e1934261868106ca070412643658d020b86243863f0c9a000c261824b049b22ac5478f6915a9092e1c5824b0b420d9a125c38b1e760e32082c6010209070e4878a2108ee289205fc801017d024e4738a5f012507068928abe812728c40b98167199d00be4eb89f319d2080c68c400380061a5a00cc1471205000e0018093011e070c00c84930c7e19345878fd900ee03a427290cd0c063fd401783610f0d00be15a92df22260fec8d381c1005d024e00184930c9218fc834801903862c3c27390570b2a168c049886521e202ac03b8a0c8387138c33e8681003213743268495000642ec261850b0a0e13840e1860106022e3456a41c3a01e193401188cd125a092c2d282590385092e80788cd125a092c0e1c8ab1399006631f864d092a000c12d836504b6097412686810cfa00643008303158e0e2489288be803313842d240038d2e000c3d986271e3a124c24a864909ba155c00c81c3124603b47bc831b1286284415a41c38032000c3d986490aae070c24990690bae189c12f887520bd00660018529159d000e34b8003092a3de400c42478602219492b87ed124222e451d403f86fa267a00cc003048e124c31f8679007e250c00c92df2422193426d84951c26139c2518a451cd60b8201fc003157a091c55a92df11e6097c31f8603156e124c33c9069092a139c7fa8f790c9a0d8454681c10c7e136c3198679141a06c446980771b2a0ed42bb9117196a2444522803f115e232473387e50fa21dec45589cd122e1ff42f34247848e19e632485c0848f1d9c00184950cf21a5c33e864d060e42e427082468cf3384c33c8493092a250c34b8a118c9a142c28382e08acf01fc2b3476780062af4818800304be2aa424990690cf22af4301913303621a042859137064d000e0018767049e1a5c24a83659d7e0d923b3c0030926125452d8a1105be1a5c46788ef0c66136c31f8acb15ca14ac3008adf07f20c0c82b848703a62ac448890c3214a427c4848b5f15fa395c865876695cb40c45084acb8b2216742cc82f104c5284600183658d2e0e2431f83650c02166482b835d25bd0d963018a1106be47dc96f40038a0e121c33e849509c20d944778003049e095c1248e690605000e2498f41151a))))) (q (q (q (ReplayFast.packedGroup 6 0x1bb436b8e8907ee31d44468c0487ef1ad46518835180d0d0e0e18d3b068624b21dacc1105a233421b3c911183a331469d86c519bd0a2e145889b02e6292a178c4ad06cd049609282f10926121c1f6857700ca3f140af873885e322b426b812508e615dc24380e705e20ed21e3ca37093a227c25888a6876b3dcc54c850118e236440bb8939125e24fc3ec893c85e3121c24984210a7a150c1e385910b2a0bc428083b4878f121c7b9857700ee108429e8543149e16442ca8f271bb6180c1dac4af20350d9e4318688849712b42598866824b0494094812502ca125426c84d509ae22b42ab88df07ed049624a88af096612b445683c706ce403c09285571142092c26f80f50ec62b5c6354367915a0ed424a8557115e12cc26b891106ce17967b0841507110d9e09b803511b622841258ad70bca0d9a457c4d70d2e0fdc24a855709b2135445783c709c6092c46f45e58bca3632457c8e10aad22b626b8696913f308c6c28d7f18e215b40429005016d225e74486ed266d179648a82070bca36040248e5907860d0c1888d6e911b1bac37686d71d1244d408e487f8aee121c073850f033521963628577090e039c22088648d8b04c407b86c50db21b5c74486eb21a20aac0d642d190961ad423e82d090df03dc36244699d4a11a2224c44925e5219e18e881290cb3ef4629411fa30a1b2c36b811e909b1054426424b9142092c0b684ad078d218e314831c89a70344269485f841a3882425c0d722ad20062d7887e886b16b421a46c582621b123fec5ab257d130602184c08fd30e9472d411f825e047a2e6c64f22c910ae285920487db10ac1f6436186c23d1a09ac135259901062108040869b17341a6448581ae12123ecc5c31b051e66316886e873b2504498893509e20e720bfcd2919a205fc69f45a3989205d40b88c28873b24c449f893515a224a21a5c34b1a7d04963018ff50b4504260928109073a0e5c539478787264b723b3c16504de0b840c888df079632c2395ca99114d0cae28784690962066a168ce850655071616881c48e4b34ec46089128d1741941e58181182915be137856f1a5111b6073933e86bf167c2cc846c805f234c017415986be056430140018002429a342c9b5134a13c44d4464383c20a8c45645d9811617622cbc0dd0796081454e44df914244a42ab41338fd20aac09943c79b16401c69f42ed982e358c6ac800781ae001a15dce0b1c1e16d2149c5910b2e0a4a15cc8750af907560ea8d14850b35841e38d4e81030aec15c8080845324fc4a0893d0b5649a20f0ca3905d9038e81385ea819f268c23e89a8804f009c0f040c98ece059c0b68cc88007125400140c3884a47ac2ba40199d120f9a001c0030192402c0018e270452137c00180c91e66033c0618147201a4074012822901c6121c2bd87250031038e03c86850e55030e07187250006032479982851c1a1a2c42580c2850b033c07180e91fb21c9400180c9050a1e1c3214683884a397a321c72501c6190c243800301920a1479983fb0986036a321c0c900063bcc2cd80cf01c603a497b444982ee05cc61a40e3819e1124321884b00060324799868301c63f647c8824b0d0b124c3cc468380060324799835b0d06023c03c80aa81b71a1406d479995263cfc2ba46438e4a000c06488ca8893000c0648e0d019e187c4768ef30b323d6439284870892190c34187988c873fd43ec83610c851e6606787250192000c7068487000603247998e0d07f6187c47686850f31112600180c91c1a033c30f88ed06b63ccc1fd8ef50e4a24b449c89331262249c1f282a3189634cc2248d308f3328640448a248d0b22ec6b38c128b830e2c1c4825b0605030e52e8289057e470c63680c2850b09347778dee819f033c1148284819f033c00180c92015033e24387250192000c06785c11c4e18ac6fe87988b831c9406782290006032479982990b821a142ab8911049622843fe808915351a167138f12819f1c9400180c9019e18ac34285990031033e00180c91e6608a406784250afa15d42498e4f20b9036e5168a2b12de28a2067c00301923ccc52e83fb0e4a1a0c0e180ce81b3036406d8d3a8ffb24442ab8a1511411ece3d987ec819f24546628c1d192636046c580cf18d51fe60c58f028fd3037443347b392164824655478785161d9e651817319c508a606480031eb21d9c11487251dea3834781848711561fa446547678192000c8fb8ef28e4b0324001845a8d0f25442af8a408d0723ac48e85e50fd119e658189768c7f034406b8bfc8c0f32b42dfd06318fd032627180c88b47023c1af81628b0748344a2837f133d0c1e1838d408adf0f0468d45498c02217a270d36f155d136e3cb892487ef332c65685e519890c1e68385491a69002e069800a85db23d453d41db87ee337a0bdcc6b19be05ec66240c98006130c064884b0a16141c0ed88ab17d6006447b424d851237ba065c8fd1dc60f1c68d40c98006130c26d80cb0aba193c28580c9202e4d0c00c850711560c1c47b8583126224bc49c89331b7a24d2064c0cb0c9e157406484e90986141c24388ab139a26cc4d488f91349032e001861f0ca6136c26180cb202e124c285824d05da0c1e274850711560c1a176c0190622246a126c2ed14ad032e2b784c30006032428584930c3e194c2bd80190c060bb489980ca8497) (q (ReplayFast.packedGroup 6 0x70e4f589e70b5627b42e282d108d610cc16789d50c36205c0b083ab2416070c4d4869512ce28f44a783d90f7e0e6415d887b13d110c64f1860b086111ae4ca89eb13da275430d89e70b8a19944d4443388d6491c21944ab8bfe1952235c161086727ac4bf89ed13aa265421989a888d335a465b84a11ad511268e691e30e590fb631085db05d716b4175434d87ca0d321eac56507a90e76310903886f30e741bc43d98c0a184c82583d91e55070e0e1920b02bd0f6627483d885a30b4428583ec838b07144d443ed85a213a44ea83ed13ce253c4f589ed25d61f6c34f87a113510fb624982d109d227541f689e688633eec4d443ed93d627b497587db0d3e1f9479c897f1e82278a1cec39d24c62922168c2d10006279a1dec5fd07790f661c7886c85a31a541ec8fc5090e0b444548d8a87b326a44f689e70b8a27ac4f689d50c3605843328994878f125464442d19f8a0b421dec60102b6415a05cc04301710ed616a904c873b29c4541839f14990e06273843120ad0de65308a83072229da1b7c5950b36480a1acc08504ea0d621b3c21b0cad0d661028716869717f432b434386e2433a195c08701162ff2193c4b5005245e218ec0ed141d0bce322860285e319040a2914e85c34cbc69083bd1a510b4e169816b02ce32e2169ccd902e23272099c1690265095e12b89ea85a327b44ea84f7138d0ae644e8a97146a13e454842af8ad23c52147ce911f6909be2b9924084bb27ac8c6894e84af25fc1c0894e849718341658358849317843e3424783e20c9a114c0d111c9078646b86ea83b718147ae41d5a6a2283a0e2c1091329070e92d89a8838316e4447419d8afe26ca0cdc583131a251c1bc89b282ff3f84974415f947e26a2099c0d114a504261b989ea81b7036c92e8a7106ee299a06dca7514d60dbc54040c987620c9a063c14d1cb9030e008840d08022f7204cc59f02b6385a04bc72f231d02061c892ba8033006426b8697021101b6025806c8033006426c84d5012e22d4109804b01ca218404c80c70eca020424a8774812f032404b84d70d2e0264061801907b2057a064c097109a36da04cc09701860064287809908d247bc07280c1058a2a5415f820d0492031c24983ed0a1221ac0e28388818f36dc04b40998032025c0b2809901ca03040c890b710be31b48e182bf043638ac26b81d50d2e12543954099812e030c426832a812f006426a84d9018e025c0638099095a135c34b80c9108e13a426181c0819321340638099095a13a426b869709860d6c0e040c78a0a026626c84d50032026406380978096093404b8ef90335031e04c801909ae1a5c26c80c3018e4b6442688130266070c0bf84151cb9031e04c84d70d2e0db40638125102608a449a894109e224c2063c0990032030c14e836d07b2243426b8697092a392406384490192070c7338a890b8a028a063c4b30639026600c84d909aa036c02580e50132128c8e39267010205841c540998032136426a80db009603944918ae1012e135c34b8099243e067400684b30962095c04085590bc63bb204cc0e50512031c04c84e681b71bcc00c921b048e093c0c3835d09ae1a5c0b284d909aa125424980db1e7e1a0c395419b9bde0204006417f9aa20f046b7415f921a135c26c84d50882125424985130a02419c34188130b2214f41e34133921a049440981c30986125464988ff05be0e72092c6290d11030e7098018814716ac8cc8742803322b400c80c30af6108424a907d0022028c5fb8ad308d610345958c211625028e00c80c30af610842cc859f095a028c80d41098a4e14a454c928e8187006424985930a52135c061410185ca33ba077cd1b195a1b7c63f40198032049426b8495092603bc31685e481df109435e85751526293c3ba40db8c5a138c1c4933309ca057c1698f5a803322b400c900f01de049426b8019092604cc807842520fa125426181011b6e12ac257862d01b50406212907d05e636dc12e825b068615147fc40ef84960d6a064c1c303b5006626b8125084a136415c812509ae04cc1578425092a124c24e810901de15d45278019019212ac17940ef8212049409982af1b6e03ba00cc9091222296c1b3819b02022944427801881df18b426c8425093a0b4447b80c9033e0d6c0f084a90c8609bc14780ef0ab5042609284d702660abc2128495092612cc46d81090aea293c1794109895a07bc25982f1095a0d0c301831d05aa05fc6cb8643021235ba168c1c306cd0abe6db848683370d9c23e82d106960114488836709be120415582af0796367460a4133826604a4807819a8267136409484d7024a109409982b9843a0ae48a1413389261364212849510fe12740b282d112220b8409980dd0ece0b864848165093a0b840d683670dd61b5c1da8439197e237c64642d1995a33446088c7f05a234ea1fbc0e70aed066e282819a85c324240b2849d05c20fdc6568c1119a2035c43243f781ba0d2c1fb81ad079630544328cd28697037463a8ca31962301c8ad83cb112d0b860b2849d05c212a41a543f78dd61b5c35a811d111a03dc5ff4019835e45dc37682af00310ed660286b5180d0d2e484816506ce137c1a581970e4a0aac151868a869709bc50f83b519590b86484891106ce137c1a58519035e1bac37686d71d120fdc1708c7e89bf24441b381ad0dd6) (ReplayFast.packedGroup 6 0x43a400a805314660d2c2d0859304c2085c05381bb2136439408980570eea04cc0b4808b016a11040d6826b251a1bac9aa86bf16d22c7c5b641bb83f607e45b940a7802a0244519834b097a004401c90e5227206e42318143011a029c42b87750a924a22096c00d012243a44d4400d81220d2c293852903aa17f4048865500a60d2c3a78a33002200e42cf8601097a003410d87050d2a47cc84183670d8a106c1178f8124ea49e41c491dd0226005484f90a510b6020c09690eb014a1adc36d86ab0e8e439408dc0f702ce046a096c34b0aba00441eb852713d6278c4dd872d1d56003e10090ac801b0244029834b0e9e28cc3198011002a1be4007838d05be003408980a921d6001c5aa8b9716762dfc44083cb10a502a640a88170e5a020c42d400d8122014c007834b0e9e1be400a8a331f2200343ba84bd002200e40218e570dd243940b4838b069e0552006c5fd01221954029800f06961d3c37c80150aba28cc008852713d6278c7558533129e27ac2dc88150a52279425e836d002200e42d08e9922ee0594717800d06be1a040e4400f80a602441a5874f0df2005425e8a330b42164c1178263015204b416f811300ae1dd425e80110072010c35386f51cae1ba48728ecb02d2022c0e6800f02a504b625e801500a602441a5874f0df216842c9826301522fbc2ae8a330bfa19547ef84bd002200e4872812d227206e6591851b164904b600880390b42180429481a707120d3c1b5838f0d0207240aa86e70d5601247d6881c815308bc048805306961d3c1b6855d1466004401c852713d6278c40a85b10c163aac72b86a70de21bd405482df056207344ca89a9037606e494f8393035d02a60488a33102a149c4f189eb0c1616c429489e51fbe0db400880390c023a648bb816509c238bc1c490d51f020722048c053029202a40488053216a149c11e823704ce04b432591ed14aa1f341e4864b216a149c29489ab135a251c4d7855f046a2d6a096c053029202447438017216a17f43288635047a08dc09682670b42180439c4237847a052430082f9046e17e456480ed04321a541d982c4846f08f4379412d802200e45d88b350e562b0c5a58b7716c6102c11b8047025908f62fe86010d7a3b7c34a903520ad02460298719012102a61a38dd4812741d42718bef102d02460488053216a004429380930c9602a4875825d2192099c859823d1d95097625e90b50292004401c86010a5214b417c888315920e342fc8015154e1e941178ebb0dbe1efa054c09100a609742d0860106d202a212ec14906661804293836d05f22b244f189eb0bf226a41c7829d1541024e048909101261684300836900a602a685a826700220f5c4dd825d17e5024e04886f300a50246048864b0b4218040498369002a12f402990b50022149c05490c921663b2c29881c593ea265c1b989aa815318cc293852913c620544f281c5002200e45d8872b176e158c740409380a6024432585fd22560be444180250e2e02a45f785750212279c049893485ef00441eb85fd0a4e085417b8a0c8f9b00442938ac3169622945db45f98b42164c54f85f88f7f1a9c74480a58022433c0528b3a8eeb2bbc28d8af08ecf00441eb85930a5a08548e046bd82921af23a3cb1703ee2c6239cc36903351cb625e8633002200e43538e811d122f8c8ae8acc8397099c00883d70a4e2fcc5a589bd12f2072c4a4472b827e2ec2185c30f06151be637c8aad03fe2d1a2a4c04900862baa25ec0110812102c5f144bb8bfa013c13983150a910e8e1cc83a31259119e35386e50a8d0f8e10b934086bf17f41f1846323ba023425d835f25190f8e5f785fd0b32167c294852b097a458c23383e31f9a0a2c5174725842e0bfc6ea4719868e374a38bc1490c020be456486810d291bce2fe8651043a0be43798e7f1f061b1235ec0eb161e1c0a048c5fd0ca2014c85a87170d7a03a402985a1216a16642c980af21e23d9c04847178b32164c17c8091015617f49a986508b831684300868106d6170237ccaad16e51bce3e6838c8dbf011c0228b188d8b4d4c16246bd8b42164c1309353015d1a2e12890408d1305749ac89508d0706548ee45578c0a155a332c461090d191628281088c87190c0b8816b1931190e659816719a917fe00c8002812300947828090884f43ec1228426870f0d741c34101806a00e464640ef81de040463f40c78c9a031a2f2c5530e8d178e7ef88a286df18dc86340999c2e02641b7409180a602422aacd5f0a2e155209ac04502690d9e12a878f06ce4b52000c0450dd61bbc36b80010d55166e03e81168b2b04a445145918a3614322bbd2a7245515d67ef84950979156e20786ac8ab343ec6f484268aaf159494d8e110ff9155628d8d608a973c8c2aa454589d2414204bc39f012e4aea29ec6130c0a1c62080c1011a35139601683f889bf171c2b2923489b33cdc15f8d28895f18bc3f442438b5e0a8410f8242852f15a414b446b8c0a18e2091c62f024511262e18565245a152c1ecc1e307be1be2168c1e31f7d048e47d81228587184c83d41c38aba41a2084c1c323aa070c21589e713d616ac1ec89e5132a271c4ea89a902120b0c4f492a520b24442161c1c30c3e0b440b2931113d616ac408896705861124293879312fd10ce3c2920687b34cac0e142cf8fb2266213ec39104f9))) (q (q (ReplayFast.packedGroup 6 0x3b1213ec00d242d09ce0068f3a84cf003489d4265801a0c22130c00d202109760068de0849700346dd423d801a40c211bc00d0b4908d60068602843716ac9564211855a191a107c7c91b321f443ca92431c5a1ed41c782d084170f3c1f541df801a1ee20eec66f1cc6186c4ec41d58b5616dc4df41cd8cde17b494d41cb801a0d820e4c00d0f2506ee0dd89a712664bd44e241bb89f6385449841b9859a0cb20aec60525361f3c3bb87d10ef616ac4b788410fb2481c913804703f211fc0ae417f8c2a159421985ce82bb05042ad415b801a052478c82f282b3003479d8f00829b38a432341398b864a4a096c2071e11041e083819c825724a449f837d1259044e006817e820b03ec3c383a1131903ee49683951255030e006914a816b00347cd40a9801a3b22053c053132102960068fe081370ddc12540978ba6025a049c3730e5102461b8847080db010c46a405781a202d2029c37304f900be09b848a802f101442a40158b721de2007c0ed08422182006c015001e003434b4015801a4272008c93f12560dcc496400fa11a003600684950022003c85c801716061804181829d0a4e14a44c089831312421c55589848023003424a8347001e00447e18017001a19344bb8bbb16260b9c5ae4011801e0034326864f029a00bc02b85fd00220f5c7e180170a4e0054020815d10350056293852903960054029837b1f4a15fc343402f801a003c327864d002e00ba02bc21925a900be7e185930c0217ec00883d70a4e2eec5898b5d02ba29941738a6e802b00441eb852702ba27c2007c00d001e125432680170c020c0400a84210a4e14b401781df20fa2af2017c00d001e193400b8601092a0c048748678802b003424a800d001e192400883d7002a005c32690e90c02149c294852d0a560c0401790fb09ba4bfc02b81df03ba082c55e807714d23f64300830100220f5c86190ef201e00940488011007201b2048c1650256138202bc00d001e192432680170c020c04581805392f226144bf908708fa2f9a007c00f092a0032007c053001a17f4329800f0842164c00b85a120fa015a007c0530bfa194c2c980170b42003c02bc2650ece026a007c00d09ae17f4029865321be14a4295800d25fe014c2fe86530b26005c2d0826123d2003a029c00d0c9e029a00bc00d092a0db400685fd002e015c23984d700a618d4048865280db01b472c405380a6003402b84d708e60db4048c0910d2a13a4001882513ce276c27783bd1275024626185270122072400189e713e2280c28e87cb1da5024629380910a52398c4f789e513b227f428e861b0c161dfa048c7db0fc21a7c350851d24d5014e2fe80170ca615745ed86010a4e014c84d89ab1b2626ca029c01700a5015e00b800d0c02135c02b90b90606024400186010712279c16e8f5e80db04dc0364057801a135c2938093038e015c0488003104a279c4f88a03135e3aac0ad908880af024c0e3801500ae00342fe80170ca6135c00883d72186167c29385290122000c41189f913e2280c4d78eab165e158c2738681154a287a049c00d0bfa005c26b86010606024c0488003104a0e240ac93308127005c30083030b26166402b800d0bfa194c26b85a1071a098c04880030b821a344f38093071102462fe801700ae4d32036c13d15fd015e00684250c92029402b80a925b200342fe84e309ba01b404840a9801a005c32480a780a60296293852907c5015e00b800d0c92015c294852b09ae4bfc0e6801117d62d745898b41173e08042a0910a812300445f58bf515ea2b4c20484390905015e00b800d0c92014e5ed86330bfa18044828b13173e4d5c09c4017801a17f429385290a5619340a6864f05ee015c0298421002e135c75d92ff018602448d5864f05ee193404dc5a10b26098c00883d70a4e1a22029c00d0c9e0bdc326859f0a4e14a4296852b09ae014c97f809b13de27c45b8857b23f209cc8db8a8b17d5026e0088ebd16b90246020804d103e206c00a93630e6215845884057801a1934327805709ae1084294852b25fe030c58d82f7029a005c75d80150121024e1d78f5e81232c4c5528b4080a7193c17b864d00a5015e294852b001a135c97f864f0c9a0bdc00883d70a4e003c3c784bb16e205744f7405380220f5c293815d13c5003e006864f0c9a16642fe85290a5a15ec4f389f9104a2dc418a820f23f20c2c7af80bd02090036048834b001a014c02b80931086003a049c60100f61c9202bc0910696003c31a80530b42210c10885fd0caa4c242c9874f04c60e2c3cf8694801f0244029800d052a03ec1a5855d146600441eb8527012624342718bef025a26ec00780a8801b014c0068057012218041a58843042e0bfc1088fdf1f95015e006805301220d2c2ae80570436420c05381bb23e608bc8758015014a1aec38e90e105be099c0e390c90b4218041b485270226026c0dc83831d5607120e6c54904e629a20ddc09100ae003402986010a4e14b47d382ff1fbe2a1a053c091014e015a0dcd0b7171904b64f18eab13d5029e1a5829d0aba149c29489e313ca279c2d485c30bd213444f540578b421804006805301220d2c29385930a5a43a4096805704ca43ac98b82ff0df212f4872803b1fbe06e202bc00d025a432404885a10c020da41a585270a5a015c98b82ff11a1015e0968091001a) (ReplayFast.packedGroup 6 0x3ed436186ab006a00e42968c7e8053010c60840019a7604f404580af015600a41fa849d000232b425b84b11a7e34f4307852b22410006068813d01ee429c00086dd202a0cbc690825b19dd043e204840f0439036604c81ab1a76403c608810303ea059406c85191a7e064c08740d9a01e04f40d58c1101b200cc69d8157102a45dc23d89e6842b02ec63f410f995a13441344099821e334469a804902060ccc0fa807700fe059409e8099182200cc06b821518a60c1c69d840304d2396465681910add0c1e0b2807f00ee07d40818d35021e334404c8c11042a314c06b80330092468469f83071a82085c677834901ae00cc09e91771cae145c3688d3d221614ca183c103027a012419981f502ca101c2a48e591a7a15bc24a81910a81085606b8033027a0c1c10a8d3a860f100c0214215809212242208fb50d861aac35c83068133040c09e810f19a234d402481f500ee01a403f816520fa403c04c8d3b18a62404084840322f6146c3618d3d0d5612542498100821f043c69a80771fb208521a4c405060f100410ec55b1a7908566088cad02ca035c10e8d3f031e08542528d3d092a16fa10ec0d7006632b408181f502ca129c10a818b18a611448a986c30db61ae419484a8842b040c656833302ca15bc511411985be0cf2087cd3502060ccc03b8165030a061c0c48c530ade34fc09e84511fb2304404282288207346c0878307020634d469d821d02320854677807700fe01ec42c8d0703ea01dc7ec8cd109060d22254c5331a790d2606f8037008e1a7435f8b1f08fd040e68d83071a76037c10e810f02320854677803700ee01fc03d88591a0e011c0fa83490d4e1bd47ec8cd10952126408144a99a8233bc69791bf045e02ba1a4c07700d201fc098813f195a34f41a488da860f01dc52c41199a8210442068d3b210a34ba087cd1b042a33bc01b807700fe01ec42c8d07008e08746a08c1102320c1c0878d3f032a063c0cb8cad19a2314c2b08411082610342038d3b1a7a34bc69a84a90a51158606b81f500ee01fc34e82690d7e34ec47884410911043e68d8c1101ae0854677803700ee01fc03d88591a0e011c10e8d4103ea05942a48d3d021e10342adc4931a5d043e0b281f51a3608746a0807700fe01ec42c8d07008e085467780371822035c2a48d3d02320c1c1c78e570d4e396436886e91d12043c6688187092a1506656856118fd043e608808721a2125463f80f5021e370c0a8430782620c4465641199822035c10a8cef006e01dc03f807b10b2341c0db8047043a35040fa81651a5215046298119195a064c69f85491a7a156c18381370a65156e208840d080e34ec6978d3508be0f442589148860f150462980d71a0e011c34e91770d5e14640f48d3b03560c1a2a4c13f0826145c8bb411982ca07d403b807f00f6216410e821519de341c0db8c111a52150462980d71a8204c408c8d3d220a1b742a1c1211f721284668818d1a7d046609881191822035c10e8d4100ee01fc03d88591a0e08540fa860719de00dc02384971a5e103472b86a70dba1bd47dc91bf19a2449c3cb454181ae341c042911f0d861c0480c4533892a31fa147c0d1051e134a298c08b18a50ce637783390ee114ae29586c28a5b1264697452b9d2613320d8c2fb036114a622e8f228a4f0b8449644e786220c548a28d291a0e314c148827b06d51386366918486ef0ddc4c6448585a204220cfc485033e32b40b9847089a3103c20184091a7a34d4697846509523c8a242c165090a34fc0bb816d02f2314c6688d2905ce03fc188809518fe346c0b1835d1e8a348406582e312ed121624284aa897b037c06b80d11a76304484c8c52890b05ac24244bb88c210748cf402f9cae3a64368802f1d0112ae2718cd089170c8c13040c5819a037c06284611a7512160618d28890704f40988d1b014a32b223fd00f18a511c62718d3e88c7087442b419d833a0dec2bf898886870d0c21ac73f136510ce074868a885f0dcc401434386e60ddc4bb406d868621c2021c0850086035c019806d22ed10560ba83c304ee015a1f5c63f260d0bde76a82f68227044c173842684cf295c2a190692472099c2bc43e38a2204221e7c4590ec24c3a048c43501210886305931a812317142d78371044202441558f3d105a0f342f58201082204f424243c98c0a184c936435389ea0e841bb858906a61f243ed8da8877b36c434f842f01010e0e311823486d7257c1b3c95d0fe225c41b983670f924c6c4b6436792ba25c41b9836112e60e544b38d991b9238b498c896b09da13c44b2851312c50d864ae897112be0dcc3e1862b12ce1fc417c896112b616dc77082cb0fa21d841b0814f1e420e3c1c982b524e649ec493896b12c61ffc3db896486c31f0c4b0836112e2259c3f8930d1b4a249c960896286c3259c4af836709860dac4b286470c560be41c4897112da16ac4ae895f06e608d416483610fe21fcc1c08add029e358479092c5090d0dae94187c086cf142c819436192ce13ac277925486bf39cc0ca8f32869b1b1c41d430189560c021a5c37305510c2e30e834c861319d4836893d09fa273a181c4290eae25a217fce33132100360068ddc85e3003417842f5801a0bd217cc00d1fe10bde006914e85e7003455d4023801a008a173c00d20050b76006927c85a3003420a4295801a)) (q (ReplayFast.packedGroup 6 0x30440148cd1004a34f4000819f011a32b48928f7b01fe3a7469f849d1a6a11448a986c30e7615b42ad408d80fe304404280251a7a125463f847301ae067c5c48b8509260acc8c288dd118a34bc36585bb086e1afc05b883b09d636e4968407f805233440cf8001235634ec49a806d8a3211c2014c0251a7a125463f80f522521b2c3718029010e022c23f8c108053067c0a94025833e000449a807f19a201b4014819f0002146c69d8025210a12ec19580af1279009603f8cd1011a009463f80f5018a01b40008d2f081604ec1888099195a020c04584a518a612d469a40c5804a31fc03680c51a42130c0cf80011a36032c1718a1d0602284a012c029095600040cf8935029e01b4000819f0a3634ec49e80ef004a03646084025a2ea41f4012859a81df0004036819f127a031449680cb05f6040c12f84da811b03140cf80010a4d01b60628029033e000449a8527098e01b463f88dd195a12f42558a9b0622032a036c001033e03142938d210052120c1738cad095603dc43786d90dae3a2435886eb00da304404681ad04ca032a036c0d700da3792062c0010906067c07780c5182200cc06b810f126a1fac173893d098e132c65681210906067c36e86d71cae1bac0fa81ad06763edc68d410f98fe03bc014819f000224d43f5893d098e132c46e8cad021e44a4255410f818a304406b80330906067c36886cd1cae1bb40d6833b014a346a062c0c501de130c0cf8001126a24f428d8d3b22ea41f4012842322563baa062c4c3033e000449a851b1a76421424d408d80020344629808d018903be077807f02073344057900f0a6103be608807f19a2036604380af8002067c49a851b1a7600a426180af12660b043118ed7014a056c24d84bf08ba0912057c001033e24d428d8d3b19a200a404c8c7f05ce32b42528d35014311742434099833e03d48c3912880ff138c014cd3f0a2e067c49a800180fe314c0148d3b0356026469e8001195a01fc62980a119a2063469f84a10a2e02bc60880d702ca34d42028330814301fc62980291a76039c0578c1101ae00cc0508e89013234f40008cad026201140b280f7035634d420284a5221a212c36e86d70a2e395c3758d3f035a065c23082e1252e3504831823303fa31fc67780ef1a0d00a605780a11d12026469e8001195a01fc629816501b233441f38591005212742528d3f21ee34d206cc0991a7a103c28d80af1822035c0008cad00fe314c0b2818d1a7e02ee2508330815f01fc23f40a18db2026469e8001195a04c403f8c5302ca150a04cc0990003000463f84951a7a01fc62981931a7e145c0948108800301fc629800101be035c69d849f18210006050807f18a604dc0c98d3f032200040b29335035e15bc28b8519028a34f40c18d3a814301fc6298185144e334203fc16501a202bc66880a1092a31fc05d80d91a7e01fc656818705c24cd44d486eb0a321afc69d91ab1822454c22084eb0d0a04944d340d9817602bc66880a1092a31fc0688165224a063c65682e103c24cd205dc0af19a2028424a8c7f02ca02ec24e80d9224a237465640d9817612740578cd10142125463f813701a202c40b28d3f01b232b40d086b50e921b6436b82df1d121bac0d78519070e34ec11791ab03d6304206cc129017702840578cd1021201fc65681870312139c69f856f08b6269c27689b480ff01fc050c0af19a211c469e813f0a2e134c3778e930142103c05d40a19a7a04fc28b84d30dde3a4c3768e890dd61afc0578cd101a205945c48b851a7646ac60880850142027c1f791530b76087c2ea87a3081602ee266849d021102be0578cad02ca02ac36c86b10bb102be06180af029e02c4694819904f6341c18a8d1b027a15bc0b280d1029e02c40cc80af1a5209ec68380d90dd61b8c68d815501a202ec0a780b1033202bc694827b1a0e036437787210dda3a241a88d2101de21440f2833c817702bc04580d102ca31fc07a80bb195a040c36586cd0ec61b8c3768d3f02a24cd40ca86a4820744a463f40bb98fe040c05d86d88207059405540af82ca20f436186db015e02ac65640ef85fa06f4117825b21a23042057c0af064202bc41e86bf0dd6034406cc165062a346c2b7813d035902be058836b07620a42055c1311f7101de20d85e50aa61392014c4a10a2a1432000c0af015631fc0148d3d00023344081833303ea05942b780771a7e062465680ef01e6085c1b78d4080ef00046688029015e040c199856f015631fc01a8d3d028207d403b81650a2e22f406c818518a603440d986ef0de21aac87a840f1a5e124469d40d9805234f428b84e9015e040c199856f195a12843648a7e815f02ac63f8103005234f40a0800119a205940c3818f031632b469f8c530942145c0688ea1065102ae0148d3d000233440fa81650156061c0c7818b195a34fc62984a10a2e12640688d2f081604d2055c103005234f40a0800119a20ccc0fa807b0ade12646ea8d2f05be00e420584850a2e146c69f8d3b031a46ac62383ea805300a404cccad00ff125463f804382ca418a014c00119a20264081833303ea05940c2818711b6314c2b7863301a22a72000c099020601dc03f816501b2311c629813d0002122483e844108ba30448a98d3f051e1b0428b8d3d092a0852000c0d1027a07d403b807f1a76043c01480010882) (ReplayFast.packedGroup 6 0x250449d85c5127e0044492812b0fa21dec00d855d01c5006e00d80fb127224fc0c189411276004449280c506d64904494860d0e1e24dc1ce8333125a0e8c3c140c581f6063200dc93f0306250449d812b0f92366449e9291018a060c4a0893b127e04ac3e48d99127a41b41c7929101f624e42e28011124a16e43e8877b030e006c1b5418781f624e449f8183128224ec008892502561f443bd88010aba3dcc0c540fb8306250449f893b02561f246cc8e2d071e171400889250fa21dec49683a301f60dfc155853706d636ac1ea855d071a24f41078a43112a135c01140c5926613b449a4011927603141b5893f02561f246cc87d10ef6060c4a085ab0b8a00447168e091272186c6cb8ffb12660fcc2ae89310bce11dc49740118306250400880fa818b0044495893f02561f246e48d9903062504393839f125241ec30d8188802324ec16a818f125a24fc09587c91b32060c4a080110b660dac1d192710586186c0c34011831e00444968227127e04ac3e48d990f9e1ddc3e887950f16060c4a08939088638b4938838f06d63cdc494860d032224dc0cb893d018a489a0cbc2d5204106462af8e1f23b6078c0e3829304c5063e49f812b0f9236643e8877b0306250414e818f1272172c716838f1b5e093c49d85ab0bd215742af8d15126d063e108892d127e04ac3e48d99030625041d192710586186c16a81868023089c16a801104b20954128920106d1062e49884f112690046008836b030624b449d82a30d2a0002008d00f002224fc09587c91b321f443ca818312820b5415683a51b5624e4221825512760a447b181e30376387c3188a57126d004649f812b0f9237246cc81831282062c495892d00224c620c5c93f0306250409587c91b32062c1b58f6b1259062e49f8183128204ac3e48d991cc6062a0c6cffb1271062e156893883130b44499412b925a04ac0c48925107e072449e412b925e16dc494812b26d10626496892f0b6e062471f892a831324bc43c846f126d061e49e83831265060e496814d80da24fc1bf812b002240bc49240e3a07624b2036c0e300da02a449e406d8c6601b2071c92d01c60d9c31582f912520e246ca893f0c1a24ec98d87d10ef6141c1d98d95127e24ec2d58935126211e40ab903507863552036c69700d9038e495893b127e1f9c3f5805280db232c28388cb125e01b40c140c987960f72036c8cb12620324071855d127e01b449e814d0986195449a815b1b7a126c49c83d70ae60ff449b414d919624c407184e9127e24d42db855d06ae24ea071c9311196038c497818712660534036c4e9127e181403641878a06232a0c1c5031265053649e8651000624ea071c931119624bc064c93f0c3e24f43028629126613a4036d2d31269006e00d806c8127006c1c0400f8036003a035c01b0a1101a600d88488083006c020406780361c0a032c01b0ed9014600d82d6809f006c2c5404d80360b6a025c2c9046900a62e280e28043371c337401f889a479200ec6710f4e14da00dc83100ca008400f804b009a01a400d8839104a00743f6804f10060e6c7a887db0d3e3ff43fb8029119a058c79b87ef058e0aac2d1402990062094027801b107200743f6839b1ea21f6c34f8ffd0fee008400f804b009a00a40b1835b059a0a54348402990062094033835d00a200a46d587f280cf200c412804f003620e400e87ed07363d443ed869f1ffa1fdc032804b009a01a490587ef058e0aac18d4051803602a4348404f803a1fb400d883909ea205a00ec01d029e013c0b087fa809f200c41285ab003620e4033806500d201ac1a58093060a1fca00ec01b107220942e285ab00ce0194027804b009a01a40358803003a1fec217839506961fcc1d880c9060a0a44199863a803b0e9c94c401b904a014441586050776207c30a856500d201ac2be85c30b560194027804b009a200c0a6836b058a0a8c014801d1dba006c33d87f7066606e20a6c051105618141dd881f0aca200c78887ef0b86013c02585df044a094c14d829d075a0f5421787fa80a3200c30f85ab029a060c1b582a300a21fec1c8914703921fda028c06500d2060c162804b009a01441d786810f65014603288170776207c028804b009a01ac2d187ed20de2acc2888809091e203c23c83e51a61060e027804b0bbe247c010801f009601340c181630fda2334340828a829b008400f804b009a00a43f9814d233a058c1ad87ec80530194034826b054600a20c1c04b009a142c48341818ffa1d3417441138a06135c08988a282af171c9584155a4ca35aa093c0b3024d054e14f895482830d941b54135824a10d44cf8125824a0df41b98974824f4bf43a68120824b0ddc4bb41218b8e10a423b8458821f13f42e880b3079d040e2db85d10cb613c477087d10f921d5c3b08d991b8a3b647208f430cde060413c85f30f3903be09e80dd112503665428a46818b24f419b8928816f0afc000402389ba008a057cf331d7215da04cc4d7000502467378662811b177c72683ad25be1a5a03fc5c5072a024481d406d8c6239b40f88d970bb607b411683f10f320b5c0938f7c808f042449a4029858a0002012c0471e0d00060128d3d0052334424a8c7f000234ec03f8c1101ae120c0cf84931a5e10e403681f2800302340cf8001125d02360128d3d011a0fdc629408d80fe)))) (q (q (q (ReplayFast.packedGroup 6 0x440f2836b1ee222aa03fd2ed0211008e7b88990803b0e6c00e873502ee366444c89ea803b01ac0dd839b0b8a19dc00e81c700460e6c2e286770fb61a7c3ef87950e1a16bc155861b09f600a4208837f1ffa3b4c1e6823f03460694104833f0e461da43398e5680471f6c6d887df0ef61c54386839b02ca01ac00e855d038e0aac4178a0700fe06744cf81b725d208bc0118f7b033106de16a8625065a0ed40f183a50f360daa035c1b71cce06dc008839b00d638b43ed869f0f4101ae0db8011003a15740358f73034e27920bbc5c50e6e1cd434f8d9926423cc2035c17700d602d44c84177803a157403585c5038205da0dbc06b003a15740db87df0fb61f8c386877b1b621a8c0f68f73100e01fc17f41ed83da06dc3f186a30fb636c43ef877b0e1a207403f8e33133107b60db87df0ef61f8c35187db1b621e5438681c70a9e01fc0f685951c6626720f6c1b70fc61a8c3ef877b0fb636c438687950a9e01fc035850f05fd06de03581e506d607b41ca81b683db171433a81e506d601ac0f6851925c6271a0f6c5c51c1217b433a806b093a49bc8cd87a713d619c40f641e5845e19ac1358695016d05de4e88f7313f901ae035822f016e19ac34a406b845e07cc0088e33076205dc0948a4311a200742ae85af055619ac0358333041e0f340fb81e509e211e430c8028841f171439b87350d3e19c44cf8db512e907de71983cd072a26520f9c177003a1574155866b07364bd43f186a300d606761178333068e06741e64177803a15747fd81c70b8a2a6450381c126762672035c623269900762d782ab0b6a1ea43d38d9902ee01ac97a801103ba1a7c00e81c71c6604a41d8899d148625d47fe899e83bb38540dd406b82ee16bc15585b50f4e36643d58e01003a07cc1cd8011036e01ac701899080d70e6c008838f0b8a048c0ee84e90cda01ac4cc87ad07b215320f9c1770b5e0aac2da87a71b321ea434f801d05763d442f6861b1e6227ac0f6c4f5036600440dbd2e305fd05de2d782ab0b6a1e9c6cc87110f521c2c2e2865d06d60e64938821f1ed61f1413f8e2d0be617dc22781ed0482090c0bb81b703ee454c36381e883db16bc15585b503da1e9c6cc836b073249c43e281e30e22171410f827f1ed619742f985f7089e18441bd81f31c560be44bd41f39c5a0b444c141ed8f4e36641b581e1a4e2186c0d989d4838f16bc155861303c2007415d8399038e0daa0f0c1e1045e19ac3198691016e15942ae858303ca0f240f5cffb13f907967fd818a83c308bc0f581e5033a07820f5c22f0cd618cc34883a5016d0796117866b0c661a4405b91df06da0786117866b0c661a4405b85650aba16bc2e28ffb13fa0f24825839b09d2414400841c78b5e0aac2da87a71b324a4427486130f561ddc97882bb07360044700838f038e25d443a89990f5a11241ef899109ee37d403641c78b5e0aac30982bb071e0e6c00885b50f4e36642a29290835312cc3129140822b131c30286170c6626d40e387cf0eee39d46cf898b022a21d499c4115898e26d430b849d022a071c3e787771b3e262c3028e750aba3d4c1c589c3136a06344e99043267904564da8605022a4ae41be837f131625640d4863d0f761a7c0e3cf4d138506a643c89f706660ac40e38297140904563198693136a35a42b3829903522a240f08333066e0cec1e080cb1316355c16685351ed208d41d8843309fe045424b862f057a45841768f4126710786302863d0f761a7c7c4406d80da276a0bfd259029b069c008406d83a627844c9814d13ba07844d3817f00da25320f0c14d13ba074c0f0414d83a6264c4d3814d06d6277c405880d00a505364f089a713aa069c448814c83a706ec4ed417f93c2074c4c9817f03c318cc98e89e083a7277c0e987cf0eee1814319902f075225f419b922713b21a5c73941d38b563ff4888897d06e640bc4c9417f86d6493c0e9406d86d6088c1c8865f045e0dc415f80b702fe27540d3925900d905fe2d782a30b9217742eb867f0cfa27144ec8b791a4a15940bf844b0bed074e11e897c837727540dcc1b30fb61a7c0dc836b13be16ac4d38ffd12fa06ec155894d195e38fc4c941bb83661f7c3bd85c5255e26e20dcc1a10372264c1d3826b03661f6c34f866b13be1a544d38ffd05460e6426c897c8373202c40681bb13bd06ce4ef81a103723d442748e35132606cc1b5880b101a06ee02989a6837306cc1b58399134d06ce0d085c5037206cc0ee81231ff6365c4ef89c50aba0f7c0c089b8836706cc0d041b983423d4471684f113b2048c4e241b389d238d44c98395134d00561d08014830f14f423e85ad0b8a1df43d3851d0bd6179c209813f01ba081c7bf40a38342276c2d684790b8e06cc30f9249134e0d8404482a3249a1ea44ef869f01f6028c7fe899306da25f40c38e3a8367276c4d386970111068600881a7134d067e43a89fe83333e0c05b419785f225d20c8c4750f6e123428e418d8c0a131c0c6418f890e1a5c6c5418d89d63aba05bc2ab016d062e4cc8395135906261a281d30a69061e2ce867f06c500762e2801c825704a490e40fb86e60ef2071d2e306d503162ae8ffb06d5004607d8939127e060c4a080c506d618bc00889250b02092c49540c581c6157406240e38306250449f812b0fa21dec49d8011124a1714071401b8306) (ReplayFast.packedGroup 6 0x26404988ab0b5a01d42438089015e01342ae864b24321ea43aa869f0062199c1eb836d09362ae404a80a3265a13ac0c084a5198502564ea8047135213e4142404d8006187c0498099009a1ea434f8755012a00c479c87e504e60f5c1338980809b000c30f80990cae02bc455809300ea121c04482350162004417880b3011a013478181cb01b102ce21485c700da025427c875d198605bc22c40b18b5a171c2f385eb040e0594084889101460dac99684c9098a4bf415280be815f000c04c9283022502562d687550d3e00c479c866707ae099c0e240898c3e19543288f331b161574044815b015d0226214808909d6028a03ac4e90006026430f80930852171c45585ad090e140c03a86510aba48643d3875b08b202c430f850b00220bdc271817a80eb22ac0498003090e140c04c861f0b8e16b4340850b046a004403a849b09c60f5c01882d30eb20bc43d8904880eb03f417380d905a63bdc04a807502b2058a044c9d5008e279427c830a800702244148827140e000c27480930852171c45585ad01660d8428189dd020a1d743b0875b0eaa1a7c3c087a70bce17ac28589e90022069c28e8667087e161c26484c5047204b2082c4e90852171c22a83df07ca365c4fd40b38166140c4ee40b38cb613a421485c70b5a02cc4fd858f07ca11543af875b1c021e9c6fd826d0bd502ce27486270bae0bac3e887e52052261a044c003012622ac0448361016613a4214810513fa0dd428189de820b177c274862705d627ac3c084e90a064aa44ef40b389d2024c21485c7115616b430280b3031a3d3475785570fa2132c3ab87610ef610ec22a9215041644542a340b39156024c30285df09d210a428189d506ea279431382eb0fa23b82044c0030126022408284e90126171c45585ad07c6004405981210eb61e9c42285e723ce278c2ae8565129e140c834854b13c9041643b81048113000c04481058a160042044c00309d2024c09389b28007416c0018487012622ac08289e90d2e02244d84105893a04144f5881102ba2792082c6290b5a041426184d50246159430a92190f561ddc23586390c120b7416689888247171c2d689fd0c0a3d3496087d100221d5c3bd9311087621142f5836b07ae27bc1508a4f12a5041621485c70b5a48ac1ef810513fa3d343e8876108aa27f47a687c90c5213cc008924906d610ac28b899917c215aa082c6150209000e2438093085222ac001812320b604ac05189d4825704ac27584f9008d04ae1ba8d87098e2792091c093115627744f484eb031d04162d6856502721e1490c40c1804613c40d380c10fbd038e97d80a5097d030621485c70b5a1d5c3b0877b0f1210fc76c827102ad02f616c8234814f16341b5409393a216b404989cf134a029c05e89d3018217246ca83608183024c4e780e30ad203044e440e3934a22ac04989cf0c0a466c4a585ad017a274c2f387a90d3e36841b68373239e2642060c9a51156024c4e786052336252c2d6855d0aca3d4c4e5897b1ffa1f443bd80c4817b18142e286130772007401180511f7615a44a587df12f626444e48385044e408a053c4e90126273c45589c71e9a1f4c35092a9014d024e04989d3134a014405e4093938e26940a68807100a22442158092817b07244bd40a789d2201c40289c50a0614144e389d30022061c6cc8f511cc63dbc1d089cb06d60ab44c84093814e0daa035c62905f101467fe8e05004700742e2817706d6008c028838f07360e540088093018201ac4a28105044a3d8c700829d0f5609f47b885a71bf1024e0118051073600440ee8395071e26442a2812280a31714704861b0375008e0bb836b00460e6c1ca80111c664b8c028402382ee0dac011844125ea004409480bd07623fec0958247059a173494140238b8a19d42748631004636c416880b501c6024c4c8923312f505de0118db103c206640c587af02ee0b444bd41778046062c07d81771ed5062e0ce81e103320e640c58990833b07840cc83990b8a38cc0548308833302d407140238046048c2748e350046048c00884fb016a06ea091c2d50b8a3dac7a8866f06d60e3c1cd844304560ab49938f82804717143c88105024601441ca867500461ea405e80c50b5a16ac4db817789e227aa062c5e7249a031205ece2d0b8a19d44e584f113c9014600e894513224bd4008818b071e0e641b5822500a205dc0cc40518bb607c46cb812b05360fc405e80508317171433a817789e22652091c791020a038e2e280e30cea13a471681230b8a38242fa85ed1c5a144c0ce412383de2662082c01d0b8a19ac036861b1c2a38243379271071e0e5408284e906d625144c88123044a10b4961818a80471714335847300d605dc036861b1c2a38249388395020a008c1b541778b8a05dc0718675034613a40f740e38cd60e640718104834705dc2e28e2d1c1226642f685f5033b36dc0a78f1f13f905de0bb819d1c5a272c23c89e4833b0e544c88479132906667a88e63031505de335817725223dac7a8836b071e0e54082899d02521b4c941417782ee11e423b89ba82ef14644e3406b8b8a01ac008839b25ea226433b81bb138e1714008839b0cea13a4716889903de2792035c06b074e01fe0b290470366011a035c49d00fd0076035801d0022042403581b900d6007402385af0556186c276802908e6)) (q (ReplayFast.packedGroup 6 0x2eac28d84cd094201ae2718bb280b71b943768009163a00c406b805b176605cc28b81ae80b71cf402884e31665014636b8009163a00c408d404d8e661d140048b1d008a00c4290841910e607d403180e116ea248c1098b610ea22d2201ec2190079001601a84cd22061dbc3b98e93000a1b343778e5702220cd40da403d883a03b401e4009814a01345b08009175e14942908b8b03f607a437f86e500a2016c5d24051971601345b081fb0a4a14840f486ff00122ebc383876b00a22ed40358b011ed21bd40378b490a76085c7f782951fd101be292851f05ca0742035c009175e2e2c2928521009a2d840fd81e90e0e1dac0288bb501f2050c0358ba5022e107c29a82f5042e14ec3128ff680d71494290804d16c207a437f86e500122ebc02dc5230a3e221a028c5210a3e18dc10484130ae1011e10680688013124c0238b010a4a148428f8ba500de014418a800916c201d40f486ff0d9a1b948eb854701e23a745d4405197162e9402885250a42030c5d083c100d6051c01885230a3e1bfc35786e50e3e151c1ed83411752103431984b122c22ed2028c1fb00a100260378165008e2c0429285230a42147c188831517422d8403a81e90dfe1c0436686e50d8644a48eb83db1666002402d8185223e2b8a03ac1f916ea031c5dc406f808e02947b4406b83d201465b0804d863e0c9411a4047808e02945c5814703f60132023cfdf028e149429080470d5e07a4026cb61064a0032023c0a505be2e2c018871f067a0f040618ba0806304f40988b8b014a2c72014c1e916c100760159100802b005411e8028802b27b401482d1002a186c4ea401593ce27b42e2801d132a27ac2d5843100620dac4f689eb13ce171400e899500520b440238015129e08942de8f411ea609f4791855d1b2e2e6a018c9e713da00744ca89eb0b560d2c4d44029803a2654014836b12fe0b2c4f5860d01b6279c2d58091072226a2014c01d01b625fc4ca89e713d600c40148aa30f9237244d4839306aa053c4dd92a1003100c64f5897f13ce00c44f64029926a3a54023401d809a014400e89e7129e26a434b80b6803b00a4026894f003a279a014c029009a253c4f3805106d60a841d489a9057e057c1cb8d1d0bfe0e349208fbf0aba488a028c04d129e279c028801d93da00744d44051809a36ac11e838c809b0b5402889ed0c56295c4f3805113da01ac1b5808d095e27942e1806f03c627ac4d4902f12fe3ff43e8879520fe29b4026406b93d626a44f3805113da40bc4bf8ffd0fa21dec16a83a9239e17fc31591970aba01ac34b8a5720fe0ad41f18183072e48fc8e8406b93ce01444f68f770bba00644dd405193ce26a44f585ab0cd60144011869512fe1f7c3ed8caf1e6e21e43bd869f06d60e3c4f1925304420a0c2ae889513d1013605a89d4805324d47198046804305044d740198006008404985c7115616b400c8a0b140e26cc01187df0ef6179c97e836b0aba15940f540198052008400c804d130e01444d8404d80520064010809311560b444ee83c510ea27ea00cc02901260134035807504ae006203ac4f10a7901ae168802900d6024c1df8e1513a901ae3ed869f1e99013601486130042024c45585ad009a01ac1b682d110ea062416681bb1c2a0f1415789ef0b7a075c29f406b8c26171c2d68da120960b343e887c909ee08d43ca877b1b3206ec31684df004626b2026c09300521814117810312fe024c0148605045e040c018c0511351006601480030042024c2e388ab0b5a0f246d0904b071e1f2427e84f71b32004403f806d2506121c34780191ac900a601080031412181404985c7115626d48cd89590c0a171c2d6929b0fa21d5c3bd843b108a179c1eb81c313ed008600180930852171c455804d0052130c26b80310042275402384f71c2a0f1408787df13ca0fb41b5402189e200842f68eae8063196c21485c70b5a27b44f084eb032200c4757851d06ae27fc1ef85ef0f0215743108f290f121d843bd80a6805301340018093115600a44f6806b09d213ac4f0838311460b34044406b93da171c2d6803107be01d44f08623097e0224139806b0fa24d1c333406b8c4616b43bd806b0bcd02262d6898b1fbe1f9424d83030fa100c621485c70b5a11540c0875d0eb615743aa869f0f4e00c421f846f0cce17ac1eb89f7047241a44ac407587ca27fc03a87d108de1f944fb826f131501d631085c70b5a1dec2f3855d110900a602680930852171c4558075093a13dc70a83c50fbe1d843bd845504360f7c2ae8029008e279408786211e520daa014c5ad09ee186c0148e150fbe1dec10d82070852171c3b0845901a611541f080490eae10f43ed869f004211bc01884c908cd01d6026809300ea203440589d509e206cc6cc818680eb01340498429115601d427484fd114604a400840758b8e01d43e887df039901d631185c70ec21dec22a821b07be01ae2ae80e2809b22ac0498003090e282c34a89eb0cba2fa406089b28007013404985c7115616b403589b300061d743ad87550f4e179c444895700ea27d42af80c513f901d683483d70875000e026800300d627ac30f80990cae024c03a89fd0f6e277c1c185030ab20bbc2f1406b8b5a024c2ae9219009a000c0448503084e01ac2f140898f5638042ae89df0f7a27f403ac5d7136605fc4f5404d8006) (ReplayFast.packedGroup 6 0x3594201917b0d861b3c08682df0b9a0c546b680251a19009e00e8d5d224a335c62e8169028e00bc6ab8195002100768928cd718ba05a446d80a50c4a449466b8147000a007c130878d1aae161454d83c6800f0294003400b84f60132004c1930035001e0138d5d000a007c6a2813d003a35a4005802b08ca064c87b83271f9a47746ad8d651832002402a80068057009c6ae801d1ad2002c6a2813d000a007c6238c5d0012050c8ee8683221e05946ab8cd7035e161433086ef04d609ec3908d0d238a01dc6b6401d9a8a04f40138d5d000a007c0a3912519ae00740d786eb0d7e00c462e86611f6a09ac22083fb229200ac74e878d1c7a0d7c1bc8d56806310640c991010056442200ed12519ae1064002816502d2442400e8c5c804f009c8928cd7006205940b591090916355a018c027224a335c0068c8901ea007c87c400da24a335c0a3800523ba1a0c14381651aae31740178319001900be0458d450b0a04f40998057082a111c13d8d211aca011c6864027800a007c6b4813f004e050c8ee8683221e05940c98d5719ae06bc62e86eb0dde198435f872104ee09ec58f8d211a1a359418a804f1a8a16148e28d6c804f35a42028049000a007c64480092652335c50a801382d6009a004cc891ad200d46a2813f005e351409f81fb1a1a0c846ab8585036a0ce40394005803e127425684b71ad2357409f8049080a004c6448035014a35140028c1900121ab426686f70ede0cd485e40099ad21014024813f1dca00c46b48ee51a8a322409f80010012081443491bb0da23f7466b40319a8a322401a8d69063a35b494082091efd00160528d450026322401a84ad1ad212dc6ae8405009204fc24e801f000a3b9484c8c5d2356335c07a81690192348418e9281027500166a28c891ad2101409f849d0009009e1888d56802712e400f8027014a004a013c03719ee0bd47ef401f81be035c0688d651832426462e40139a8a050c2568d69096e35742028049027e1274009801f0d5a3b94013802d8186355a013c13f1a8a161402f8e591ada05d421191a118b9007e0a180f903f6097468640139a8a12b46b484b71aba1014024813f093a05940ca83310192355c7728d210b0a013c72c82091ad9002e20780311fb63592004cc5d188e351409e80cb00022ef4004809d010a10546ab805b02ca05a4951815519ae03fc8848d6900c234341ac822f0f2e0c8c0058d5d230612dc03d8143004e004c03e83d31ed20fe489681bf0aa214e411b4013805a0be40ec400b86b208ec11882750066081409e80dd080a002c2608eff017237b42638013257e114c00f4061800204f404284150642355a02dc085013a0004102813d01ba06b402b86ed0dde09d474487211a1a027c1178797023206f202cc4050a2e35740508d6a80a3403c62e404d862a3432018c405081635741e88d5a80530c5c05e400b809210140774009805201340048b1d00a22c04079800b175e00c403886d900122c7402884e11601002e0058493174901460058499174900c624e802900162e940048b1d094212945d98529175100a60058ba500522ebc018803500a100c65d580df00122c7402d80311766146402c8e9f1601016e0048b1d02e62ecc018c4e3006101660148baf0016125c5d240319756002458e8b3301ee059c02c8ae3011600c202ccb3300b2020c0439009158101660048b1d02ce03dc02285250a461a6c36c80aa80a3125c580403181aa002c5d28009163a011401885250a461a6c02886d90882111c08e8ba9093a3c8a028c5250a463bea014c009163a00a40b3817300d62cca014cbab0a3600a432289348053146c06f840f00122c7405d8bb28017148c28f80290016221c5d7400b80a22eac005804d8012013458e400b80162c0400490631639014601485230a3e2462005c0290a46147c0058bb5081a0f6a005c0290a46147c1ed8061081210045d58ba900122c74005804d82ce05bc0b98b3315c646ec5d9400b80162b8c073845f252d002e0a5804f16ea10940048b1d009a01944598b8b00162d82026c5250a4203ac560804d16c209d41a681e6809b154c03c8649177100a601c8009163a1d1439e86fd0d7e01341ff8061081610242068401175e2eac5da8ba900a22dd402c8b010052039c0758ae3158205bc41d915304d609d42208b61237a00b42f240598dae002458e80450a4a148c07980750d3205940b78083096a2b8a014c5250a42052c459802880a301342068bb508122eac2058baf0e661b540048b1d0062013c0a58ff31601013639e86d70e8a1bec399803900122c7402d804d019a0164037404d80fe2c0401c873300a22ebc0048b1d008a00c4031804d16ea08140fc81ff17162d845a4831705e501360048b1d008a00c4399803900c607d40288baf00fe2c040a5805b0e7a1b5c33485230a4201a45d5804d15c603944398ba910ba0fa45d98441237201be0558b32809b01445d7807f1602052c3a086b70e7a19a401c806f175201340748ac1010a4572037c5230a4201ba03fc0390e66016c39e86d700eb002486d8b1c80df111c1f4405b80122c74022803102ce05bc0b88b3315c62e842518b7501ba018c10281f917160c3c5b040598a4a147c02c80dd01ae2dd4560918b104208bc0e78b4880a31cf40288b330dca1dbc02d8ac1011e002458e803122ea))) (q (q (ReplayFast.packedGroup 6 0xc14a82cd0016006c448836b03aa1f5a006ca01006a000c1b9801d07121a4c168806d001a004401b8395079213b40134035847a00c2003c03d006a0e2c001837300420dac00382bf242500f634a801e806b007c34a801f000619ec1d9837306d600d40258080806b1cbc3ea87431f3a2552010d2750051005e00181c9001d000e00a80171342000c8ea80ac8007005c4d0899b0006263a00bc99b0042005c4ce4021931e267c010847d059d005e2e2899f0b56263c00b806d09ae188c01a81970aba183401e4017933e1acc3068016807f08f4005403d8fea3b82010c0190042144c0e9402180420052018c00b0d2e00c2013ca032312009c31281c90496006a013c027140100ee4d389ad0a262692002c38d020e001201cc55f1116384423740358cae00d43284037941604545044035868e02a41c48695015204d401b864d006a005201bc641206a121c1329112806b155427186810a16029432180108067002c018c389000a0d0c01f898c805f00ac4d7402d834e26d2015c019134500a60068010803f066c00f4027940628140ea81da804b16ac04d402189da131c981401f87160012007c389001d00763478004802f072400540138046381471f400b802a002c00b80108017004c4c4800b2086006e34a8389024a0012009c0131309005e0d38976802723248ea801912f1003e1a18004801725e400c89848013270400c8a0280030afc000800786d605040a98020800b003c00d80071ad2002400285171ad5001600480070026357477280071ad2001465b84a52376335c0058c89000a005c65b40138026002200bc16711b9004e23280071dca039c01240098012001465b800b023e3222004c0071ad2001465b800b191203cc0978045093a11a42528d5d02161b44004911b21ea004c6b24009800a32dc0058c8901e643e40038d69000a32dc2528d5d08d20594951816702e2119466b8d5700123c0a003c00b1912001465b8043002e35ac0038d65000a32dc0b985191269005e00f801d000e35940028cb700163224079812f006a005c0b292a302e21d947818d57000211940858d5d0da201740fc82051a1a0c3c6a2401f800a32dc005801f1911007600e80071aca001465b800b191203cc09780df00524a8c0134029800a32dc0058c8901be09ac079812f008a042c01386d10d9a05c438d86ed1aae06d4144828d000234340fc92c709020ada013c10b1bce4cd200fc8e319ad00760058c89000a32dc831800d834e0052003c00d19ae108483e8c19010e001465b800b191203cc0978167000d003600691bb003700149518017801632240029063196d003600a91ab183235ac0028cb700163224079812f001a005c0b98d5d09d6042c36586bf22a606ac62e4017800a32dc0b9800b11ba3222006c005196e05cc0058c89094e2372004c24d051a0024000400b8016003424c8d5a801b130c007801b000a32dc1eb840b002e3484074800d003a35140a4801f08c6019c6ae8ee5094a2ba47ec8cd6803f35b410181fd19ee06c4686401d8036080467b825123fd005e06e800d040a00746a2400d8986006c0068005196e04c402290f50dba005c77291ab19ae41f407b8167082e44346ae4017800a32dc098804521ea1bc401c8017035e35740b28457254500760ff81f919ee343417d80291e09006e0068005196e04c40228c190066035c24a84991ad2356c20580151dca006c66b80f702ce021c00e801f000203246a280271aba443436c86dd0dae3a2487a86eb013e0a9c0d6402780024724013820703f235b42a98d0c804f001465b803b04ca0b8200fc495002a3b946b4800d000a32dc076801f094a37446ae4025882e122200fc01d1832006c66b8087000a32dc0b380f710de1b643588151069e01b200ecc190036335c0438005196e059c24a8d690932356c20580d70262011424e886f0db21b7437086d71d1243d43a986eb013e133c0d6863306760a9c6a28d2102920b4472e401b89c60032009c5291ab500366b5800d0029001600a8013000a35ac28c85171aca35a4210814711b206a4052801d1a89004e0028d6b002635a428b80148027006c007801f0962357402484b3093a004c24a84931912356c08082350ada1d2c33486cd0dca1a74088854703ea1aa416f852f1fde33da00fc4b11aba10042498d5a803b18cc0a380051ad6010406180011aae05e42cb401b827a02946a240138026006c084801b002600146b584eb09e2116c4f0401b802611040028d6b003613cc008401b800a35ac49a82b9076e4992009c441000a35ac09480131ad2145c49a926502f205b427e8d5719ae09343fc83111de2032c5414013888200146b584b11aba11142288d6508da3172007c0d701a2014460c400d8a2e002e24a8d68801307e46864007a30e042a002c01f000a001c0068d691dca016400793290622335c6ab80130012051409f8c5d01161054690803d009e356c6b68039001605f436180250099003e0068d69027e001c772801f1a8a003c2718cd7003606540c98d57188e31742c2808b035a08a420a86ef088234848388d6d2502196446391b48037003c006801a801f138c003800d1dca335c0b4866518b900368928cd7001a064c008816b005900368928cd7003e31740b4808b003a35740068c89006a04dc07a80270622355c20a8d21001e) (ReplayFast.packedGroup 4 0xc01584410a0200ec06789a30fb226c476b8383061a228a003c0b5000d000e34b81c9002e004c00389b3000e002c0078011000600541a989b50016000c007801110320dac7e8800c801f001c001800d001626cc0078e9506d6088c9868013029e0092007c0030d2a003a00bc0a90d2d004e998801308561a540b0923d1f060002009c007135d00360368013000e000c4d989b5001a0dac00b8581128d005e0098007136a005c2768014802f00341b58003000e26cc00989b50c361c243ed8db10e4e002c34f8f391356005400b86b3135d005e0eb80071366000c2f88605012e26c41b68f64801b001c00989b51366005434a89af001a007c97685e1085a1f1c3ed89a313561a7c2374013800e26bc0038013002e187c94a802a802f4c74009c0130022001c4d9800306d6206401f4013a3aa0036003802e801326cc003c009006208f400a80090d2600cc00f8007140e282c50180230fbe1f743bd8777001a01b418989f51ea6157481589c0801b002434982d10065002600b8695000e399c8ea8008800f005400680030b56001c009836b07220a8c2e480fb034e1c4c3d480110502055c8ea880500a5004e01080078b56001c001801d06d6004c00d89c3003210b412489f70072067a00ec5ab06e60aa4419883700a5003600681a70022)) (q (ReplayFast.packedGroup 2 0x540088007001a000c277800500124bac3ed869f00521f9479c800b135621e41d28000801300540088007001a077c0164005802a0044003800d03be00b400a801109de001c00692eb0fb61a7c0028f3700162a8c1b68dae800b00540018007001a000400291df06da21f2003c007016a0022003c007093a) (ReplayFast.packedGroup 1 0x13000e003400283a700120014003800d0006002c1d580008017001c0068009044e37cc002c0051ccd002600382d50019001600380150342))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27630 : (runProg 6 (evenMask 217) (s27630,get4 s27630 0) p27630).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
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
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3947 := (m.poolC true [47] [1, 2] 1 0 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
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
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h16 h64 h78 h91 h96 h106 h109 h110 h112 h120 h122
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u80 := (R u16 Z758 16)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u46 := (R u110 Z2348 110)
  have u102 := (R u110 (R u109 (R u106 Z2379 106) 109) 110)
  have u126 := (R u110 (R u109 (R u106 Z2380 106) 109) 110)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have good : Claims4 f s27630 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z3999 u14 14) u78 78) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u4 Z984 4),(R (R (R Z4898 u14 14) u78 78) u120 120),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1822 4),Z6740,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u68 Z174 68),Z4218,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1154,(R (R (R Z5636 u96 96) u112 112) u126 126),Z1154,Z1154⟩,⟨Z2047,Z7119,Z2047,Z2047⟩,Z3247⟩,⟨⟨(R u65 Z427 65),(R Z4654 u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1337 u122 122),Z6129,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u109 Z2438 109),(R Z7556 u64 64),(R u109 Z2438 109),(R u109 Z2438 109)⟩,Z3501⟩,⟨⟨Z722,(R (R Z4793 u14 14) u78 78),Z722,Z722⟩,⟨Z1518,Z6471,Z1518,Z1518⟩,⟨(R u53 Z2721 53),(R Z7822 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z4034 u14 14) u78 78) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u53 Z1032 53),(R (R Z4995 u102 102) u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1862 68),(R Z6882 u64 64),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u121 Z3027 121)⟩,⟨⟨(R Z250 u14 14),(R Z4298 u120 120),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1186,(R Z5842 u112 112),Z1186,Z1186⟩,⟨Z2196,Z7186,Z2196,Z2196⟩,Z3337⟩,⟨⟨(R Z518 u27 27),(R Z4718 u120 120),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u91 Z1384 91),Z6206,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7651 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3583⟩,⟨⟨(R Z756 u80 80),(R (R Z4825 u14 14) u78 78),(R Z756 u80 80),(R Z756 u80 80)⟩,⟨Z1569,Z6533,Z1569,Z1569⟩,(R u117 Z2748 117),Z3806⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4070 u96 96),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1098,(R Z5185 u126 126),Z1098,Z1098⟩,⟨Z1977,Z6953,Z1977,Z1977⟩,Z3085⟩,⟨⟨Z327,(R Z4446 u96 96),Z327,Z327⟩,⟨(R Z1231 u120 120),Z5989,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R Z2241 u105 105),Z7272,(R Z2241 u105 105),(R Z2241 u105 105)⟩,Z3384⟩,⟨⟨(R u4 Z566 4),(R (R Z4750 u14 14) u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1419 u27 27),(R Z6290 u64 64),(R Z1419 u27 27),(R Z1419 u27 27)⟩,⟨Z2609,(R Z7687 u64 64),Z2609,Z2609⟩,Z3635⟩,⟨⟨(R u65 Z845 65),(R (R (R (R Z4847 u14 14) u78 78) u102 102) u126 126),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u16 Z1612 16),Z6577,(R u16 Z1612 16),(R u16 Z1612 16)⟩,Z2806,Z3862⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4126,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1124,(R Z5297 u112 112),Z1124,Z1124⟩,⟨Z2012,(R Z7008 u64 64),Z2012,Z2012⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R u4 Z353 4),Z4518,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1299,Z6058,Z1299,Z1299⟩,⟨(R u110 (R u109 Z2323 109) 110),Z7395,(R u110 (R u109 Z2323 109) 110),(R u110 (R u109 Z2323 109) 110)⟩,Z3430⟩,⟨⟨(R u109 Z641 109),(R (R (R Z4772 u14 14) u78 78) u102 102),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1485,Z6409,Z1485,Z1485⟩,⟨Z2668,Z7756,Z2668,Z2668⟩,Z3684⟩,⟨⟨Z916,(R (R Z4875 u14 14) u78 78),Z916,Z916⟩,⟨Z1770,Z6653,Z1770,Z1770⟩,(R u117 Z2848 117),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4008 u14 14) u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z990 4),(R (R Z4902 u14 14) u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1831 4),Z6800,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u1 Z181 1),(R Z4238 u120 120),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1163,(R Z5646 u96 96),Z1163,Z1163⟩,⟨(R (R Z2078 u102 102) u112 112),(R Z7136 u64 64),(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,(R Z3260 u125 125)⟩,⟨⟨(R Z461 u14 14),(R Z4671 u112 112),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u91 Z1368 91),Z6145,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u109 Z2442 109),Z7582,(R u109 Z2442 109),(R u109 Z2442 109)⟩,Z3527⟩,⟨⟨Z744,(R (R (R Z4797 u14 14) u78 78) u126 126),Z744,Z744⟩,⟨(R (R (R Z1549 u78 78) u96 96) u126 126),(R Z6491 u64 64),(R (R (R Z1549 u78 78) u96 96) u126 126),(R (R (R Z1549 u78 78) u96 96) u126 126)⟩,⟨(R u53 Z2729 53),(R Z7836 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4039 u14 14) u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1062 117),Z5007,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u53 Z1874 53),Z6905,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u121 Z3037 121)⟩,⟨⟨(R Z275 u78 78),(R Z4370 u96 96),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1195,Z5854,Z1195,Z1195⟩,⟨Z2220,Z7232,Z2220,Z2220⟩,Z3352⟩,⟨⟨(R u91 Z538 91),(R (R Z4735 u14 14) u78 78),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R u91 Z1389 91),Z6226,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7659 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3591⟩,⟨⟨(R u16 Z777 16),(R (R (R (R Z4831 u14 14) u78 78) u96 96) u112 112),(R u16 Z777 16),(R u16 Z777 16)⟩,⟨(R u91 Z1592 91),Z6541,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u53 Z2754 53),Z3827⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4086,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1104,(R Z5228 u112 112),Z1104,Z1104⟩,⟨Z1986,Z6973,Z1986,Z1986⟩,Z3095⟩,⟨⟨Z332,(R Z4458 u96 96),Z332,Z332⟩,⟨Z1235,Z6002,Z1235,Z1235⟩,⟨Z2249,(R Z7291 u64 64),Z2249,Z2249⟩,Z3390⟩,⟨⟨(R u68 Z586 68),(R (R (R Z4756 u14 14) u78 78) u102 102),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u91 Z1429 91),Z6361,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2623,(R Z7704 u64 64),Z2623,Z2623⟩,Z3642⟩,⟨⟨Z879,(R (R Z4853 u14 14) u78 78),Z879,Z879⟩,⟨(R u16 Z1620 16),(R Z6598 u64 64),(R u16 Z1620 16),(R u16 Z1620 16)⟩,(R u53 Z2810 53),Z3873⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4142 u102 102),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1128,(R Z5351 u96 96),Z1128,Z1128⟩,⟨Z2025,(R Z7021 u64 64),Z2025,Z2025⟩,(R Z3183 u46 46)⟩,⟨⟨(R u68 Z372 68),(R Z4538 u120 120),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1308,Z6070,Z1308,Z1308⟩,⟨Z2401,Z7501,Z2401,Z2401⟩,Z3446⟩,⟨⟨(R u16 Z707 16),(R (R Z4778 u14 14) u78 78),(R u16 Z707 16),(R u16 Z707 16)⟩,⟨(R Z1498 u125 125),Z6422,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2677,(R Z7762 u64 64),Z2677,Z2677⟩,Z3692⟩,⟨⟨(R Z941 u27 27),(R (R (R Z4886 u14 14) u78 78) u112 112),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1788,(R Z6669 u64 64),Z1788,Z1788⟩,(R Z2881 u64 64),(R (R Z3974 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4021 u14 14) u78 78) u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z1006 68),Z4938,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1837 4),(R Z6828 u64 64),(R u4 Z1837 4),(R u4 Z1837 4)⟩,Z2999⟩,⟨⟨(R u65 Z207 65),Z4258,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1176,(R Z5737 u112 112),Z1176,Z1176⟩,⟨(R (R (R Z2082 u102 102) u112 112) u120 120),Z7160,(R (R (R Z2082 u102 102) u112 112) u120 120),(R (R (R Z2082 u102 102) u112 112) u120 120)⟩,(R (R (R Z3312 u96 96) u120 120) u126 126)⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R Z4678 u120 120),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R u91 Z1373 91),Z6162,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2446,Z7620,Z2446,Z2446⟩,Z3536⟩,⟨⟨Z748,(R (R Z4815 u14 14) u78 78),Z748,Z748⟩,⟨Z1555,Z6502,Z1555,Z1555⟩,⟨(R u117 Z2737 117),(R Z7852 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3786⟩⟩,⟨⟨⟨Z35,(R (R (R Z4044 u14 14) u78 78) u126 126),Z35,Z35⟩,⟨Z1079,Z5023,Z1079,Z1079⟩,⟨(R u117 (R u109 Z1914 109) 117),Z6911,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z281,(R Z4406 u120 120),Z281,Z281⟩,⟨Z1202,Z5954,Z1202,Z1202⟩,⟨Z2224,(R Z7247 u64 64),Z2224,Z2224⟩,Z3359⟩,⟨⟨(R u16 (R u4 Z551 4) 16),(R (R Z4740 u14 14) u78 78),(R u16 (R u4 Z551 4) 16),(R u16 (R u4 Z551 4) 16)⟩,⟨(R u91 Z1393 91),Z6250,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2576,Z7667,Z2576,Z2576⟩,Z3603⟩,⟨⟨(R u16 (R Z781 u14 14) 16),(R (R (R Z4835 u14 14) u78 78) u96 96),(R u16 (R Z781 u14 14) 16),(R u16 (R Z781 u14 14) 16)⟩,⟨(R u91 Z1596 91),Z6550,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u53 Z2758 53),Z3831⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4098,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1114,(R Z5246 u96 96),Z1114,Z1114⟩,⟨Z1995,Z6980,Z1995,Z1995⟩,(R Z3099 u122 122)⟩,⟨⟨(R u16 (R u4 Z339 4) 16),(R Z4478 u102 102),(R u16 (R u4 Z339 4) 16),(R u16 (R u4 Z339 4) 16)⟩,⟨(R u121 Z1270 121),Z6022,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2267,(R Z7342 u64 64),Z2267,Z2267⟩,Z3417⟩,⟨⟨(R Z620 u14 14),(R (R Z4762 u14 14) u78 78),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1450,Z6374,Z1450,Z1450⟩,⟨Z2645,(R Z7722 u64 64),Z2645,Z2645⟩,Z3649⟩,⟨⟨Z888,(R (R (R Z4857 u14 14) u78 78) u126 126),Z888,Z888⟩,⟨(R u65 Z1689 65),Z6618,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u53 Z2820 53),Z3877⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4174 u120 120),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1132,(R (R Z5514 u96 96) u112 112),Z1132,Z1132⟩,⟨Z2029,(R Z7036 u64 64),Z2029,Z2029⟩,(R Z3233 u64 64)⟩,⟨⟨Z387,(R Z4594 u112 112),Z387,Z387⟩,⟨Z1319,Z6082,Z1319,Z1319⟩,⟨Z2409,Z7516,Z2409,Z2409⟩,Z3472⟩,⟨⟨(R u16 Z711 16),(R (R (R Z4782 u14 14) u78 78) u126 126),(R u16 Z711 16),(R u16 Z711 16)⟩,⟨Z1502,(R Z6446 u64 64),Z1502,Z1502⟩,⟨Z2690,(R Z7795 u64 64),Z2690,Z2690⟩,Z3727⟩,⟨⟨(R u91 Z961 91),(R (R (R Z4890 u14 14) u78 78) u120 120),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1805,Z6682,Z1805,Z1805⟩,(R u57 Z2918 57),(R (R Z3982 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4026 u14 14) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1013 68),(R Z4980 u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1853 68),(R Z6847 u64 64),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u57 Z3010 57)⟩,⟨⟨(R u65 Z214 65),Z4278,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1180,Z5804,Z1180,Z1180⟩,⟨(R u110 (R u106 Z2180 106) 110),Z7178,(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,Z3317⟩,⟨⟨Z493,(R Z4694 u120 120),Z493,Z493⟩,⟨(R u91 Z1377 91),Z6182,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u16 Z2463 16),Z7641,(R u16 Z2463 16),(R u16 Z2463 16)⟩,Z3547⟩,⟨⟨(R Z752 u80 80),(R (R Z4821 u14 14) u78 78),(R Z752 u80 80),(R Z752 u80 80)⟩,⟨Z1562,Z6514,Z1562,Z1562⟩,(R u117 Z2742 117),Z3797⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4048 u14 14) u78 78),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1090,Z5044,Z1090,Z1090⟩,⟨Z1937,Z6923,Z1937,Z1937⟩,(R Z3073 u64 64)⟩,⟨⟨Z304,(R Z4428 u96 96),Z304,Z304⟩,⟨Z1209,Z5974,Z1209,Z1209⟩,⟨Z2234,Z7259,Z2234,Z2234⟩,Z3376⟩,⟨⟨(R u4 Z560 4),(R (R Z4746 u14 14) u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1409,Z6266,Z1409,Z1409⟩,⟨Z2599,Z7676,Z2599,Z2599⟩,Z3619⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4840 u14 14) u78 78) u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1607,(R Z6565 u64 64),Z1607,Z1607⟩,(R u53 Z2762 53),Z3858⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4114 u126 126),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1118,Z5259,Z1118,Z1118⟩,⟨Z2001,(R Z6991 u64 64),Z2001,Z2001⟩,(R Z3104 u122 122)⟩,⟨⟨(R u4 Z346 4),(R (R Z4498 u102 102) u120 120),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z6038,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u106 Z2272 106),Z7364,(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3424⟩,⟨⟨Z637,(R (R Z4767 u14 14) u78 78),Z637,Z637⟩,⟨Z1472,Z6382,Z1472,Z1472⟩,⟨Z2663,Z7746,Z2663,Z2663⟩,Z3677⟩,⟨⟨Z911,(R (R Z4871 u14 14) u78 78),Z911,Z911⟩,⟨(R Z1734 u42 42),Z6634,(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R u117 Z2844 117),Z3881⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4198,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1143,(R (R Z5587 u96 96) u102 102),Z1143,Z1143⟩,⟨Z2038,Z7107,Z2038,Z2038⟩,Z3243⟩,⟨⟨(R u65 Z415 65),(R Z4614 u126 126),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1326,Z6114,Z1326,Z1326⟩,⟨Z2419,Z7533,Z2419,Z2419⟩,Z3493⟩,⟨⟨(R u16 Z715 16),(R (R (R Z4787 u14 14) u78 78) u102 102),(R u16 Z715 16),(R u16 Z715 16)⟩,⟨Z1509,Z6457,Z1509,Z1509⟩,⟨(R Z2715 u120 120),Z7806,(R Z2715 u120 120),(R Z2715 u120 120)⟩,Z3754⟩,⟨⟨(R u4 Z976 4),(R (R (R Z4894 u14 14) u78 78) u120 120),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1815,Z6719,Z1815,Z1815⟩,(R u57 Z2927 57),(R (R Z3994 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z4000 u14 14) u78 78) u96 96),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z986 4),(R (R (R (R Z4899 u14 14) u78 78) u120 120) u126 126),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1825 4),Z6742,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125)⟩,⟨⟨Z175,(R Z4226 u112 112),Z175,Z175⟩,⟨Z1158,(R (R Z5637 u96 96) u112 112),Z1158,Z1158⟩,⟨Z2052,Z7122,Z2052,Z2052⟩,Z3257⟩,⟨⟨(R u65 Z430 65),(R (R Z4658 u112 112) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1338 u122 122),Z6130,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u109 Z2439 109),Z7567,(R u109 Z2439 109),(R u109 Z2439 109)⟩,Z3503⟩,⟨⟨Z723,(R (R Z4794 u14 14) u78 78),Z723,Z723⟩,⟨(R Z1526 u14 14),Z6486,(R Z1526 u14 14),(R Z1526 u14 14)⟩,⟨(R u53 Z2722 53),(R Z7831 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4035 u14 14) u78 78) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u53 Z1038 53),Z5003,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1863 68),(R Z6883 u64 64),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u121 Z3028 121)⟩,⟨⟨Z251,Z4302,Z251,Z251⟩,⟨Z1191,(R (R Z5843 u112 112) u120 120),Z1191,Z1191⟩,⟨Z2197,(R Z7187 u64 64),Z2197,Z2197⟩,Z3339⟩,⟨⟨(R u91 Z531 91),(R Z4730 u126 126),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u91 Z1386 91),Z6210,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7654,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3585⟩,⟨⟨(R u16 Z764 16),(R (R (R (R Z4826 u14 14) u78 78) u96 96) u102 102),(R u16 Z764 16),(R u16 Z764 16)⟩,⟨Z1573,Z6534,Z1573,Z1573⟩,(R u117 Z2751 117),Z3808⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4074 u102 102),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1100,(R Z5196 u102 102),Z1100,Z1100⟩,⟨Z1981,Z6964,Z1981,Z1981⟩,Z3086⟩,⟨⟨Z328,(R Z4450 u96 96),Z328,Z328⟩,⟨(R (R Z1232 u96 96) u120 120),Z5990,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2242,Z7280,Z2242,Z2242⟩,Z3385⟩,⟨⟨(R u68 Z574 68),(R (R Z4752 u14 14) u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1420,Z6350,Z1420,Z1420⟩,⟨(R Z2610 u122 122),Z7691,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3637⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4848 u14 14) u78 78) u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u16 Z1614 16),Z6578,(R u16 Z1614 16),(R u16 Z1614 16)⟩,(R u53 Z2807 53),Z3863⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4127,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1125,Z5298,Z1125,Z1125⟩,⟨Z2014,Z7009,Z2014,Z2014⟩,(R Z3180 u64 64)⟩,⟨⟨(R u68 Z361 68),Z4520,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1300,Z6061,Z1300,Z1300⟩,⟨(R u110 (R u109 Z2325 109) 110),(R Z7396 u64 64),(R u110 (R u109 Z2325 109) 110),(R u110 (R u109 Z2325 109) 110)⟩,Z3441⟩,⟨⟨(R Z646 u78 78),(R (R Z4773 u14 14) u78 78),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R Z1495 u125 125),Z6410,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2670,Z7757,Z2670,Z2670⟩,Z3686⟩,⟨⟨Z917,(R (R (R Z4883 u14 14) u78 78) u112 112),Z917,Z917⟩,⟨Z1773,Z6654,Z1773,Z1773⟩,(R Z2857 u120 120),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4013 u14 14) u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z999 68),(R (R (R Z4903 u14 14) u78 78) u126 126),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1833 4),(R Z6805 u64 64),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u1 Z186 1),Z4242,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1169,(R Z5657 u102 102),Z1169,Z1169⟩,⟨(R (R Z2079 u102 102) u120 120),Z7146,(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,(R Z3261 u125 125)⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z4672 u112 112),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u91 Z1369 91),Z6146,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u109 Z2443 109),Z7586,(R u109 Z2443 109),(R u109 Z2443 109)⟩,Z3528⟩,⟨⟨Z745,(R (R Z4798 u14 14) u78 78),Z745,Z745⟩,⟨(R (R (R Z1550 u78 78) u96 96) u126 126),Z6493,(R (R (R Z1550 u78 78) u96 96) u126 126),(R (R (R Z1550 u78 78) u96 96) u126 126)⟩,⟨(R u53 Z2732 53),(R Z7841 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4040 u14 14) u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1064 117),Z5009,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1909 117),Z6906,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R (R Z276 u78 78) u102 102),(R Z4374 u102 102),(R (R Z276 u78 78) u102 102),(R (R Z276 u78 78) u102 102)⟩,⟨Z1197,Z5856,Z1197,Z1197⟩,⟨Z2221,Z7235,Z2221,Z2221⟩,Z3353⟩,⟨⟨Z541,(R (R Z4737 u14 14) u78 78),Z541,Z541⟩,⟨(R u91 Z1390 91),(R Z6230 u64 64),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7661,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3593⟩,⟨⟨(R u16 Z778 16),(R (R (R Z4832 u14 14) u78 78) u96 96),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1593,Z6545,Z1593,Z1593⟩,(R u53 Z2755 53),Z3828⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4088,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1105,Z5234,Z1105,Z1105⟩,⟨Z1988,Z6975,Z1988,Z1988⟩,Z3096⟩,⟨⟨Z333,(R (R Z4462 u96 96) u126 126),Z333,Z333⟩,⟨(R u57 Z1242 57),Z6006,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2259,(R Z7292 u64 64),Z2259,Z2259⟩,Z3412⟩,⟨⟨(R u68 Z587 68),(R (R Z4757 u14 14) u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u91 Z1430 91),Z6362,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2634,Z7706,Z2634,Z2634⟩,Z3644⟩,⟨⟨Z882,(R (R Z4854 u14 14) u78 78),Z882,Z882⟩,⟨(R u16 Z1623 16),Z6602,(R u16 Z1623 16),(R u16 Z1623 16)⟩,(R u53 Z2817 53),Z3874⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4154,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1129,(R (R Z5401 u112 112) u126 126),Z1129,Z1129⟩,⟨Z2026,(R Z7026 u64 64),Z2026,Z2026⟩,Z3211⟩,⟨⟨(R u68 Z373 68),(R Z4546 u126 126),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1315,Z6074,Z1315,Z1315⟩,⟨Z2406,Z7506,Z2406,Z2406⟩,Z3469⟩,⟨⟨(R u16 Z708 16),(R (R Z4779 u14 14) u78 78),(R u16 Z708 16),(R u16 Z708 16)⟩,⟨(R Z1499 u125 125),Z6425,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2678,(R Z7767 u64 64),Z2678,Z2678⟩,Z3696⟩,⟨⟨(R Z942 u27 27),(R (R (R (R Z4887 u14 14) u78 78) u112 112) u126 126),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1789,(R Z6670 u64 64),Z1789,Z1789⟩,(R Z2883 u64 64),(R (R Z3975 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4022 u14 14) u78 78) u112 112),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u68 Z1008 68),(R Z4939 u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1838 4),Z6833,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u57 Z3000 57)⟩,⟨⟨(R u65 Z208 65),(R Z4262 u96 96),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1177,Z5740,Z1177,Z1177⟩,⟨(R u110 (R u106 Z2173 106) 110),(R Z7162 u64 64),(R u110 (R u106 Z2173 106) 110),(R u110 (R u106 Z2173 106) 110)⟩,(R (R (R Z3313 u96 96) u112 112) u126 126)⟩,⟨⟨(R u106 Z476 106),Z4681,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u91 Z1374 91),(R Z6166 u64 64),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2447,(R Z7622 u64 64),Z2447,Z2447⟩,Z3538⟩,⟨⟨Z749,(R (R Z4817 u14 14) u78 78),Z749,Z749⟩,⟨Z1556,Z6506,Z1556,Z1556⟩,(R u117 Z2738 117),Z3787⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4045 u14 14) u78 78),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1082,Z5026,Z1082,Z1082⟩,⟨(R u117 (R u109 Z1917 109) 117),Z6914,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,Z3052⟩,⟨⟨Z301,Z4410,Z301,Z301⟩,⟨Z1203,Z5958,Z1203,Z1203⟩,⟨Z2225,Z7248,Z2225,Z2225⟩,Z3372⟩,⟨⟨(R u4 Z554 4),(R (R Z4742 u14 14) u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1394,Z6253,Z1394,Z1394⟩,⟨Z2580,Z7670,Z2580,Z2580⟩,Z3613⟩,⟨⟨(R u16 Z783 16),(R (R (R (R Z4836 u14 14) u78 78) u96 96) u126 126),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u91 Z1597 91),Z6557,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u53 Z2759 53),Z3833⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4102,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1115,(R Z5247 u102 102),Z1115,Z1115⟩,⟨Z1996,(R Z6981 u64 64),Z1996,Z1996⟩,(R Z3100 u122 122)⟩,⟨⟨(R u4 Z340 4),(R (R Z4486 u102 102) u112 112),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1271 121),(R Z6026 u64 64),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2268 u42 42),(R Z7352 u64 64),(R Z2268 u42 42),(R Z2268 u42 42)⟩,Z3418⟩,⟨⟨(R (R Z621 u14 14) u45 45),(R (R Z4763 u14 14) u78 78),(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨Z1469,Z6377,Z1469,Z1469⟩,⟨Z2649,(R Z7731 u64 64),Z2649,Z2649⟩,Z3651⟩,⟨⟨Z901,(R (R Z4858 u14 14) u78 78),Z901,Z901⟩,⟨(R u65 Z1698 65),Z6622,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u53 Z2821 53),Z3878⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4178,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1134,(R Z5520 u96 96),Z1134,Z1134⟩,⟨Z2030,Z7042,Z2030,Z2030⟩,(R Z3234 u64 64)⟩,⟨⟨(R u1 Z389 1),Z4598,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1320,Z6094,Z1320,Z1320⟩,⟨Z2410,Z7520,Z2410,Z2410⟩,Z3488⟩,⟨⟨(R u16 Z712 16),(R (R Z4783 u14 14) u78 78),(R u16 Z712 16),(R u16 Z712 16)⟩,⟨Z1504,Z6450,Z1504,Z1504⟩,⟨Z2694,Z7797,Z2694,Z2694⟩,Z3729⟩,⟨⟨Z966,(R (R Z4891 u14 14) u78 78),Z966,Z966⟩,⟨Z1808,(R Z6686 u64 64),Z1808,Z1808⟩,(R u57 Z2920 57),(R (R Z3984 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4028 u14 14) u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1015 68),(R (R Z4984 u96 96) u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1854 68),Z6850,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u57 Z3011 57)⟩,⟨⟨Z225,(R Z4286 u112 112),Z225,Z225⟩,⟨Z1181,Z5808,Z1181,Z1181⟩,⟨(R (R u106 (R Z2186 u105 105) 106) u122 122),Z7179,(R (R u106 (R Z2186 u105 105) 106) u122 122),(R (R u106 (R Z2186 u105 105) 106) u122 122)⟩,Z3319⟩,⟨⟨(R Z514 u27 27),Z4697,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u91 Z1378 91),Z6190,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u16 Z2472 16),(R Z7642 u64 64),(R u16 Z2472 16),(R u16 Z2472 16)⟩,Z3548⟩,⟨⟨(R Z753 u80 80),(R (R (R Z4822 u14 14) u78 78) u120 120),(R Z753 u80 80),(R Z753 u80 80)⟩,⟨Z1563,Z6522,Z1563,Z1563⟩,(R u117 Z2744 117),Z3800⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4054,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1092,Z5048,Z1092,Z1092⟩,⟨(R Z1945 u46 46),Z6929,(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R Z3074 u64 64)⟩,⟨⟨Z306,(R Z4434 u96 96),Z306,Z306⟩,⟨Z1211,Z5978,Z1211,Z1211⟩,⟨(R Z2236 u105 105),Z7263,(R Z2236 u105 105),(R Z2236 u105 105)⟩,Z3378⟩,⟨⟨(R u4 Z561 4),(R (R (R Z4747 u14 14) u78 78) u120 120),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1412,Z6270,Z1412,Z1412⟩,⟨Z2602,(R Z7677 u64 64),Z2602,Z2602⟩,Z3620⟩,⟨⟨(R u1 Z819 1),(R (R (R (R Z4842 u14 14) u78 78) u102 102) u112 112),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1608,(R Z6566 u64 64),Z1608,Z1608⟩,(R u53 Z2763 53),Z3859⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4118,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1119,(R Z5261 u112 112),Z1119,Z1119⟩,⟨Z2007,Z6998,Z2007,Z2007⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u4 Z347 4),(R Z4502 u102 102),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1279 121),Z6046,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2282 106),Z7368,(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3425⟩,⟨⟨(R u109 Z638 109),(R (R Z4768 u14 14) u78 78),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨Z1474,Z6394,Z1474,Z1474⟩,⟨Z2665,(R Z7747 u64 64),Z2665,Z2665⟩,Z3680⟩,⟨⟨Z913,(R (R (R Z4872 u14 14) u78 78) u120 120),Z913,Z913⟩,⟨(R Z1736 u42 42),Z6642,(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u117 Z2845 117),Z3882⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4202 u96 96),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1146,(R (R (R Z5591 u96 96) u102 102) u112 112),Z1146,Z1146⟩,⟨Z2042,Z7109,Z2042,Z2042⟩,Z3244⟩,⟨⟨(R u65 Z418 65),Z4618,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1328,Z6118,Z1328,Z1328⟩,⟨Z2420,Z7540,Z2420,Z2420⟩,Z3495⟩,⟨⟨Z716,(R (R Z4788 u14 14) u78 78),Z716,Z716⟩,⟨Z1511,Z6462,Z1511,Z1511⟩,⟨Z2716,(R Z7807 u64 64),Z2716,Z2716⟩,Z3756⟩,⟨⟨(R u4 Z978 4),(R (R Z4895 u14 14) u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1816,Z6725,Z1816,Z1816⟩,(R u57 Z2929 57),(R (R Z3996 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4005 u14 14) u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z987 4),(R (R (R Z4900 u14 14) u78 78) u120 120),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1827 4),(R Z6747 u64 64),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u1 Z176 1),Z4230,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1160,(R Z5638 u96 96),Z1160,Z1160⟩,⟨Z2055,(R Z7127 u64 64),Z2055,Z2055⟩,(R Z3258 u125 125)⟩,⟨⟨(R Z436 u105 105),(R (R Z4666 u112 112) u126 126),(R Z436 u105 105),(R Z436 u105 105)⟩,⟨(R Z1339 u122 122),Z6138,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u109 Z2440 109),Z7576,(R u109 Z2440 109),(R u109 Z2440 109)⟩,Z3505⟩,⟨⟨Z742,(R (R (R Z4795 u14 14) u78 78) u120 120),Z742,Z742⟩,⟨Z1531,(R Z6489 u64 64),Z1531,Z1531⟩,⟨(R u53 Z2725 53),(R Z7832 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4036 u14 14) u78 78) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1053 117),(R Z5005 u112 112),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1864 68),Z6895,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R Z254 u14 14),(R Z4306 u126 126),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1192,(R Z5846 u112 112),Z1192,Z1192⟩,⟨Z2198,Z7209,Z2198,Z2198⟩,Z3341⟩,⟨⟨Z532,(R (R Z4733 u14 14) u78 78),Z532,Z532⟩,⟨(R u91 Z1387 91),Z6214,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7657,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3586⟩,⟨⟨(R u16 Z766 16),(R (R (R Z4827 u14 14) u78 78) u96 96),(R u16 Z766 16),(R u16 Z766 16)⟩,⟨(R u91 Z1590 91),Z6537,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R (R u117 Z2752 117) u125 125),Z3823⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4078,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1102,Z5199,Z1102,Z1102⟩,⟨Z1982,Z6965,Z1982,Z1982⟩,Z3087⟩,⟨⟨Z329,(R (R Z4454 u96 96) u120 120),Z329,Z329⟩,⟨(R (R Z1233 u96 96) u120 120),Z5994,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2247,(R Z7282 u64 64),Z2247,Z2247⟩,Z3386⟩,⟨⟨(R u68 Z580 68),(R (R Z4754 u14 14) u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u91 Z1422 91),Z6354,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2611 u122 122),(R Z7696 u64 64),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3639⟩,⟨⟨Z859,(R (R Z4850 u14 14) u78 78),Z859,Z859⟩,⟨Z1617,Z6582,Z1617,Z1617⟩,(R u53 Z2808 53),Z3866⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4134,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1126,Z5334,Z1126,Z1126⟩,⟨Z2021,Z7010,Z2021,Z2021⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R u68 Z366 68),(R Z4526 u112 112),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1302,Z6062,Z1302,Z1302⟩,⟨(R u110 (R u109 Z2330 109) 110),(R Z7397 u64 64),(R u110 (R u109 Z2330 109) 110),(R u110 (R u109 Z2330 109) 110)⟩,Z3443⟩,⟨⟨Z705,(R (R Z4775 u14 14) u78 78),Z705,Z705⟩,⟨(R Z1496 u125 125),Z6414,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2671,(R Z7758 u64 64),Z2671,Z2671⟩,Z3689⟩,⟨⟨(R Z938 u27 27),(R (R (R Z4884 u14 14) u78 78) u112 112),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1782,Z6662,Z1782,Z1782⟩,Z2878,(R Z3947 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4015 u14 14) u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1002 68),Z4926,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1834 4),Z6812,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u65 Z202 65),(R Z4246 u126 126),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1172,(R (R Z5696 u102 102) u126 126),Z1172,Z1172⟩,⟨(R (R (R Z2080 u102 102) u112 112) u120 120),(R Z7151 u64 64),(R (R (R Z2080 u102 102) u112 112) u120 120),(R (R (R Z2080 u102 102) u112 112) u120 120)⟩,(R Z3263 u125 125)⟩,⟨⟨(R Z464 u42 42),Z4674,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u91 Z1370 91),Z6150,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2444,(R Z7596 u64 64),Z2444,Z2444⟩,Z3531⟩,⟨⟨Z746,(R (R (R Z4813 u14 14) u78 78) u96 96),Z746,Z746⟩,⟨(R (R (R Z1552 u78 78) u96 96) u126 126),Z6494,(R (R (R Z1552 u78 78) u96 96) u126 126),(R (R (R Z1552 u78 78) u96 96) u126 126)⟩,⟨(R u53 Z2735 53),(R Z7842 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4042 u14 14) u78 78) u126 126),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1065 117),(R Z5010 u126 126),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 (R u109 Z1911 109) 117),Z6907,(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,(R u121 Z3039 121)⟩,⟨⟨(R (R Z279 u78 78) u102 102),(R Z4394 u112 112),(R (R Z279 u78 78) u102 102),(R (R Z279 u78 78) u102 102)⟩,⟨Z1198,Z5861,Z1198,Z1198⟩,⟨Z2222,(R Z7237 u64 64),Z2222,Z2222⟩,Z3355⟩,⟨⟨Z546,(R (R (R Z4738 u14 14) u78 78) u96 96),Z546,Z546⟩,⟨(R u91 Z1391 91),Z6242,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7665,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3594⟩,⟨⟨(R u16 (R Z779 u14 14) 16),(R (R (R Z4833 u14 14) u78 78) u96 96),(R u16 (R Z779 u14 14) 16),(R u16 (R Z779 u14 14) 16)⟩,⟨Z1594,Z6546,Z1594,Z1594⟩,(R u53 Z2756 53),Z3829⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4094 u112 112),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1110,(R (R Z5240 u96 96) u112 112),Z1110,Z1110⟩,⟨Z1990,Z6976,Z1990,Z1990⟩,Z3097⟩,⟨⟨Z334,(R Z4466 u96 96),Z334,Z334⟩,⟨(R u121 (R u91 Z1265 91) 121),Z6010,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R Z2264 u42 42),Z7334,(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3413⟩,⟨⟨(R u68 Z592 68),(R (R Z4759 u14 14) u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1446 u96 96),Z6366,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2635,Z7712,Z2635,Z2635⟩,Z3645⟩,⟨⟨Z885,(R (R (R Z4855 u14 14) u78 78) u120 120),Z885,Z885⟩,⟨(R Z1628 u64 64),Z6606,(R Z1628 u64 64),(R Z1628 u64 64)⟩,(R u53 Z2818 53),Z3875⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4162 u112 112),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1130,(R Z5402 u112 112),Z1130,Z1130⟩,⟨Z2027,(R Z7030 u64 64),Z2027,Z2027⟩,Z3230⟩,⟨⟨(R u68 Z379 68),Z4550,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1316,Z6077,Z1316,Z1316⟩,⟨Z2407,Z7510,Z2407,Z2407⟩,Z3470⟩,⟨⟨(R u16 Z709 16),(R (R (R Z4780 u14 14) u78 78) u120 120),(R u16 Z709 16),(R u16 Z709 16)⟩,⟨Z1500,Z6426,Z1500,Z1500⟩,⟨Z2680,(R Z7768 u64 64),Z2680,Z2680⟩,Z3725⟩,⟨⟨Z956,(R (R (R Z4888 u14 14) u78 78) u112 112),Z956,Z956⟩,⟨Z1802,(R Z6671 u64 64),Z1802,Z1802⟩,(R u57 Z2914 57),(R (R Z3976 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4023 u14 14) u78 78) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1010 68),Z4946,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1848 68),(R Z6838 u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u57 Z3001 57)⟩,⟨⟨(R u65 Z212 65),(R Z4266 u102 102),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1178,(R Z5743 u120 120),Z1178,Z1178⟩,⟨(R u110 (R u106 Z2175 106) 110),(R Z7172 u64 64),(R u110 (R u106 Z2175 106) 110),(R u110 (R u106 Z2175 106) 110)⟩,(R (R (R (R Z3314 u96 96) u112 112) u120 120) u126 126)⟩,⟨⟨(R u106 Z482 106),Z4682,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u91 Z1375 91),Z6170,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2459,(R Z7631 u64 64),Z2459,Z2459⟩,Z3540⟩,⟨⟨Z750,(R (R (R Z4819 u14 14) u78 78) u112 112),Z750,Z750⟩,⟨Z1557,Z6509,Z1557,Z1557⟩,(R u117 Z2740 117),Z3789⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4046 u14 14) u78 78),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1087,(R Z5041 u112 112),Z1087,Z1087⟩,⟨Z1928,(R Z6916 u64 64),Z1928,Z1928⟩,Z3066⟩,⟨⟨Z302,(R (R Z4422 u96 96) u102 102),Z302,Z302⟩,⟨Z1205,Z5962,Z1205,Z1205⟩,⟨Z2232,Z7254,Z2232,Z2232⟩,Z3373⟩,⟨⟨(R u4 Z555 4),(R (R (R Z4744 u14 14) u78 78) u112 112),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1405,Z6254,Z1405,Z1405⟩,⟨Z2581,(R Z7672 u64 64),Z2581,Z2581⟩,Z3614⟩,⟨⟨(R u16 (R Z784 u14 14) 16),(R (R (R Z4837 u14 14) u78 78) u96 96),(R u16 (R Z784 u14 14) 16),(R u16 (R Z784 u14 14) 16)⟩,⟨(R u91 Z1598 91),Z6561,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u53 Z2760 53),Z3837⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4106 u120 120),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1116,(R (R Z5251 u102 102) u112 112),Z1116,Z1116⟩,⟨Z1998,Z6986,Z1998,Z1998⟩,(R Z3101 u122 122)⟩,⟨⟨(R u4 Z341 4),(R Z4490 u102 102),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z6030,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u106 Z2270 106),Z7353,(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3420⟩,⟨⟨(R (R Z622 u14 14) u45 45),(R (R (R Z4764 u14 14) u78 78) u120 120),(R (R Z622 u14 14) u45 45),(R (R Z622 u14 14) u45 45)⟩,⟨Z1470,Z6378,Z1470,Z1470⟩,⟨Z2660,Z7735,Z2660,Z2660⟩,Z3672⟩,⟨⟨Z903,(R (R (R Z4869 u14 14) u78 78) u112 112),Z903,Z903⟩,⟨(R Z1706 u105 105),(R Z6626 u64 64),(R Z1706 u105 105),(R Z1706 u105 105)⟩,(R u53 Z2822 53),Z3879⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4182 u126 126),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1135,(R (R Z5570 u112 112) u126 126),Z1135,Z1135⟩,⟨Z2032,(R Z7052 u64 64),Z2032,Z2032⟩,(R Z3235 u64 64)⟩,⟨⟨(R u1 Z392 1),Z4602,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1322,(R Z6098 u64 64),Z1322,Z1322⟩,⟨Z2411,Z7525,Z2411,Z2411⟩,Z3489⟩,⟨⟨(R u16 Z713 16),(R (R Z4785 u14 14) u78 78),(R u16 Z713 16),(R u16 Z713 16)⟩,⟨Z1505,Z6453,Z1505,Z1505⟩,⟨(R Z2713 u120 120),Z7800,(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z3730⟩,⟨⟨Z970,(R (R (R Z4892 u14 14) u78 78) u126 126),Z970,Z970⟩,⟨Z1813,(R Z6706 u64 64),Z1813,Z1813⟩,(R u57 Z2922 57),(R (R Z3987 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4031 u14 14) u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1016 68),(R Z4988 u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1857 68),(R Z6873 u64 64),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u57 Z3013 57)⟩,⟨⟨Z228,Z4290,Z228,Z228⟩,⟨Z1182,(R Z5838 u112 112),Z1182,Z1182⟩,⟨Z2189,Z7182,Z2189,Z2189⟩,Z3323⟩,⟨⟨Z515,(R Z4702 u126 126),Z515,Z515⟩,⟨(R u91 Z1379 91),Z6193,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7643,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3550⟩,⟨⟨(R Z754 u80 80),(R (R Z4823 u14 14) u78 78),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1567,Z6526,Z1567,Z1567⟩,(R u117 Z2745 117),Z3801⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4058,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1093,(R Z5066 u112 112),Z1093,Z1093⟩,⟨Z1947,Z6930,Z1947,Z1947⟩,(R Z3075 u64 64)⟩,⟨⟨Z321,(R (R Z4443 u96 96) u112 112),Z321,Z321⟩,⟨(R Z1229 u96 96),Z5982,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2238 u105 105),(R Z7264 u64 64),(R Z2238 u105 105),(R Z2238 u105 105)⟩,Z3380⟩,⟨⟨(R u16 (R u4 Z563 4) 16),(R (R Z4748 u14 14) u78 78),(R u16 (R u4 Z563 4) 16),(R u16 (R u4 Z563 4) 16)⟩,⟨(R Z1415 u27 27),Z6274,(R Z1415 u27 27),(R Z1415 u27 27)⟩,⟨(R Z2607 u122 122),(R Z7681 u64 64),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3632⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4843 u14 14) u78 78) u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u16 Z1609 16),(R Z6567 u64 64),(R u16 Z1609 16),(R u16 Z1609 16)⟩,(R u117 Z2786 117),Z3860⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4120,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1122,Z5263,Z1122,Z1122⟩,⟨Z2008,(R Z7000 u64 64),Z2008,Z2008⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u16 (R u4 Z351 4) 16),(R (R Z4506 u102 102) u126 126),(R u16 (R u4 Z351 4) 16),(R u16 (R u4 Z351 4) 16)⟩,⟨(R u121 Z1280 121),Z6050,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2284 106),Z7385,(R u106 Z2284 106),(R u106 Z2284 106)⟩,Z3427⟩,⟨⟨Z639,(R (R Z4770 u14 14) u78 78),Z639,Z639⟩,⟨Z1476,(R Z6398 u64 64),Z1476,Z1476⟩,⟨Z2666,(R Z7753 u64 64),Z2666,Z2666⟩,Z3682⟩,⟨⟨Z914,(R (R Z4873 u14 14) u78 78),Z914,Z914⟩,⟨(R Z1761 u102 102),Z6646,(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u117 Z2846 117),Z3883⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4206 u102 102),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1151,(R (R Z5601 u96 96) u112 112),Z1151,Z1151⟩,⟨Z2044,Z7112,Z2044,Z2044⟩,Z3245⟩,⟨⟨(R u65 Z421 65),Z4620,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1331,Z6122,Z1331,Z1331⟩,⟨Z2421,Z7546,Z2421,Z2421⟩,Z3498⟩,⟨⟨Z719,(R (R Z4790 u14 14) u78 78),Z719,Z719⟩,⟨Z1513,Z6469,Z1513,Z1513⟩,⟨(R Z2717 u120 120),(R Z7816 u64 64),(R Z2717 u120 120),(R Z2717 u120 120)⟩,Z3758⟩,⟨⟨(R u4 Z980 4),(R (R (R Z4896 u14 14) u78 78) u126 126),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1817,(R Z6730 u64 64),Z1817,Z1817⟩,(R u121 Z2936 121),(R (R (R Z3997 u14 14) u78 78) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4007 u14 14) u78 78),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z989 4),(R (R (R Z4901 u14 14) u78 78) u126 126),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1828 4),(R Z6763 u64 64),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u1 Z180 1),Z4234,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1161,(R Z5642 u96 96),Z1161,Z1161⟩,⟨(R (R (R Z2077 u102 102) u112 112) u120 120),Z7131,(R (R (R Z2077 u102 102) u112 112) u120 120),(R (R (R Z2077 u102 102) u112 112) u120 120)⟩,(R Z3259 u125 125)⟩,⟨⟨Z440,(R Z4670 u112 112),Z440,Z440⟩,⟨(R Z1340 u122 122),Z6142,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u109 Z2441 109),(R Z7577 u64 64),(R u109 Z2441 109),(R u109 Z2441 109)⟩,Z3506⟩,⟨⟨Z743,(R (R Z4796 u14 14) u78 78),Z743,Z743⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z6490 u64 64),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u53 Z2728 53),Z7834,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4037 u14 14) u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1058 117),Z5006,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1865,Z6901,Z1865,Z1865⟩,(R u121 Z3036 121)⟩,⟨⟨Z257,Z4310,Z257,Z257⟩,⟨Z1193,(R (R Z5852 u112 112) u126 126),Z1193,Z1193⟩,⟨Z2207,Z7229,Z2207,Z2207⟩,Z3351⟩,⟨⟨(R u91 Z535 91),(R (R Z4734 u14 14) u78 78),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1388 91),Z6222,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7658,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3589⟩,⟨⟨(R u16 Z768 16),(R (R (R Z4829 u14 14) u78 78) u96 96),(R u16 Z768 16),(R u16 Z768 16)⟩,⟨(R u91 Z1591 91),Z6538,(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2753,Z3826⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4080,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1103,(R Z5222 u96 96),Z1103,Z1103⟩,⟨Z1984,(R Z6970 u64 64),Z1984,Z1984⟩,Z3088⟩,⟨⟨Z330,(R Z4457 u96 96),Z330,Z330⟩,⟨(R (R Z1234 u96 96) u120 120),Z5998,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2248,Z7290,Z2248,Z2248⟩,Z3388⟩,⟨⟨(R u68 Z581 68),(R (R (R Z4755 u14 14) u78 78) u96 96),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u91 Z1424 91),Z6358,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2613,Z7699,Z2613,Z2613⟩,Z3641⟩,⟨⟨Z864,(R (R (R Z4852 u14 14) u78 78) u112 112),Z864,Z864⟩,⟨(R u16 Z1618 16),Z6594,(R u16 Z1618 16),(R u16 Z1618 16)⟩,(R u53 Z2809 53),Z3868⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4138 u96 96),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1127,(R (R Z5345 u96 96) u112 112),Z1127,Z1127⟩,⟨Z2024,Z7013,Z2024,Z2024⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨(R u68 Z367 68),Z4529,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1305,Z6066,Z1305,Z1305⟩,⟨(R (R u109 (R Z2347 u105 105) 109) u125 125),Z7495,(R (R u109 (R Z2347 u105 105) 109) u125 125),(R (R u109 (R Z2347 u105 105) 109) u125 125)⟩,Z3445⟩,⟨⟨(R u16 Z706 16),(R (R (R Z4777 u14 14) u78 78) u112 112),(R u16 Z706 16),(R u16 Z706 16)⟩,⟨(R Z1497 u125 125),Z6418,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2673,Z7760,Z2673,Z2673⟩,Z3691⟩,⟨⟨Z940,(R (R (R (R Z4885 u14 14) u78 78) u112 112) u120 120),Z940,Z940⟩,⟨Z1787,Z6666,Z1787,Z1787⟩,(R Z2880 u64 64),(R (R Z3973 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4016 u14 14) u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1004 68),Z4928,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1836 4),Z6823,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u65 Z206 65),Z4250,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1175,(R Z5718 u112 112),Z1175,Z1175⟩,⟨(R (R Z2081 u112 112) u120 120),Z7152,(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,(R (R (R Z3311 u112 112) u120 120) u126 126)⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z4676,(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨(R u91 Z1372 91),Z6158,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2445,Z7606,Z2445,Z2445⟩,Z3534⟩,⟨⟨Z747,(R (R (R Z4814 u14 14) u78 78) u102 102),Z747,Z747⟩,⟨Z1553,Z6498,Z1553,Z1553⟩,⟨(R u53 Z2736 53),(R Z7847 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4043 u14 14) u78 78) u126 126),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1076,(R Z5022 u112 112),Z1076,Z1076⟩,⟨(R u117 Z1913 117),Z6908,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R (R Z280 u78 78) u102 102),Z4398,(R (R Z280 u78 78) u102 102),(R (R Z280 u78 78) u102 102)⟩,⟨Z1200,Z5867,Z1200,Z1200⟩,⟨Z2223,Z7245,Z2223,Z2223⟩,Z3357⟩,⟨⟨(R u4 Z548 4),(R (R (R Z4739 u14 14) u78 78) u102 102),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 Z1392 91),Z6246,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2560,(R Z7666 u64 64),Z2560,Z2560⟩,Z3596⟩,⟨⟨(R u16 (R Z780 u14 14) 16),(R (R (R (R Z4834 u14 14) u78 78) u96 96) u120 120),(R u16 (R Z780 u14 14) 16),(R u16 (R Z780 u14 14) 16)⟩,⟨Z1595,Z6549,Z1595,Z1595⟩,(R u53 Z2757 53),Z3830⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4095 u112 112),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1113,(R Z5242 u96 96),Z1113,Z1113⟩,⟨Z1992,Z6979,Z1992,Z1992⟩,Z3098⟩,⟨⟨(R u4 Z335 4),(R Z4470 u102 102),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1268 121),Z6018,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2266 u42 42),Z7340,(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3415⟩,⟨⟨Z599,(R (R (R Z4761 u14 14) u78 78) u112 112),Z599,Z599⟩,⟨Z1447,Z6370,Z1447,Z1447⟩,⟨Z2639,Z7720,Z2639,Z2639⟩,Z3647⟩,⟨⟨Z887,(R (R Z4856 u14 14) u78 78),Z887,Z887⟩,⟨(R u1 Z1663 1),Z6610,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u53 Z2819 53),Z3876⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4166,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1131,(R Z5406 u126 126),Z1131,Z1131⟩,⟨Z2028,(R Z7035 u64 64),Z2028,Z2028⟩,(R Z3232 u64 64)⟩,⟨⟨(R Z384 u80 80),Z4552,(R Z384 u80 80),(R Z384 u80 80)⟩,⟨Z1317,Z6078,Z1317,Z1317⟩,⟨Z2408,(R Z7511 u64 64),Z2408,Z2408⟩,Z3471⟩,⟨⟨(R u16 Z710 16),(R (R Z4781 u14 14) u78 78),(R u16 Z710 16),(R u16 Z710 16)⟩,⟨Z1501,Z6442,Z1501,Z1501⟩,⟨Z2683,(R Z7786 u64 64),Z2683,Z2683⟩,Z3726⟩,⟨⟨(R u91 Z958 91),(R (R Z4889 u14 14) u78 78),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1803,Z6678,Z1803,Z1803⟩,(R u57 Z2916 57),(R (R Z3980 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4024 u14 14) u78 78) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1012 68),(R (R Z4979 u96 96) u102 102),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1851 68),Z6846,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u57 Z3002 57)⟩,⟨⟨(R u65 Z213 65),Z4270,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1179,(R Z5801 u112 112),Z1179,Z1179⟩,⟨(R u106 Z2177 106),Z7176,(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R (R (R (R Z3316 u96 96) u112 112) u120 120) u126 126)⟩,⟨⟨(R Z487 u78 78),(R Z4686 u126 126),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u91 Z1376 91),Z6178,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u16 Z2461 16),Z7637,(R u16 Z2461 16),(R u16 Z2461 16)⟩,Z3546⟩,⟨⟨Z751,(R (R Z4820 u14 14) u78 78),Z751,Z751⟩,⟨Z1561,Z6510,Z1561,Z1561⟩,(R u117 Z2741 117),Z3794⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4047 u14 14) u78 78),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1088,Z5042,Z1088,Z1088⟩,⟨Z1931,Z6920,Z1931,Z1931⟩,Z3072⟩,⟨⟨Z303,(R Z4426 u96 96),Z303,Z303⟩,⟨Z1207,Z5966,Z1207,Z1207⟩,⟨Z2233,(R Z7256 u64 64),Z2233,Z2233⟩,Z3375⟩,⟨⟨(R u16 (R u4 Z557 4) 16),(R (R Z4745 u14 14) u78 78),(R u16 (R u4 Z557 4) 16),(R u16 (R u4 Z557 4) 16)⟩,⟨Z1407,Z6262,Z1407,Z1407⟩,⟨Z2582,Z7675,Z2582,Z2582⟩,Z3615⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4838 u14 14) u78 78) u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1599,Z6562,Z1599,Z1599⟩,(R u53 Z2761 53),Z3854⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4110,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1117,(R Z5252 u102 102),Z1117,Z1117⟩,⟨Z2000,Z6989,Z2000,Z2000⟩,(R Z3102 u122 122)⟩,⟨⟨(R u16 (R u4 Z345 4) 16),(R Z4494 u102 102),(R u16 (R u4 Z345 4) 16),(R u16 (R u4 Z345 4) 16)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z6034,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u106 Z2271 106),(R Z7361 u64 64),(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3422⟩,⟨⟨(R (R Z623 u14 14) u45 45),(R (R (R Z4766 u14 14) u78 78) u126 126),(R (R Z623 u14 14) u45 45),(R (R Z623 u14 14) u45 45)⟩,⟨Z1471,Z6379,Z1471,Z1471⟩,⟨Z2661,(R Z7740 u64 64),Z2661,Z2661⟩,Z3675⟩,⟨⟨Z908,(R (R Z4870 u14 14) u78 78),Z908,Z908⟩,⟨Z1712,Z6630,Z1712,Z1712⟩,(R u117 Z2843 117),Z3880⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4190,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1137,(R Z5571 u112 112),Z1137,Z1137⟩,⟨Z2033,Z7089,Z2033,Z2033⟩,Z3237⟩,⟨⟨(R u1 Z398 1),(R Z4606 u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1325,Z6106,Z1325,Z1325⟩,⟨Z2418,(R Z7530 u64 64),Z2418,Z2418⟩,Z3491⟩,⟨⟨(R u16 Z714 16),(R (R (R Z4786 u14 14) u78 78) u96 96),(R u16 Z714 16),(R u16 Z714 16)⟩,⟨Z1507,Z6454,Z1507,Z1507⟩,⟨(R Z2714 u120 120),Z7805,(R Z2714 u120 120),(R Z2714 u120 120)⟩,Z3732⟩,⟨⟨(R u4 Z973 4),(R (R Z4893 u14 14) u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1814,(R Z6710 u64 64),Z1814,Z1814⟩,(R u57 Z2926 57),(R (R Z3988 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4032 u14 14) u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u53 Z1027 53),(R Z4991 u102 102),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1860 68),(R Z6877 u64 64),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u121 Z3026 121)⟩,⟨⟨(R Z249 u14 14),Z4294,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1184,(R (R Z5839 u112 112) u120 120),Z1184,Z1184⟩,⟨Z2194,Z7185,Z2194,Z2194⟩,Z3331⟩,⟨⟨(R Z517 u27 27),(R (R Z4714 u120 120) u126 126),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u91 Z1381 91),Z6202,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7646,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3581⟩,⟨⟨(R Z755 u80 80),(R (R (R Z4824 u14 14) u78 78) u126 126),(R Z755 u80 80),(R Z755 u80 80)⟩,⟨Z1568,(R Z6530 u64 64),Z1568,Z1568⟩,(R u117 Z2747 117),Z3803⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4066,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1097,(R (R Z5174 u112 112) u120 120),Z1097,Z1097⟩,⟨(R Z1948 u46 46),(R Z6931 u64 64),(R Z1948 u46 46),(R Z1948 u46 46)⟩,Z3084⟩,⟨⟨Z322,(R (R Z4444 u96 96) u112 112),Z322,Z322⟩,⟨(R (R Z1230 u96 96) u120 120),Z5986,(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R Z2239 u105 105),(R Z7271 u64 64),(R Z2239 u105 105),(R Z2239 u105 105)⟩,Z3382⟩,⟨⟨(R u16 (R u4 Z564 4) 16),(R (R (R Z4749 u14 14) u78 78) u126 126),(R u16 (R u4 Z564 4) 16),(R u16 (R u4 Z564 4) 16)⟩,⟨(R Z1418 u27 27),Z6286,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R Z2608 u122 122),(R Z7686 u64 64),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3633⟩,⟨⟨(R u65 Z843 65),(R (R (R (R Z4845 u14 14) u78 78) u102 102) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1611,Z6570,Z1611,Z1611⟩,(R (R (R Z2805 u102 102) u120 120) u126 126),Z3861⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4122,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1123,(R (R Z5294 u112 112) u120 120),Z1123,Z1123⟩,⟨Z2010,Z7003,Z2010,Z2010⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u16 (R u4 Z352 4) 16),(R Z4510 u102 102),(R u16 (R u4 Z352 4) 16),(R u16 (R u4 Z352 4) 16)⟩,⟨Z1288,Z6054,Z1288,Z1288⟩,⟨(R Z2293 u112 112),(R Z7387 u64 64),(R Z2293 u112 112),(R Z2293 u112 112)⟩,Z3428⟩,⟨⟨(R u109 Z640 109),(R (R (R Z4771 u14 14) u78 78) u96 96),(R u109 Z640 109),(R u109 Z640 109)⟩,⟨Z1479,Z6402,Z1479,Z1479⟩,⟨Z2667,Z7754,Z2667,Z2667⟩,Z3683⟩,⟨⟨Z915,(R (R (R Z4874 u14 14) u78 78) u126 126),Z915,Z915⟩,⟨Z1765,(R Z6650 u64 64),Z1765,Z1765⟩,(R u117 Z2847 117),Z3884⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4210,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1153,(R (R Z5618 u96 96) u112 112),Z1153,Z1153⟩,⟨Z2046,(R Z7117 u64 64),Z2046,Z2046⟩,Z3246⟩,⟨⟨(R u65 Z424 65),(R Z4650 u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1336 u122 122),Z6126,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R Z2423 u45 45),Z7554,(R Z2423 u45 45),(R Z2423 u45 45)⟩,Z3500⟩,⟨⟨Z721,(R (R (R Z4792 u14 14) u78 78) u112 112),Z721,Z721⟩,⟨Z1515,Z6470,Z1515,Z1515⟩,⟨(R Z2718 u120 120),(R Z7817 u64 64),(R Z2718 u120 120),(R Z2718 u120 120)⟩,Z3759⟩,⟨⟨(R u4 Z982 4),(R (R Z4897 u14 14) u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1818,Z6732,Z1818,Z1818⟩,(R u121 Z2938 121),(R (R (R Z3998 u14 14) u78 78) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27630 ok27630)
