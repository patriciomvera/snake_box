import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s30279 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3187075) (lf 90117) (lf 90117)) (node (lf 1297089471455625232) (lf 11543740460) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 98530627489893313900199942) (lf 140754333843470) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 974899) (lf 8191093043734633545754) (lf 974899) (lf 974899))) (node (node (lf 1646727) (lf 12080701492) (lf 1646727) (lf 1646727)) (node (lf 11611234443) (lf 1116991671688069172) (lf 11611234443) (lf 11611234443)) (node (lf 8781650092566125265038) (lf 1022421580024102948) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9445854497302812229816) (lf 8191183122324250886182) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 11879456911) (lf 16644087928) (lf 11879456911) (lf 11879456911)) (node (lf 1369121227842846736) (lf 102262903586874) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 69825498701911) (lf 140750239850558) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326229) (lf 8191291221909447508030) (lf 3326229) (lf 3326229))) (node (node (lf 50031738707979) (lf 9060712544) (lf 50031738707979) (lf 50031738707979)) (node (lf 136351858458792) (lf 113256140816462) (lf 136351858458792) (lf 136351858458792)) (node (lf 909387) (lf 1153018271159943182) (lf 909387) (lf 909387)) (lf 3260743))) (node (node (node (lf 1335429) (lf 1105925) (lf 1335429) (lf 1335429)) (node (lf 88255274414891845003001860) (lf 11677384750) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5436416069) (lf 1022401787874983958) (lf 5436416069) (lf 5436416069)) (node (lf 2056371) (lf 7969786161343779700768) (lf 2056371) (lf 2056371))) (node (node (lf 9597722763) (lf 1105974) (lf 9597722763) (lf 9597722763)) (node (lf 90673421238059478307602444) (lf 9371972909123995729972) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 6107619411) (lf 1022425978204897318) (lf 6107619411) (lf 6107619411)) (node (lf 2089087) (lf 140748629278758) (lf 2089087) (lf 2089087))) (node (node (lf 10403094675) (lf 125351037075463) (lf 10403094675) (lf 10403094675)) (node (lf 12148170899) (lf 1015884) (lf 12148170899) (lf 12148170899)) (node (lf 1585320401457250336) (lf 124808529248336) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3178789) (lf 1153043564356943952) (lf 3178789) (lf 3178789))) (node (node (lf 12684845205) (lf 1144050653854679160) (lf 12684845205) (lf 12684845205)) (node (lf 9224218816401005428890) (lf 139646433230934) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1663147) (lf 8191075026037589147668) (lf 1663147) (lf 1663147)) (lf 3490135))) (node (node (node (lf 303109) (lf 126454441484390) (lf 303109) (lf 303109)) (node (lf 88859811120682653817520134) (lf 1116988373153185838) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13893198019) (lf 1022405086678351898) (lf 13893198019) (lf 13893198019)) (node (lf 16443547829) (lf 891800694129475616) (lf 16443547829) (lf 16443547829))) (node (node (lf 11610988683) (lf 102263507484730) (lf 11610988683) (lf 11610988683)) (node (lf 8707709976289488486540) (lf 126450682921014) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16443285653) (lf 140749300326448) (lf 16443285653) (lf 16443285653)) (node (lf 17249067257) (lf 140749300367408) (lf 17249067257) (lf 17249067257))) (node (node (lf 1482901) (lf 1035941172919189582) (lf 1482901) (lf 1482901)) (node (lf 103916265447573) (lf 17046683734) (lf 103916265447573) (lf 103916265447573)) (node (lf 1099004218327990436) (lf 7674566187574735667212) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3211569)) (node (node (lf 88521357615255) (lf 1294460) (lf 88521357615255) (lf 88521357615255)) (node (lf 69823216705583) (lf 1022399588180606988) (lf 69823216705583) (lf 69823216705583)) (node (lf 8523735119) (lf 1153030366190682132) (lf 8523735119) (lf 8523735119)) (lf 3514795))) (node (node (node (lf 139271) (lf 95666571755566) (lf 139271) (lf 139271)) (node (lf 3825606697) (lf 98961818304564) (lf 3825606697) (lf 3825606697)) (node (lf 100949364644900102929465414) (lf 1022413883174158368) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139654621749478) (lf 828752498369429540) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 7600770206283894702214) (lf 13825531982) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 97318524477583) (lf 1117019159478976566) (lf 97318524477583) (lf 97318524477583)) (node (lf 12691792317210438467608) (lf 1022431477239513148) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3326217) (lf 1153025970828460092) (lf 3326217) (lf 3326217))) (node (node (lf 3825410069) (lf 9060483162) (lf 3825410069) (lf 3825410069)) (node (lf 93696104730989123407855654) (lf 136354877866086) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 57731273498665) (lf 1153030365653811212) (lf 57731273498665) (lf 57731273498665)) (lf 3391803)) (node (node (lf 105014031999119) (lf 7600869300864496861228) (lf 105014031999119) (lf 105014031999119)) (node (lf 13624729795) (lf 140754333827084) (lf 13624729795) (lf 13624729795)) (node (lf 17248919761) (lf 1153022669743390742) (lf 17248919761) (lf 17248919761)) (lf 3441003)))) (node (node (node (node (lf 155655) (lf 3416479) (lf 155655) (lf 155655)) (node (lf 1335331) (lf 1116987273641558060) (lf 1335331) (lf 1335331)) (node (lf 127007486189767) (lf 1022408384810631188) (lf 127007486189767) (lf 127007486189767)) (node (lf 111830139851395718072385586) (lf 8191183115727181119514) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1646725) (lf 1026919680013271092) (lf 1646725) (lf 1646725)) (node (lf 12550758539) (lf 98962489655348) (lf 12550758539) (lf 12550758539)) (node (lf 53331750412365) (lf 1022435873675477028) (lf 53331750412365) (lf 53331750412365)) (node (lf 2056315) (lf 1153024869840420902) (lf 2056315) (lf 2056315))) (node (node (lf 14026940557) (lf 1015815) (lf 14026940557) (lf 14026940557)) (node (lf 11879702697) (lf 102262903668794) (lf 11879702697) (lf 11879702697)) (node (lf 69825364451407) (lf 1022439174357893188) (lf 69825364451407) (lf 69825364451407)) (node (lf 3277079) (lf 1153043563148984382) (lf 3277079) (lf 3277079))) (node (node (lf 1270064576834265098) (lf 1035953267681312868) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 1116994424494424216) (lf 1026933971449757774) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1958125) (lf 1153030365788028942) (lf 1958125) (lf 1958125)) (lf 3457357))) (node (node (node (lf 1335431) (lf 10603642887) (lf 1335431) (lf 1335431)) (node (lf 125906229469349) (lf 102266258800686) (lf 125906229469349) (lf 125906229469349)) (node (lf 7047094345) (lf 1022413882503069718) (lf 7047094345) (lf 7047094345)) (node (lf 9224480056518695862450) (lf 7969822190140798730272) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10403045515) (lf 9060401206) (lf 10403045515) (lf 10403045515)) (node (lf 103915460059301) (lf 622646) (lf 103915460059301) (lf 103915460059301)) (node (lf 14564352197) (lf 124805710676006) (lf 14564352197) (lf 14564352197)) (node (lf 14093884496544365527102) (lf 8191201142220318539824) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12013756563) (lf 136348502523980) (lf 12013756563) (lf 12013756563)) (node (lf 1482805) (lf 13825212494) (lf 1482805) (lf 1482805)) (node (lf 1892579) (lf 124809066119256) (lf 1892579) (lf 1892579)) (node (lf 3309861) (lf 140751984722008) (lf 3309861) (lf 3309861))) (node (node (lf 1548443) (lf 12080889908) (lf 1548443) (lf 1548443)) (node (lf 68723570860085) (lf 8322285658) (lf 68723570860085) (lf 68723570860085)) (node (lf 7315693645) (lf 1153012774004375572) (lf 7315693645) (lf 7315693645)) (lf 3277145))) (node (node (node (lf 1351813) (lf 11543814188) (lf 1351813) (lf 1351813)) (node (lf 8486285992611741450374) (lf 95663954772014) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 42336231399437) (lf 1022418280818081818) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121147495) (lf 8191327234213792120864) (lf 8121147495) (lf 8121147495))) (node (node (lf 43433863553039) (lf 102263507599418) (lf 43433863553039) (lf 43433863553039)) (node (lf 34637904994343) (lf 6443155510) (lf 34637904994343) (lf 34637904994343)) (node (lf 52232775720983) (lf 1022421581366280248) (lf 52232775720983) (lf 52232775720983)) (node (lf 3260675) (lf 1153025970560024632) (lf 3260675) (lf 3260675))) (node (node (lf 84023517546404981246148614) (lf 1144027564110495822) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 6936804533563976614036) (lf 16643981402) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 108203214782563847118798918) (lf 1153011673955860492) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3326257)) (node (node (lf 88521357582479) (lf 139648580960342) (lf 88521357582479) (lf 88521357582479)) (node (lf 140200551866543) (lf 1022408384273760268) (lf 140200551866543) (lf 140200551866543)) (node (lf 2089199) (lf 1153040261795479572) (lf 2089199) (lf 2089199)) (lf 3359079))) (node (node (node (lf 335877) (lf 11677319175) (lf 335877) (lf 335877)) (node (lf 11879653543) (lf 12080218164) (lf 11879653543) (lf 11879653543)) (node (lf 122609573945543) (lf 1130507970812559392) (lf 122609573945543) (lf 122609573945543)) (node (lf 13872496543863466164280) (lf 1153025969217847332) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1140973581) (lf 1106006) (lf 1140973581) (lf 1140973581)) (node (lf 96218744414351) (lf 12482986042) (lf 96218744414351) (lf 96218744414351)) (node (lf 16711884953) (lf 138001326604348) (lf 16711884953) (lf 16711884953)) (node (lf 3293453) (lf 8191246184813662093372) (lf 3293453) (lf 3293453))) (node (node (lf 5973155865) (lf 136348368306266) (lf 5973155865) (lf 5973155865)) (node (lf 31339772813353) (lf 139654620758136) (lf 31339772813353) (lf 31339772813353)) (node (lf 66527500738601) (lf 8191020979543525720078) (lf 66527500738601) (lf 66527500738601)) (lf 3522875)) (node (node (lf 7010483411371519295630) (lf 94563100704812) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1613893) (lf 1022405085873045518) (lf 1613893) (lf 1613893)) (node (lf 140753462198480) (lf 8191201127926667378710) (lf 140753462198480) (lf 140753462198480)) (lf 3482023)))) (node (node (node (node (lf 286731) (lf 3539325) (lf 286731) (lf 286731)) (node (lf 12013838499) (lf 1144008871808516140) (lf 12013838499) (lf 12013838499)) (node (lf 1035937878814244998) (lf 1022421578950361108) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2007251) (lf 1153025968546758682) (lf 2007251) (lf 2007251))) (node (node (lf 1384601) (lf 1116991671687872519) (lf 1384601) (lf 1384601)) (node (lf 33538393350181) (lf 98962489688116) (lf 33538393350181) (lf 33538393350181)) (node (lf 53331750395921) (lf 140754334023716) (lf 53331750395921) (lf 53331750395921)) (node (lf 1007675) (lf 8191237165519779430438) (lf 1007675) (lf 1007675))) (node (node (lf 1204243) (lf 17046683655) (lf 1204243) (lf 1204243)) (node (lf 797232803100295312) (lf 1144016568390221882) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14966964382) (lf 1022431477910601798) (lf 14966964382) (lf 14966964382)) (node (lf 3195163) (lf 8191291226307494019142) (lf 3195163) (lf 3195163))) (node (node (lf 12550627475) (lf 125353386279012) (lf 12550627475) (lf 12550627475)) (node (lf 94905178124558541550665754) (lf 8486529207877977800782) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1941675) (lf 1153043559927758862) (lf 1941675) (lf 1941675)) (lf 3457359))) (node (node (node (lf 1597579) (lf 1294471) (lf 1597579) (lf 1597579)) (node (lf 8412526037914533249156) (lf 11677646894) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14564270279) (lf 1022424877619511318) (lf 14564270279) (lf 14564270279)) (node (lf 8121131061) (lf 7674701306558673305632) (lf 8121131061) (lf 8121131061))) (node (node (lf 13624369291) (lf 9060483126) (lf 13624369291) (lf 13624369291)) (node (lf 103915728511117) (lf 786486) (lf 103915728511117) (lf 103915728511117)) (node (lf 1777861) (lf 1022420481317765168) (lf 1777861) (lf 1777861)) (node (lf 141304358953151) (lf 1153029268558086192) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1243006692703223812) (lf 139647037456460) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 33538661720085) (lf 13825441870) (lf 33538661720085) (lf 33538661720085)) (node (lf 59930430971973) (lf 17181728872) (lf 59930430971973) (lf 59930430971973)) (lf 3260711)) (node (node (lf 12684894349) (lf 12483543098) (lf 12684894349) (lf 12684894349)) (node (lf 103916399665325) (lf 125352647884890) (lf 103916399665325) (lf 103916399665325)) (node (lf 7315497005) (lf 1153022669609173012) (lf 7315497005) (lf 7315497005)) (lf 3440987))) (node (node (node (lf 188423) (lf 94566926172204) (lf 188423) (lf 188423)) (node (lf 1384489) (lf 1116988373153300526) (lf 1384489) (lf 1384489)) (node (lf 12249124497688531386380) (lf 1022425977399590938) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8523800663) (lf 6789149506826970382372) (lf 8523800663) (lf 8523800663))) (node (node (lf 9961593105863866925062) (lf 1026922978548154426) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 34637770711055) (lf 139646433148982) (lf 34637770711055) (lf 34637770711055)) (node (lf 103367511432038939215151174) (lf 1022435875017654328) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3514795) (lf 8191291218610912624696) (lf 3514795) (lf 3514795))) (node (node (lf 86871620378758) (lf 9060483158) (lf 86871620378758) (lf 86871620378758)) (node (lf 9002857884217955877012) (lf 15435874400) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135805189808295) (lf 1153018271025725452) (lf 135805189808295) (lf 135805189808295)) (lf 3473719)) (node (node (lf 122606352326799) (lf 139648580960346) (lf 122606352326799) (lf 122606352326799)) (node (lf 139650796044462) (lf 1022421578413490188) (lf 139650796044462) (lf 139650796044462)) (node (lf 16040911055) (lf 8191093041535610290198) (lf 16040911055) (lf 16040911055)) (lf 3539303))) (node (node (node (lf 335897) (lf 95666572050478) (lf 335897) (lf 335897)) (node (lf 12416589993) (lf 12080382004) (lf 12416589993) (lf 12416589993)) (node (lf 113813078204559) (lf 1022435873407041568) (lf 113813078204559) (lf 113813078204559)) (node (lf 141303956299961) (lf 140748495061028) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 2214731789) (lf 786439) (lf 2214731789) (lf 2214731789)) (node (lf 8781505959783715651750) (lf 136351925076026) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12765696389844703002698) (lf 1022431477373730878) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3244303) (lf 1153040264479834172) (lf 3244303) (lf 3244303))) (node (node (lf 14563877015) (lf 139647037456474) (lf 14563877015) (lf 14563877015)) (node (lf 66524279119913) (lf 8322203724) (lf 66524279119913) (lf 66524279119913)) (node (lf 13282196222757233557544) (lf 1153003977508569102) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3547567)) (node (node (lf 8191210140627843072142) (lf 11543347244) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 11953940561512800755716) (lf 1022420479036063758) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 140753461969072) (lf 8191246163922941165590) (lf 140753461969072) (lf 140753461969072)) (lf 3473779)))) (node (node (node (node (lf 548899) (lf 3441023) (lf 548899) (lf 548899)) (node (lf 1351717) (lf 1144008871808598060) (lf 1351717) (lf 1351717)) (node (lf 4899528773) (lf 1022435872601735188) (lf 4899528773) (lf 4899528773)) (node (lf 2023635) (lf 7231862355198526914592) (lf 2023635) (lf 2023635))) (node (node (lf 1138699) (lf 102263507337270) (lf 1138699) (lf 1138699)) (node (lf 59927477723173) (lf 1026919677798645812) (lf 59927477723173) (lf 59927477723173)) (node (lf 14027448521) (lf 1130506871703568422) (lf 14027448521) (lf 14027448521)) (node (lf 14020088513050675347516) (lf 1153035864956862502) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 5570207763) (lf 8926183500) (lf 5570207763) (lf 5570207763)) (node (lf 3557187603) (lf 786508) (lf 3557187603) (lf 3557187603)) (node (lf 53332689952801) (lf 140752723689542) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211553) (lf 1153043563685855302) (lf 3211553) (lf 3211553))) (node (node (lf 10805797013) (lf 126452897906790) (lf 10805797013) (lf 10805797013)) (node (lf 105015911211163) (lf 136347495645270) (lf 105015911211163) (lf 105015911211163)) (node (lf 1958059) (lf 1153003977911222292) (lf 1958059) (lf 1958059)) (lf 3342673))) (node (node (node (lf 7158066364012550996100) (lf 10604290138) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 30239724199971) (lf 126455514972206) (lf 30239724199971) (lf 30239724199971)) (node (lf 1663051) (lf 1022439171270885398) (lf 1663051) (lf 1663051)) (node (lf 16712114405) (lf 7305793446681575456800) (lf 16712114405) (lf 16712114405))) (node (node (lf 9887652990688889487364) (lf 9060712502) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 130304812884133) (lf 1015862) (lf 130304812884133) (lf 130304812884133)) (node (lf 14564237461) (lf 1022435874480783408) (lf 14564237461) (lf 14564237461)) (node (lf 9445881521099734106302) (lf 1153035865627951152) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 12147925139) (lf 113258758094926) (lf 12147925139) (lf 12147925139)) (node (lf 101716973740197) (lf 15301640278) (lf 101716973740197) (lf 101716973740197)) (node (lf 130307497435301) (lf 1152999579327774732) (lf 130307497435301) (lf 130307497435301)) (lf 3440943)) (node (node (lf 1220749) (lf 1294432) (lf 1220749) (lf 1220749)) (node (lf 103916332548268) (lf 124805308178464) (lf 103916332548268) (lf 103916332548268)) (node (lf 1957999) (lf 1153025968144105492) (lf 1957999) (lf 1957999)) (lf 3318163))) (node (node (node (lf 1237127) (lf 1116987273641295879) (lf 1237127) (lf 1237127)) (node (lf 7046766631) (lf 1144009971320225838) (lf 7046766631) (lf 7046766631)) (node (lf 44535523106831) (lf 124804905369626) (lf 44535523106831) (lf 44535523106831)) (node (lf 7986667575) (lf 6789194542823244169252) (lf 7986667575) (lf 7986667575))) (node (node (lf 96217938911371) (lf 622599) (lf 96217938911371) (lf 96217938911371)) (node (lf 97318524510375) (lf 8322236470) (lf 97318524510375) (lf 97318524510375)) (node (lf 1777753) (lf 1022421581634715708) (lf 1777753) (lf 1777753)) (node (lf 3211529) (lf 1153043562746331192) (lf 3211529) (lf 3211529))) (node (node (lf 2214797335) (lf 136348502523990) (lf 2214797335) (lf 2214797335)) (node (lf 34638441930775) (lf 126459138850916) (lf 34638441930775) (lf 34638441930775)) (node (lf 1108012517094375590) (lf 8191201122429109239820) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3227961)) (node (node (lf 122606218076311) (lf 95669054717996) (lf 122606218076311) (lf 122606218076311)) (node (lf 4765294659) (lf 1022435872064864268) (lf 4765294659) (lf 4765294659)) (node (lf 16040714415) (lf 1153012774138593302) (lf 16040714415) (lf 16040714415)) (lf 3309929))) (node (node (node (lf 1106053) (lf 1144009971924451374) (lf 1106053) (lf 1106053)) (node (lf 3959808043) (lf 12080611380) (lf 3959808043) (lf 3959808043)) (node (lf 8781650092566125297862) (lf 1022408385884373028) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 136905641107641) (lf 1153018272770555942) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 5436088337) (lf 15435874309) (lf 5436088337) (lf 5436088337)) (node (lf 8781505959233624260750) (lf 927843783860142138) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53332690034775) (lf 1022439173955239998) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195157) (lf 1153029269497610302) (lf 3195157) (lf 3195157))) (node (node (lf 12416458905) (lf 126450683084805) (lf 12416458905) (lf 12416458905)) (node (lf 11511308765289616048152) (lf 125351037239372) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 893003) (lf 1153009475066789902) (lf 893003) (lf 893003)) (lf 3342661)) (node (node (lf 1297089471455625232) (lf 11543511084) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1630279) (lf 1022431474152505358) (lf 1630279) (lf 1630279)) (node (lf 958547) (lf 8191327228716233981974) (lf 958547) (lf 958547)) (lf 3408249))))) (node (node (node (node (node (lf 155653) (lf 3219847) (lf 155653) (lf 155653)) (node (lf 10805829785) (lf 139649520484396) (lf 10805829785) (lf 10805829785)) (node (lf 98531217785703672605851654) (lf 1022401787740766228) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 811091) (lf 8191102050933888303130) (lf 811091) (lf 811091))) (node (node (lf 1187973) (lf 98964972601396) (lf 1187973) (lf 1187973)) (node (lf 11745452195) (lf 8486430114392524308532) (lf 11745452195) (lf 11745452195)) (node (lf 8781650092016033906830) (lf 1022424878559035428) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1121531563521802424) (lf 828753597881057318) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14026940559) (lf 16643981319) (lf 14026940559) (lf 14026940559)) (node (lf 1369121227708629008) (lf 102261024571450) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 69825498701903) (lf 1022425980218163268) (lf 69825498701903) (lf 69825498701903)) (node (lf 3162391) (lf 1153035866567475262) (lf 3162391) (lf 3162391))) (node (node (lf 1270046982567772170) (lf 139646433230853) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 136351858458776) (lf 1026933971449725006) (lf 136351858458776) (lf 136351858458776)) (node (lf 909355) (lf 1153022669206519822) (lf 909355) (lf 909355)) (lf 3293511))) (node (node (node (lf 1597573) (lf 125353386082309) (lf 1597573) (lf 1597573)) (node (lf 99517413499043) (lf 95663551856686) (lf 99517413499043) (lf 99517413499043)) (node (lf 5973286981) (lf 1022405086409916438) (lf 5973286981) (lf 5973286981)) (node (lf 1859795) (lf 8191147090228696973344) (lf 1859795) (lf 1859795))) (node (node (lf 10403029131) (lf 8926101558) (lf 10403029131) (lf 10403029131)) (node (lf 97318390292645) (lf 12482723894) (lf 97318390292645) (lf 97318390292645)) (node (lf 1728707) (lf 1022431475763118118) (lf 1728707) (lf 1728707)) (node (lf 14093884496544902529118) (lf 828759095439196208) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10403111059) (lf 125353386082380) (lf 10403111059) (lf 10403111059)) (node (lf 12550824099) (lf 17046683724) (lf 12550824099) (lf 12550824099)) (node (lf 827491) (lf 140752723771472) (lf 827491) (lf 827491)) (node (lf 3195173) (lf 140751447851088) (lf 3195173) (lf 3195173))) (node (node (lf 1269909) (lf 139647037456508) (lf 1269909) (lf 1269909)) (node (lf 9224227823600260169882) (lf 1035953265466703958) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224444023323630321834) (lf 6789140490831622602772) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3178841))) (node (node (node (lf 565253) (lf 136350046150776) (lf 565253) (lf 565253)) (node (lf 88859811120685952419553286) (lf 8486430111093989425198) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 13893197963) (lf 1022407285701640218) (lf 13893197963) (lf 13893197963)) (node (lf 2007221) (lf 1153030366995988512) (lf 2007221) (lf 2007221))) (node (node (lf 11611021453) (lf 927843786880041018) (lf 11611021453) (lf 11611021453)) (node (lf 8707709974640019669132) (lf 136347495530550) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1098997070428668052) (lf 140749300523056) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 17249059064) (lf 7010609525898806263864) (lf 17249059064) (lf 17249059064))) (node (node (lf 1237015) (lf 1035941173053407310) (lf 1237015) (lf 1237015)) (node (lf 101716973625493) (lf 786522) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003074083391570215076) (lf 8191075021639542636556) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3244337)) (node (node (lf 88521357615247) (lf 17046945918) (lf 88521357615247) (lf 88521357615247)) (node (lf 69823216672815) (lf 1022401787203895308) (lf 69823216672815) (lf 69823216672815)) (node (lf 8523735087) (lf 8191291198819703324692) (lf 8523735087) (lf 8523735087)) (lf 3391845))) (node (node (node (lf 204807) (lf 837765197128482862) (lf 204807) (lf 204807)) (node (lf 7046832169) (lf 1035926877187260468) (lf 7046832169) (lf 7046832169)) (node (lf 100949364644899552838074382) (lf 1022418281220735008) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2039929) (lf 8191201135623248773156) (lf 2039929) (lf 2039929))) (node (node (lf 7600842263877932630150) (lf 704517) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 105015240155279) (lf 12482871354) (lf 105015240155279) (lf 105015240155279)) (node (lf 12691900403601495359512) (lf 1022435875286089788) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3195149) (lf 8191237177614407335996) (lf 3195149) (lf 3195149))) (node (node (lf 5972893717) (lf 125353251864666) (lf 5972893717) (lf 5972893717)) (node (lf 93696104703966975552176150) (lf 15436054630) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 66527500755017) (lf 1153035863212032012) (lf 66527500755017) (lf 66527500755017)) (lf 3440955)) (node (node (lf 122606218043535) (lf 8412526040109193527340) (lf 122606218043535) (lf 122606218043535)) (node (lf 14161600707) (lf 1022398488803180558) (lf 14161600707) (lf 14161600707)) (node (lf 17248919729) (lf 7010609507207108591638) (lf 17248919729) (lf 17248919729)) (lf 3457387)))) (node (node (node (node (lf 286727) (lf 3441021) (lf 286727) (lf 286727)) (node (lf 2617548835) (lf 1144008871808434220) (lf 2617548835) (lf 2617548835)) (node (lf 127007486173379) (lf 1022413882368851988) (lf 127007486173379) (lf 127007486173379)) (node (lf 2023669) (lf 1153022670011826202) (lf 2023669) (lf 2023669))) (node (node (lf 1253521) (lf 1026919677798285319) (lf 1253521) (lf 1253521)) (node (lf 6862972516324592599178) (lf 1026919677798563892) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 53331750412361) (lf 1022439172210409508) (lf 53331750412361) (lf 53331750412361)) (node (lf 1024123) (lf 7231979452087373643814) (lf 1024123) (lf 1024123))) (node (node (lf 11879587985) (lf 1106044) (lf 11879587985) (lf 11879587985)) (node (lf 11879702673) (lf 1144016568389992506) (lf 11879702673) (lf 11879702673)) (node (lf 69825364418639) (lf 124807723941956) (lf 69825364418639) (lf 69825364418639)) (node (lf 3293463) (lf 140750239891518) (lf 3293463) (lf 3293463))) (node (node (lf 10671579283) (lf 1117018060839911524) (lf 10671579283) (lf 10671579283)) (node (lf 1531963) (lf 113258019897422) (lf 1531963) (lf 1531963)) (node (lf 1941731) (lf 1153035863346249742) (lf 1941731) (lf 1941731)) (lf 3490125))) (node (node (node (lf 1597575) (lf 1294341) (lf 1597575) (lf 1597575)) (node (lf 125906229502117) (lf 837765194242801710) (lf 125906229502117) (lf 125906229502117)) (node (lf 7047159881) (lf 1022418280549646358) (lf 7047159881) (lf 7047159881)) (node (lf 2007157) (lf 8191183119025716002848) (lf 2007157) (lf 2007157))) (node (node (lf 11476787339) (lf 8926216246) (lf 11476787339) (lf 11476787339)) (node (lf 103915460059277) (lf 13825065014) (lf 103915460059277) (lf 103915460059277)) (node (lf 1728709) (lf 140752723427366) (lf 1728709) (lf 1728709)) (node (lf 115457101795695841518534718) (lf 1153024870511509552) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 14161240211) (lf 8322121733) (lf 14161240211) (lf 14161240211)) (node (lf 33538930286629) (lf 125358150811726) (lf 33538930286629) (lf 33538930286629)) (node (lf 1859779) (lf 140752723837016) (lf 1859779) (lf 1859779)) (node (lf 3162407) (lf 140752387375198) (lf 3162407) (lf 3162407))) (node (node (lf 10805747853) (lf 927840489888661556) (lf 10805747853) (lf 10805747853)) (node (lf 68723570860077) (lf 139646433230938) (lf 68723570860077) (lf 68723570860077)) (node (lf 7315693613) (lf 8191147083631627206676) (lf 7315693613) (lf 7315693613)) (lf 3342681))) (node (node (node (lf 1613957) (lf 11543085063) (lf 1613957) (lf 1613957)) (node (lf 1035920284480454790) (lf 1116988373153267758) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 44535388872717) (lf 1022420479841370138) (lf 44535388872717) (lf 44535388872717)) (node (lf 8121147479) (lf 1153040262600785952) (lf 8121147479) (lf 8121147479))) (node (node (lf 9961448974183116652550) (lf 102263641817146) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 26941189316623) (lf 126450683002934) (lf 26941189316623) (lf 26941189316623)) (node (lf 48934106488855) (lf 1022424879901212728) (lf 48934106488855) (lf 48934106488855)) (node (lf 3326211) (lf 8191246182614638837816) (lf 3326211) (lf 3326211))) (node (node (lf 10256777044238889312262) (lf 8926216278) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 9002857885867424759972) (lf 1015898) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 108203214782563847118798886) (lf 7010510422517748121612) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3424565)) (node (node (lf 105014166282391) (lf 10603987034) (lf 105014166282391) (lf 105014166282391)) (node (lf 140200551866527) (lf 1022413881831981068) (lf 140200551866527) (lf 140200551866527)) (node (lf 1958095) (lf 1153043560330412052) (lf 1958095) (lf 1958095)) (lf 3408231))) (node (node (node (lf 204817) (lf 11678048302) (lf 204817) (lf 204817)) (node (lf 12416524455) (lf 113261777895476) (lf 12416524455) (lf 12416524455)) (node (lf 114912858267791) (lf 1022424878290599968) (lf 114912858267791) (lf 114912858267791)) (node (lf 13872496543863466033208) (lf 1153030367264423972) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 2214731791) (lf 1089626) (lf 2214731791) (lf 2214731791)) (node (lf 105015105872015) (lf 12483035194) (lf 105015105872015) (lf 105015105872015)) (node (lf 136354006106264) (lf 140752723607612) (lf 136354006106264) (lf 136354006106264)) (node (lf 3326221) (lf 1153030368875036732) (lf 3326221) (lf 3326221))) (node (node (lf 10268893333) (lf 136348502523994) (lf 10268893333) (lf 10268893333)) (node (lf 31339772813337) (lf 17046683772) (lf 31339772813337) (lf 31339772813337)) (node (lf 13282128667113555558440) (lf 1153002877996924942) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3309885)) (node (node (lf 8191075032088930599054) (lf 102266124582956) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 11953832472922519257092) (lf 1130491476929937422) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 140753462198448) (lf 1153024868766679062) (lf 140753462198448) (lf 140753462198448)) (lf 3359091)))) (node (node (node (node (lf 548875) (lf 3359103) (lf 548875) (lf 548875)) (node (lf 11476983971) (lf 94564443177004) (lf 11476983971) (lf 11476983971)) (node (lf 1035941177416278150) (lf 1022424877485293588) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 2007219) (lf 8191246166121964421146) (lf 2007219) (lf 2007219))) (node (node (lf 1646745) (lf 1144013269854748677) (lf 1646745) (lf 1646745)) (node (lf 26941055082509) (lf 1116991671688183860) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396576851988690042896) (lf 1022413883576811558) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2089211) (lf 8191246172719034187814) (lf 2089211) (lf 2089211))) (node (node (lf 1543675923) (lf 17046757502) (lf 1543675923) (lf 1543675923)) (node (lf 1466419) (lf 13825065036) (lf 1466419) (lf 1466419)) (node (lf 17047478430) (lf 1022435875957178438) (lf 17047478430) (lf 17047478430)) (node (lf 3244315) (lf 1153035867104346182) (lf 3244315) (lf 3244315))) (node (node (lf 12550627467) (lf 1144039658604183652) (lf 12550627467) (lf 12550627467)) (node (lf 94905178124557991190806554) (lf 1035941172315209806) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1958115) (lf 140747018665998) (lf 1958115) (lf 1958115)) (lf 3178833))) (node (node (node (lf 1335443) (lf 10604306508) (lf 1335443) (lf 1335443)) (node (lf 8412526040113556504708) (lf 11677679662) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14027399365) (lf 1022425977131155478) (lf 14027399365) (lf 14027399365)) (node (lf 8389566565) (lf 7969849211738563002400) (lf 8389566565) (lf 8389566565))) (node (node (lf 7453250302387237781643) (lf 125353251864630) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130304812916909) (lf 15301640246) (lf 130304812916909) (lf 130304812916909)) (node (lf 2007257) (lf 1022424879364341808) (lf 2007257) (lf 2007257)) (node (lf 141304358756543) (lf 1153030368069730352) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 10182836929063844724740) (lf 113258623844430) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 93091568025198314593337380) (lf 139651802185806) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 57731139018789) (lf 17181925480) (lf 57731139018789) (lf 57731139018789)) (lf 3309863)) (node (node (lf 1319053) (lf 1294412) (lf 1319053) (lf 1319053)) (node (lf 12685107381) (lf 126452159529050) (lf 12685107381) (lf 12685107381)) (node (lf 1941733) (lf 7010609506107596963860) (lf 1941733) (lf 1941733)) (lf 3473755))) (node (node (node (lf 319495) (lf 94566926204972) (lf 319495) (lf 319495)) (node (lf 2751782949) (lf 95665833852974) (lf 2751782949) (lf 2751782949)) (node (lf 1695823) (lf 1022431474957811738) (lf 1695823) (lf 1695823)) (node (lf 8523800631) (lf 7010510435711887654948) (lf 8523800631) (lf 8523800631))) (node (node (lf 96217938927759) (lf 1035930177802911802) (lf 96217938927759) (lf 96217938927759)) (node (lf 61026049777679) (lf 6443188278) (lf 61026049777679) (lf 61026049777679)) (node (lf 103367511432038939215151126) (lf 1022439173552586808) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3547567) (lf 1153035866164822072) (lf 3547567) (lf 3547567))) (node (node (lf 86871553228934) (lf 125353251864662) (lf 86871553228934) (lf 86871553228934)) (node (lf 9002857885867424645268) (lf 16643981408) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1108016365720846534) (lf 8191183108030599725068) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3522871)) (node (node (lf 122608365609119) (lf 125354929586272) (lf 122608365609119) (lf 122608365609119)) (node (lf 139650796044446) (lf 1022424876948422668) (lf 139650796044446) (lf 139650796044446)) (node (lf 16040911023) (lf 6936723451720333836310) (lf 16040911023) (lf 16040911023)) (lf 3211625))) (node (node (node (lf 598041) (lf 1035923580867362862) (lf 598041) (lf 598041)) (node (lf 1400875) (lf 125356405981236) (lf 1400875) (lf 1400875)) (node (lf 122609439694991) (lf 1022439171941974048) (lf 122609439694991) (lf 122609439694991)) (node (lf 136905775325369) (lf 6789194543922755797030) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 3288473613) (lf 1106016) (lf 3288473613) (lf 3288473613)) (node (lf 8781442908838841073806) (lf 12483264570) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12765696389844703002650) (lf 1130517868430622782) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3260687) (lf 999902478349353020) (lf 3260687) (lf 3260687))) (node (node (lf 10805780629) (lf 125351037239301) (lf 10805780629) (lf 10805780629)) (node (lf 11511025036863824265240) (lf 125351037190220) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 909421) (lf 1153006176531857422) (lf 909421) (lf 909421)) (lf 3195205)) (node (node (lf 8191210140077751713934) (lf 113261241024556) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 15369543875) (lf 1022421578547707918) (lf 15369543875) (lf 15369543875)) (node (lf 140753327751344) (lf 1153030366324899862) (lf 140753327751344) (lf 140753327751344)) (lf 3506547)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473791) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528894341157) (lf 98967723868206) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436416071) (lf 1022439171136667668) (lf 5436416071) (lf 5436416071)) (node (lf 2023603) (lf 8191093047033168429088) (lf 2023603) (lf 2023603))) (node (node (lf 1006739467) (lf 442373) (lf 1006739467) (lf 1006739467)) (node (lf 90671650296583557193433100) (lf 1144013269855109172) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14027448465) (lf 1022421580158320678) (lf 14027448465) (lf 14027448465)) (node (lf 1711436586065756220) (lf 8191327237512327004198) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 1812127763) (lf 9060433996) (lf 1812127763) (lf 1812127763)) (node (lf 3959873587) (lf 15301640268) (lf 3959873587) (lf 3959873587)) (node (lf 53332287299617) (lf 140754334302278) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244321) (lf 140750776762438) (lf 3244321) (lf 3244321))) (node (node (lf 12684894363) (lf 1144040758250029158) (lf 12684894363) (lf 12684894363)) (node (lf 9224227824150620029098) (lf 8322236502) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1859787) (lf 8191048004439824875540) (lf 1859787) (lf 1859787)) (lf 3359063))) (node (node (node (lf 1089541) (lf 10604306522) (lf 1089541) (lf 1089541)) (node (lf 56628540203047) (lf 136351119769646) (lf 56628540203047) (lf 56628540203047)) (node (lf 5302231115) (lf 1130525562327777302) (lf 5302231115) (lf 5302231115)) (node (lf 2040053) (lf 8191237162221244547104) (lf 2040053) (lf 2040053))) (node (node (lf 9887797105876965343236) (lf 12483338298) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 6936768500368374268044) (lf 17046683702) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16443449493) (lf 999895880944042032) (lf 16443449493) (lf 16443449493)) (node (lf 9445881521099733975230) (lf 8191327243009885143088) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1220755) (lf 113258623926350) (lf 1220755) (lf 1220755)) (node (lf 101716973740181) (lf 15435874390) (lf 101716973740181) (lf 101716973740181)) (node (lf 1099008066820260036) (lf 8191020978444014092300) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3457327)) (node (node (lf 1548437) (lf 15302115428) (lf 1548437) (lf 1548437)) (node (lf 1564735) (lf 124805710831654) (lf 1564735) (lf 1564735)) (node (lf 8523735143) (lf 7969876226739257507860) (lf 8523735143) (lf 8523735143)) (lf 3375457))) (node (node (node (lf 1368199) (lf 94567060701228) (lf 1368199) (lf 1368199)) (node (lf 3288670245) (lf 1035923580129165358) (lf 3288670245) (lf 3288670245)) (node (lf 52232238784527) (lf 140752723329050) (lf 52232238784527) (lf 52232238784527)) (node (lf 17114800375) (lf 8191147092427720228900) (lf 17114800375) (lf 17114800375))) (node (node (lf 113810124955787) (lf 1105996) (lf 113810124955787) (lf 113810124955787)) (node (lf 105015240155307) (lf 8322285622) (lf 105015240155307) (lf 105015240155307)) (node (lf 53332287348809) (lf 1022424880169648188) (lf 53332287348809) (lf 53332287348809)) (node (lf 3227913) (lf 7305766440476973973564) (lf 3227913) (lf 3227913))) (node (node (lf 3825410071) (lf 9060712534) (lf 3825410071) (lf 3825410071)) (node (lf 31339772698647) (lf 136354743648356) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076870067985174806694) (lf 1153024868095590412) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3277113)) (node (node (lf 105014032031887) (lf 783720898263105580) (lf 105014032031887) (lf 105014032031887)) (node (lf 5033746499) (lf 1022439170599796748) (lf 5033746499) (lf 5033746499)) (node (lf 17248936145) (lf 8191147084731138834454) (lf 17248936145) (lf 17248936145)) (lf 3342697))) (node (node (node (lf 1187975) (lf 98965106638900) (lf 1187975) (lf 1187975)) (node (lf 11745468587) (lf 139650057355316) (lf 11745468587) (lf 11745468587)) (node (lf 8191291231262545068174) (lf 1022413883442593828) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 141303956054201) (lf 6936804525309719674918) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 5436219409) (lf 15436128358) (lf 5436219409) (lf 5436219409)) (node (lf 1450033) (lf 927843784262795322) (lf 1450033) (lf 1450033)) (node (lf 53332690034767) (lf 1130525565012131902) (lf 53332690034767) (lf 53332690034767)) (node (lf 3227925) (lf 8191246185913173721150) (lf 3227925) (lf 3227925))) (node (node (lf 14563942553) (lf 126452897726560) (lf 14563942553) (lf 14563942553)) (node (lf 136901614280873) (lf 8322285644) (lf 136901614280873) (lf 136901614280873)) (node (lf 892971) (lf 1153011674090078222) (lf 892971) (lf 892971)) (lf 3162439)) (node (node (lf 158336117121048) (lf 125355869110316) (lf 158336117121048) (lf 158336117121048)) (node (lf 47834058006599) (lf 1022439170734014478) (lf 47834058006599) (lf 47834058006599)) (node (lf 958515) (lf 999881587628425238) (lf 958515) (lf 958515)) (lf 3424633))))) (node (node (node (node (node (lf 286725) (lf 3375485) (lf 286725) (lf 286725)) (node (lf 10805829777) (lf 927836086473424940) (lf 10805829777) (lf 10805829777)) (node (lf 98531217821732469624815622) (lf 1022405086275698708) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 811059) (lf 8191147086930162090010) (lf 811059) (lf 811059))) (node (node (lf 1253509) (lf 98964972716084) (lf 1253509) (lf 1253509)) (node (lf 12550791339) (lf 927840487606960180) (lf 12550791339) (lf 12550791339)) (node (lf 1712209) (lf 1022425978070679588) (lf 1712209) (lf 1712209)) (node (lf 1153058410315055288) (lf 1153022670817132582) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 10805715085) (lf 16644104312) (lf 10805715085) (lf 10805715085)) (node (lf 97318524526737) (lf 1116994970223067194) (lf 97318524526737) (lf 97318524526737)) (node (lf 52232909938767) (lf 1022431477776384068) (lf 52232909938767) (lf 52232909938767)) (node (lf 3211543) (lf 8191327250706466537534) (lf 3211543) (lf 3211543))) (node (node (lf 1270064574753816586) (lf 139647037456480) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 1116994424494424216) (lf 1144027563506188366) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 811083) (lf 1153024868229808142) (lf 811083) (lf 811083)) (lf 3342663))) (node (node (node (lf 1138823) (lf 94568604295212) (lf 1138823) (lf 1138823)) (node (lf 125906229436579) (lf 95663954509870) (lf 125906229436579) (lf 125906229436579)) (node (lf 7047028805) (lf 1022407285433204758) (lf 7047028805) (lf 7047028805)) (node (lf 1859763) (lf 1153018272367902752) (lf 1859763) (lf 1859763))) (node (node (lf 11476770955) (lf 113258757996598) (lf 11476770955) (lf 11476770955)) (node (lf 103915728511147) (lf 102260621656118) (lf 103915728511147) (lf 103915728511147)) (node (lf 1728659) (lf 1022435873809694758) (lf 1728659) (lf 1728659)) (node (lf 14093884496544902529086) (lf 1153022671488221232) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12013723795) (lf 126452897726540) (lf 12013723795) (lf 12013723795)) (node (lf 12550824083) (lf 13825130574) (lf 12550824083) (lf 12550824083)) (node (lf 843875) (lf 999917871176597592) (lf 843875) (lf 843875)) (node (lf 3227941) (lf 999917871512141912) (lf 3227941) (lf 3227941))) (node (node (lf 12684845197) (lf 11544018988) (lf 12684845197) (lf 12684845197)) (node (lf 1548349) (lf 136347764326486) (lf 1548349) (lf 1548349)) (node (lf 1941613) (lf 7010510426915794632724) (lf 1941613) (lf 1941613)) (lf 3211609))) (node (node (node (lf 1155205) (lf 10604306556) (lf 1155205) (lf 1155205)) (node (lf 127005338443943) (lf 927837189072076846) (lf 127005338443943) (lf 127005338443943)) (node (lf 113263322349706) (lf 1022408385213284378) (lf 113263322349706) (lf 113263322349706)) (node (lf 2023543) (lf 8191291205416773091360) (lf 2023543) (lf 2023543))) (node (node (lf 774698310208405636) (lf 102263507566650) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8707709976289488437388) (lf 113255738097718) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 48934106587207) (lf 140754334122032) (lf 48934106587207) (lf 48934106587207)) (node (lf 3195139) (lf 1153024871048380472) (lf 3195139) (lf 3195139))) (node (node (lf 10256632912558071889926) (lf 1117005966212005966) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 134702591025317) (lf 15301640282) (lf 134702591025317) (lf 134702591025317)) (node (lf 1892455) (lf 6789140486433576091660) (lf 1892455) (lf 1892455)) (lf 3260721)) (node (node (lf 105014166282395) (lf 10603937878) (lf 105014166282395) (lf 105014166282395)) (node (lf 1432179320012849198) (lf 1022405085738827788) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 7449731119) (lf 1153035863748902932) (lf 7449731119) (lf 7449731119)) (lf 3424613))) (node (node (node (lf 335879) (lf 837765197262700590) (lf 335879) (lf 335879)) (node (lf 7046897705) (lf 102266661453876) (lf 7046897705) (lf 7046897705)) (node (lf 122609573945547) (lf 1022420480244023328) (lf 122609573945547) (lf 122609573945547)) (node (lf 66527500640313) (lf 1153024869706203172) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 7600842271574581174406) (lf 1089622) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 131404458762415) (lf 113262180548666) (lf 131404458762415) (lf 131404458762415)) (node (lf 12691900407449987383320) (lf 1022439173821022268) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3244301) (lf 1153029269363392572) (lf 3244301) (lf 3244301))) (node (node (lf 3825475609) (lf 125353386082394) (lf 3825475609) (lf 3825475609)) (node (lf 93696104730988573316399126) (lf 139653412798566) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 66527500754985) (lf 8191327223218675843084) (lf 66527500754985) (lf 66527500754985)) (lf 3473723)) (node (node (lf 122608365592727) (lf 8486313016404165951532) (lf 122608365592727) (lf 122608365592727)) (node (lf 14161633475) (lf 1022399588314824718) (lf 14161633475) (lf 14161633475)) (node (lf 15906513073) (lf 7305757412386998288406) (lf 15906513073) (lf 15906513073)) (lf 3506539)))) (node (node (node (node (lf 548871) (lf 3473789) (lf 548871) (lf 548871)) (node (lf 11208532131) (lf 927836089560449068) (lf 11208532131) (lf 11208532131)) (node (lf 927851487757353094) (lf 1022418280415428628) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 2056437) (lf 1153024869035114522) (lf 2056437) (lf 2056437))) (node (node (lf 1384593) (lf 1026919680147488820) (lf 1384593) (lf 1384593)) (node (lf 1417261) (lf 1116991671688151092) (lf 1417261) (lf 1417261)) (node (lf 53331750412305) (lf 124805576458276) (lf 53331750412305) (lf 53331750412305)) (node (lf 1040507) (lf 8191210143922015158310) (lf 1040507) (lf 1040507))) (node (node (lf 14027071633) (lf 17046683653) (lf 14027071633) (lf 14027071633)) (node (lf 11879686313) (lf 8486529196882861523002) (lf 11879686313) (lf 11879686313)) (node (lf 140202699514015) (lf 140752723673156) (lf 140202699514015) (lf 140202699514015)) (node (lf 3326231) (lf 1153030369411907652) (lf 3326231) (lf 3326231))) (node (node (lf 10671579275) (lf 1117018059967332359) (lf 10671579275) (lf 10671579275)) (node (lf 34638710399003) (lf 1144027563506221134) (lf 34638710399003) (lf 34638710399003)) (node (lf 2056429) (lf 8191327224318187470862) (lf 2056429) (lf 2056429)) (lf 3408207))) (node (node (node (lf 1204363) (lf 1294469) (lf 1204363) (lf 1204363)) (node (lf 6641602578041397330052) (lf 837765194645454894) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13490512069) (lf 1022420479572934678) (lf 13490512069) (lf 13490512069)) (node (lf 8389599349) (lf 1153022670414479392) (lf 8389599349) (lf 8389599349))) (node (node (lf 13624270987) (lf 9060433974) (lf 13624270987) (lf 13624270987)) (node (lf 103915728511141) (lf 704566) (lf 103915728511141) (lf 103915728511141)) (node (lf 1728661) (lf 140754334040102) (lf 1728661) (lf 1728661)) (node (lf 141304358953199) (lf 8191210149419573297200) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 7748434236364146507923) (lf 8926494796) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33538930286613) (lf 126457662455886) (lf 33538930286613) (lf 33538930286613)) (node (lf 1859747) (lf 124809468772446) (lf 1859747) (lf 1859747)) (lf 3211559)) (node (node (lf 12684894357) (lf 1144013272002838580) (lf 12684894357) (lf 12684894357)) (node (lf 68723570810925) (lf 1035953265466703962) (lf 68723570810925) (lf 68723570810925)) (node (lf 8389501005) (lf 1153018271562596372) (lf 8389501005) (lf 8389501005)) (lf 3359067))) (node (node (node (lf 1105927) (lf 11543830572) (lf 1105927) (lf 1105927)) (node (lf 1035923583082487942) (lf 95665833820206) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 59928820162573) (lf 1022421579353014298) (lf 59928820162573) (lf 59928820162573)) (node (lf 8121147447) (lf 999887085186564128) (lf 8121147447) (lf 8121147447))) (node (node (lf 9961593089371192508422) (lf 102261024309253) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 34637904994319) (lf 136347495612470) (lf 34637904994319) (lf 34637904994319)) (node (lf 47834326425623) (lf 1022425979412856888) (lf 47834326425623) (lf 47834326425623)) (node (lf 3416479) (lf 1153030368606601272) (lf 3416479) (lf 3416479))) (node (node (lf 711652314142883974) (lf 9060434006) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 9002857885867424759956) (lf 17046683738) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 108203214782563297027211302) (lf 8191102043237306908684) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3408183)) (node (node (lf 122606352326807) (lf 125354929586266) (lf 122606352326807) (lf 122606352326807)) (node (lf 140200551768223) (lf 1022418279878557708) (lf 140200551768223) (lf 140200551768223)) (node (lf 1958063) (lf 6789122477532624715798) (lf 1958063) (lf 1958063)) (lf 3424615))) (node (node (node (lf 335889) (lf 927837189810274350) (lf 335889) (lf 335889)) (node (lf 11879653541) (lf 12080300084) (lf 11879653541) (lf 11879653541)) (node (lf 122609573945487) (lf 1022425977802244128) (lf 122609573945487) (lf 122609573945487)) (node (lf 13872496543862660726840) (lf 1153035864822644772) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 3288473615) (lf 1106010) (lf 3288473615) (lf 3288473615)) (node (lf 131403384938639) (lf 125356808634426) (lf 131403384938639) (lf 131403384938639)) (node (lf 52232909905995) (lf 140754334220348) (lf 52232909905995) (lf 52232909905995)) (node (lf 3162383) (lf 1153035866433257532) (lf 3162383) (lf 3162383))) (node (node (lf 10805780631) (lf 8926494810) (lf 10805780631) (lf 10805780631)) (node (lf 66524279136309) (lf 125351037157452) (lf 66524279136309) (lf 66524279136309)) (node (lf 108807751456828358694338600) (lf 6124994650483552600078) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3309887)) (node (node (lf 8191210140627843104918) (lf 7600896322462261133356) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 97926681079912863791333380) (lf 1022413881966198798) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 130857723101360) (lf 1153025968278323222) (lf 130857723101360) (lf 130857723101360)) (lf 3391859)))) (node (node (node (node (lf 286739) (lf 3383707) (lf 286739) (lf 286739)) (node (lf 12013854883) (lf 1116987273641672748) (lf 12013854883) (lf 12013854883)) (node (lf 1035941177349128326) (lf 1022425976996937748) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2056439) (lf 1153035864151556122) (lf 2056439) (lf 2056439))) (node (node (lf 1646761) (lf 1144013270325116980) (lf 1646761) (lf 1646761)) (node (lf 33538393350157) (lf 98964368736308) (lf 33538393350157) (lf 33538393350157)) (node (lf 12396644407632502259728) (lf 1022418281623388198) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2056379) (lf 1153030367398641702) (lf 2056379) (lf 2056379))) (node (node (lf 1812111379) (lf 113258623778892) (lf 1812111379) (lf 1812111379)) (node (lf 3691421747) (lf 704588) (lf 3691421747) (lf 3691421747)) (node (lf 53332690018385) (lf 1022439174492110918) (lf 53332690018385) (lf 53332690018385)) (node (lf 3277083) (lf 8191327255104513048646) (lf 3277083) (lf 3277083))) (node (node (lf 102815008776339) (lf 1144039658738401380) (lf 102815008776339) (lf 102815008776339)) (node (lf 105016045559979) (lf 6443188310) (lf 105016045559979) (lf 105016045559979)) (node (lf 2056431) (lf 5903633724897170210836) (lf 2056431) (lf 2056431)) (lf 3211601))) (node (node (node (lf 1597587) (lf 10604290134) (lf 1597587) (lf 1597587)) (node (lf 8412526040113757855876) (lf 11677728814) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14564270277) (lf 1022431474689376278) (lf 14564270277) (lf 14564270277)) (node (lf 8389566517) (lf 8191210140623480274976) (lf 8389566517) (lf 8389566517))) (node (node (lf 1155085) (lf 126452897726518) (lf 1155085) (lf 1155085)) (node (lf 130304007577741) (lf 15435874358) (lf 130304007577741) (lf 130304007577741)) (node (lf 1777813) (lf 1022425978875985968) (lf 1777813) (lf 1777813)) (node (lf 140204310257855) (lf 7969930285327948841008) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1243022085866012676) (lf 113258758062158) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 93091568025198314593337364) (lf 737366) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 107598678076773038304280612) (lf 5903597691702104670220) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3457325)) (node (node (lf 1548449) (lf 1294422) (lf 1548449) (lf 1548449)) (node (lf 12685107373) (lf 136347764326490) (lf 12685107373) (lf 12685107373)) (node (lf 1941677) (lf 1153024868632461332) (lf 1941677) (lf 1941677)) (lf 3490139))) (node (node (node (lf 581639) (lf 1026915281966759980) (lf 581639) (lf 581639)) (node (lf 3288670247) (lf 1035923578652721198) (lf 3288670247) (lf 3288670247)) (node (lf 44535523139599) (lf 1022435873004388378) (lf 44535523139599) (lf 44535523139599)) (node (lf 7986798679) (lf 8191102056431446442020) (lf 7986798679) (lf 7986798679))) (node (node (lf 113810124972175) (lf 1144016568994218042) (lf 113810124972175) (lf 113810124972175)) (node (lf 91277957943850287122169894) (lf 125351037190198) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 103367511405016791359471638) (lf 124806918635576) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3383707) (lf 8191327247407931654200) (lf 3383707) (lf 3383707))) (node (node (lf 1253401) (lf 126452897726550) (lf 1253401) (lf 1253401)) (node (lf 31339772796951) (lf 1015904) (lf 31339772796951) (lf 31339772796951)) (node (lf 1108016365720846502) (lf 1153022669072302092) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3178809)) (node (node (lf 87421577519247) (lf 139648580960352) (lf 87421577519247) (lf 87421577519247)) (node (lf 139650795946142) (lf 1022425976460066828) (lf 139650795946142) (lf 139650795946142)) (node (lf 17114718415) (lf 7010510428015306260502) (lf 17114718415) (lf 17114718415)) (lf 3228009))) (node (node (node (lf 598057) (lf 1116988374160179246) (lf 598057) (lf 598057)) (node (lf 3154485291) (lf 126455917625396) (lf 3154485291) (lf 3154485291)) (node (lf 122609439662223) (lf 124805308022816) (lf 122609439662223) (lf 122609439662223)) (node (lf 141303956283609) (lf 8191147093527231856678) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 5435957261) (lf 15301910628) (lf 5435957261) (lf 5435957261)) (node (lf 8781505959783715651726) (lf 139650460008506) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12765696389844702937114) (lf 972881979761164350) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3326223) (lf 1153043563014766652) (lf 3326223) (lf 3326223))) (node (node (lf 12416393365) (lf 125353251864672) (lf 12416393365) (lf 12416393365)) (node (lf 94300641405253634983526424) (lf 136347495645260) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 893027) (lf 7674566188674247294990) (lf 893027) (lf 893027)) (lf 3227973)) (node (node (lf 1318945) (lf 11543429164) (lf 1318945) (lf 1318945)) (node (lf 15369576645) (lf 1022424877082640398) (lf 15369576645) (lf 15369576645)) (node (lf 974965) (lf 8191291199919214952470) (lf 974965) (lf 974965)) (lf 3252619)))) (node (node (node (node (lf 1138821) (lf 3506559) (lf 1138821) (lf 1138821)) (node (lf 88253503491431971867082756) (lf 810743596881182766) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5973286983) (lf 124804502716436) (lf 5973286983) (lf 5973286983)) (node (lf 2056419) (lf 8191102054232423186464) (lf 2056419) (lf 2056419))) (node (node (lf 1812045835) (lf 1089590) (lf 1812045835) (lf 1812045835)) (node (lf 90673421238059478307651620) (lf 8486529193584326639668) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912791167120) (lf 1130507971215212582) (lf 114912791167120) (lf 114912791167120)) (node (lf 1711436586065690684) (lf 1153040263003439142) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 3422740499) (lf 8926265420) (lf 3422740499) (lf 3422740499)) (node (lf 12550840499) (lf 15435874380) (lf 12550840499) (lf 12550840499)) (node (lf 1585320401457315920) (lf 1022435876628267088) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3277089) (lf 8191327260602071187536) (lf 3277089) (lf 3277089))) (node (node (lf 1319067) (lf 136348368339064) (lf 1319067) (lf 1319067)) (node (lf 9224227824150620029082) (lf 139646433181782) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1859755) (lf 1153006176934510612) (lf 1859755) (lf 1859755)) (lf 3408215))) (node (node (node (lf 106501) (lf 10604290144) (lf 106501) (lf 106501)) (node (lf 88858040197222780681601030) (lf 11677958190) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6107537483) (lf 124804636934166) (lf 6107537483) (lf 6107537483)) (node (lf 16712114357) (lf 882793494874718240) (lf 16712114357) (lf 16712114357))) (node (node (lf 81000834017446539126980612) (lf 12482723847) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707709976289488486564) (lf 5771984950) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1613973) (lf 1022439173015715888) (lf 1613973) (lf 1613973)) (node (lf 9445881521099197104318) (lf 1153040263674527792) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 12147957909) (lf 113258758144078) (lf 12147957909) (lf 12147957909)) (node (lf 103915996995749) (lf 16643981398) (lf 103915996995749) (lf 103915996995749)) (node (lf 1099008066820260004) (lf 8191029985643268849676) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3522863)) (node (node (lf 1548429) (lf 15436333158) (lf 1548429) (lf 1548429)) (node (lf 34638576148527) (lf 1022395190134030348) (lf 34638576148527) (lf 34638576148527)) (node (lf 7449927759) (lf 1153029266679037972) (lf 7449927759) (lf 7449927759)) (lf 3408225))) (node (node (node (lf 1630343) (lf 1144008872278605868) (lf 1630343) (lf 1630343)) (node (lf 3825541157) (lf 1116988373421981742) (lf 3825541157) (lf 3825541157)) (node (lf 43435743043599) (lf 1022407286104293408) (lf 43435743043599) (lf 43435743043599)) (node (lf 16712130791) (lf 792723701350400036) (lf 16712130791) (lf 16712130791))) (node (node (lf 113811198828687) (lf 13825515598) (lf 113811198828687) (lf 113811198828687)) (node (lf 97318524510351) (lf 139646433230902) (lf 97318524510351) (lf 97318524510351)) (node (lf 66526963769431) (lf 1022425979681292348) (lf 66526963769431) (lf 66526963769431)) (node (lf 3260681) (lf 8191210156016643063868) (lf 3260681) (lf 3260681))) (node (node (lf 5972893719) (lf 139647037456470) (lf 5972893719) (lf 5972893719)) (node (lf 34638307680279) (lf 15301836900) (lf 34638307680279) (lf 34638307680279)) (node (lf 66527500755045) (lf 8191210129628363997196) (lf 66527500755045) (lf 66527500755045)) (lf 3309881)) (node (node (lf 122606218076303) (lf 98967589650476) (lf 122606218076303) (lf 122606218076303)) (node (lf 13356277955) (lf 124803965845516) (lf 13356277955) (lf 13356277955)) (node (lf 17248936113) (lf 1153018271696814102) (lf 17248936113) (lf 17248936113)) (lf 3359083))) (node (node (node (lf 1253511) (lf 12080685108) (lf 1253511) (lf 1253511)) (node (lf 11611234467) (lf 98961818484788) (lf 11611234467) (lf 11611234467)) (node (lf 8781587041621250719886) (lf 1022418281489170468) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1153058410315284696) (lf 7010591501604692099110) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 9731956877) (lf 15436144742) (lf 9731956877) (lf 9731956877)) (node (lf 11215841098488869093392) (lf 102261024538682) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 69825498701915) (lf 124807321288766) (lf 69825498701915) (lf 69825498701915)) (node (lf 3277077) (lf 1153030369009254462) (lf 3277077) (lf 3277077))) (node (node (lf 14564139161) (lf 8322285573) (lf 14564139161) (lf 14564139161)) (node (lf 136901614280857) (lf 136347764326476) (lf 136901614280857) (lf 136901614280857)) (node (lf 909411) (lf 7010510423617259749390) (lf 909411) (lf 909411)) (lf 3211591)) (node (node (lf 158336117121040) (lf 126455380754476) (lf 158336117121040) (lf 158336117121040)) (node (lf 56630151028807) (lf 124804100063246) (lf 56630151028807) (lf 56630151028807)) (node (lf 974947) (lf 1153043560464629782) (lf 974947) (lf 974947)) (lf 3449251))))) (node (node (node (node (node (lf 90119) (lf 3391869) (lf 90119) (lf 90119)) (node (lf 88521290481808) (lf 1035922479140929580) (lf 88521290481808) (lf 88521290481808)) (node (lf 98531217821735768226848774) (lf 1022407285298987028) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 679987) (lf 1153018271965249562) (lf 679987) (lf 679987))) (node (node (lf 1384581) (lf 98965106933812) (lf 1384581) (lf 1384581)) (node (lf 12550758563) (lf 98962087002164) (lf 12550758563) (lf 12550758563)) (node (lf 44535523156041) (lf 1022431475628900388) (lf 44535523156041) (lf 44535523156041)) (node (lf 1153058410180837560) (lf 7010609516003201613862) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 11879456909) (lf 1089660) (lf 11879456909) (lf 11879456909)) (node (lf 11879702701) (lf 102262903619642) (lf 11879702701) (lf 11879702701)) (node (lf 69825364451415) (lf 1022435875822960708) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227927) (lf 1153040264614051902) (lf 3227927) (lf 3227927))) (node (node (lf 1270064576834265106) (lf 1035953267547095140) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 136351858360472) (lf 113256140849230) (lf 136351858360472) (lf 136351858360472)) (node (lf 109412288176133264657432618) (lf 1153029266276384782) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3375437))) (node (node (node (lf 1204359) (lf 95668115193863) (lf 1204359) (lf 1204359)) (node (lf 125905692598437) (lf 1035923578652377134) (lf 125905692598437) (lf 125905692598437)) (node (lf 5973352521) (lf 1022408384944848918) (lf 5973352521) (lf 5973352521)) (node (lf 1728691) (lf 7674674284960909033504) (lf 1728691) (lf 1728691))) (node (node (lf 13624254603) (lf 8926183478) (lf 13624254603) (lf 13624254603)) (node (lf 97318390292621) (lf 102261024309302) (lf 97318390292621) (lf 97318390292621)) (node (lf 1777875) (lf 1022439172344627238) (lf 1777875) (lf 1777875)) (node (lf 14093884496544902398014) (lf 7010609521500759752752) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 14161207443) (lf 136348368306252) (lf 14161207443) (lf 14161207443)) (node (lf 837768498751226002) (lf 13825163342) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1876195) (lf 1022439175700070488) (lf 1876195) (lf 1876195)) (node (lf 3260709) (lf 1153043564893814872) (lf 3260709) (lf 3260709))) (node (node (lf 1269901) (lf 11678236718) (lf 1269901) (lf 1269901)) (node (lf 33539064504365) (lf 125351037239386) (lf 33539064504365) (lf 33539064504365)) (node (lf 8389501029) (lf 8191102047635353419796) (lf 8389501029) (lf 8389501029)) (lf 3227993))) (node (node (node (lf 1220741) (lf 94566925910060) (lf 1220741) (lf 1220741)) (node (lf 783718705347707014) (lf 95663552118830) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 44535388921869) (lf 1022413882771505178) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523817079) (lf 1153035864554209312) (lf 8523817079) (lf 8523817079))) (node (node (lf 1171471) (lf 102263641784378) (lf 1171471) (lf 1171471)) (node (lf 1433647) (lf 6040502326) (lf 1433647) (lf 1433647)) (node (lf 52232775721031) (lf 1022420481854636088) (lf 52232775721031) (lf 52232775721031)) (node (lf 3227907) (lf 8191210153817619808312) (lf 3227907) (lf 3227907))) (node (node (lf 10256777027746147745798) (lf 1117005966346223694) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 103915996881045) (lf 15435874394) (lf 103915996881045) (lf 103915996881045)) (node (lf 57731273252903) (lf 8191093036038052151308) (lf 57731273252903) (lf 57731273252903)) (lf 3309873)) (node (node (lf 122606352326811) (lf 10603987030) (lf 122606352326811) (lf 122606352326811)) (node (lf 105015911243935) (lf 1022407284762116108) (lf 105015911243935) (lf 105015911243935)) (node (lf 1958119) (lf 8191327227616722354196) (lf 1958119) (lf 1958119)) (lf 3457381))) (node (node (node (lf 598023) (lf 11678031918) (lf 598023) (lf 598023)) (node (lf 11342766245) (lf 7600896326860307644468) (lf 11342766245) (lf 11342766245)) (node (lf 114912858300559) (lf 1022421579755667488) (lf 114912858300559) (lf 114912858300559)) (node (lf 13872496543863466164312) (lf 8191210142822503530532) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1187857) (lf 704519) (lf 1187857) (lf 1187857)) (node (lf 131403519221903) (lf 12482953274) (lf 131403519221903) (lf 131403519221903)) (node (lf 16711885001) (lf 124807187071036) (lf 16711885001) (lf 16711885001)) (node (lf 3260685) (lf 7969885255928744820796) (lf 3260685) (lf 3260685))) (node (node (lf 5972959257) (lf 126452897726554) (lf 5972959257) (lf 5972959257)) (node (lf 1515577) (lf 16644014200) (lf 1515577) (lf 1515577)) (node (lf 66527500738633) (lf 1153043559793541132) (lf 66527500738633) (lf 66527500738633)) (lf 3506491)) (node (node (lf 122608365592719) (lf 11543167020) (lf 122608365592719) (lf 122608365592719)) (node (lf 8338874188302428700867) (lf 1022401787338113038) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 17248690353) (lf 7969840199041750106134) (lf 17248690353) (lf 17248690353)) (lf 3285391)))) (node (node (node (node (lf 155659) (lf 3506557) (lf 155659) (lf 155659)) (node (lf 11476967587) (lf 94564443144236) (lf 11476967587) (lf 11476967587)) (node (lf 8486430125394151096454) (lf 1022420479438716948) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2007267) (lf 8191210137324945391642) (lf 2007267) (lf 2007267))) (node (node (lf 1646737) (lf 1035926879402246196) (lf 1646737) (lf 1646737)) (node (lf 33538124898341) (lf 1144013269855027252) (lf 33538124898341) (lf 33538124898341)) (node (lf 53331750395977) (lf 140752723410980) (lf 53331750395977) (lf 53331750395977)) (node (lf 1007707) (lf 1153025969352065062) (lf 1007707) (lf 1007707))) (node (node (lf 14027202705) (lf 17046741118) (lf 14027202705) (lf 14027202705)) (node (lf 11879686289) (lf 1116994970491748410) (lf 11879686289) (lf 11879686289)) (node (lf 17047478478) (lf 140754334285892) (lf 17047478478) (lf 17047478478)) (node (lf 3162395) (lf 1153043563551637572) (lf 3162395) (lf 3162395))) (node (node (lf 12550660251) (lf 1117018060974129252) (lf 12550660251) (lf 12550660251)) (node (lf 94905178124558541550665770) (lf 1144027563506270286) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1941707) (lf 1153040261392826382) (lf 1941707) (lf 1941707)) (lf 3440975))) (node (node (node (lf 1335435) (lf 1294343) (lf 1335435) (lf 1335435)) (node (lf 8412490009117514285188) (lf 11677564974) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14027399367) (lf 1130507970141470742) (lf 14027399367) (lf 14027399367)) (node (lf 8121131109) (lf 1153024869437767712) (lf 8121131109) (lf 8121131109))) (node (node (lf 11476885643) (lf 8926265398) (lf 11476885643) (lf 11476885643)) (node (lf 97318390243469) (lf 737334) (lf 97318390243469) (lf 97318390243469)) (node (lf 14161584277) (lf 1022418282294476848) (lf 14161584277) (lf 14161584277)) (node (lf 141304358953183) (lf 1153025970023153712) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 1220629) (lf 9060712524) (lf 1220629) (lf 1220629)) (node (lf 31339638464533) (lf 136353267253326) (lf 31339638464533) (lf 31339638464533)) (node (lf 1876069) (lf 140752723886174) (lf 1876069) (lf 1876069)) (lf 3227943)) (node (node (lf 1319061) (lf 1294390) (lf 1319061) (lf 1319061)) (node (lf 1423171021246464044) (lf 1117018059967332442) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 8389500973) (lf 8191183112428646236180) (lf 8389500973) (lf 8389500973)) (lf 3391835))) (node (node (node (lf 122887) (lf 94566926090284) (lf 122887) (lf 122887)) (node (lf 1035923583015338118) (lf 95663954804782) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12249124497688531386436) (lf 1022424877887946778) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8523800679) (lf 1153043561135718432) (lf 8523800679) (lf 8523800679))) (node (node (lf 81605370723237347941498886) (lf 102263507648570) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 25841409253391) (lf 8322203702) (lf 25841409253391) (lf 25841409253391)) (node (lf 52232641372183) (lf 1022431476971077688) (lf 52232641372183) (lf 52232641372183)) (node (lf 3482023) (lf 7969930289725995352120) (lf 3482023) (lf 3482023))) (node (node (lf 83573018345606) (lf 8926265430) (lf 83573018345606) (lf 83573018345606)) (node (lf 9002839869819446395028) (lf 15301640288) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 131407143297191) (lf 8191147079233580695564) (lf 131407143297191) (lf 131407143297191)) (lf 3424567)) (node (node (lf 105014166282383) (lf 10604216410) (lf 105014166282383) (lf 105014166282383)) (node (lf 105015844126878) (lf 1022420478901846028) (lf 105015844126878) (lf 105015844126878)) (node (lf 17114718439) (lf 6789140491931134230550) (lf 17114718439) (lf 17114718439)) (lf 3457383))) (node (node (node (lf 598033) (lf 95666572017710) (lf 598033) (lf 598033)) (node (lf 12416524453) (lf 12080332852) (lf 12416524453) (lf 12416524453)) (node (lf 131405666967695) (lf 1022431475360464928) (lf 131405666967695) (lf 131405666967695)) (node (lf 141303956299993) (lf 1153043561404153892) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 5435957263) (lf 1089632) (lf 5435957263) (lf 5435957263)) (node (lf 7010555477762724118670) (lf 126456320278586) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 52232909905947) (lf 1022424880303865918) (lf 52232909905947) (lf 52232909905947)) (node (lf 3211535) (lf 8191327249606954909756) (lf 3211535) (lf 3211535))) (node (node (lf 12416393367) (lf 9060712538) (lf 12416393367) (lf 12416393367)) (node (lf 66524279136297) (lf 136347495612492) (lf 66524279136297) (lf 66524279136297)) (node (lf 13282196222757367775272) (lf 8191029986742780477454) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3350935)) (node (node (lf 8191210140627843104910) (lf 837764095133827116) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 11953940559313576148996) (lf 1022418280012775438) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1153052362329948336) (lf 8191237156723686408214) (lf 1153052362329948336) (lf 1153052362329948336)) (lf 3424627)))) (node (node (node (node (lf 548883) (lf 3408255) (lf 548883) (lf 548883)) (node (lf 8338730055520019054755) (lf 1144008871808548908) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1646665) (lf 1022431474555158548) (lf 1646665) (lf 1646665)) (node (lf 2023651) (lf 1153043560733065242) (lf 2023651) (lf 2023651))) (node (node (lf 7379454317793767374980) (lf 1144013270459334708) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 33538124849165) (lf 1144013269855060020) (lf 33538124849165) (lf 33538124849165)) (node (lf 12396644407632368042000) (lf 1022420480646676518) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1711436586065756268) (lf 8191291208715307974694) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 3422724115) (lf 113258757996620) (lf 3422724115) (lf 3422724115)) (node (lf 3959857203) (lf 737356) (lf 3959857203) (lf 3959857203)) (node (lf 53332690018337) (lf 124807858159686) (lf 53332690018337) (lf 53332690018337)) (node (lf 3178785) (lf 1153040265150922822) (lf 3178785) (lf 3178785))) (node (node (lf 102815008776331) (lf 1117019160485757030) (lf 102815008776331) (lf 102815008776331)) (node (lf 103916399648939) (lf 125351037190230) (lf 103916399648939) (lf 103916399648939)) (node (lf 1958091) (lf 6789077440436839301140) (lf 1958091) (lf 1958091)) (lf 3244369))) (node (node (node (lf 1597603) (lf 10604306518) (lf 1597603) (lf 1597603)) (node (lf 30239724216359) (lf 125356003328046) (lf 30239724216359) (lf 30239724216359)) (node (lf 14564335817) (lf 1022435872735952918) (lf 14564335817) (lf 14564335817)) (node (lf 7852564533) (lf 1153025968949411872) (lf 7852564533) (lf 7852564533))) (node (node (lf 42334217707533) (lf 136348502523958) (lf 42334217707533) (lf 42334217707533)) (node (lf 103915460010125) (lf 16643981366) (lf 103915460010125) (lf 103915460010125)) (node (lf 16443449541) (lf 1022431476434206768) (lf 16443449541) (lf 16443449541)) (node (lf 9445881521099734106334) (lf 8191291214212866113584) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1243022086067363844) (lf 113258623877198) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 103916265447603) (lf 786518) (lf 103916265447603) (lf 103916265447603)) (node (lf 107598678076771388835266596) (lf 7674485122781442850828) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3408175)) (node (node (lf 12684796045) (lf 1294426) (lf 12684796045) (lf 12684796045)) (node (lf 12685058221) (lf 139646433460314) (lf 12685058221) (lf 12685058221)) (node (lf 15906676909) (lf 8191210134026410508308) (lf 15906676909) (lf 15906676909)) (lf 3539291))) (node (node (node (lf 1171591) (lf 1026915279751708679) (lf 1171591) (lf 1171591)) (node (lf 3825541159) (lf 95665833902126) (lf 3825541159) (lf 3825541159)) (node (lf 52232238784583) (lf 1022439171539320858) (lf 52232238784583) (lf 52232238784583)) (node (lf 7986798647) (lf 1153012775078117412) (lf 7986798647) (lf 7986798647))) (node (node (lf 113811198713999) (lf 1089612) (lf 113811198713999) (lf 113811198713999)) (node (lf 91277957943849737030778894) (lf 126450683035702) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 103367511432038389123694614) (lf 140752723574840) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3178761) (lf 1153040264211398712) (lf 3178761) (lf 3178761))) (node (node (lf 1677910037) (lf 136348368306262) (lf 1677910037) (lf 1677910037)) (node (lf 34638441930791) (lf 17046683744) (lf 34638441930791) (lf 34638441930791)) (node (lf 1071983720075411622) (lf 7010609501709550452748) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3211577)) (node (node (lf 105014032031895) (lf 1035953269224816740) (lf 105014032031895) (lf 105014032031895)) (node (lf 1597507) (lf 1022431474018287628) (lf 1597507) (lf 1597507)) (node (lf 17114718383) (lf 8191102048734865047574) (lf 17114718383) (lf 17114718383)) (lf 3260777))) (node (node (node (lf 79791760605869320014184452) (lf 95666572329006) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 3959791659) (lf 136351522422836) (lf 3959791659) (lf 3959791659)) (node (lf 131405532684431) (lf 140752723378208) (lf 131405532684431) (lf 131405532684431)) (node (lf 141303956283577) (lf 792724800862027814) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 3288604689) (lf 15301927012) (lf 3288604689) (lf 3288604689)) (node (lf 8781505959783715618958) (lf 1116994970222952506) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1826911) (lf 1130522266477199422) (lf 1826911) (lf 1826911)) (node (lf 3178773) (lf 140750105673788) (lf 3178773) (lf 3178773))) (node (node (lf 14563877013) (lf 125353386082400) (lf 14563877013) (lf 14563877013)) (node (lf 11511308765289750265880) (lf 8322236492) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1007725) (lf 8191075022739054264334) (lf 1007725) (lf 1007725)) (lf 3260741)) (node (node (lf 158331889188880) (lf 11543461932) (lf 158331889188880) (lf 158331889188880)) (node (lf 1026930679425286276) (lf 1022425976594284558) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 958563) (lf 1153035863883120662) (lf 958563) (lf 958563)) (lf 3375481)))) (node (node (node (node (lf 1204357) (lf 3539327) (lf 1204357) (lf 1204357)) (node (lf 88255274378863047984037892) (lf 8412526041208705155118) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7047028807) (lf 140752723279892) (lf 7047028807) (lf 7047028807)) (node (lf 2056403) (lf 7674638256163890004000) (lf 2056403) (lf 2056403))) (node (node (lf 1812062219) (lf 442375) (lf 1812062219) (lf 1812062219)) (node (lf 90673421238057828838834188) (lf 9150611980239078457396) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1728595) (lf 1022424878693253158) (lf 1728595) (lf 1728595)) (node (lf 14020088513050675347516) (lf 1153043561538371622) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10134659219) (lf 9060483148) (lf 10134659219) (lf 10134659219)) (node (lf 12148170915) (lf 16643981388) (lf 12148170915) (lf 12148170915)) (node (lf 1585320401457315872) (lf 1022439175163199568) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3326241) (lf 1153040265822011472) (lf 3326241) (lf 3326241))) (node (node (lf 10403094669) (lf 136348502556792) (lf 10403094669) (lf 10403094669)) (node (lf 9224227824150619963546) (lf 8322285654) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 2056363) (lf 6789122476433113088020) (lf 2056363) (lf 2056363)) (lf 3424599))) (node (node (node (lf 172037) (lf 125354929872996) (lf 172037) (lf 172037)) (node (lf 88859811084653856798556166) (lf 139649654702126) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6107553867) (lf 140752723296278) (lf 6107553867) (lf 6107553867)) (node (lf 2007269) (lf 8191246169420499304480) (lf 2007269) (lf 2007269))) (node (node (lf 9887797121270329483268) (lf 12483354682) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 8707655931444491223180) (lf 6443073590) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 2007189) (lf 124806381764656) (lf 2007189) (lf 2007189)) (node (lf 9408965512754617893054) (lf 1153043562209460272) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1253525) (lf 1026933973664432206) (lf 1253525) (lf 1253525)) (node (lf 103916265447589) (lf 1015894) (lf 103916265447589) (lf 103916265447589)) (node (lf 1062975421309026468) (lf 7231844329804901122060) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3178801)) (node (node (lf 846764701211852940) (lf 16644292728) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 69823216705591) (lf 1022398488668962828) (lf 69823216705591) (lf 69823216705591)) (node (lf 7449927727) (lf 8191246162823429537812) (lf 7449927727) (lf 7449927727)) (lf 3490145))) (node (node (node (lf 57349) (lf 1144008872412823596) (lf 57349) (lf 57349)) (node (lf 7046766629) (lf 12080037940) (lf 7046766629) (lf 7046766629)) (node (lf 52232104501263) (lf 1022408385615937568) (lf 52232104501263) (lf 52232104501263)) (node (lf 17114783975) (lf 1153018272636338212) (lf 17114783975) (lf 17114783975))) (node (node (lf 6420178585566483398790) (lf 13825064967) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 105015240155303) (lf 1035953265466703926) (lf 105015240155303) (lf 105015240155303)) (node (lf 66526963769417) (lf 1130512370738184252) (lf 66526963769417) (lf 66526963769417)) (node (lf 3293449) (lf 855787290273235004) (lf 3293449) (lf 3293449))) (node (node (lf 2214797333) (lf 8926265434) (lf 2214797333) (lf 2214797333)) (node (lf 34638307581975) (lf 139653278580836) (lf 34638307581975) (lf 34638307581975)) (node (lf 57731273498697) (lf 1153025967607234572) (lf 57731273498697) (lf 57731273498697)) (lf 3359035)) (node (node (lf 122608365592731) (lf 810742496027377708) (lf 122608365592731) (lf 122608365592731)) (node (lf 13624713411) (lf 140752723214348) (lf 13624713411) (lf 13624713411)) (node (lf 16040730801) (lf 6936804516513626652694) (lf 16040730801) (lf 16040730801)) (lf 3391851))) (node (node (node (lf 1384583) (lf 12080021511) (lf 1384583) (lf 1384583)) (node (lf 12550774955) (lf 1026919677798481972) (lf 12550774955) (lf 12550774955)) (node (lf 8781650092566125297806) (lf 1022420480512458788) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1153058410315284664) (lf 7231952430489609371686) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10805715087) (lf 16643981317) (lf 10805715087) (lf 10805715087)) (node (lf 11215841098488869093392) (lf 1116994970223034426) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 53332690001999) (lf 138001460822078) (lf 53332690001999) (lf 53332690001999)) (node (lf 3293461) (lf 7969930293024530235454) (lf 3293461) (lf 3293461))) (node (node (lf 1269787) (lf 8926494816) (lf 1269787) (lf 1269787)) (node (lf 101716906541208) (lf 113255738163278) (lf 101716906541208) (lf 101716906541208)) (node (lf 1007727) (lf 1153012773601722382) (lf 1007727) (lf 1007727)) (lf 3227975)) (node (node (lf 1297089471455625232) (lf 136350985551916) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 56630687948871) (lf 140752723230734) (lf 56630687948871) (lf 56630687948871)) (node (lf 974931) (lf 140747555536918) (lf 974931) (lf 974931)) (lf 3473785))))))
set_option maxRecDepth 524288 in
private def p30279 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x140c5bf46e382e205320c4c1890dc532b63068b6a8e9f1ff43a747ef8ffa1fbc3044c9d8fea1e9a64cc7171923200437647e383f21e9c3b2c7f50e3518363068af28ec7200c371472382f6185608580968c1b0efc55c44ed8e46405430e86150b2a18342f585e90cfe4034138810f09da1d8c04b8f7500ba1554344899889db13b43b1c049009634cc64885331a1d13b631985a7021e183430a867f201a148c27646899a6632b42a38d1a89db165430e86151eea155413880970d261a2434a8913117e23b447e85bb0c9e3264183900b109a0eec13b83ab11420c6c40987650ec61da43f487fd0ee21f8c3f7881f0b0e182427686aa99331a4c4898695117e21ac1e083d1114208ec64e4723a02a187430a85950d2a1834391900d202217ac2f4853b0cfe14f4138810f0096025c7ba805d0aaa242c45f88fd19320eac1d4884d0456220264ccce91932151c66f5011a02a1654808901304e217aa80ac6150b2a18342f484370cf9404e8068723202e2d7434a8ced20260c3c80a5017a01a1c8c2cf85950d2a17bc5ae8ced20260424160901595da0eac4fd501391ea23dc04b50118c2a183433f500f81860b02806c6150c1a19f40be867e8e47183430a87230cfd25964b28963012d2e0e28385091705401e7b386d88e9b3d043a646dd8dba04c43f386fc9f0f01dc7c387a897c32f8436d4ffd884e059c28d84e5092e1e9c5f0c7f50f2d1c8e7fe86150b2a183433185eb0bd219f4138810f086e05f46999007051a0ac41568be1192200f412f900d0ae21f4c4018723043e082c65688f51ee9403620f84251a36343c02e804b012d401e138869507720c44194833f1922097c80388f52017167c2ca8f75012e402602b82f8a00f0b1c17182df180232b41059007037a2f82803c04f007a026c07480cb04421bc4392c7f50e49264e4c98995012d3ff630e85950d2a18347fe85eb0a7a0ab41dc50058206025a801c1bd057d40060be80969fff16bc4fd4ffd8c3a185431e867f067e14f27fdc5cd05e93fe60c78f37876a3cda3dbc7690ee21eda7fbc6930cbe173c35c4ff58d220efc3df4ff38216081a3cfc7fd0f3d3fc60be82711fdf043c04b4fed8ee21da27f5c7511f2b1fa43e74f938b0e3e543b248138d220efc7c946a590261d7c300c68d0d4a18041c74fe99eae20127f3c4a109f213c27f2c8090f793e662928f989fc7193c2dd86a29f63040407047df84e20e223d7c7af0fbe3ec2387c8010e1d3f8638e8fdf9f0e01da3acc7f50eb11d763dc875c9fbb12842694fdb8fc6161a7ecc5c90d6d3f5e2e682f08d9b1b344034fa18d1e10f42d68fa09fab0a142d14fd381ba11fa7e8c695050a0f242eb839b0c361afa7e7c8150f591aa634686a88a431ef42904fcd8b821aa27e5c5c90d791efe32986a68dab1a2c40988170daa1b3440287af1f951b4636887be9f1301dc7c483789f9713d427985790bf21a5a7e4c12302a53ede2d78fb70d453f1e25184a500713f1634a83cb0d7d3f0e06a83109f83170c346865307861a927dfc443088200e27dec68d0d2e1b3c7ddc68d0c9e16ec3524fb98a4a15327dbc6cf0d393ed6133853c9f6714a429682489f6313c430185869f5f161c16a87df10121cda3eec587100a20543ee47b58da21ed27d6c5ad1f5714243468fa90d2e201436a87ad10263d2a7d4c509087e170434685f50bf21a8c7aa84f09f4f20243d74f559eaa1eba1f2c0b107ca04ac01c47cd8f9a20627d2c52b0a5a00e27d1c6510a161a8a3c4c7e90f113e8640b86cd0f5e204c36a88050d2e17e42784f9f8d1a1a927cec6951f211cf606e8285078e0bd2367cf8d1025117629287610eca1b3436787370f961f8c16b854d08ba161a369c6d30e791f363fe87cc9f3709e416a43838706161a7ccc3ff0a993e5e2c387b31f2b1fa43f14f9386360e3a3c3c27906360e4a351c68d0d45114627884510f5a20543c34f91831e0e8a7c7c7ad1f1b2054402473b8fd21cea7c5c2470ba6092a7c4c75b1f0f1f9c36e4f8587ba103a1a9c04904ce083411843498692184c1a94f838df206264018718830f062400781869f0303c40fb406980da01a404e80b89eff001c00481829efb0c741cd4ecb9d96095c7494f7b808e05d404b4f798a52153c2d14e41841a08ba71ec26904ce0af271cce391c82106471e4e39883e109471c4f778d2a09fc2d14001802600041f54f7180b63dc27bac05b04d6025a7b9c26106e53dc6125803708213dbe29486930cbe18a27b6c38706fe18f41a84f6b835606c41a84f6990121f2a7b3c8030e453d7e02d8f5e9ec7099c7b14f6582f2081a7b1c05b041a092a7b0c2df1eb93d7e1258021012d3d7602d826904991dee400877a9eb71b54402869e9eb315d42bd8609071e1fbc3fe87628f171e2c2c386d10fc93d5e40a875e9e8f3d1c28e4f558d9a205a7a9c4890876114279ec5230c6e16ac79e4f51863a0d427a7c5270a753d3638387f50de10a7610c82fb05393d2e34685c1087e1a8c2ff84f09e9310d433e4f479e5e1eea7a2c6350b5e0eb434c4f43902e3d0640487609e7f0c5c1c74f3d843614da79dc4890a393ce634687ad0f5e1b543668805102e1a5c2b986a29e6f09fc1cf4f3586da19aa799c68d0b8609d43528f318b0e205c1c1c8090fbd0e061c1809107013cbe40a88129e5b13fc21d83ff08c1) (ReplayFast.packedGroup 6 0x6e365801a8d931b2400d46c78d8e006a362c6c500353f363468fcc871f1a441c743938d220e4a1c8c69107211a5e34586968d3b1a2c34e46ab8d1a1aaa27ac68f09e913c634784f089e71a3c27945358a4614d229bc5230a6d407e02b901e8dc7016437147618d261d8273fc6931cfd3ec602b8fb0a02314a48084f378d2a3cda7fcc6951ff13f2e3498fca9fb31a4c7ec4f8b80b63e2a7dac5271f693e1602e8f848e7b176439e4fc980b23f227d1c5c11f453df634a8f7c9c83099c720424780b6091a124c05b0491092e02d824a849f016c127441180ba104220ac05d0829103e02e840e881b0174206441380ba104a35dc6930d751ae634986b88d7b1a4c35e46b78d261ada35fc6930d7d093602d824c845f012411743a38d2a0e8a10bc52d042d0f9e29583e681c7015c071455b8a52156a0a7c059029d054e02c815282a301640a840e580ae039206fc05701bd038602b80e0818b0114062414d80b2053229ec5270a79150629385408ab314a42ac45578a52155a2aac5290aa9154e2948552845b01241164235809208d2118c049046108ce024823287ef012c1fb439b8d2a0e6a1cec69507390e7e34a839e87431a541d04f458d163d1229fc5270a7d150e2938542a05f015c8174f918d163e42343c68b0d0d39f60248e7ca01b16cc806501d8b6a40727d9c05b1f65352614a82911a9140ee06f80ab207302b42d143e3882214ac1f18628a06f18a40969032a06b38bc776851b1de140ce2ce859b01663e92818c5bb0a9540be0818467203d40ae13d810302120bcc7b182bea043183c30b867ca03f02b40704fe580ae016c1794f918d1e1a445834f498c72149c29e867f04de3d6a5dbc6390cf91a1e347868d176d14ee31c8f490a751a16342860b0d0d110e22180db01653da60b8816f0d013d6e33e867f1d1705f41bf4e7d80fe00a41184d699b8635a422c8dbe9ca718ec273867c903f172c24c85e88ed309dc1df88130ed21dc440f475f8d161d7a3e7c5250b7e195c3e74da58c6609e43d7c3c10f5d201e7f288068f9f08ec2a547af8b861a9634586a48e6b18cc2d386998d161a6234fc529205501e6483868b009640342768079203a1a7c47a887d1092169c319889d1cfa22ec13b83ab0e6a1d84487875f10251d8632d8e7e8e6b0c6c80e8849075609dc025900d11ea18cc2d3868b07763d6a34fc079203a241c025900d00920ca447a8849075a086c80f8079050a13b434f87350c363e4441647358d3e0214194808709da01e41bf8285105a3e44309867e8d3f01e41e3882c8a9b1fa439a445d9cca36d41978ec480f3241c345804b201a011c024845d0c1e14a431280790a9a23d443388bb11f621f42d3863306a20d3c44e83a506ce0ef418d823b0cae1a7c1b0874f101501e603c808708ba3ecc2948083008a012443388fb0a9a21f43d783b1113a0c44424823b19262f241498c788a9b117429488fb10ce01e40438fb3010a011c0248329113a0dfc11d8c9518120cbc63c445d920e012c806804700f20084024808709da11742a686a11b4a23d443388bb10fa148c2e182790782091c44e83d12056194c18d88fb04763a2c72985330a961f2c3e788090fd21d843a8881306c20e941b383489cfb0ecc3d748dd8b9617aa3d7c047009218f47a8454d8d16012c80680790042021c123902b1b4a23d4433890f1176227447d85230b4e196c7ec8e7f04f216fc32b823b09ee0f3c28688e511ba23ac1ff843f0f5e3da42a64da5808e012443e863d20411176025900d00f2008404382472056117473e86a1010a0ca4043837f00f20084123804700920f4443388bb113a23ec1e0823b1b4939f681788f49b4b39f46d2832f1ca540be44e886711f608ec03c80870042091c024900b1092086c72b502d8e1e060a22ec085010613b422e890f0cb63f6473f81d3040d117603c80870042091c815890700964034276902d121e1a2c32d8fd91cfe0eec1e7850d11ea219c45d889d11f623742d383a904f23cfc2df86570476117234dc68b0d353cfe13c8f3ea05b021c04184ed20160c44487865b1fb2172473f85ef003a008c8178395205940be0238045003a008c0df8399205b168c2328444a057197480850298b8e17aa7c6c4a10a0e13ca352c6991f1a1a923c8c7e90f21409e28386a29eb70e3c3afcf5b0ebd40963488279077a0e3a40fc81f1f75402e02280492015408e023804920430c741d98350a03f0ee4732501d808a0124183827b057d406e2cc85eea033086c63f501784a632a25cecb9d00ed405616e82e30745404e03b8b9d017d402e13f900a9cff172435c4e518092012c7288e830a6639fa808c5c70aa91eb63d688150f761472806c5270c7214ea805c3b505851f1e3f487c68ddb013c40086ed0199401e2dd85488e3f1c7c24a46db8fea1b6c03b471f8f3207e43b7871e97c32f8403b4d3380ee401c10e47c58f8a1ff44054d1b8dda2004687c7171f011e9e3fa87a709c933a60b7809699bf0b7c12447a38f461c0e40087028c2b05e430a47ed90121fb430449eb99be27ac1d489dc99bf0eac1d68a648dbb1b7403b4ba183f21d963b287068df3200c37c4b9d8ec61b625c7c71b04012e16089814697032e0427c84fb09fa2e125c0cb81171e14145d04b818a0e14245c04b95970e142c5ca4b8d973a13fc5c64b7f8a02)) (q (ReplayFast.packedGroup 6 0x1ba48b4c133001e02e28b2c07300de004400a9164a2cf1b9405c51658172441c0985163822a04c28b0c4690819457e3f5915d8e0a456e37c8130a2b31ca437f51578ec61bba887c133221e051a8aac08b0939454e1908038a2a3026c067514f814203f407046019e5e3d5c300514d9f3e3d0e7a1838ea29709fc83383b5063a0c8c16082c3229309b411851478c8605041a68351228b09bc117514382163d925f5c0f901de2faa8a0c9eb14f228041d38af2a27f0284062513d87a203741e9509b8a0e426a523c4fd148d44ee4ff83ab15e144e632584dd09f2134289bc5731f3d44d608d8144a267027c0665131884e3482897cd13194a151c69447b98db21ee42b8512d8ae61a5a895c16f070d44a63278fbb0f9a1fa2893c12d0071449604583869e5b10b4796512384160872890c2af045d447e60e833119194476171810106213ef63198fbca237194c86d509f8742427c1ce51198b5e1a7288bc27f073d445612582f2a22705b40a840e581fe0392888c133221f1be438243358e960cd2864c3152191443614290e6a217097c7ef51098c5a1a6a883c6e70df9441614283a2a207191c35351018ca21a9a87fc5ad0d3943f62ff858109e1437e14290df20ad43ee13f83b5073543e640e880f0d521a9c2b985f50d2d43de2cc83a2a1eb086c31b8534a1e70c543f750f187521fc2877c5c30d5143b613d82c0a1d7086c19950e984560d42850c3b3063a428487250e787663df2872c3b3218d438e0a090b088c710fc2e28462a1c317e482150df83520e8a86ecfbf0b45436e34b86cf0d4d43663208f4ea1af161427850d5874606a41cd50d3814200e2868c5af0d2d433e26e866aa19b19742ad50538b5a414a865c22b0a793fae7f58360a193149432b87eea18f0c741ce46d58daa1a9a78bc5c51e2d431632181410985416e82d9044a1870a241cf505ba0b6134a860c6350d3542fe2ba8696a17b1b844024fe19fc207da85dc6db0de142e611d8e8ea16f18b482150b582e20542859c26b049905ce0b984c2a163190c1a650af82f20e1a856c31d0699419e1da906685730ae42d150ab82da0532854c6f90dad429e11585b70a85429613f839aa1470c7431450a18742427e14283d497c32f84249509d8f6a2074353509b8c8e18b479c50998b4e18cc34b509784fe3df284ac28721270a247e350918cbe173c35b4f399e7213c42bc85810d2e1b3c351508f8f7a1eec3668f2f0d2e15cc35150899e5e13c42c086a28ab3154c2ac85890ba63ed48448246a11b1b3c34c508b8ba6154a844c20d0a79421e1ee840ca10b410c2449031a062203a1c8c6991fd20e42304c7a10c11390e7238e4308b235e2841c17506fd42067d384f08c7b19f431e837ea0ff0fac3b78076a0fb199c83dc7c90fed41e614282f8a0ef1ed430450758152037a839c11f029941c636687f8a0df048c836c16f029941ae0be84eaa0d318bc2ae8668a0cf09fc1d050658ef21ec2831c3b307414186138837ea0bf0bd417b828304954176268905b8f3e1ec282cc2590db5415e142839aa0ab1b643a383009e7f3cfc79550539f1e1a62828c5af0d31413e13282570fe94136089904b82921c0c365504981520382823c65b0d6d411621e87d6a08716b434b47fb89121fea820c62d207f16b4815903d9f1e1a5a81dc10301c91e463c887b2a0631b4428e502b8942405621e84f0846b09b411a5013887e13c2803c12302993ff621e84f49fcf1b643a383029fb716b47de4fb789ba199a7c6c65b1eb3175435b478f8f1e3d2e3cf84d09e2f09d43ed447b8b2e11ea74ece9d0a8e3c5a79fced90cca3c9a796c3dd0821337e16787da970b15743334815807a404a228c68f08a120263458fb69007015c81d4305860a40aa2bbc5771eb114ee293853a900303e47fe47fd8a123d2a3fdc5bd1e591fd629290308fe71a5480a47f18d223cfa3f5c05117091fa629290068fcf016c66f461584e218523f2c68d1f191f5e3478fe68fab05bc1bf4787877a1e1a3dfc68d0f7d000621180008a9314942a4421f8082087a110c04104410876020821c87db010c1f643eb80860faa1f7c04307dd02f601e80bc817300f405c40bb807a02ea05fc03d017d05260288148828f01440a3414b80a2052a0a2c051028904ce01f81328197013c06540cf809e033a066c04f0199034602780d0847f014c11f424180a6090211ec053047904de01f813687e3010c1f8424380a6090a09ac03f026904c601f813088070154201440580aa1012200c0550801101e02a84068d4f1a34353454b8a4a152a3e1c8090f851b8640a86e08f9320543e4479b902a1e6a364c7e70d911dde3f387768e631f9c39847278fce1c9a373c7e70dcd1f063f387d68e8b1f9c3a246f38fce1bca3c0c7e70f011b1e3fa86c68eff1fd43ea47758fea1dd2397c7f50e5d1c1e3fa87068df71fd437d47718fea1dfa3a9c7710ea51e863e087a08fb71fa47ed47798ffa1fea3a5c7fd0e951dbe3b787788fb31dbc3ed47ab8ede1eaa3ccc76f0f311e163b787848f731ee43ec476d8f721db23b5c7b90ed51d1e3dc87468e671ee439947298f721ca2362c8030d891dce40187728e23200c388472b90021caa304c7f30c111f863f886088dc31fac30445878fca161a36fc7e10b0d01de37080768db31b7c03b46d78db201da365c6d700ed) (ReplayFast.packedGroup 6 0xf642a38402a0eb076c83a5275808a041404b446788ce11bc2d152738baa1afa938c62d0d310b9e23884770b450b7616e82e70b4549be0ec9006a4db132c0a3521b822a0cbc09942a184ae486a14dc29b0af60a82935c733048149a6020815d00a210ac885526782b2046c5d08144a03f11cc80f526582461b8a20ac413082a023c01880e2a4c711d4206526184a6082c110525f88ea41228afc15722bd497605582dd01c5496e0fc8f83026149662168475210d495e1708249005e038a92ac04308463f7a929c09f0195494660485471829493e2658c3ca49b2f5c28d8bd8a497010c7ef52499a52145c696524781523e92922cc550a36314a91cc59d2471490e4e189b1077e26ba920caeb077e2ac291fc2710fa948f69108c7d198e0cc4606523b81d62fe291cc2c322920b0205fc44b01ea02fa91bc1a70366310291ac32d02c204ca919c1572463044c0a2521b86ae0dca90bd2171a1610846905017a436405c64651238662448a917c16702be3062916c4370bd948ae71e824aa45303f405080dea44f03c4912c09d01714526293852d2291488e0e882f8a4434884607832b180d4886196832f18fd487e6318c65065a301290ecce10a36338a90dc25f04b231e290cc0430082320a90bc429084a3412699c20b1a65484690886d6a42b03c407c8bd6a4271b6c36b86e522d31be48b452118df204da907c03f0086304a906c3430f51482e690851b1a51482605080e2a40f481c65f82551951481e13182591925481621890caa40748046388c730a2a31ba900d2011a3a145c68f52018a36146469351ff9832146c60b51fd8e12051a8fdc093012a0e228fcc1470f4613828fbc0e91fbd47d664880caa3e703c404e80b9031306240fc51f1a2fe1c5a8f7c41b0dad1ea6293852d0f51300e6248c43065e300a8f6c53318d547ae0ac8146a3d301540288c32a3cf03dc7f351df9a6234ac3328cd6a3b7035423f51d788da453a8e8c4f92327128427950cb8a5214ac20842ff85960bfa600c43307ed2e5618685ea931b0d6c61144c1808e1302448cc7d0a66332a445c1090939216639586ca8f5309bc118456d8d422e045ca45519a2a349c2658c38898304840518fa489771904865412580a204946b844af9f0e1382254c5890b220bd2092cc0117fe01540298d891afe475c2a884a9024a19f48c9867e824b2ffc60080531afe01546c491d70aa212a409284af23c6363a257c4af0a5e476c0298d7f2302360c5ff8c0100aa36248eb8551095204946c9854500ce0194332856d0f821ea48e8814e895f476c0298d7f2302360c5ff8c0100aa36248eb8551095204946c983531af612ec6c791df0cca22444c6832f0656086c6b58d8510b212bc1da8629042a0c9a25dc0531afe2ffc60080551b12475c2a884a9024a478a254c0551b12014c6bf91d71b2615448ed8c0117fe184c31d863f23020d4c6c18d7b0982363c25484bb1b0e222c6b551e586a6473c8f0c5b71e9d477e6c98d871af615048ef51d780a635fc02a8d8923c2092c01991d7029d130631f863b23be19946c3889109820cbc6b551e382e2053a8f0c0551b1202540488411006a053a8edd1e323b605bc0b88d831b1e19946c951dba3c2190c0298d7f00aa36246008bff23b5478e8f18902a3a3018c033816d02e235e46c791d109c9478e8f0864300a635fc02a8d8918022ffc8ed816f02e21a128f0c14100aa3624218842d0126190c26184a5029d477e3328533131947763bb87a891170cbc299888aa3b7053c01a81250aa210428ecc1ff0e321be409951d7812602447b851d584d6092a8e9c11f02d6053a8e8c0551b12146c28b8d8b1b2210bc2349161006a45540a751cf841a08b289cc4a12271473631a8633143d3aa61918287073535666ac8e6305263aa28e5c6710cee18a28e4c5e50bbe168a8e3c05900ae07ca8ced19d0fed46c634f9029235a09a48d851c58de61c528e1c65109423ce2829d0532055470684686a28be712848df45f18be616242f851bf8d2e3e3c80951bd8baa14347e251bb8c9613748dcc69720e2199a8dbc033048d46d60b781508f931f2440250278ca2409a5c7c6db171d454e13e828122a546ce1368310a0f703cc17e80b90ec61d022a4c66720f615228d8c10f062146be7cf8583071d46b62e385e8a3571f6c3f051a98f6a203c34e50938c4e463484983a0a34f08ac2db82bc8f871f0c3fc51a582f6468e0868206a3433cbc7cf519f864204e41a6519d9e5e1a8a8cdc63507521a62865c5b721954666168823ca32f03ac0fb5195865e08728c9c16f0cf219cc093c14f024b049c09286288deb1e1437a5191a2fe1b2a8c7c1130265463619182870741462e099837323131d7437f518788320f64098876f07d546162a3823ea30716dc29e518182de09ac1c2517f8e0605128bec0f1007a014408986dc8fc71f8c270517b8f0a1c32240c3d907d511ee23d8480a2f301540288df08e8f173c35f42ff8db21d1c17f51778a363c9a794c09109d518f621b8095012618f41c34e9d9d3a3ca28bac145002a08f28b9c5d7079a1af23b7c76f0e0145c60bd84eaa2df06bc6d65073883e1b6a25bc16b20e512a625484b70c5144fe07e913ea2db1bec3784129825218a28b5c1130261457e089915e8423084411846e984ce091a039c07300de01d410e87290dfe))) (q (q (ReplayFast.packedGroup 6 0xcf619e8628a73f172435f539d8092011c1a84b798a462de29cdc5d10aa54e662e1908ca72f0e8c30d86be9f5f14942df823b1f5d4e5611d8fb8a7271fbc7d390d6a13b141c84e87e4a63f170c7cf51a1a34220127aacf5520251fc698f87f09fab17347ea519b8b9a466a9c8c26906214e3e2d68b78a223044c0ab9110a71b0f3482bc50d24e50f261e490568f171e2c977538b890a11ea9c4c50d0e8d4e1e1e5937aa70b07d40df538387963fe29c0c5d7079a1afa14ec5b30bda0a7429e537f8b9a0f529bec18f07a94dee0c790e4a6f31dcc3ca43ed8a660fb2831c31d20c54dde21486daa6eb0a149b9c3c7073d4dc618e9344a6df19742a9536d8c26186c341536b88761f6a9b4c5c50fb5156e02d805d0ab51cc611e87310e114d9e04a8248a6cb3cb423c5363841a09229b0cc9903f1062604e80f1031144468888144a6bf045409951d9822a057c8ec535d9f0607e22aac5250aa943a629285bd0fb51db63b6870a8aab19543f74217863e085a13ec5cf0cbe155210bc27d042d190632090e8a6b70f1c88650f38c9a43ca9acc09101160c429abc10701894d56138831087bf0f7c22250978762425a892c08d224944161e49104a6a709c41c353518cba15529a7c2190a794d3602c805703e13ed67da824aa697063c1cf534982de0e229a3c387069d3f4e2ec8fd2a68b0a141e383a2a103409c25085072102205a9a1c5b50bdd4d0613c831b04761d461b082d50e761d4299fc2851ef94cf62e68307267716d42f553398b063e7a99bc5a70c6614d210bc223042d4cd60c79333863a419a998c5b504fe0af27f5c23b1fd64cbe2ae87cea65b173413d83070b6a0bc41a982bca33709ec2da85a2a11b42347cf50f1a3363fa4878532b86da193433452898a4a4a22940c15f25014a8e0ac92a2a593058c964525b82be496a8c5c16123150f8e02e83e288a310f422851dd883a4772985c42b26154ae608d92b8a65305640fc517d82b245f2990c31b26414bee2e792faa60b0584982521b82c2486a96ec0ef25b949ee077927aa4ff03bc93f5277884a49da942c42d250949b60ae926ca247094c89152578202495a5cac5b517294c9e0af813089031074240532582ba463a8c2c2592309465612e9194a0d31924834503b88da40ea94fc17b252d4a6e07e929aa4bf05ac94f52398b1648e292ec1dd24bd47d62d991aca2c310bc8b0515181d24542890c26d2241413e327904e8feb193c3fa47eb82ae1faa3f4c64f0fd11f9e13487e68f0f1a443c3473f81da0c048fa873ea413040492e4125809e0492853c0fd24111d1e32f8746a10f1904853458d885a421a276c58d09d93e162168f849c83012472053238bb2037417c532184ee0efc1c752fb8cbe154a190c32125f543b618390eca63f3fb4408869a9fb3196c7ec514d840a080c04b457b8ae615ec8a6500184e2400298ec3f70062031298dc26d045947760ae83d909960fbc8ee84e2a63310bc2348412a077078c81d5317812a024c1238033029d4c56028815d0db5436611690d9045d4c4e12c85332623082c10f530f8c7214f281cc10101c6497481c40cf8026033a824c10308da0774824530d8bb211f2985c26502d21b6a984c5b50bd94c1e02187750db600341f551658b3216842414073a2ca01ca982c32f026d1bb638b800f0dd94c0e1659252a60316242cc82bca5ff040c07140b182120312057c0b1015e168a97ec63f25cd4bee18f80388dd3083437452f988da4bde081849ca5eb16b421e844e8e9b0c6c1b2874d071d3f663608fd8a1471a5485152f38bae0f3435c52f1a0ce3ddc401c19303223e9216ec2dd0202200a977c43b089d4bb6217840ea59744cc08d92ca85ef324438180cd001e0512177c2f70b320bba29bc80d0f8e14da78acd8d1e3a116478a52eb8b8e154a974c1850e1e1bda918c11324614a8621083d908ae4a828b5c15722d54b9e2d9853c8a7f16cc29f52e5851a08ca095c091011a081a094c12b02514b8e04d80e901754b8602184211fbd4b7e2188096a5bb027c93d52db807a03e4948c159252106260c480baa5b3073410351d783c6475a96bc42f08d6103296ac47503a2453a969c71d03f10b1604e80f5173a4afa15dc2bb0b220b120a4c14925a345ec20252cf865204ca966c51b03fd4b2e7a68144a4eb05ec93a52c989c6456c3d252c7840245a438c52c58b663d3a961c17d070d478611691e1046147c68f881f6a5834aa409952bf81ea112c05d52bd813a02ea95dc41b08014ae60ac8ba1028d4ade0bd80ff040d0dde0ad8265028a0ddc95ac75d0e1548c60ab915d24614ace135837ea00f070480352b1838e081a957c09b01d20332956c5b30bd54aae09892a98df24a9e38c81f68ec31b043b052a588621032951c11324b54a862678400a53f047c94ec1e102994a6e8a783c724114a662ea86bca52f10dc275507380aa41ca013c01f004e025a1a2c01d004a025a19cc345067218a294ac1d924c945a63b19168a313462409b52938116023c275529180a23f82947c437251b043424e528b87be0fda944c7ed0f963ee2943c65d08214a161ee8f2d081a4a0e2e88554814f057c8b140a5814a029c2d15281807e080438c871b0df21b6c0048130a4ff116c066527d85a2032a8e7c267239d49ee22c80cc8dbb00fc36e5279807e058c21386dca4ef) (ReplayFast.packedGroup 6 0xd2aa25c323050e0e8aa24c64306a20d3413790ae9f3316f47cc54478942337e28386511e710b4e1698cdea88b028c01c54438b4e3ef2a20c6430092011c1a7543f831e418a5c6cb8117194d1e32180870092011c04293469dff146477f435589a23f74201835522f60512363c6fb0d8e018c0994ac589f213fc562543d89f213fc5c54d3380a634ca7f4cfe90e69152632583ff0b7a15227dbc64b1f6d50ee1d58a02a1db16d487654398bd217ac087849ca7774eec55d54379d6214cc72f543582020b849c847e98aba1fa2583c3c128692b66583839315b115262ae8548a86b0f0c55154339e5e3f02a18c5cb08f14cde12e9336a1133f3c8444b779e762ddaa17c16701f21c7a42cc85904854da613c9368a85b194c355542b8e4e1d6aa14c6531ea9509e2d391be9eb314347ac5425822a4b060af92c0a847102c2a945838ca6160a403c8070d3540b681686f6a8434d647f9541f8b8214243515415887e505231cc6390b92196c29d541d8baa11e2a0dc479283310c42085417835e130a81ec5ad0bfe17d481e9014a1f33e8487c86a70f6a17fc9e5453b8b664ab45db853b0bd23fc67f8867ea01f16d480754158b8242029c5c51d07f24e2aa09c507207d50460bd8097086210dc23d540f8bf21a5a16cc26904260b64123540d8cb61afa699c2531a6545d6383872f22e9502e04d80caa81310d4025805702024002a03c3b526e54f3e0b18115279d4ffe0c79344a7ef08ec5b250778d1e41142509076a7774eec5b553e59e8a280a9b9c285031e4dca9e2cf45075a086c9e2880aa6fb43ec9be9066a77718b4591904310161de414e8af50c9a4f949fb93baa7cb18b4821880b0ef2454c1b393bb8cd64ffc5a05153876642b60a08feb8c8642b27a7c4a10a0a404a3e2d3370f8a42622dbcb9d244d113e2829052853b0e4c14e85b70c5a28fc7a7844f140616bc1d593e90d313d3e1de83930c5a1fc453d444f853a0e4c51f83bd1226243c2db862d07160f440a083b704562d7c2d38f4f06ce0d2410c844f27ca4cda227c90f122608ac5af855d089d3d3e1c9890f122608ac5af829d147e0ef41c583d1063619347f5844f96ca171c1db81410c860ca4331844f1e9e4d4c0aa816f02fa2d5c3618f0709ba36e48878dec9e9f0d241a686e90c364042227c5b5089d08ae1db8141210e08ac32083f322a5161608986dc853b0e4c1c586630b6e0a741c093f727fa501c1dc86c31d89113e36185ea853b0e4c2db862d0b9a0c6c348864d0c862d049dd9407140616bc13b8699101a20143c4854d28121b84291858516be16cc7a7829d07d212142278b22a80f198c361933ca7771a449dd9407281312845a65407a17a2d7aa02c27b060e0edc8d3540381ba2ccaa00c43d0fb54ffe26e8b56a7fb0ea453d53bf861a4efa7eac6951fa9470e27e91c28a17194428550f58b5643d28c8c053232116de1c98b6a845716dc1db8141210e08ac161864107e6030419045358aba14d483453fb8b56157487a87c320d14fe60af86dc9f2709e47c9902487bf02b41ef53bb874a0ea41d58a7b2776280a9fbc36d14f54fd621b849ca7e7084c12742df85be4e429f8cfa70fad135602a805109a94fbe0438049008e02141c383488f1710ec3c553ed89124bba9f5c7bd0a394fa67f490248f9342643e4932ea7cf0db450d502586364092887c113221d4f6613c838e8d9f0c1c1e844ef964e13f45944393872613bc7fa86cf27b24f864fc93c189fa27da367d3d516a914d63e1853487270efc27793e10c9a3e7c2b993c11fea1a84331831b0d860e4c36753e58f8a1a5a1c9c4fd16aa0e4c58c53e18c5a18bc3188b5d279b12ec53c53bb860e4eea367d33d146513be1df864d06364f849ec86cf0c5a27dc27789f08d9f4f8431683bf0c9a0c6c9e693e509de1b3c58d53e5a7c24f343678b44a79b4f341d4862d102e1b3425d904314d14f8e1ee83f6a7c32d549efcb4b167e205c7d390451641488e0e99222a7bb172c23e53db81ba07a289bc0f11fc11fde3fc87f70d9a3cbc89b50dd8b9643729b5c4fd21b547e60ae91f88aeb16b49b544ef8b5a0e4e86d90430aea13bc4028f2f1eae0e4a9ecc3ab27994f5e34885c304f21f6a995c63126553cce21e8f329e6b137479a4f55902614247aa45358c5e16a429a53c98bb24f229eac4fd16954f4e26e851ca7a310ac36d53cd8c9a4f329e7d0a902654f363168582a79713f480a53c981ba0bca79dc5031e75204e2e085090d55142e2e0850b0d55160e18d83bf0af61a642c18812a67309ec1794393a6720e4a9e3c5c70aad4ede13f8310a11b08ec5a848138af642322c1c8050b063d5c40951a184f21d7a367c6cf21311d7e3af838e8aeb4edc2ba857d23421a5a9e2c74b06654f0e29285bf1f2d42f629190bd21310cd619a880aa7830f0c98f53bf84de4c045ca50d7811a034c82f41fd901620143f78fcf21ad07ee0fd806b03f94ef60b7814ea77709ec8d353b9836a07ba9dbc68b0fda1fbc40b880b226d4e4e34786a310324e4c40b53b58fde1ec427853b38b420bd29b4c43f26d14ec606e81f0a75f1d940a54f4b9e9620629d6c0f9275709947f053a98b6a0afa89bd1370d2d4e9e2da82c08f5f0eac13b85af0f5d4e9628389c68fe30ea43f8525784d2495a9d1c0ff01c14c0e0769302a7433bc477b86651d89)) (q (ReplayFast.packedGroup 6 0x39c07b84e9040e31727a1cb5f14063d0c39a4cd9808e14b429580a9024200e2616c38b060b0ca41b483b9112e04ec30b85930b3a162c294860f298a1a0c2f68305086e30b47b182f305e244f424e4c2d8b3a162c8014aa186361d7e13b875e912f2eec51f485d83c204b21b4cbbb290e21741b48cd8898329eca488b5e86d304ec66388970c4a183c2608c2d06d251041a684b7023e072c0f08fa518ca2fc404c8165112703aca5780ca86d30da453d44c186d204ec66386250a4e14a4296860f00a20d6c0ad8c970496093c1758f611ec609445f88cb10696339c07688931542157c82a43698276331c44b85290a5a0da49108c97049e0bac7b08f6317e232c463f923d0e7e312c2608bcf0526026c83d473f813e1cfa910c13b198e0dac19485270a5a0d6c61694bb296202440b58231244152ee194813b198e149c294852d0a56047c910823119ce02542a3841119b952c60a681d7039607846258c6517e203ac92994af99224d0638b81f6912f016402d934090bb04ec29394af296239f444b923d13460eb41d4885d11a952c6a5792f1a5e22daaa57c13b0c4a183c0a0834ca7ef309c61e8547186526364c68c5e977714a429682c7049e2eec1e893f719352eee163852927ee14a429682c7049e326c1ea94af074a18949be852916ca16fc2938b5f058e14b41278bbb140609d45b587dd169a10f459154af8b3a1894296852b0742065c0ca8913121e00e29a0cc2d06b6325a32bc6570b7e0ef49a05251812602541c3512f812602541bf47a5a25e13943d286f90266494460e547fa9ba34424c1d4db18d904ee09d84b10276260c81094b129760e1a4c1c13b0a4e14ac4c19131885a0fda7c3cf87085610a468e4f87a26234a24c1d48729ae44bca57841d00aa1b0c33194d728fe405c09d85930c4a162ca6f85ed29ba09c4a708093097a3db40da94db02ce146c07c84e513063e1aa70c5270a560fdaa6fc5270a563002a6ecd210a8e328aa6dcc5f0a8e31d2a57c13b0a4e14aca57813b0a4e14ac1fb947f190a0104a6b8ca100a6345c215901702761894049843306fe344419484bd1eda30540de81a917aa314407a93cea903077c17c547f843204ec1f4948116d614de2d386330a6e426209dd47f0276264e19f87a88277149c5af947f0276264c1a0c175068151e60be867b070d04eea3c94d7293e14a409d94a90a8e2d9209dc5930b1609c42f6808700fe0254a3f85290a56264c207846b0275535e294852d23a9264e4c986230c1e536426154d3881e340aa54cd030a6632124c9d47f0b16164c2f5947d0bd2043c13886170c7a149ca69817d2996264aa3fd4790b3a1894293858b29b605d490694d706fe09c40d182bd074252a466d947f18fd535ea6b86232189536ea6994d78b26162ca6b94db086e17a2a6dc17d28f2164c2c585290a5a14aca6b85e90bd609c408793530496009c1a2807900724b7c4cd8cab0a8e3462a6bc17d0c4a183c33d8381070e09bca6b54799a6251e4a6cc67b0d85535e25a8350a9ab531c9a25479a9aa16742c5826f04e2323465f947919ce0af41488a02a8f3188c3079478a9ab188c30784c302ea43141bf54d38c46534630784c2a99f19ec1c054cd8a663222a65cd311a1a14cc64754c9a3da31d2a63c195032e3e92a62d3bb16d14fde9fb8a3e90bb1674312858b0742067c42e549b8b3a1894a4d54c383be0e829fbd3f7157553060b7802720d952fe0e78f64a97b2bd41de8abaa977188c293852b0c1e024c0ba83f7098552e6293852d28f552de6438bc70896320aa5acc6105223192a59cb6b27fa2bd2a58c5270a5652be04a83f6a95b2f3c66d844b19c1217e5e28c610526317242ec2c310be217440154ab845e0cfc1605459a8b2202a978ca7b121e164c2cd86250b164ff41d68af525e2280aa54c9eb16d5529e1d183b8a94b09741308c7aa947185c3078682a94331ec2998cb2a93f31e42998c9ea93b200c1d15019875a4062a4dc803074147b68f68c5ca93306ac0cc9032a43b487463254978b3a162c15f8307061a3ecaa4ac167171d524e04480810c2e188c312861d0c1e06bc0ce9036a923086c501548f8396081aa46cc8f19ae0cbc60f548b83760d2aa44c6170c46189430e860f0396071481b54878a522d92a42c19d0741520e27c8b4ca903149c5af413b834204ec0db9032a8ff14cc5af547d8a4e14b4156947b84da08ba2dbcc6b17a6313c078815f0b6d51e60dd84c2a48f321468b85331a0541f609192468a971924317855d20fa152aa3bc5910b3217aaa3ac0f128e7057c0fb547182164d52802c437200951be75c8e6d0526358a19ac3350d310d061a0837ea137128484d546d9b16117c789546b9e423c6422c8d90a8d301f40408fd909d5519e27d848927d74fac870cfa70d9a438480a4b858c922e122e7c5cf0cbe156a232c5cb0b1e11942f44fc39fa63f0aa32cab9077a28f2a31c43123c6518601a840c9c631454718545f898e132c6fe52df80ba4b7aa2ec16f24dd516e18a945989421552067c0770db61e1437880cf0805515e7e786032025515631a903e8feb3eec3e687f4a8a710bc20854518bf61a627ccc6551f311f7629185a70fba1cd2a27c8050d3950cea1988049e8720343e390f48d4b1a94a2785fb1e85513e7cf85f50d4946be32991aea89b190c374824704d6) (ReplayFast.packedGroup 6 0xbec3ad82f303c233f464f825500a600fc7b08c6b02be200a7b0c16f05e233bc2ce859305f61d6c17981e1040d33f607380f7040e31aa3adc2f119de1d6c07380f301ee03b45e98c6b17ea02840e580de900744f436b475b993e0bc4677816f007e342c893815502be31ac3aac1cb02a108f61788cef02de327c029803f058e08f4659825505962fd40f0814d005a037c07380ff020631ac0af92170dad08f61788cef0dde09c43ea8329047a1d543598d0c8eab09c47ec912a847b0b1c09d83d5047a07840f281d718d62fd46848c4f201244cc28191d885e305bc64f83bb05e21cfc1648bf5196604043aa813b04e20b1c1dd935506fe425c58347558ec24d4a178cc9f0e821d54659825505e2341407d830085e3343464f8755196609542c9859d07760bc40b78053007e185c68591270eb61afc40186d701ce03dc0768c6b17ea30f60e482069007058ca6c8d068eb71cb4377852b22c240ec6818bf5230a03b400888028eab3434138816f193e014c01f913d1a160dfca3c82591a0e058c36b872b0bce3412395c6250a4e14b430780f901ea31ac5e991211ed50dd612c8d0a86d314a429584c9099e341ca0c8d0282ab014c12c86d6800b042c002835b06ae30c48018cee800b00140aa8d0b0cca341c0bd8c3d1fe608f46189111035e304a11ec1cb039233bc39f8bf482ab05546858c830416095c294852b047a025461e83750eaa1cac12085470822340a11ec1551906082c0858005058e095c188828d187a0dd4a15821c82ab095c02985270a5a44848a48bd306520dd43ad8d0d007a179c682921701ea3f7a002cd0d047a00140aa816502b631ac6188059023e0da40e48ff2800b342c67e85270a522acc55a855d0bce001267ed20f047a011c12b80530b361674293852d06b60d5c6188cef00b2047c25b8fa519fa07840eb80b318d62fd4627912102ca402492992192175001668283670c4a149c296860f1ec20ca400280f901ea31ac5e9912103620d2a907cd0d0bce485a11ed13d0479402607580f117ea2f4c0f082e30142039c06f423da01231ac1b38fe5047a0d5c6778c1319060cbc312860f069e0584907825700a6149c2948a1b14e629d41718bf501d63f7c3ad83790aba342a89ecd0b224f105c20f907ba196340a804c3671fca08f41ab8cef06b630c4085900382da523a7f2c6250c1e51f41a69148847b304c0b082571906082c197823d0e561d541b94f6184ae4524641820b047a1cac3aa8f6118d630f47f28c1302c20dca7f2d1491ec23e760d78c6a9ec3341407c81651906082c90c825700a608f439592170d9530f6194914919060cbc61e400584ae014c1ba87550eb61cac11e80051e87485c7ef4cfd86b60d5c6188cef02da072c0a64c3d8656304c0d68cda985b06c466d4bfd839e3fca5ddc1b317a526360af8132912f52e414680b8912b06347d2473f8a5214b416382d10e7d200e294852d019649f4163873f849e327a2afc9fb0abe3f9a1b5c0eb01ee2fb21b4c04729310d1e614811f181504ee09d89c28537164c2ce873e82770da41a3829b0776164c2ce8a3f06d604ec39fc05700b60be21b5c5930b3a14a47b1914905e104ee1a392f115760a6c2ce85270b1614a4296813b06ae0dac63f8c97245613021b5c34706d60da451f859d0b160ee418390028277149c5af834725e20dac1b4829b077628fc09d8cc707720c1c2c9859d0a4e14a4296852b05e2092c04a8cd507ee22421b5c29b077616743128f9c86d32aec14d83bb0b3a18941de89c315ea244c4878368868f2aec14d83bb027616743129441068e0ef44e18af512260da6a6383a2868f28fc14d83bb0b26167429483471ec60bc418394b8868f04ec312860f29160d3a182c35f18550a6e55d94c5177628fc1828369112a1cfc48783470a522d942938b5f16d62444489856128fa0bec1d2813b0c2e18943078735101a15342f3830706120c2c34190171406225c2af898d069e29ec2608803180631f46438c0705360dac08a80f50db926360bb84b9096e4b7ca4f889106b64fda44bc13b0c4a149c3078cd5191a32a4260835b069e12dc61e48958a4e2d7c5b5830506d20e9457a831b0e6a20147ab838f04ee0c1c501473f8c2e183c09d867e8ac314a4296826904950d1e7a1805b068d0e464c68c62868f164c2ce83c720123d0a182c897068e15845b58369074a2eec2c9859d0a4e14a42968b5f15ea169c319831b060a0bcc1258251197e2ff439f8390860b0da444b85610c4a04ec182889514f630b41a38cfd07a616742c98fe50a5a14ac06c813900713d0e31294d4868f0d1c2b0c30506d20ecc53d43478c4a04ec1828895112e0da45dd86170a4e183c53d8347185a2d7ca628f610d0615847a14f618276185c293860f16be5314a5084b90d053d0e25c81ad23d92256a208894985b04ec312860f068e0d3a486c13700aa107c854456181ee098c09d86170c4a149c294860f14f62d945af94c5121a244448783470abe1a0c1a790550972059444843478b3a164c7f286230c4a14a4296852b1ec60d1c17982f107a603640f081db224d0c165b5856106d20e942938305076a3d0a2b0c897185a0ca4a6286170276183c341859d0b263f941b48bbb0c4a149c294852d16ca2d7c4868911121e2bd42b0855f076a200c11984c1268a31f463d836b20aa)))) (q (q (q (ReplayFast.packedGroup 6 0x313c0888015043a1cac5e9829710b91cae296852b008a511217fc23d1a0a001417e80d7199605841648bf506d21bf409786250c1e0bfc194834d026604540d48c4e85ff035c0978fe51966013c6658161007e149c29683530466327c14682fe859308f4682800506d21bf417e805901ae332c0b0803f0a4e14b41648cb30e56320c024907d189e04540998329065a0d4c1198cdb193e342c14682b702aa2f4c3b183748e570da437e82c9196608f4682800505fa016406b8ccb02c200fc197921b0266313c004801520fa1b5c0228f6717a60a4c10e42c980b2035c6658161025e3f94641832f243604cc6278111059241f2002c0d71996058407380fb01de03d407c8cb317ea2f4c63580050142072464f82e101bd0da611e82f106d116de134855f85c23eca1b4c03f047a341417e80d7199605847ef8053193e035c665852706d20d4c641832f10fd0da609786250a52183c7b1834e85fb105c20d907a847b035c6658161025e1894294860f047a313c08a836906520d3c0998fe50dee32cc64882fd17ea3d8c9818c9e85fb040c11e8c4f022a035c665816106d20ca409986ff0eba04bc312860f069e0bf4294918b1ec6327c150835b19de30c42af900318d5157e11e8c4f022a035c6658369065204bc312860f069e058409986f90e323f943954369847a313c08a80d7199605841b481330df21c642af8c6b0b6e1cae65980f703ed157e06b8ccb02c2157c0028561193d157e2af8c83047a313c08a80d7199605841b481330dfa1b9c659872b17a60a4c1ba472b9966157c641823d189e045406b8ccb02c20da409986ff0eba0bf43ad872b052230b2395c5270a52278c4f2872b1a151d6e2af859d0b1606c415e472b81ae332c0b0855d06f1157e086823d189e045406b8ccb02c20da409986ff0eba04bc293852d1fca08c41a98cb30122327c7b9835b06ae30c4a478cee86eb027407980b886d308f462780d719960bf40b0812f007e149c296832f065a320c66d8fe504660d4c15b8cb31a160a3464f8bd301e6014c91286e5224e1b6a11ec23d033a31aa11ec0d719960584097823d01ee03c40758cb317a62fd47f28045034a015c824907d247a34246188369221d08f606b8ccb02c208f40fb42fd84ca342a11ec0d719961c6c38e8745047a320c17e832906e90bf606b8ccb025e3f94659826102c200fc29385290a5a14ac11983530462342c1468c9f012a41cc17e8d030596103c2358bf486eb035c66587190df2058409b423d8e321be498240d7847a1d6c635815f01ae00fc6858cb304c603dc1ba859d0a4e162c29481a703522f4c160872b0abe27f242ec1a919b5200e04d80b88eb7067406b423d8b6e08f2164c08503aa053209ac2e320e9035e16480d7189e045437c813485930b2463583290f52320c19881b519b516de2f38d0c86eb014ca6b8c9e8593313c06b86f9014d08f6097803f0c461894296852b242e535c64f805305e20dd46598255047a31ac0af82c919de1d6c16382cb17ea015c40185b7008a03f4050803910ba037a2dbc803047a535c64f8375196609540299217007e2f4c39585b690070dd465994d7193e00fc02980d705e2095411e8c6b02be485c1648cef0eb60b2c5fa8057058e1be4296852b20ea02a4041803902224c9a3add21720a90b2612a80530592415211ec3751966035c178876317761cac912823c8e57149c296828d05264514641437581ae3d9ca6b8c9f05e21d8c3958bf50eb62f4c04d880318d602e414694b906ea320a401c72b17ea1d6c5e9809b01ae535c64f82f100a6485c6828763007e057c44b8c8325c6094c36d871b0de2033424481f88eb71cac5fa827129ae327c1788053242e00fc293852d2242041c64182530eb60ac40d28311189e0b1c04f81b118d6057c36d86f101951d6e29685272242320c06b86f919b60cc40d381b3189e31ac396c11513191cae06b82f10df2015c3968c830e5631ac0af875b008a02847d28111037a336c3e9c33102651d6e01f94d7193e0bc43968c8304a6485c029872b18d6057c36d871b1f022f4a396c05704e2035c3b185270a5a01243d4822f22420ca41468bd322d248940ab8c4f20fa30c2395c0d71ece535c64f8c8303662f4c1bac1b519b60a5c89142f19a0a03d407c8bd3036631aa06bd4d701ad08f60ce8c4e81af04bc01f8c9f00a6035c618815706ea44f436b823d1a0a03d43958bd2847b035c6188113047a1c1421b842f05e2341a395c6250a4e14b407d80f9196631ac1389121036205e47b6423d81ae30c438281130c2e189430e85290c1e08f468383e305e349b4681423d993e0dd489e87d30c2e189430e85290c1e05f468583e31a06151c27586630add035e377816f05e233bc11e80d719661d6c3958bd31ec22fd40f082e301be00b40a6472b8dde0bc4677823d01ae32cc401841704e205bc1bf8c9f00a61cb401f85270a5a4484641820b04a608fc68585471a0610c42178d071a0a058c39586d69ec31bbc11e8cfd81d2502a401c75b04e205bc02c94c1012e072c0f0804518d62fd45e9900928151d6e294852b011e0404087810717ea34145e9915108a61164a6940d785e233bc0b78c9f00a600fc2c9859d0a5214ac17d82550eb60bcc0f08cfd1006023c06b80ff0206103c6358d051a06057c8f7480382de0bc4677859d0b26) (ReplayFast.packedGroup 6 0x157c00294df1f0e14a49058a6723fe15546688a851e5a344a542c265015203c401e85270a5a015483986d70dca1be49938137260a003c1948c8925ca02e22aac0a9000a537c9058a6723fe4804078803d0abe3e1c025851b199e09942aa8a831a22015436b86f90b26166c8b58c3500b2076483e847d0a212a0e44b80048aab02a400294df01e249142aa811500aa1b72533c4bd0009290e131825b04c232349068cd4941b2f1c9068bcc85fb016417e49e181ee03c45e5498d82ce056461b489580aa014c650473f93d62d522afc1670aa30594668433f84a23ecc80b4305a6c2494a158c0f9247508762c9859b214e037c0d2c1e708f10486694924f1a2d036664a8305199102ce20f80f3023102a6054800529be12c4059819d036606bca708093012a10b47c380ff00ae012c30b85930b3a14b42958121040e00e40e781c903a2036422191e90d7e0a6c7d9813b0e7e329c4c68d1f1a4e30e46968cf9183609641af803d01ea058c82640b3815202cc00286170b26166c2ce862529be2fe40ce81b3036a538444b8be717e20e84047809329262fdc23e8207039607345f98bfb0d7e0e345c0845715f104d608d91f8815300140598be929be12f463a8c6f085230140d28bc501ea14dc054816102c6318ca048c7081530cfc62e85b718be014c63a825f0082012c36b86f90152458c62040a98b6e317c08080570a5a14ac054907d0072308c088919106be04d463341a5980a06940b184b118e1069602b852b0a5a012c0508039022230146378c75067e317412f86250aa203ec63085b718be082c2af82e3034a41f43f982b102661bf4393821d051a44fa158cc0518ba0ca41988c6505620ee20d2cc6718ba16dc62f8111180a188c3128c23025a0d7c0d2917f18ca1bdc3e9455f80ae14ac296804b014200e407e86230c4a429c06f855f112a04b22afc5930b3614a40f193648aa3154402b852b0a5a012c05080390222301463a8c6f08520cfc62e825f0db91546293852b00aa44c4636433f867e537c29b84bd1fc90cfe63a94df18de10a4293852d0a5609bc3d4920d045e0ca419f8c05007e12c463881630aa244841fb8c61085a48dc07d826318da01549e74551807e0a34214859d0b162f1416080f522d205542af8c5e8243015c3118625040e27840e4812c822f162c2c985e8816700140598117000a283429484531f0a04842a880c70a4e14ac0d983f72926023c04992d8941b537c00249ed877e04ea4f2c3b7045d278e0ab910e93c32254103456d88a6140c2b6458597aa117c5ed41178a52114c7c28c6d08b2045a059c0050166161444b8c6c8b0b0014a6f8584912b062c44a4585800a06bc0d980c7112e30542cd859308fa1554077804f0096149c2958bd501360fdc0408095086a344c0b1819d036a40cc628949b0222458c4f086fd051a1b9c05c45558a4e14ac8988d10816700140598117035e537c2cd83f90b26031c23e859d0a52155467885370ac251fc65182f905a2290a2aacc170b36164c063847d0c4a14a4296860f0a6e1f9ca3f8555199e3f94643834f065e2a0a2aac5291286042c02581b329123d9229bc5930b1617b208cc1570b09045ea6f8c6e816702cc00284850b360fe42c980c708fa149c294852d0a560fdc04a811702322e4208bc5270a560014242859b07f2164c063847d01660fdc04a84bd180a12c463a8c71177203bc02785290a5a045c5c981198496260a08bc163007e106c31990990a6e202c12f927900ee005c08c81170f0a100c2aa92ba816700142cd83f90b26031c242847d01de013c02586170b3a1894293858b0a5a14ac0d984b1033a06d40d780b307420fdc040808f01260254a4980390222278414682c11fe6523c0e686bf0276263404d80b922ae49ea4f0c6250a4e14a4296822f228e27844f18c8924f2092c80b49e393c6338c673825f24f127865df8c0f180e0a5c4f08a0d075227b24f1c33113c3299c54283ab13c126365ec8bd717b614542b648978a523cb242ec63323851d6e383926c8e7f04ec5c0872b96fe15b22a8cd1f08b2345214dc5510536131c2648c328537344c2678c36831b05b4803412f80b2048c395412188b6117c68840d7a2ae02e2002c0051826048425b8c31000a304c0d181af01ae313a090c12f000a304c023859b0b3a048402c816b023e49bc0f18fa5037202ca090cc3102421d6c6274121825e0014609804702420bc40c681df1f4a2fd4677805b0536327c39f875d86be21823adc005182606bc06bc0d718d50da602b90d285ff1c0c9a040d782b2001460981bb0372336c5e980f101ae489c3b192a685fb047c7d2423d871a2baa097c005182612d40978d09000a304c68385171f3904be0028c13047a341c0d181bb035e06e46278cdb18d62f4c0b3812e85e3015c66c42c98a5214aca29423d800a12d4609412fa3e6035e1468297052a320ca5c8cb2800b001406b8ccb025e098412e8cb31fca320a002c23d01ae332c0b080051862044c17e8bd305fe04cc17882c885ff035c66585270a5a0ca4197832d1906336c15b823285fb00146188113047a341406b8ccb02c204bc2c9858b01ea0b24099832f19063f942f642c980a2035c6658161007e3d0c37e4005847a341406b8ccb02c200fc02c82fd06d21bf400282c917ea013c36b8f6705fe320c197921b0266)) (q (ReplayFast.packedGroup 6 0x149c8908c8700d601b431285290c1e333c1a5832b153a49847b3875706e60a8411d8cf105c6287a1a3c06b00de0d1a097c02701d604bc2f38bfe8e6311ac3d2412f834e04ba0c0c00307d252a42a3949e825f015c02280a11f4a009c2db852d0a4e448407386170c4a14a40c08fb101c60b8c3f987310f4a04bc8eb8799270231e46428c810276151c3d4caef077e2ad23d2c5290a564bb23ccc0030e6214cc05080e70302038c0138fb1008a16dc30b85270a520bf48eb9381059204ec3cc8c1b18121e9460a479981423ec430b80e701c64e0409d80030a66015c0228fa5022216dc29385290f320cc40de8ce5192e33743d2cb830a8e2eb23ccc06b00da149c09986f70dfa1c3c393926104423114653801117060612398c731004d060601381810e63179c69841818a5a009c293912101421cc4229846d08d6039c0c085b70006185c2c9859d0c4a14a46228c431842314493b820b0d8a151c3c186bf07463134577873302760f048c241818a5a009c29391210142015c0228fa502221cc4229846d08d61e6431286170b6e01b4073800307d2164c2ce8529025e1b1435f83a3030204ec06f82c70f4a527c29994a924ee32042a3878315de1ccc1df82428f4b149c4e684fd13a51b160f082e301bd04be3118625025d060606e802708a611b423586250c2e164c2ce86bf074604ec0c085e71a31060602b804501423e9408880270b6e14b4293912100c206042f38caa8303000c1ec85290a8e49dc577877d030232041e083bf144d060600180430a4e14a410585330d8a06045d647998c4a009c2db80610006010c2ce85270a52329c6458c5718723454696820b07b214cc2a3927713ae2eb43be81e10d8a0e8c0c08b0c8e63028402b80451f4a188c3128143025d0d1e1a381468dd70f64200436b8e6205121a3c7090f021002013c0f701f2039c311862506d6278465b8057014201147d280270286069c097c1b90259009e02b804501423e941a38c29025e311c013855f814e1be438c81fa804f30a48eb8cbd025e311c02b804501423e941a380030b3a162c28b8cb9086e05c48658027196a127489f8cbf08a606f471e8c93014e49dc3c086fc800b0944131826504be157c6574003800a12c400144af81e2029c24bd10725790d3608a925a8153106c7ef4077883e3f7a038d35d026d000e1a6800300e234a412c94d7194901c6001834d095e000c03b8259092e0d3400294df01521bac651851b00e11baea6b834c8abf1674293858b0a5a31eca5587a8898b3d34919407180e201b412885270a5a535c6048bc9202e1ea41178329051a4b1a03bc497000601c40368251069a0014a6f80a90a4e14b49058c1d00ee1ea41178329051a13149638bdc898b0d3400184af80ee149c296912129ae481a24bc003069a483403bd4d7202d000e00284bd0005005e3758799092d000e0018a831a26005c054800529be347407c8d29245e306401f9073112d005e00285291e5a0d3400b800317b20014a6f8f870aaa02a400294df2402347407c85270a560fdc25e8093245e47fc8be8a85186e49bc922401781520014a6f80031a3a03e41a68f870a4e14ac25e922f23fe0fdc2168555150a069c9224003869a0014a6f80a90c4a149c296852b0c1e000c28d801701ee485465b84bd224206f41fb8351225d005e05480030a360d3400294df1f0e2a0c2aa8167095e00fc36b80770df21e143d584c5150a138c9228663002e069c5eb40179a224c9c8be8137002e30d41948405230251fa257c0a900060014a6f84bd23fd000e1a6800529be3e1c54185550152059c1b38a0d0006157c5c74003800a537c7c38a83141a149c29583f7010212f41a684af0152059c0258529037a526c9408c0f14ce000c4be88cd12e625e41d4855d29ae1e92533c5552929283600294df015214a407c80f7056232dc2db947f16a1225e38d82010151157e01f8041007a28345df4555a9ae2252262c0a902ce0014a6f8d1100aa131c2658d1f186a05bc9378c53150a12f460b44af800a149c295913101520014a6f8d2101f2482c0b38f871a2e01542578bdd007a2e3a257cd1700aa02a400294df1a4203e490581671f0e12f460e803f095d0d3600294df1f0e02a4293852b0abe225c2aa834d1a5234845ee920b01f212f460e83f7007e10b468b8055095f12bc36b81210df204bc0538c58869b001444b85550152157ca6f8f870a4e14ac25e834d19a2333c5e68c0d0a3603e401f83f7085a333402a84af0dae132c37c8c2b014e04bc624434d800a12f444b85550c2e183c34180a90abe537c7c385270a560fdc2168a67069a347460c8bd901f2069c36e811518a90d3631285270c1e19945a985170a3647fc5eb8d11034e06f49228ce1069a04541968a81153e2a4c96485a9098a1142533c0050a4e14ac30783f7085a537c30b8683015201546898a671a212a1608a86dc94cf199428d8b52912f1674293858b0a5214b4128889704c6099412f8259195e31f464a822f28fa48aa44bc2510a5214b466a8257049632a22aac555015203c400294df1f0e225c25e92811839225e00294df14ce155405480f1007a157c7c38897199a01545c74a678aaa185c3078683000a299c54284bd1831299e2aa80a90c2e183c341855f000a537c7c3889714ce2a163328b5294cf2a1468945558152) (ReplayFast.packedGroup 6 0x37ea176c0531bae0ba405685b31c8237441718d3d22f210bc2f293e31bb637ec6f782930a66215a174c5b501590b8e05685b5009e44fc6b742b19bde0a6e21693e2815b013c6b780531bae02b4080810305360bb42f6429b809e35bc0568103020202340298dd722f209342a785ec815b013c6b780531bae45e461d8c39053602b417382130562091a02fc05f001a002c004800700c20cc43639166856345e40298dd71876013c6b7829b015a11dc23582690bd902b60718031005e02ac0568f7926ce103a14dc04f1ade014c6eb9179187630e417482e105da0b9c2d183e10bda10bc2064173832a0c949a2414985c20b9c92b854f2071036601e804f23ed02668ca9159243501be07792e0803b05648f840158036005400e81b31845009e23487a4803b00540dc8015034e005400d806b00060fa431186250a4e14b4096801d004e30145f4811301da3184890856118ba532462f81bd18ca0cc4099915924c1009e0d98014803b0114296852b06d1005600d800307d2188c307802701e6007400a941718c1005604c801d0592009c074801b01ce000c1f485270a52036400a85610536308c5f48c7118ea317c4c18c6d06be132c6338ba305c647b483a947d241a06fa00ac02701d2006c00a85b717d22f9491881af17c5005606c8099003a0b2400d806b00de01b40018173053631c462f898318da0f64265840502921e0c00a926a853705e42f3902126a505ce06c8099003a0b2401380e90036039c2948c2317ca4fdc7b281d105362b2a06cc099003a0b2401380e90036158406c82a10c2e183c341817318c50a860d7812e82e714a46388c751306199457040d98ac20e440b980d90bce30fc1ad8caa81b315845f78bfd01b105ce307800307d2188c0b9421d99520d6c66a412f8c46000c1f494d08133007401380f301d203d400d80e700060fa4311860f18de30d45fc8cb70b6e328c0978ccf06b605cc68e8c35040e074404c412f8b6e328c68e8c3502f252fc1038cf103a20d7c04ccd1f09922ab200ec6170c4a183c00e861d0a5210c41f1401d803a009c07480f501322fe400d8c6f02f603cc65b85930b3611e40e88ff2803b026401380f501e632dc0748bf90b6e328c00d8c6f02f630d407386170b2614a400e809508623484a3f812f297e081c67881d106be51e468f86b717022b5a097c02701ea03cc65b80e917f216dc6518c3500060fa42938529199e0d6c56f8ac10a6652dc8a481411fc900762db8ca300ae05ec61a80030a4e14a4295840f003a400404b8ccf04da0d6c6438d2128fe14cc56f401d9a2230d430b85930b3a007407180e124464e0468f813b099e15b4499409981324a3c001812f004e03cc0748bed0e6232d41ec8c2900de114c2368cbd099e10043be86f922d612d4605412f804e03a40738099025e087210fc00307d214cca4f889106b6309210ec4370c2e183c2f3867f22e104be21b85e717fe09c42c58057200201e48574099804e03cc00d8c610bce31da013c01b178a06bc0138bd500060fa430b86230c4a1874294860f07c610c426140279782009c5df8113013204bc267800307b20d1c4e384fb138904be26784f700060f641fc801b178a185c2c983470b0a2ef40e786bf0ada04ea04cc02700362f145ed8099177a0744097800307d2188c307817b098504be00d8bc501ce081a04cc0271782026400d8bc501da2f2c5df806b036a2f3c8878329066245245e3409981de2f7400d8bc5177e044c00183d900d601bc266819d1786027c8b591870dee1bf43878777030a0fbc2988450804f006c0d78bc4803701bc00180f101d6009c0979215177a16dc5ee8bc90e622f541ec854700362f0410f8bc30236026410e840522f647aa10ec73117aa132c25a8bd8813304bc078801b178201bc90a80eb177a009c2db8bc917ba1cc45ea85470132000c1ec805701ce1894294860f177e08742658bd9086e40047f28bcd069e2f1c197835b14c5087e001873117aa0f641789049177e2f6c267821da5a21faa00dc0f1025e009c90a8bdd01d62ef42db8bc90e622f542a3809900ae41f400d40998006149c2948049043a261a00dc12f01e2009c0758bbd0b6e2f2490a8bdd0e622f542a3859d0c4a14a45e1801b01322f3c1d08aef071a497c5e8421d8a662f1a04cc12f01e2009c0758bbd0b6e2f2490a8bdd0e622f542a380030a4e14a4a3e8bc70a662d6200dc0f1025e2f0c01380eb177a16dc5e4921517ba1cc45ea854701ce000c30b85930b3a18942938529270a51f45e3853300361b145e883a315de275c0f186bf13da2b7a00dc12f01e2009c0758bbd0b6e2f245e3820b000648545ee8533177e04543988bd50a8e0f64030806f0086149c294809900361b244eb87850e2a078c93b8405030a14145ed412f804e03e400185270a5a44840978c87043a14cc690421d81f214b40138527224204bc64382b10b6e328c02b804501423e9408881bd19c201ac10e8cf1043e1c8439386fd054230d417e87d3182d0a86035835f22fd087e105806d01ce087c14680c4843b009c150827101f214b42939121025e321c15885b71946082c02b804501423e94088806b00da039c311862505c61b1488e907501be087461a812d051a079c7bd821f1a3e10c43908d1d0e0613240a342a1825e03e401382b10b6e328c0de8ce10a5a))) (q (q (ReplayFast.packedGroup 6 0x1be027806e906b03fca5f482d82ae463a3f9c1152469171e08185c68dd71064375404b8862012a02fc29700bd1fc607592528fbb190c85147d38c86467a1a5c64306950d463218350815b014405647c38d1642f20fec68f03f915d634585748f5f18d43f847a58c6243ca3d1c4fd1e71008693f851926c1004e22593070dca02ec0038013004102a607c80a88f33112c2a7479182ae044c26786c723f9021628a8084876327044d883ab1349088e00f93330762190c0a081931ea2088c7e34783a866410a3b6c01f0b3a52722c4c5890b1e11f23afcdf108b237d23abc05d00ae39146bb84591c7d1cc682287910ff514ee00f85cd1ec6197499e91cf1c82190c29d4721841602621a7c643069d0dd614a8374860b03ac18246c78de61e04066801308011b16089926c8d4b0f6420c83ee8c5709ac0ba833b06fd17ce01e80e90d95171e23580e0878b05143b683c48b0b0ffc89c456d8c3219f22b3c0dd0bb20f1c83c454f81e24af22a0c31506da112229fc42307d513d6020910a87c305740a34119803e04621a4c01f1fe10466800867e810f16cc987408582c6132427087a30fd501e600f805919d1012e8f18035082101261ac9232808f00f407892908043010c225842120fd007e08c8021003e219c45d8047009602140438386808f227448383e1008e01241a483a51fd24092025c4f5120e0f84319804b121e3f6403c88d709ee16d442488e511d60eac82944f59176046608c802080f31b0403c43479b5a0cc4755402190fa012c4878087010a14fc1c48901068e23d42a7801f0042021c27a854111f513d600f88670042021c2a2824909e9153e00f88670042021c32f824911f613d644e836d09e9150612390108a7f18ec025890f010e1b0432d8f5a89eb08ec72844519d56354414b8e5e889318dc87543858c9641da1b4c6431ea1012e025890685e319441c2404b868e0bc4025884906d211242288f45100a3cbc7e088b2889311241d6887c889309d42e188d70d1a1cd43ee880d087a1f1c27a84491e7a221227ac735101a153446b82750b5a0a7c10d887c86d3007c433804b11ae0d1c08c85ad0b860da442a88d104ea0eac27a43698096235c08c88490c66148c2d687af1132194c1e18f331191012e023804906d2190c02583b11ea1012e1b485b50a7e22ec025908711ae16b400f88f51b4a219a29fc643008e012402583a5273a0d249f7862700f219ec261436991ae16b429f82f106d243c443e436986d222ea29fc01f0a7e0f04433453f8b6a007c29f900b10c514fe1e1889c8a63171c9b744f587821a92279c3ab0d4911461a38888870b140435143698b6a402a178c01f10cd04663219022807719747ad401f803e23d401d804b2019022602881188107197433e401f803e235c48380238c66410a00fc451100a3cbc00f82f1010a020c04380891ebe0da417886530d463f8c01185c112810da6279894f09fa252a011c2f10ca63fd43538fe310820eec46982852645007e2288385010a007c025803b008e053c31d88051eae3f3c1788049010e197401184d90d06130c313837f1eda0e941d99321119e230446490451189008e0448023007617349b7840d09ea253c4a582f10ca6203c36888051e5e3f3c27e86a70a3e0da441a83bb03ea05fc9ed44f5807617349b783f905e2194c405879f09e6134425088ea89e71404283895e88a320147e788a7114622bc82288aa870b407442443338a0e414a174c43d210100ee01d845107c20bc44518393118213d4441892d062a0db431793c5203a213a01dc03b0c860214023804b011213ac2618627268d00ee279853f203a221422888ef07c214c427982f10c8e00ea022c36d062a0cca01dc087010a0e1485b880b0ef215a42b3862f003e053c02282e9007501164238f3510a100ee10d90b710161de43178047008a00ec02493c51a8a368c3358dcf062a0c6405b815709ba0144825453f89e625b2298d01d09e611441f082f110a622ac1c988c909ea221487a87c3265513d618e934689e7114427982f112fe426c4a744f3920e0f8417884fd08a218bc81f88e488a30f841788b53124e2674319896909fa40fc4ab43e1868e23d21aac5c123810d1e024804b0a7d0bf614a8e5a85e3243c17882fd068e4e344164347810a011c02580890c161142178c2fd0092012c483835505e2255c4a289691e9e1ed440790990a82262a178c90705e224ec499893709f2410448a42f187c2186417884f727020d1c41e42f1920e0bc44a7895f20822472178c90706aa0f84025862d0c3201242a082f0899b1374325866a87c30d5417e8085008e012c04483e086ab241c17e860b0c5618fc416938109ee13341788957128a262c1aa8968899b253c4af893b12ea0d56250942685e320b49c084f706aa258c49f89530be6407417843558d16148c84c880b100a203c3cf87791f9e1b442668933126e137432584a11f6e44e43eb84d30a3e19ac3f785670aba0f6c0ac811d06a913362d388e50be623aa228c61907c313ac26143918c4e130a1b4c4f309ea128421e891885fb0bf4416434789f620e217ec3cd0ec10bc62d385af10a90bb631691ba85d322ac442836d12d10b8e2d7875e8563016c02b85a10b2e0be2056c0ad22f216cc15882ed1bea014c6eb82e9015a16cc7208dd105c634f422589210a66) (ReplayFast.packedGroup 6 0x88e255831906ba088c08e84ad0c4e127c55d8b4d15ea29ec18d84f10f860e941d58b5f0c82280a18cc11d06322daa278c5ad2352411218cc11d12260c641ae811d0c4e22445a68b23208a1ed440789c3031e50fc83393e514f512ae08e8b6a878b07bc0f98203029d088e111835d823a2d02111c11d16d604741118b56863304745ab4223823a2d3427c903d164504761ae82230dc20c6408e865114fa13c4543411d8632088c5378611093e12ac08e835d04461b8418c83c50f4618cc2b28543201a2a2a2b2c4ab201a29fa2a1c49f06ba1b8427e9089100a1e8c3198611095604741118319078a16b41748fa10d3a170c35383a50776403444691cd0daa4cb44f543c59526150c31992c5153d0c661ae86e1023a1a1c313849f0c6a0c642b2854317322dd428085ad2086436c405880507763cbc351857d0b861fbc528831721be2c1218cc35d0dc21a1c255849f06320f14328861f09fa40f48068b6c8c3f40345cb43c58c6a1e8c1e285010c3e410c40588051e5e1a8c2be87ef062a403456a461fa01a2dca1e2c6350f462cd218cc35d0dc2186424f861f21322014797880b0f3e169c31a87a30f860c5418b8319166a140486d8fe30d4616e42e18ad70aa60fe426b84d102ba0f12370c22306ba0474255849f16a62cdc3708a9119be18cc8068a988dc318d466f8b4284471b84111866d06ba2d0c4798b191562141c7d08ff515d60ecc36a479b8b760ba2370c223166d19b632986511591088e1ae849f044617d43298651157a410c4028fcf27962b1a30fc651166a2c54278c4fd2079088e313811d06ba13c42558223166a2c5c80685010b5a2d14319909921b620141dd8f2f0d46170c51990df155e3fd45744223893e1e8c31984fd0c4e12b4255866d0c3e0edc3208fa111ee2acc1118ff50dc119b624f87a30c6613f484488050c32187c2d68fa10d3a1a8c7f183a50b7219b437086d50ab623f2370d00d15d919b67fa83ab13cd187e8068b1a8acb17d43288b990a8713f42a144f1893e2d2427e84f10c66150e79c91c3207a2dba278c61109564b145ad43db8ab6265a1aec49f0c4e0d749ea8b21093e189c1ae83db0f6a4f2c5a543db903a2cfc32886a70d463f8c2dc8b6307761864313855b0c1a224486a435d973e2ea45bd86510f3610f437087b5103a420435385c30776295c86f860c823b047424f862706ba1e6c32384a7095612b430c84f11036206440b881d1f2a1e7c3bc8fa70da21b8426e851f0a3a134426984d5120e121407c83f9083605641ed8543202a24ac5f08565209e19b22a1c6111716150c7db855d258a2ec22a1c5cb12de1294311861f0c2218bc3188bb1152a16cc2a1822510fa226443380ab08f9241e7a78b768f3714042838ba887b7191c33186e109ba147426884d307f2106c1ed8b8b27362eca1edc7d707b6100c3be86c30df245ac6e446e1975240545bd44f18c8e13c45d48507204e1a9c2e183bb14ae437c584839315b513c632385010d461a9c2e183bb09e2294c86f8ad889e3191c28086a30b023f8c26e8fa3211213c43dd87b10a3e14743cf80f92272134c20d815903ee1c5c38c877b0df2100c8b583d91b750d765cd8b71173e4f2c3da881d0f7e241c1dd85c3149a437c5808393159d04763438933166a12ac308811d0c5a205c366909920864b145b9411d8c5a191c25384ab095a127c5a18501023a1a8c402912c823b1e6c316864709ba140426a84d3211e134435186a70a3e14742b9857d02b2106c07c86970dc2202c1ae811d0ef248c40a28fb70cd636ec3848265249524ce316909b0c8e127c3d18b36925b02740c1492784e209bc15d492184d24c5c03c491d822648d248cc0e92449245601e80f31fbd243e07f925c8ecb0d640ff8765109d241e32384fd0d4524061d0918d0c4a0c9444c48fb8b0215f49da46a9960e28841df8a2886d7046c0c240cb89fa1efc35386a90f6a43f2008c265266d003e12a91750de2032c007801106d523d60e684b691df074c7f948eb81d24d8467e48e584da0d2a46bc42f08d64bda3dfc4fd103a203c3df88d70d4e1aa42fa85730d2e2b3a46bc4fd103a44023dfc4fd103a1efa469cfd916a52346133936281af4abc04d80d6919f126c8ed40a5814a0312466c68f280123261ad801c918b39c473585471cad1f66137837e8e931f643a448c18c6a0cca285c3c30a1522ee57183a914d122ce08d81828f1f0b343f8475582de1d52393d12306621c9c37e882c881f09341278095006e103a230c65507fe16f4282843f09421e3c230401f803e4012457c01f291122ae00f949a914f007c8a648a3803e4b7a31cc01f0c71227600f94108457007c1154899803e4372190c01f0641225e00f90009123007c84a4889803e424a442c01f206d220e00f903287cb007c1f24723803e1c8a30ac01f0c2921f600f8fbe90cf007c7e34863803e3e9242bc01f1ee900e600f8038812f007c04b450b8476142a42acd5b052639923e6c5c926fd0c8e00f8621064a0c8c13f90dc8a173e643e6850a8dab007c84a862721260e6c0bf83bb0da9214e2918637062a1fb2428c01f086e3fba427c15b02892126213942e815301540544085884e021229dc53b0dd105262db8148803b046c00e4847808234ca2a4c62f0a91210627e90f8907b1a3c9b448398c6a4f123e1c6330f85)) (q (ReplayFast.packedGroup 6 0x2fd607581f8802703d4009402181f20082457c1cf115d212628d8848919f172c4674bf1821646ca29dc05b0a7517ce02785f295db09845764bef84a64c423b6c6250ed90d2621b8348866b18d419a4b0783e24d34091803895f33abc6ee83591d4927b657c8b0689df27b42778b3286d7027c1b54be98c7619fa24bc0f5092d28662ec93b32619252e9f0894b14312e2e29585290b36164ca0d4227844e2e2a10ac05d2506102c10a49c7938e51b4a35491581de03ec6c0400f97d2003a35ec41f12291aee35d86bd0c3643da5f6c25d04ae395a5f2cbe51d292fa66fb8e9906b63b4a5f3c0eb01e234e25f2c35b1be52f8e9188dac8baf3fdc2eb4bd78426091a5eac15702c237825e0cbc11d812f4e30786250c4622125e5c15902ca37825e0ce790a8e3aca007ceb91d323b4c6fb8d8b01da056c0074bbd86be0d6c7644bbb9bda37641ab8de0977327e41d68a708233041c08c4bb3a86e3b025d8c6290cfe0cdc7ad4bad820204625d5ca851b5903164ab82f28147028c0624ba39ec6255c1a742cb9d520654165412d8c4a188c09646498c96192459d4b9f82f64ac25b6c17114ad2c1e5838b6d1cb2097c7514b9b812a3ca25ccce3918c6272c6024a5382fa294a159d20505652e5e0b28f88972709a44ab42c38b1616741614aa58b1616741604a97952e2a925c8c63514ed0ae6218841285530aa415c4b8d886a0fda5c5c63f23052e0e1d689f096ff21f423e4b0194be0eb44f34a5b9bbe3b0c1af8e7a94a747ec27543e78072219c1f34a4da8e629167c180a688c329145268a5b08c2294a542c15f150908468f0821116012a965528d9502b6367a583cb6d160d2dee23d84310881217ea64885f13f52dde00182bb179632c465f874d18f5218e04f8a62825b04b44314327864e3dba56cc0f900a2056497092d288ff014456c4215842a00e2220c5d508fe11ec220841096e71d1c2ebc5d720bd2dc617f91ea952f057c54b4b6f82b24ebc0fb4b6d84c6096c1308af91cc12c368b58b0b8df21c64a394b0795f22bb2580c52d0c512be612891e513a52bbe4178fe095db09741328e5c95bf0cb45154add865a2a2a56cc053009e35b256bcd1b255d2b5664892ae920f146428d8eba8dab1b5448342838b220a0c13d90d8959703d40748d8a958f00fc9084ac1a2da1fc255ec09b24fd2a960b0815f02ae373254dca9b1cf1200e6b188031b152a7e05f80b90136361a3ccce071aa21e647584345868a031254ec05b012d2a6e214815495332a64791841f1e252a66214841b1e3526c64d88a9901ea03bc69a4a999a8203a46ba49b181e203e40758d36925726c44954a9782ca05646cb4a9380ae03f404b4a8382822a0c87140b1886604240584a8f84c22a2a2adc5d30ab52a2e0b0918906f12a2602e842d012d2a1e4ab8f6306a12a0e1378350921b00fc13180f702be2432533c05b14cd2a060b3842b173929f620f808894cf0c8401c820d06a1298ea5780cc81630d140584a598a660a4c4fd407780aa01da038c15f00e1295e091814e945b1d8c00380b89457057c9548136944f05b407f8c3c94471aa451f49378df604c2499c9371265287e2188a1782e213aa508c35b116928365068aa5078628aa506c3bf0782288a4f6c4fb0a062d32162c4210589278635986c28deb116496e86f50dd5275e07a86cb0db6324437292af091202ea4eac2af26ad274e4e989d504c6095474149d593a639cc12c8ea293a7095c13282611ced27463b786a4819f013c22c841b019d273613293768ed7228c84546ff84d2091a1d7d35f071a1bfc3b583ae86e7055c1ac8049256a0dca165d0c30071003e165800e8f23106c22b87909397058436e46b98d6e074c35c49c99b02116475949c7a8d6116c22b8d88938b34e422c8d60936335ac22c8dc090ab09741308e5e80271084009445188a2352442a492b9b6235ac6ce8d991b52056c49547ad89f613743d68f4e933b16bc13a868b087e17144ce87db0f66203480985f921a1267630185f7237d262e250905d1e9d0e3e1d582770b5e51441c746398d8218e24c3c6351fb513ce13b84f292ff3d5c797831b077e46ba19ec6430679007e02b801e92fb083c1164979884e04d2159c59b0b2611f2152c2a505660b9a201c45925ba1bd420149759a7e0a4c70c4973807e484a4b6c10912d310cc24e47e382ce1f8a4b1c11323d5257e26581132591255e10a824a87c70f8c193841092a737f41af8e9e929f38246cd832f1c01252e9e08a1709f228424a2c6530c9e1944565494183d207b406e850e92570d6c96546e18dc224ac4ea493f9c5a3b5c28d8ed2927734ec6a9832f1a8d24de49b84fd0a022a1a49bca910a0e2a22499ca9b152e13e4547492ba74a272a17ecd5905fa0a4414b8d4e85fb0bf46a34907a2ee3c823d1c65920ed1d3614b872b8a6627ea370c6e113a213e44e446e18a0213f44e246d58a32145c78f46878d0e2c2c56e83bd14b11a1e3438a2d07862a9a343c3c1077e28921b0c65306c119065c08640864f00d401b83268c831cac5c68baa8b0718d41d485828c3f022c1bf4195864a06541ce457d8b7e4e522b2c36d0c9a19aa2a1c247095709ac33f435d8e9a133c7dc40198032090218cc5890bdd088e319903e823b04745ab811d164604741ae83190956088c1948635169a2bd49fe84f920a5) (q (ReplayFast.packedGroup 6 0x20046ed81bb243a0b0c63a920b0e9a321a400c12f241a377c0dd880118eb0b0c001852718e920066ef812f0376483416186630282167431283a100060fa439f8ce3295a20046704c89837604ba643cc890a36321a6efc1b9025d29660018527179e31fc52c8ce698c3006c63080f31789314e28883cb0a1d02fe0019225017e314a6edd24d1789376600183e90b1614b413790d89baf07948da4d139a26000a6e8c00307d23194a568bcf0312312a657cc6502ce338a63ecc8f108e32aa638c8bf11020ea44854c23995e529412d8c7c931b263461145519ba215446384bf780aa013c5fb4dd383c204b263acc5d18ca2f143a68c749ba305a40b38c62995f52946574c2398e205746114c2780a601446134dbd855e46ca239c47301b636f26e7c8f7120a157447e4dcd96a625dc2ae897a9b53164c2c58da8985730ac631815b184530ae0ac8165185537268e9834e88fb05c450f929708f91dbe0b892970bd11206992876f09012f8622c8be09b333c0c28d8f0697772eec1ac8d989b8316cc60085f09adb16441098d6c9b7b11d41f34dbb935226fc1b689ae9b5348b450b4281805e0094016828111312ef67478bbd1bd9344e20c84231a2534168db814c8597182c68241978596065c01c4da584b201da6d1c25d04ca39c26cfc03f008636f26cdca8d1a7613ec5fd4d9986be3a1269acd3514d1365ea61839a9ab32d9c53c836d1571296e6ac8a5b1bc60d6c7434d959e123c1c28a8f028deb3ae47598d811d621bd47034d778b22406a6bac45f226535b6814824e9ab3296c1ac83571ba50dde1ac866506ed34ee5a98d3b14e12b86323865315c1353e69b8a648e573bcc7318ee305fa1caa684d33907a1255e9a2828505de34244ab4d4988b644ca6a3ca2127ce28ea570c64f15c1351628a8e209a83093c126802f011a038a14ecae5165e0a745554d179a2e280a69fc26b1f1534f628d89789a770db45584d3795e20db45514d35963e0db45544bfb97f62cba699c3cb0ec134a677784cb1bd1187e046861e9a4f05b4093429f843616ac14f4ccb8a1e332a156c087055a4ab2690c3d11e110bb67db82ed0ff215e49f84d1f9fc63e8c5964d119a222daa68ec4a109f207f22b2c6310ac92f8620d8be0870b18bc1c24d1b8b6617a268cc4c7099e379a5ffc05700ba2ffa566cacd145d345e4f383c313b12b3659183c31551233629285bf11992a365378aaf06da2d22409c6511599180e3168635151917f613a843f0d1e17f42ff86031e62204a2fec43f0d1e404c7aa87b30bfa3c5a688ca3d07862ae2686c5af1e2d342e2d689f09413446488490ff14112b363298acc9a13174c17a4a578ba210249b741f183e2295c0f74d07a3a6049c682c6190985340e12293508ccf18b43334cf982de049a566c6471599118e168846299e30bec99d4cef82fe031c0a181f299d33ba477384c91bc92f0e2918bc299bf18fc96246818c361a0266ec43f1f2e3d3a66dcef11bd6132477a421984324b9a66cc7351ffe1a62668c1e908da07b2667c285276d33362e6830726851f563ea81ea9997190477a4bb18cfe0dec5d84ca38c4e328a2cbc0372549120e2c982c90905163e2c785970bd132fe32190b11973186c33f46118c22186433f4cb78c66511a232c46527b92bb66418ffa93a72bb44e98e6104b63a8a65ac0e9259532ce01f90a90fe5329e12b82611cf132965f380e91af1274e13189d2994722441d142278536089c5444ca18c4a52e41a84c9f938226d44db89b328aa26a2481c90309ba239a63dc9c1075a26a236acc9f0daa31ea64fc6d51c953266107947a992f001c00481849927027404f8d3885bb40bc2f285df05b932160868f6492fb473c4be45c78b964ab460040318b8e00c496b4c838b2216642f64c7b9c9e1454723413382c604ca636c11525d24d7a635c11525d21cb262fc36b238a44ca427c359109d316664c913298af169c9c74c5181f20072627c49909363dea624c15903ed25f64be82f294c703ac5314945928a1a9a2fcc5af0bf1311e323919d0cd1310e2809482987f2ba48228ae2987b29bc8228a68871f3d04366838e900f0df4403456d8c2215b22f0c09322a9176e2ed85e09877098c7ef486381d6218a2f0c5e10212029261ccfa9238530de2e08633238130d653783ad13ed1efe82287b50f7d30ce5aa8aeb075229c2618cdb71d8e0cbc7334c2d82064fd260bc5db182d30a600183e9191e32aca4694cb24c13096558829d15d53086a628ae9155e0e4c5a449df865e0a4c4ef4c1982fa1f7a60bc5e10b4530566f98dff0a8e3762609cf191e56151c74f4bff8b96120a4dec43725f126964d289bd1352086c4dd4bfd8006109420c8d16937b27044df89bb137a15743e244af80062f6c6398c1b18ae347c22584ae97f72aac1b68a6a979b015c02e847a872f0c941cb889897930c241858096861b0c34187809697871cd42d3883d1019201e1bd80968ffb3ea434d88051f9e3cbc3fe45f98b4e27ea2fac4fd1786201c3dd85f90bea4222403c807178713f428e4bbf979a2f0c5df8bc70e422f225d6d24116ad0b9602b8bac85b70b6c17285a286e73a946ee8dad06e63aba201c41b0805288e35494bd14450d4e72083b706a51b1e3f586c70e11274e12f826513a60d4c72c4b7182b2046c5b84bf9823647aa191c6250645) (ReplayFast.packedGroup 6 0x15442aa8233045e04e404a92f9110515562ce858b0582000c02183e90a4e2ddc6118a59058a27ec7f38055248d0dd6171852b0372068c29b80271a2631842ce858b0582000c0218527241a15543908b771486296416283031fce1d040b3876318aa0dd45ec47218b3a162c15e800307d2149c400452b83760b8e09780d70c2e188c312861d0c1e0b8c0ce81b3056636a495b888485c704bc06b82e31b5214ac0c08aa5018227b20c0c6250a4e14b40c082328a5704bc06b8da90b16164c91682e311561674312852706a20af442f920523d200545fe81a70a5630ac611872118ca30146208cb318c514ae06b906a85c706a40de812f01ae185c2c986230c4a18742c5860f0bda36a44de888485430d4406b83808463035c2ce862513c2529a0bac0d702ea4d4a05fc0bf177d087e029800b192a31e460480991889087613880d70c2e188c312861d0c1e44ac88e88848303376485840d7854214ac02e805b00b2087c31285270a5206bc06b867b036a42c473e923d111a223c43d8181043a4fda06bc6170c1e035c33f413b87560b8a06bc59d0462189410f819d074206cc08b86170b261d348a186b90276087c8a182a10a56016400a807d00b6015c2c9859b0b3a4a3c2298bff11de488ca3886a9051a2f4406b8bf28e9b162c295807f0b3a149c29682c1045e2512295c52b0c2e183c457874d0bce0d223a6c74d043e06bc118852d0c4a42c429381b3247208cc455885e915f528c3a6c21f0a560434118859d0b1605e415084370cf6025c403861504de22ac3a642c9859233923a6c2bd090514ae11888ab043e0a840bd86170b2618940ce81af036614ac3a690b11fca48e491e8ff3115e0acc35f9141126633923a6c21f09ce1852295c21f036606bc2ce86250a4e162c29682c10e9a42c411991410a551d362ce858b058219ec6ec89448a571894858923900060fa46588c0f18fe2f3ca5689df198d0a86150821e8593000c2938d2d17b61d3464542b38c2e18740e881cd17a508c60da821f856608c448682c90a56016c370805d17fa000c021804d00b2005461586d70df212d410f472d800631fc2998ce6843f017402d80590c4a149c2948fe5069e48f443d888d111e087c9fb8cd519ce247460e46e18dc2099412c8c948dc3335412b8ca88a571b841188a8f0bce0b2400183e9242e243411882b309ce13a445585290a5650644c68fe5247a18941a7830d179245046328c0f067e006c4c98ac68ac322ac7f2923d0c4a0d3c0018043002a30ac09685610182405c8a08fdf18ca303c62586fd0e592a3e30b860f121a19fa4f6c1a70259097612e8ac693d722ac8a0490d921a0b24159867b13a748340dc898385862512486c2310a5a0acc486852923aa32841948271059205f433d86170c1e274c21b810f069201e4451933d002a228447e886b130608ec5158c0893a70b2433d8116921b08c448682c8928b000c2938ceb1a622f7c3a68c8e921b05f48304483a28233aa118c2c906a614a4295800307d212d4a0c8bfd0c1e19ec1598625216227b4293852d090608cc1188e7d04ce0a3455288950d8204ec48680c10072044490f80030086006c4c993f91fce302a486ca7914e629b4319944714dd120e16483530cf60acc31284b5216214dc24284d90b3a162c91e82bd0d8204ec2418a79110222ac4f585f514dd217e5bb914114b11c86001804312891b8625a82c88907149c5388b55169e40644fc43538b16164c2f542c585220a545e342b38376185c30782c505660d4c2f3867e86a71c84360813b0b36217c0de8c61035214a429582c9056650645fe82c500060fa42ce85270a5a274c1a99207112a279403f808d27ea120c54782330652418c3708d2d18e632f468a890d18352a3e09d8bfd00060fa4296852b051a0ed454786e18dc2036c06e812d0072078408886a917324fe46084a8f8006010c6398cbd1326479a4f2c00307d2185c311861d0a4e14b430789e50421274e159859b10be06f40d482c50b3a18942c5834f057e0ee41d189d30c821b845ff848301b6374a4e9c663191632f46698a8f1835217e39082c905660b1436081bd035214a42959419090a13644de885e928b264c7f0485f97ee04ec27b8c6117fa164c2ce852710be0d4c17989450652418c35483d118ce28ac60849458a4e0d4c9038bf718c22ff473e88830222316a42fcc610006010c1f4859d0c4a149c2c58529069e274c15f885f0772264c1d18b8f07763d1c4a247218c2e183c162867e85670b1430b860f0cfe1b041628537059204ec0d481bd0e420acc5c58641095d0ace287851303ce0aca390c6251fca0d3c2ce83a307720a34a4b83070d52304464d8c81189a1c84664499382be264a62dc00300860fa45cc8fe127f2264e0b28c0c858b06a416489930cf6185c294852b0c1e0b14a6b9017283215545fe81bd18b60d2402c8015184f309c63b4c5ba02e000c1f4859d0a4e162c63082bf10be309e60f8a8518b50b1616489930cf614a429594190aaa06f4a6b90170006010c63b8d23183e316c5ef815f05892a3e1978a8e85930b24a51498d97ee16dc44a480198ba5324a5a89fa859304bc40081bb0372483481085270bce2ddc63a8a4318c214a429691d523a626340018043184e0b246898fe0990f2bac4fc83ab16a9200609781a31bbe04bc90680030a4e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18a667a86b31a49189631584788c473fdc0f290908c3b22fc48583ab1099185e32890270a0e12847a5460fa71210422fec62d2371176e5748ae720822b8a2e3cae9075627da2dbc5af1a15168ea1d8af48b3b44446e5459b875a280a2c9c4b7037d005604d80148b17097c7324587875229ba2bfc5c10bf90c0e2da8302864716cc191421f843e42c22b0c16f256505560aa937c8aab149486486de8aa30ecc7f545378ca62aa2296c5250b7e161a295cce91a3234a2191c27305c50a0666783228007000c14045298006349a293c00319f113ce0018d06895f000c5d842dd80060b72241c003182d11e600191ca88cf000c2ed439780060e5a16dc00305b5049e00181268553000c154433d80060cf2152c0030549029600180a488cb000c44c43eb80063f52057c003015d0dd6001919a86bb000c81c435380061f7219fc00308cd04a6001812885cf000c173433980060ce2191c00323910c0e0018f7685c7000c2d142d9800618a2164c3d9080907f60fe8698858b16442cc85e8858717543a393971e5a1684a0e42bf94660f0c55742b387e608ba151cb1b1f5a2caa0cbcea9032d0a862d985ec84bb18d43198a7284b718d43198a7e842f299c10b423180060c748e58fea843f184c34040158842005210ec46508f508562e385f0842305643b2418185b235b20bac0b51949017e049805e82ab16d4191412f8ba6340a096c2a31931048602789d6822f19641ae40bf817e4e4a06bcb0703dd033e07780ce81831a5448040bf8afe23ea039c61b0429017e04a876a804f14144c5401b8b5e13ca00bc41d12bd005622580f5002e4afa002d37907d5000e00180d700fa0204275800301ae017402c85270a5223a46e781208007005400281af037606e40018027096a179c06b86170b261adc00d8271241a313c16186410591009e00281af037606e401381412471006e8ef80c116a5000e00281af000a006c2ce858b03760b0425a8625002a149c2968003228e08ca001c59d0b160b04293872116ee0b2452c82c513f6000c4fc4027802a00140d181bb115612d40a092030e7e32bc6e840038006492428b94cc803706e4002c01b000a009c0da88ab00be3f9405f811680bf035c92886148037006c2ce86250a4e162c01382c103022ddc1a889eb14b1009e0d98004803706d4002c05f004e0014455801b00e63f9405fc5e704b901ce00280d704e24b0c097401b822e000c0218c77183e34c45ef801b02be10944c1914929720ca4146916902aa535c655402783520054002947d0c4a02fc1a7807300be14a429683b90eda1f9c370812d0bce04bc0ba8027178905d625786e10c4a0d3c06b85930b36006c4c9920508f20dd46cd8c0c825b000c0218c771a6232ac614801b132610947b38154817f01cc002947d002a017c0d4821d29ae405c30b85930d7e035c00186c318ee34c4655801b084a014c6134073800a51f402f8003051a01cc05f85e7292e31dc698948d0036264c2128c7c817f001402f947d00e606a4146800300860fa490b8307292e0cfc5df821f004e006c4c980be80e7001406b83b700e503066978c770a2e34aa039c7df02fa04ba02fc625000a149c2969121037a0d4406b812f240a2ff460c8230800b000c021859d0a4e162c0ba80c1058231840c0872116ee296416289fb00be10940028533178e301c181815f0e8228b48f3405f858a323460e8bdd223e096c02f815f00e625ca060c17501ae000c1f486170c46189430e85270c1e03048588211018218940ba90b10b3a162c15e923d1156149c53991410e5903060ba85930b16069c150818104de0304061812d025e48b403c42a182ea1894150417582ea035c15989e482eb0d4c06b86c3057e05d400a85930c2e18941a783b91f8a0b8a1bac00300862ff444a86d70df2458c601813685c7035c293852913490afe0de86230b16035c00183e90c2e167430e85270c1e0edc15f821184220ace5cd812e82eb162c2c985ed01ae04bc21b906a804f000c6378c0518c60584009401585c6005401381af036a06740d982b30bce450c08bcfe51305009e08b82e3002a18942f38175096a06e40dd81a323be22ac01394b90696120a013c02717fa263491c83290fa6220c2db86e10006010c63b8cd700362e5a0bac11705c63f940ba8983022e0b8c2c58175002a009c5fe898d01ae164c0d385610ede3f948ef85510006010c1f48c7719ae34c4a65801b1b461ee20bac1a9037a0b8c3128015021e035c30b85930b36188c30e860f06ea04ba08bc2e3002a05d42f389d305c6045c00a4175802a0b8c0dd811788fa04ba00ac015036a06cc0d782e3033a0acc8a18fe51156097200ac117002a22ac171800307d2485c3128231037205d412ec00307d21894293834b0586450439694ad163508c606b800307d2189429385291fca42c491e887f14ee29e453a8a73299215743e2801b1326335412e8c1c82eb438c8a4411785c605d408b827128f204ba00ac2e30a5606eca3e81bd035218941a7800307d2485c08b8231051a525c10f86e11912481400a8171216a053c0f181111362316a00ac21f0006010c00a8a97017f2e7405f452b85c609c408b9479191111f60878437112d0dd64de93f508fa2212171c2e3035e0b8c25a82e303723184295859d0b160b040d185270a5a14dc0138d1306ea) (ReplayFast.packedGroup 6 0x3afc0d58e2502fe06841288091011a050c0f588d7227e3ae428c8ad9044e3ac20d5c0a300d607046ee820b1b02073c757884f0e0a1be438884571aa206c40d58eab0fe636b222bceaf00d6377404e85f28417028c0358ddd02b607041b38251011a02540d98d5104163afc0e98eaf15f2213c65a87050e12114c3b180d9093a4b8c1d7c4871d71082e0358ddd035e36b444c809f02b61fcc19686f713c631b464887548343082c71288ab0342381c04e803d01463acc1058e2500d6377408d83af0e121c14388815b08ae03a46c081cf1d5e17ce3a0889888af015412884571fbd0ebe0358ddd02b6213c0a38eaf099e074c75f420b84a2028c759820b1aa2015422b80f1007a05947f0420b8416377405181a11c0e0bde0b281bd03723aac6d6832d284a03ac4808d81051a07841d78eae84173acc0518251012202540de81b91d5636b41968add13c6198c26584eb1d7906861058eb3034e354417b8e250342115e20e84190e5e3af217bcd511bba028c1b382f71d7e077c57c81a317c50bde0788ddd099e0bdc0ed8d8108be4abc378870712c60d1e0d18dac85ef028c6ee836715f22dba105ceb3014601ac0ea81d91c4a360475f816508be069c56b8d508343028c0358ddd02b60d9c12881c3038a071c6c08af91d7e03a42f9845f05ed052e75989c908ae074475f40a39d4a1df471280a31d7203e40a581a104de397c020808d012a024442b8e7900a6094410586d71ece069c7038347097a2eaa1a3ce5f176649840de81b9068d028e0a5809511163a940a5823f0efa028c71246cb833e381a051c45304de2ecc75881a11cbe010404680950122215c73c80531d8209442e58b950146240489f8e071b0244cc37887710efe1b6c93b857102b2059c75986631bba287c75e423f92da172c40041a19d8210a4212841f1d723ac4759896d07ba08520a5cea50efa38941378e5f0082023404a809110ae39e40298ec11aa2052c11f81a11d7e07940f38ddd1b021b2c2148425083e3ae4758888f1d651b2e0788251011a025436592db19223ae4957845309390686752877d1c4a3544078826f1cbe010404680950122215c73c80531d8209440d08ebd0e4a1094397c4b11d611c961288ea5011a025404888571cf2014c1378e5f00821df47128d5101e23f8411fce25041705640af8ddd23a636b20a5c77d1c4a3544078826f1cbe010404680950122215c73c820b00a63b041288eaf047e36040a58ddd03c6075475f8e0703423af44c1897f02be36b425c8eb112e61b94392872f2625260e2148425083e3ae47588eb308d60f74952497f81e239e40298fe08343059c2158517171d052e128808d012a024442b826f1cbe39e410580410efa38946a88eaf047e36040788ec102b20d7c0d08ebd24d21c240a585d90992381c0ee8ebe834305647578d5101e23b0404680950122215c73c826f04a206846d6888d03ed068672f804100a612e475884251fbe1b5c3848f670bb24c4c70381a108a125ce6a892270e5f06ec228423f81e239e40298ec101360b4493e86f10e5e466411f835f0a8a2f046ee804b1d7a24360b393d08efb06d40358ddd04de397c04680950122215c73c8eab035e36b439381b308a11d5628292ae838301ac6ee811b02262254703412b9b5a105c21b8433085e3af47588eb302c60f6422f84c70802456c3be406b80d60674703406b82da289c03581cb2006023c8d18eb9038206bc6d6812b0eaa3a940b08d81020a3544073803f022a24348a882c7036a3aac91a86f91d82341454d490d835e36b403586f10df6243444c41c188a62724a30814c80d7289c6c081af1b5a05b47579113038207347038ebf022a027c10281b51d560e340c187130e2a1bec37987f31d4a01ac22d845f1d723acc21788571f9651dc177839f144501ae04f913301a201ac168935f1cf20ca4959495f836a0e7215fc2bf169925160758c5917e91e9e38d83710f4d24761328076921b1fcc3aa8ea4920303c40758d51227e360247dc1a31c0d11369718cfd255e026c223844d1e2e02e2477cdad022622be07c925a915706cc6a84899836a3aaa44ac1991b59223e234858c911b1c64442c6f922d5220e07c80eb1d72007c6c044218836108475992591d6121ee0d38d5081c3039c07c80e108da3ae242fc15902be377425b8dac9003331408484332676200240ac1b91b59200e0d38e06900302942d9931c8ff748a48178375227d000e2da80028fcf24546a447df9596200c5658a9e8fbb1a1479f8b528fa72c745a38b591676148c3d147c589921f8a3afc75f1add1ee628d8ed48f43146428b8ece8f1b0cb4888476f959620520c8c3250322419a3b6ca71091213ec9f584d921c21e347d68a7b0eda29dc8208a6c8edb18ec360808314ea1fec536476b8ca64daa3b2c17920c1041e0838dbc8e9b3d8c1068f8b26dd1d061c688b28bb3046c1af8144859b0b3444945d38bb2174c7c244c586be131493e473f9bea3b441ad8e968e5b00dc20647219afe0d6c6b8456386264f621fec3fd0ac644a2370c68b1a191b7e1d68448845308a404344638caa118a1a7c1bb069d1afe3488f928d6740448e792e68af70f0c32993988aef15ec4bf944e88c70ffc2928691094210fc3f6928923561e3423185768a5b14b43da90448d031ed436887a123a2147c28e8c511fb9)) (q (ReplayFast.packedGroup 6 0x3ac6618cc11d72069c6a8809b017602e447592af0b6209d422985c508be1e2c7598423085e138426484131bba188c320401d841637740368e2502b203ac109806d04163774712815901d607dc051820b1bba046c04f818304f20dac00e832900da38940ac81c3077606b4075804f0e2e1c6438d871d19221c0c7b38759019a2fe404285c50cb2128418d82210cb2171475287510686052c0208e5e844301b47128159058e00846618cc1119239e47cd82470dd21ce41048e5f10aa1fbc110862f06f100760368e25041637740ac80eb042600840d6806d1c4a070c1058ddd21063a9405182270b8a046c1dd809f01d60dac0c1843f04f20b1c0368e250042330c660801d119239e47cd8bd70dd21cdc72f8f41070640942d28299074a0cac15e89dc844f01b4712820b1bba056443142138e224a9a105d1d30359070e03681ad02fe031c8e981e8835b01b471280eb1b5a2c2c6d6806d014e38920c5c06d1c4a03aca39414b88a608dc11c8fdf0d92105c1fd83d7081a3aca068c28d056e489c6a840a380da38943f880a31bba05646488717232d028e068806d1c4a1fc4648871701d6028c08f93bc81a301b471287f119221c5c07580d0825710743f140d1a8e636b2051cea502ca07da042c159226901b60358ddd010a3afc0e381d103a6381c6c08eaf013e04ac73c835f00da1bc437787070e2248cc6d68741035a3aaa036c06b1bba021475f81d1038e381c0e98eaf014604ac73c806d1d7a05ec6c082d105de027c010925319fa034407389151aa2228c75c8eb3086e4a5c1ff92750d3e21ca036c35f1b020b440ae84cb0bb23acc38587090e661bcc929806d122a090c75c8545263104ae0428ebf03a60744095814b04263fea0a5c05b0042229c09582c7014601ac6ee80851d7e071c70381d11b02074c0288021082e052c75e84cb1d6610bc2168eb91d823ac448a804324a61bc498593151d4a097c69f8e5f05060bd20a5c0851d7e074c0e880210256175c21b84311432143a095c05b010a3afc0e88d81038e381c010818b1d7a04ac1248545029610dc21a8431038504ae0428ebf038e074ca2580851d7e074c7578021025609320e1ceb31d723ac41ec84028317021475f81c71c0e01ac6ee811b03a63abc010818b0e12213c75282472166512c095418b814601ac6ee84cb1d663b040428ebf03a63abc0e88021031610bc75c891524d21ba472f418b83a6071c0c582468343360422984692266245475c418b806e512c208812b9fee288a051c0851d7e071c703806b1bba046c0518ebd07c21c140958eb912f207446c087090de6027c48a80cd09120682095c0851d7e074c75781d11b0204ac02d818a825704ac0a5c021114d04ae0358ddd010a3afc0e38e070236028c75e83e10e121e040e88d81013e01440108417086610bc7588eb300860f6416486c90a8a2f04104824a814701ac6ee80851d7e071c0e98eaf03a23604010817b044e04ac08680a28257021475f81c703a2089c010812b00ba229a095c0851d7e074475c891500d637740e38d811d661bd40a5841b0d8e12e46d6408580d6377401080851d7a05ec0958d8100ae03fc00f88a3012e3ae47598435099e3ac495087850e1a082a095c0851d7a01ac6ee80210256133c759805d0862229a095c0c70256021475e81c3044f10dc21a84310de9070e01088a7025601ac6ee8e0700ba3acc22f81c30e12082e3f5916e83871bcc3c092af25ba1bac6a88eb9047e3ac2095c895038636040958eb908b624540e28eaf010a3af40bd806b1bba00840ab81130f223acc02e8431114649d46a892af0de21bec383884f1d4a4b3c30f412b838a3abc0e18d81010a3af40bd806b1bba0084086843701472a7404b8e7905de0b443ae4085814601ac6ee80851c0e07fc75c810d0992046c1f087090de61c1438881b31aa2115c41a8d81255e06bc229812b0939028e0d780a283ff132428a897881473a940358ddd09920214703811b07c21c1437c8dad0fe62262042c0a31d4a05e40cc81c51d5e070c6c0806b1bba13240108dad0226021475c810d0256025c54e818b9cf20bbc168886e81470714757806b1bba0d640cc8be280430084035820a80430dcc75782271b5a062c75e80211c0e028c0ff8ebf03b2377408983771d8107fe0108e070316389405182271b5a00fc75e81690a2e23c41d781d51b0203ac0ff871b26163b021d7c18b1d7a389428b837301460d9c57c8ab086e7089c6d680a303163af40b480211c0e07140eb81df03b638946ee8ebf1b02132428b80eb1742258a113c02111f5062e0108e07031621ea105cddd0042381c0518367038a06640cd8af91b5a1e34755418b8042381c0c58ddd033a068c7128dad03572234a3a418b8042381c0c591e283431d8c38881b31aa24b8c6c081cf08ad00860d080a3011a02540d58e2502ca082c6a880f1044e3afc01088d71d7214640c481f908961c6475886f9097a0bde0538dac8043389404e8d8100423ae424e845314c5089e113820b1aa206ac71281a104a2235c0f18eb91bba108496d4227835638941058d5101e200f4051816504a204947f08d811c4a023404a8f8110c61c642298763093a0ebc2a7420b83563894051836704a2082c0dc82f7037a36b4755832d284a0dcc07581e71b01082e05181ab1c4a082c17b8ddc8417) (ReplayFast.packedGroup 6 0x2f9c07b801d014635ec05cc727051a0d12051c02513a9021619480591ae205046b5882d0dfa00fc0ac805d1b12016c6bf8da51b2501b620c841d1b0e12e46c7406b80b6016439088a0809f0cc44164049899622a2010c05320b100760108e2500d637740248ebd010a132c759806d1d7e0674703801d0146013c377401d80da3afc00e8510814711d40d0404f804238940278dad00d622146ee4085809e36b40108e25038201ac6ee87eb13c61c140ce87630df21c440da81b31c0e3aac6a8809d0fe61d044968ea51d5e0e9c41a89191b0101b60278dad00923af40108e2500d6377400e84c90fd61c1437c819d036a381c75587f303fe3a946428eb8809f00840d78e2480930084712801d02f6468c2f84021803a012470380211d7a013c9328ddc809f012470381a31b5a013c0d58d50809f200c024c01d198a012407c80f101d63ae46a887fb1b0101260108ebd096a29346d64021814636b40368e07022a0084027925b0a363ae40368e07014636b4010804f009101b605c80a31b5a02140368eab09b20074752832d137e087c4d440b9817602e475c40bb803a146c4dc40b98042028c6d680b90176457c6ee40bb803a41ba05cc01d20de14446ee846909963aca051c8fb028206e46a88021009e01b4755801d10be07dc38c876318f6489a042c01d0172021470389b9014646d46ee4085810a0d1a05cc0851b5a0084027801d10be3a940fb882f105626e438d814109be1b6c1b889a88147046c0428dad003a217c26e83e103721c0c6878d50810b00840278085007e198c00e885f1372137426f8a2b15de457c194825126923772027c0f1009e3542042c06d1d562b7c752406d837636b40d48e07014e06f46a880f1003a217c954404f803a03ac6c080a101c10126010801d014e1bdc648851108a611b48998d8080433afc28b89b9003b00746c080491d72235c0108ebd009e377400e8d810146381c0ee8ebf099201b47128517010a3544078812b1d65028e00e8d8100923ae40368e25010a354407880211d7a013c6ee81590236235c75982ff24d9012604280490ec6008475e804f1bba00746c0806d1c4a028c70387991a7a07fc2658ebf24b23aca051c0211d7a109c0368e250a3602146a880f1009e377400e8d8103ba1f1475f408580423af40368e25010a3ae428d80a2810b00746c0808500423af40278ddd0996235c75940a3809e37740368e25037223ba042c0211d7a01b4712804f1bba056405187030e2e021400e8d81227e028c3848781047e235c7588eb30dd6114c99e90a68147013c6ee806d01723892024c04f1bba01b471287050092028c05cc7eb17f21b2c6d640a3809e377438c80211d7a01b47128159003a36042658eb311ae021675c80f9259901260368e251aa203c438c804f18923772010c06d1c4a013c6ee815901461c640108f811aa1008600e8d81010a01b471280491d72146475f81e7009e37740ee8e07023605640518705028a2be40be8eaf0bb239e421080f900a2008407e8a93114610d47608eb100861b5c12f8e5f0e9a4b0a051c0a30372028c3b1801d1b0202140368e2500923ae428c8ebf03ba12e43cc40a38df200746c0808500da38940248eb90a323afc0ee82f71c0d01260368e25009e377400e8d810042007c0bb817d1b5a3a9408980a31d5e012438287030df21c5c91a947501723aaa051cdad003a36040ed81e71c0e3afc46b804f1bba01b471280211d66133c3f589e30e161c14194832d065e1ccc3b18eab1cbe03448e7822d1cf2329c104835b17820902042c04f1bba00746c08021010a3ae400f817702fa36b475280a300923abc46b87eb03ce3acc2678ebe8147013c6ee8dad02263a940368e250e0a1c0c37c8717246a3aac05180f1017306f46a840a3809e377403693291c4902160278ddd010a36b4089806d115e3892042c06d1c4a03e40278ddd02b200746c080851d7e07740f38e071d5e046c1088ea5097207e4933871906be1d8c73c87990c5606dc1ce823d1d55021647d817700da38940278ddd02b202146a88189089612e47584085809e377400e8d8100da389401080fd1526228c21a8eb31d62133c950917b17f1013e0278dad096a013c6d6801d1b02078c75f81d51c0e01b47128ebd02ce145c0428eb9014635440c4844b097a3ac2051c04f10290216042801d1b02078c75f806d1c4a145c0278dad02d6015c0108103012e105c2178eb3098e1f8a042c06d1c4a013c6d680f103723542027c01d1b02078c75f806d1c4a013c04280a31d7a145c0fd40a380da3894010817111050216027806d28e63892027c06d1c4a00746c081d5148a381a00ec06d1c4a0074703804f03ae377407581a3161a36b2027c01d1c0e068c00e8e07009e37740ec8ebf1d5e01b471280eb1b5a062c38b871919221d8c0d481a71aa2026c67e92af017249f4163845308a239e4320862311a1013e0368e2502b203ac0fb87170e06050c027801d1c0e00840d18dad02264b0491983291d162be2027c01d1c0e01b471281a71aa2026c0278ebf03be3abc0ec8ddd1d7a059c07581a3035236b47558113098a224c53192c11cf20b1c22983310a1e397c7fb88d0809f01b47128ebd02ce0074703851717ea1c5c648804f157a21ea027c06d1c4a3af40b3851717ea1c6c64e87190ec61c5c648801d1c0e))) (q (q (ReplayFast.packedGroup 6 0x66c0d0862d02ee0c6c2db850d1fb203341de91a1075627c40e189f6828b14347ec938d079a45cc06e82110c16186432f85e7088211ec5bd8093085a05120d0c177033614347ec8b1f13fe0eac0fd8b3c82ef14347ec8b530356066c18d85b70d1618b40bb938d0cbe27e45a88b37075607fca2c8b4282ef06ac18d8a3513f20ef40bb419b825614347ec81a0822f14347ec812b022e066c0d0cae315e22bac57390b710162014407879f1f9e1b440d08ae88337045c2868fd903362c7c4ff8b3d16a60eac0fdc4f11691066e0d5831b0a1a045c2db819b1fb20bec316821103f6088410f8a34844306ac18d850d022e16dc7ec80cd03f6087e1de91a08423143493986190c164e242ea80dd05ea2dcc8b2809117363cb40a2d41703e1045e286819b24e619143059299271204ac7ec81ab0baa1a4c5798b2116aa2d9c59f8b6309ba045c51e80dd036e2d2a08bca0104ee0bec16383bd0b7e08ec2a5814516ba16cc2f6853d08ce1ba47468d4b052a045a0cdc12b0a1a3f640cd83a5228208445908b5516ce05045a581db036e2cfa0edd13f039e076c0df42118a1a04ac0cd8fd903f62b8c5788aeb216e20147e785c7208a2b9a0fdc50d02563f640d5831b075627c44ff85c713f2070e31681ab0c9a42dc68e89f483370f341dd812b0a1a3f640d5819b147a28ec51489d90b6e18b4550419b825614347ec81ab03f6066c1058a09100a3f3c7ab81c284172bcc5908b4b204a1edc822419b825606ac105819b03fe2d52105c8051eae08268128aea83ff16dc93841fb8a1a3f640fd8a09167d07ee09581ab100a3d5c8128ae68387409461f41c1a84605d20dbc4dd09f241143d88fcf0f3e1eec9c59138835706ac55c41ad8a3235120d5c50d1fb22ac45578aa9155a13e48208ab68343137427c91390fae14741fc8439090a50c20cdc50d11a5062e9f4869a82ef0eac8d041758c860c8416c416b82562bca0a5c4f114a1051618d83bd04f21f2c3e88f410da61d4c3c382d719de0d92095c3cb025614342ea940d270e46f430d93892706063c882939704e628f45908b4b15722cfc5b18b67140229e42d8843d0d1e12842df86310aa904ae8de861b079604ac0c7895e82570f2c2869387029605ac0ba91bd0c8a186430d860b0baa50349c49383031e0e740f681ef074a050c8e980d51412203440587890e9e1de45a98d3b0c5a19ac09584d9028a130c24283e9031605dc538418b95a64bd455f4177862a42341b141758a1a0f2c8de861b0baa50349c49383031e0e741d28a0910161a2c5a98a49143a29545278a250c5a516a0b5d1bd0c364ffa0a5d1bd0c3605ac0a593ff0a1a0f2c94c85e70baa4e0c0c79359272e07b40f785a1029e3f0ca188035012a183a0a5c50d0796052c2ea940d019a46f430d850d1fa2066c9a2416b82960f2c28685d5281a1cf4066414b87964e1c28691bd0c8a186430d860b0baa50341639383031e4e5c1ce85a1074a06d40dd88cf141207b4406880b101e1e243bc86d1025605142428499142e130c1f4816b25ea052c58a93d3163d05ae5468b3514de2d2431a90ce829713e497a8b14828b1754641939682571754a0692990d264d642f3831105862e6c27940e194da2ab41b68b3c819b28ec5188a2f019a28ca068cb9b2585033627c904081770d3c1a540b9831a066c29540b194de02a60548a6b14f21db453440a994da30cc53c84f9015229cc319903f14d102a68a08a7909f2299445d8c3d087a40fc82087b30bee29dc3c480a925ea0fa480640a98b5a220424285cb0c724ff498493d7060e286a051c43f0fae3f3c3dd87b10ef21e7c28284a10c5a192c26e87ad1f6e134c28f866b01f2122c0ac93aa810b18ec25a867c80db09e4231406b8b663d2200cc41f0a8e0064202404f9b3238da020c0411b0a06d40278d39008236140358d8300b235c403e807f1af205d40ac81f70e320dfc1a086f9065220b46b5404f808206f46c24041808235e40d980411af206bc69c806b1b06016c6bf80591ae201f46b5806d1af6013c3ec802b01020fdc6b580591ae20ca441686fd0f82016c6bf805d1b1214bc6c982590a8e107c2b5404f80b235c402d8d7f1a7201b46bd80411af200a403f804f0652190c042828d258a08ba027c0591ae2016c6bf806d1af6013c73e408580ba36246c3841900b235c40ab8d3900d620b437b86fd0e021dec37387770f561f7c0428d8f0996120427182c90a6a1a92042c05d1b12016c6bf928f08a649dc6c9406d852e1c9a027cd8700b235c40ab811300ba362429789d10261010604280411af6028c69c8be700da35ac02d8d7f1b260964027406d9cfa14bc03f8029045a0a3402c8d7102b201b425e8d8680db01746c4806d007a049435287730eea1b5c37280690175028e04280411af601fc014822d00b635fc157801d04aa03dc05c804f80ba362402c8d7114fa364a020c0591ae2056402e8d8900b635fc03e807f0082094c0518d87019a06e46b58727009e0a3437e80b10152362a066c0a31b0e016c6bf80591ae234e414b8727097a35aa051c05b1afe094c02080591ae2056402e8d89024a10640518d3917ce0a5c36b87270ec635ac91380bb834635ca051c0a3017306e46b540a380b635fc02c8d7100fa01ec03f80810171021602d8d7f00b235c403e807b00fe02040a08d6b010a) (ReplayFast.packedGroup 6 0x44cc9718e11033e357a002c02b010239f4734800507ee3be2002c05b1d1e094c02e8efd0836015c02080ef00b237b41ec80891b7208ac00284928457112c0dc8d5e8113106c077808884130ac49ee88e08387003c024805d00ae010411b822b08a601f403f82390b9e1d841c381c306ae082211cc05700ba271c229850e846f3c0c22c8efc844f01ec03f8ccf03f60c42064c5230a4a262200ac5230d7d003e024800f00ba015c27b89c708f624f449a84f91271003e06488e1009208ac00782271346173c00a8ccd133221dc11d88b8802b012400782271346172468d892f00fa01ec040807f068a00ac1fb8029045e012400782271346005442d807b00fe51bc18883cd1089005602b804100ba116424489c5002a3c32113c83100ba089c29880c9009208dc1e688e1045623f4450823b10d508de00789128457015c020805d00b63a5422c8e98844f003c48980490192089a104c209116d089e03f85cf0be21724349868b00f600940158445044e256449a8b1512aa18b421d85ad20862034874827305c616d418883cd106d089e2e7805700ba087c49489171236249432589c707fe3c4c41981d3123e390c28d8026843f009401584450b9e017410f893912ce0ffc789848912c1087e2e485cf0d26410481f902b128e265c2fb86330f6616f42ba8323131d087628681db841623a2064c04900ae017410e4011906620dc41d8223107d003e02b83bb00ba087c00793dd087200444cf9103102e3e9c4b789810fae256a008c3bb0b9600441dd910311b63e84476401192d624a47d08fe30d4e19141ed400f843e012402b80410776016c02c88e11f9a206c40b800f03b60324008822708b237dc74c835b1171089e02e805b00b22f9445c40118d9a1f1c02483bb044e1704346805d00b6016454c93c711f2262429185a7002208ac6fb8a111d3108ae02b804100ba016c026805901de116422a8df31d2a2f941c1815b059e2162113c62d1f2a1a3402480570082017402d804d00b20ff48278c1502b608ac4118227046e3c4c0778455139a1b6437286f10e5208f411c8cd8847b012402b804100ba3c4c077805b1d2a17c42928029051a2fbc4629121089a358211cc05d00b600a403f85f9045e27ec874828f118908de22c85471d31089e1139128845715743f4822788b23c8a0edc3bb1f9a20643bc85c1120a017402d81db0c5a311c9e38dce83b7017402d899120d24f1c4cc400f921601248fa88fd043e003c48240c9843e2412007c5b30092003c03d805d00b601fc2f886890b1e0b6c188400f87763f3440c87791036087c0248057008201f402e807f001e12ec1c480c903873b4c22c8ecc81930eec7e688190ef219940ed400f809233341fe862d0c9e14947ca85c100ae010402c86692252199c3fa8367209e05a422c8df706b621840e1828d0092015c020805b009a016406482cf001e211c2ba8e6d0ede0abc6b1421f8092017402d80570a62087c23d89c71826250a10fc05d0092015c10e821e844342644b2421f8d42143a108c5ff09421a9c7d08b1480930124361805d0a6223f4476891311b61e6c47440498d820122051c04d11e6208447688e901462382104c6491152229445a88b1115a0ffc26e80268093242c02484f7041223a2105c8431066410441d4209920a18b4476903f11b507fe4b888cb078221c20fdc05b00ae173417c41db9142159444041c3a65622820d0c05d00b625244cd85d12199012602b805d08f623840e18961009213fc4a6404980ae017402c875f0342070c4b0807d00b601fc36094691e2a0e1c0ed8f110e7e01220edc05700ba01643af805b009a123428d8757035e35a4089927922be132c76541c3838613ec47941c3834223a447985cf00ba015c36094691e2a13744cb8731125106860d081c303b607ec0ff8c3911e507fe02b805d00b214143af84a1130a052c3d987b50f12203c84c89310b5a410424493ed28ce477478841fb92ba070c0ed81a11f5a2c520edc1a112b650544d141c392c2068402b805d08f601644b88641129a246c3af8fa30912207478886d109963cea0dbc65d0ab5068602b805d08f623820bbc5ad02d740c434e414b89f6404a066c12b0a1a3f6408b81ab0baa1adc8b9861b1f22052c0668b5316ce2c7c5788b3d14762d845a485ad04f210f429640cd834218b40b5831b075202c40e18177019a28d20bbc1b702ed070e5a887d311fa08aa0b5c16b15d506de1d2836706da438c05841a1874a2bcc5b18a3d02ee0d9c8718d5882ef33c432b414b82962d5459f820b1479052e0a581771fda2044884417782ee082451a417782960334812816b95d2176c27c8ae682972d4c0b58177204a2974520814b149505de57b8aff161e13c4582416b8ece1ed40b58b7d174a41145da416b9fda20443b387b50d3a43fc2bc8b150fae2dd208bc177022e05aa0cdd0450d1e10f413a93c2822f1a441c58177022e06ac2868a0116422d2c7ec82770b6210f45b381a103362cfc3188a790282070c51e8faf16aa2d8c1059389074a076c0db41c38a1a3f640e18b66834314347ec8b6728ca03740d08b3e833714347ec8b67167e066c51e81c381ba06860db8b5483371a4450082770b6210f42868fd9167e06ac5b3864d06360b1c7d78b6316aa424426e84f920ee18a465d8b9b25260c420bbc1450356)) (q (ReplayFast.packedGroup 6 0x3bac1ee8ee48497125c8b1424982fa070c275407b84da01ea121c037056502962cc82ab014909060758d74847f09c4219810f00f108f6134807a832f06540cb423b8b3629ea11cc3b5266107ce0f981ed01fe038a11bc4a5064a0b620c9c28903260e7a115c4fd1371089e24d81c2844318b426e82208447410427c89b8844313fc842421f8ba2508a015c02b1c52389c28a8e2a843b09e446640c1831e09fc060420b82da468a063cf950e76172c32785bb04ea0f0c11d857d05ae0b541fc80c705f616242f642098ef215920e0c62d05d9001600281c082eb00140ba4155800a05520cbc005032d07fe002847c83f7001423941f1800a2dfa0edc0051945070e0028806836f00141cb41ad800a2f220d0c005061904660028118833f00141f340c1800a03020bfc00510a105ae002834882b7001445340ed800a18e205cc0051139028e0028464812f00141904089800a225a040c005112101fe002888880fb00141f2407b800a1c8a02ec0050c29016e002887c80b300144334057800a3dea01cc0050071013600280968093241c75a4041920e3ada015c7a10f723b42014c0291e0a146c78040298a2e3bfa012ce23035a387a00dc5c905c50046793945f1e31003e7a386a2800b242c002800f002222042c188a08023006c0128005110223f445f863511b62284008800f00ae01fc7ed8783077621ac79b8831044e255a012c05d0a61006e008800f0d421b0c02b804100fe01f4002838900ba016c02c89051102191c31688a10b060db47058de11d0a3b3404f835f02361fdc0c185650eb61c4a002c02b004a001400783bb03f61aa2002c0290b720094015800f000a242c45f88a10036194c4268f9f102e1b342ef83b7009900a6012802b001e242c45f88a10726241403d88fd00523eec1db88170d9a0124026d1a711ee008c46d4049801e228445f8393120a01ec01488fd0d4200142f383071142016c1e890b910d50096450802b001e1a84012827b07a21aa4146859900b6013402b80590ca6208443588bf0b863f0418d80491036206403d873b1f2a1d3c47e87cf047615f420f8f9b1afa37541b080ed04c6056c7f3407b80ba016c866404980fa016c02c807f0d860e1c5de4025804a2284015800f0053187442688bf0ed223f2012c025005200ac145800f036e228445f8393120900ae00890e50776003c479890b11da210446d4011802213dc0bf800f1062063c45f88ed00921ed440e802a80931f94474402b9fea2282008c19d10624d340bf800f11da0eec47486512139003e4898011001e0014360802b1062012403d808107760f3448588bf11021ebc435408198e201f402e805703e2471c05c88e880f720c4360808880571b040158005090a01ec04080a3022e1272051c9b9108a210c1d88825107620dc2d784f909ba05aa024c07d252d00ae360800500fa0edc25d80490c4e4a5c015808107ee4312044c50d1216028c482404980fe01f41c390e28023003c48586c100224e0c41b89b9107613e41054011800a01ec040849d022e20c2007c00500f60204489849d0092173c0668005090a01f4040801109d620dc044897b1b9a003a044c0810b9e20dc03e84eb00ba016c044896712d6137474e4089906e13e4044819e80233e3427b85cf019a0044485419f80fa01ec03f8081033e068428e87bd1f4e1b340e19045044225ba0e1c92f2132248a0d0c98112c2247c1118976833f256c4a8894d27d62c52024c00500fa012494b80c989624032044c20b0111012606485cf019a01244dc883709f220ea064c65b176d01262e7805d00b6012474e81db011326044ad84dd133d01264b38925133225548208996801f017402d80591e363a742658c14800b012402e8057001e070c485800511b602243b08fcb0192082427b821d114a21b41de88c2819339fc30d85f121f6089a044c05d00ae23842e593dd06320ac4044883100f601fc7fc83108113015c02e88e127ba0ac40ff808911aa21942e182e9118d022602b805d11c24f741588bcd09ee022406489a120822572044c3c110d50016024800f0386242c002819f00ba016c02b8059008237b47818e8f1dfa03bc20d8089092636e43cb803f02ae0084785419f8ec201f4040819f129a25ac4b084eb09ba3c1a0cfc7610b9e016c0d081fb033e18b44cb8875217222da0d0c7611f9613dc02e80570b424f7410f8934833f3f2c27b85cf03f6016c747903f115221bc11d8954800b242c34581c3001e012402e805b00ae00144a493dd126210e415885ad10f203244d0862d208601046808e8f05a62032064c05700ba25249ee82b110f225c449885ad0b4210e45e684f70b961a2c2988d1b034203244ca85bf0c66257432a9053094240ac1d287b30f621f6c3f7827906260e6c46a4005801e0124002819f028236e20cfc0050652003c0248f0300ba3bf402b804101de016c74780591bda00fc0ab882d0dfa36947854005801e0124781805d1dfa106c02b804101de016c74780591bda242c0e1804d005201fc00291f5033e36e401f81570456124c5f0879504aa094c3b1801d1cd24b8c11682af1abd08ae02e8efd0836015c02080ef04561e5c24a884112ce261c443422b80b237b437d916a833f003c0248f0300ba3bf420d80570082070c044822b097a3be2044c0ef09261e4c3ca8c910ec6) (ReplayFast.packedGroup 6 0x37ac0108db502ae00fc0288ec508ba01ec00e80fb04c23f7c2148ef68033004c6f580211b6a055c21b80711c1a00640fa81bf1116114c05088631b09006671780131bd600846da811302ae10dc03881310dee32440d98d5b1c1a4a3c229801904d901c60388077021a2e7a03bc0211b6a38bc03b8013161a37aa038c1a71ab63bd40098deb004236d40898157033a38bc07880fd1dd601c4098925b11ae1bdc27f8ad51b0901c671780131bd600846da811300e103f671780131bd600846da8113099e01c68f587030e2e51d2021c58b1ded00860d781b91c5e356c25a84bd1de23b942118021003a010c023c2631ded010e00980471bd5008625a8071206a3bc401080131bd6043c02184cb1dd611a405ec42f0939010e6ad81a31c1a010c7174071834612f47728d5b00e2112c77684b51de2108c25f84ad1c5e03c401080131bd60564706811b026a02740fc84cb02821c5c775870f263211a42178183199610341c5832680e3356c0098deb1c5e05640d181891c1901a64478ee4808703c40098b711bd500867178ef500d212d40098cdb1de201c47174013a3a603f46da80211c5e02f477881670026010c0918d8517ea1bb492d4123804238bc0098db501fa0d34706812303aa054a07ec02101ef01dc71740bd8026008471791d316da36d42af8e0c8027008471780131dea145c77885191dda10dc0b884b51b6a057c2588d9f142e18ec03b8ced16da053c0938e0d006a19cc05392871dee3b1437e891d1dd501de07880f71ab5010e8e98db5004238bc02180bd1c1a045403b88af1dd901de6da807724b502f605e84530026075c7e58cca817b474c22980211c5e004c77a89b90a32145c7768ef1086e222c93281be8087114c0108e2f00263bd428c85171dda3bc40218c2d1b0901c60388eed00ee1f8c211826880ef03c40758d5b01423612038c0f9084e1f8a034c517096a3bc2010d113031a383401080131dea07246c281af1b6a0454778816302621bec0d98d5b00d2027c3788713255e13ec0c240699b6a045404f80690de21c4c95781850a0a2cda034cef11b6a058c49b402182da053c85a818d1c1a06cc6ad811f1b6a33b40e48d8501d2010c89986f100423b1406886790ce614a2021c0131dea114c22f94631dd5008637d811102c204c2009c013039a42d400981cd0042010c6ad80f504163bb2010c0211ab6010e0d980128043010c7628ef102d20084706801302da07340348eeb01fa053447a8035022236d48b08eed0496112c77280bd01b21b72034c0431d8a3bc40b4841d007a01540388fdf0dfa0084706801322c601a2038c0d90087004c0e691b4806306cc6ad4021833a004e7178253002600c4778903500ee01c4a2e8dd71c1a3b8401081e323ae164a010c16f02ce04946c2809f059a3aac138823f021e01e47728ef7085e010c12692530de200844868e8904be39943a68386849b0b1c16893171d1101c671780311de2059c1298ec500e2078c09281f70e363bdc9d0868511fe4c2a038c0711c1a3b147178013006240d4778807704a612dc6da81bf23ae049477b8265150901c60ec8fc880634a547068e2f04a6293425a8db4802738bc12982731dd6004ca2e8e0d006209dc6c2807102be0932038c1f90e2e324413d40319c5e004ca2e8e0d1bae3b841398eeb04a63bc40b381f90e2e32440188d85013e0c143c7927d058e3aac7448271236e4ef2018c47503c6453c2c9401384e63bac71782531d8a05941418ef101fa0a2c23a81e324b200c48a784b71dca3bb46ad807100ca004a145c2731dd60a0c77880fd1c5e094c09291d300e10a0e7178ec502ca09cc7758253252a38340fc8717192209dc6c2827ba266114ca3142778862078c93180350dc509ce13992951c1a474c6da81151c5e094c92d4273a3a63bc420e8e2f00aa094c6da807128ba0d3470640719b6a3bc4717803f02ce2e3c7628e2f02ce08043d3807084d312f4772425381f203c40758eed1ab6475c6c2424da3a636d207ec427049a4584776407788563bda00cc0a11ab600f42358eeb08da3bd4267805119da046c0a3870901fa3b1400c82dd04a50066229846b1dd611b477a84cf0236051c38487810dd63b943858733039e037477083591dee099420f80190802101c74483d70a8a234403b4253803a03cc48e8ef681fb017477b801d04c61af2050c253227e03f4050826901c611bc99d4269a67a44fa129d13f19da094a07bcced01f203dc0758eed1d56361489f8253854e0ad419f8307214d036676282651ded02f602a812524b23baa03bd2fd180100060008ef680d306bc6da40018eee1bcc7768d5b01ea01740008e6504a603647788db524d237ac08f81991c1a02740348ee5085a3bac96e8d85039241b2034c6e7257d00066ad8eed00ba09c40348077000101a63738eed1ab603d402e8069086a3b94225826880d33bac13880691b6a01de1a1908280d33bc47768d5b01ea00f40b180771b4a3a2405e86e70de6356c03492dd051a50d46c2426da55e3612134d2bd017b067470640018eee1b9c07a8db5082e10c42168ef11dca058c225800107e214fc05e852f001a0a3492a8e4104b23a2206cc77701ea017420b810b04be094c778816324d2036427a8deb1b0a014c74482e11241094e20b8431086a3bac77283d908960fb2126c41d0846)))) (q (q (q (ReplayFast.packedGroup 6 0xc741a8802f025a0e8207dc31d06a203ec1d08285020e06fa07dc31d06a200bc07d8f7d0b3204b668d812c831b047486240fb863a03ec0b6831d216205f41c3831d2162190c34a8673023a0b6207dc399063a00bc0c6818f01f506366cb8512805f0494a1f802f033e51da017c1b9005d00e60c6803883734e1c09241b79efa0f2c09241a38b86003a0cfc31d021e05b4667418d84864362017c02f0d8504f634a80a3051200e2017c02f06fa04f47f54189946e276451f8a3d147216ac7de41858c8205a40c28b31164a2ccc593885d165506160c28b3516822cfc2fc8faa830b06140c48a3f16d626745a641899a3e205c366818d031228dc84c8a3c831b2acc84c8ab883130f0c2858b63168e2d642fc86330ed505a65588b57146a2d44594850b166d00be017837b215904266218b3509fa2d0207cc501148d00be0b48643005e043c2f3804d0cfa10cc0a082ca805f06247ec8169063a190c34a90ad005e427c0d380f902120d0c08e8479098651dc12184331efa08546e087cd287104267ec831d213e068c1a8402f863a00bc0a08350805f42b41a18109009a10cc24c900d005e51dca1f4109821a04240c781be805f1a540179335045d00be01b802f041e111424141898312013424c817e8313126c0bf418593b2279c50189f30a1627f20bfc50f18a61d820b4c31d086e05a40a090b106a205f40ff826f009a007c24d817f0cf651dc29d8f7d0f9a0bcc1ea8c53208d05fe21b831d028241ac85841798b420a24143819e82d310dc18e818f028205a40848205037d05b613888e482d342c41a8826f03864b0a0b0c10f2365056613182551d4104d60928b53026a30940c7812516a604d43618c2516aa056451a8b4316ae4dc49ba934514e20e0469d8b19074a0c4c7058fad0b5a06d40de8b29066a38b406e8be7149905665588b571f82205c366862d20862c6209acb3716a605645758b4316aa18b4250864b026a2ca408b81ab028a0c6c51a87c303162d3c25d8c32826b2d4c5a1813516a905665a18b5502562cdc59481358a0a410458c4125824a1a844e089b7045626e44d9903d1f42210435183bb0b86269c64f910d248504964e189c1136a26cc4db89b909f2088c4df903f01da18cc4dd412383424d0a090c5330ae1044e32186830cba2e8a081c1b301f103f60bc87d881f71b544dc40f984fe4e9a00bc0171e21006e349801a805300a47198e311c6903de7ae86ff0b2e14c207ac1a1267503ce5118d2081d3202c3bc880f09f2192c26e85650d0103961df831b0ca615da06cc65109424224402869d0ae615e484040cd9eb2197c06640c1877202f68a0800081570fe430b40a78c8619f2052c3b50181028634a8230811f0e2c656407b8c4206da03ac59101490116318804480e318bc5c240698d2a08da02fc08f00bd017615d872a808f00f409040438d1e337201fc17f0d0900c65dd8bbc8043184c65c40138c260e42000c00101ee006477880131bd601a466d84cb1dd600c46c281d125aa0082018c00101d200c2010c00119da356c07a80f31dda0b747554001802637ac0108db50226055c09880191de2004c6f580431dda109c0108db502ae00fc02886fd1fbe03640098deb00a200846da803f02ae006477880431dda109c37e8fdf00ba40d400080470039010e0098deb004236d4089815700864aac7174043808601c4775842f2519010e0218d8500323bc40098deb004236d4229807500f63bac26586c680f700640098deb004236d42348cdb22bd01d602e80191de200846da801300ea37aa021c0191de2010c0098cdb1bd600846da811302ae45741f0404380ba006477880211b6a004c6f5804300eb136c8af404380863bac038c0191de2004c6f584cb00d1010e02e801908ea010c0389034808711d407f92d503a2243c9d1901f1ab6039470680ab008610bc97c4043802637ac0108db50226055c0288ced1dda01d42e982e3053614e402186dc80eb004c6f580211b6a055c772844b049501c608180bc80bb0174034c0131bd600848af8db480bb006477880131bd600846da811302ae014466d84cb1dd604c437e805d24f249540348eec80bb004c6f580211b6a044c0ab81310e021eac00c8ef100ea139402e8e2f2462198c128836f215e3b1202ec0131bd600849518db48033004c6f580211b6a044c0ab813100323bb40508ef5002637ac03d89b90a3238bc07c817b004236d437b86fd0e061fac26784ff0a023bac21884eb00ba01c44d58f8d135901ee0098deb01423bd403d8e0d00323bb40108db50226055c0538e2f0262457c91886f70dfa133c64887031dd610c402e8ec5109e0d6c7708e89039e08f43f38d8481f305ec0098deb01423bd400c8eed004236d4194882d13c61bf42678eeb086213ac02e8cbe814f044c07c851924b50286050807b833a01ea050c0191dda00846da8e0d014238bc07c8a4c8143006477684d91c1a004c6f580211b6a044c0ab813124621bdc648870f014e07440e98d851dc2027c05083bd1165029e70684f71372004c6f580211b6a044c0ab81310dee1c3c8af81f50366147c6ad87bd049602747d384470fae0612050c0ef24a501ee00c8eed002637ac0108db51c5e03e458640779582029a000c1b3000101760098deb004236d40ab803f00a2017400e8ef701f610a461d40718026) (ReplayFast.packedGroup 6 0xf1ca25804d0bf20e9434e4051831e4d141e3861b1f9e014482b805f168101467e7940726e64d6c0c79345078e512c02685f90c360c4c1d2805100be4bcc360806f151a2c5c03d8baf171208845d3407b8e6a202c3a5877900f62b4c5a98a130a822a4203dc633099a29dc41c8a1480df1a2c250902b04b61a64405806f0fde34745bc406f8c961964561405f969a40ac59140519682501c9b9935b031e4d141e3944b009a17e430d8313074a4bcc3608b3d0c06038434c880b0e9601444f38a6108922aca028ca6d13ea150459c404d8c36184c1e385cd050a4b1435985b31f6a0fac03d83df05f100f62f484332871007674f80531db2393c74f8d6702ca095c01e9136803305ec00c801d021a10dc0ff804d10ae094402f806f0cf619e433981c3035e13b43b094770d3e3f5c04a81b3036a4d2c2938a2322820f8c76f8db31bc6355c753805101663b6a04ac06f0cf600740ff9477021a05ec21b804d04de4efc0d893a880df4a7c00e405fa34a0076068801d0be2042c2738088803b19ec068401981a219ec00e81b5003100760bd801d0cf62e6c1c3401d81fa190c19483a5106a05ec08281d32006081c0e281a903e606bc1248095086e10d421880b907a242bc02f8a87058e367c4e380cf17022cb460a806f02b2007418384ef190d01be0378dc51b3a35ac0778c5e80df278c0ab882d099e1bf47898d8900de3c32067ce9f1b2237f46e58f2b18263c8478c825902ae033a0f9c10503a63f6406841a9a6b64cd4a1f947128ed041610280fd021604148928673035207cc34983a5094e0ce415d83b083e70e941a9819d00fd06a61e9819d214103f6a6780fd02f6418400e40fd8c3e0bec41a817b03a6400c10383810ce606bc0d480fd256607ca0d4c2fb074a040c1e580fd256606a46e58dfd1d3e39bc148872683e70e948a093010d723422028c05300a23a1c2b08de283e319643f041dd84fa1ba497e409d813a31aa0ebc30f201d066e320895303f9017e32e805f0cf9052e0a084a3094a085c02c41219f4e1b34a07814a81cf1094090409985260262071c0e92211036628380d8815f17dc85f406d84f20f042e1860080570ea431a831700d900965dc8b548003196c09a80250056186c4d7812b0002063c8828045815e2ae2015c025270626ba000c00102562b12012c125008a000432f865b0c360f2c095818f270e3fe435d9105073a0e8c1c086ad0b220a249f981f323a6066c0eb92090392038c20a92ff01ce00a4015802506ae2fec6cd82611d36369c7018e9312060fec5428e1c83af063c9dc4045808a1ad435784f70c36437c0eb8124833318b431a8a770766066487240fb876603ea0ebc61b21f6000432f865b0c8a063c9c3839d07460e041d293f3141200c440581430f3e1de40eb84dd0aca3f7453741d794ee0c5431a8d1d16910116092818f03ae1ad430d839d0cb601145b341d78002196c0eb86b1079607c40ee84dd16cd07c600084f9139d077679380d122a6356476c41d78b92000432d861b21f60494095818f270e50f488283a3070235645b38591051213740f98ed503372e6c9498a17062248b2096c5b10335011632f8b63157200041d98a790c620c54092812b16962cc434781d68003197c32d861b0c162cfc5568b3b167a18b40ee89f5000228c41e483a520a2202c3a583b301c229b49fd804504322ce2000cb3f03ba27d432d8b3d0c5a197c59d8aad0c1600041d29051101a202c7ca932f167216cc0e683b314d9000632d81dd167e0b1c4fa861b025a00040f883ad0b2229b41d08199833203ea096c61b0d6204b41ce41f18b9227d400083ad14da00bc07d9387284217ba0eec61b076a088c09241d98d8600020e8c8bb164105e60bc839e838f2c0455c41a9929624cc1d6810916a9057634a818f024e07aa094c1d121cd02be5108aab155e26744f340138d82143c09281df26f6049436081dd03be0dec33886770cf6057409481a9015e047423c831f0676091c9428012815f089c2e5858903e202bc0e341a98ce219dc09482270b961b041be867b15da090c0d481f1038f00dc08e8174835306b4216818c82bb049411385cb08a61b040ee81df03b2071c1bd837d0cf6167c0ae8a23043e08d452b81a902822a1a0aecc2f19e631a467f8cf702ba2fac28d84290e3d092e0f68124844f1264113409b8c3e44bc24e40478136011a0e9c1d31ec907f62ce8dfc808712842e28505008617dc30281fc848717742f180ae847f10fc7a2880d100a515c370423d8c96137434042378b462daa11ac1dd2901012658a8a0513b6281c4f4850b141501065a08aad077e2b9a013c459004d009601280410a2e0122118c523070904c608a902d026108be3ce879f1f4e20643eb858105e108ae1078b2683f707ec0f44223879642920b8cf071e12145c71b412782e2049a10fc3bb0d2a16542cf8a23035a0bd210ac65d043d083e08b812484170c043a4856e80e701cc2a941e3810e4ab4156820f2635075e250864b0a4a18242c241d1a87e0f520e6c74b269e01120ccc3b3033206e618e9448836f36841a18e1a833f190c19b82d8808301047114139827206fa0b6c2350bd503e651f816d01f228d20b6c6a70ca228c207dc31d005e03ec6bb83a1025b063c09240fb828203ec2e4831d025a05b485881b7199e0e643b09124825b)) (q (ReplayFast.packedGroup 6 0xa417080d300c2019c032803280a7018403280528067388c1638033048a099c7c28e4d1c3638ec332805386021d2407340339c462a247268e3b0cca0c043a1877f0ade039c016c5451ec6386a014c053000e02b40f081d5001635043a38029006601ba014c00b0dd2014c00390a7015a07840e481d500c6015477d8e0f19f635747339463005a3ab414991f311ae00a2037c0551c263bec037809e80a702b4003800b0392015471f81e11c6a00ce0f08869081e227c3a383c3122100b690494350b6a0522005c05300aa3a4c003858d1d2202b409281e11d1a072470e81d51c06002c030806300ce019448488df11ce21fc04f81f7071a18d438b871b0e1e325c22793068017049405681d50652014c0e48e1d1c060184a1291d31b4d001e0168053001602b400380a31c39001e029800b00663a3403b8e03000e027c03c807303560ef44344079904e0ef44144033815a0784092400b815a00cc175800a806700cc06e86e900f21a4c9c481170baa4fcc7ae85b5067e4c2203cc08b000e00cc06e80d500f2036c05681c908a601540398efb1c6a11ac78080950096212478240958816025c6e44079815a015413590b300f201cc2048efa811700cc06a80dd015a022c13590b32302295c03c408b80660374003808b00e63b1c73381bb1dba0cac058408b8066037405681c9000e01dc03980611c1e36dc61894251c6900ce0198055015a12dc6df800900c2018c88992ab1c7d00ce00380ad08d6054488990b5012602447b88747248600a44784007800e00b606e8124800f025405680af001606d4003400b83c2002c06f802d02a5002e046808b048e00cc94e4007815a02bc0f09229012a0e5434a807700a601547498e031a9a11dc235847105ce001c046808b020239d48da80531c0602b40058e81029a00cc08f8da70166026472a40b38d2a0aa42a8822c800f014c74b8e1d015a07849148d4d00aa3a4c003806100c6037c016906d0dc63a6c28d80b31cea08048f9871905261d8c72a92bf1d2214e414d40b38bc61f72057c38b00ee02b402980a3015e380c04f8e1c815f025405780b3017211ac7228e2308e211dc18185ed0b66212c89f88d9053639046a1844b12e902e603b8095071602b479b90e5239e158443f809f0376253a059c69502020a949c840af80ee0e2c05680551c26028c04f8e3e814703fc0e480df005a42aa04fc06100c6084c7bf409580ee02b4484882f03c2037409590c7222e21a444f891110fe212c1e183ad1db901de05681d5105d01ce45e806f90d20f04488404f834a4f7200ec04d003a1b0c095938300020f2c9c3939f09ee00c40278135008a01bc5a58b4914de2cd43168f4520e21332037c06f164a28c4536823f167d01be0378b3116ce29e47a784dd04121ec2037c5af00de29dc597823f147501be250862d237e1a5c0748a6a809f013400e86c302564e0c9c3800107964e7c27b8031026a27744fa89f713e627fc3188f4f20ca1332018cd471ab22a345fd80e10d1626742508f4f13ce1ec43da880f13ba27fc05787a4803b063c1c58073003a0eec02781b5039e06cc0e581af03720e040188e0b1b62324c5ea8130809f00741dd807301f6013c018c0311a75013e039804d003a03ec1c08e2d00ee53141c08e2d031e382c1c58095009e3b6427e85090a0e01ba04ac3811c5a063c705838b030e1c4438c80951db207946248de0812b1c4438c87150de602540f08d83048244cc76684530a06518c0fc81671dad025638887190e261c1c6f08bcb17f214040fc407781e203ac6aa8d83214e055489f406f9c5a382c1a6806f1b62078425a8d831dae059c4a2404f83ce07946c18de101d6027c08d81830e261c5438386f317f250548994031a98a356454688411a690076039804d031e007430d83a3073a16640c081b50cc20b1401881ef0146155a018c8d70aad0076026807326f63fe40c7801d036a080c1cf819503b206041c0814f0062071a00ec04d00e64dec09a8381031e013c00e809503d2028c03b94c51ab22a340cc91c301c101de71680771b05028e234850e80ef382c764944b25d6093c74282d100ee36c40dd811f097a05e204ac46d0a1d00760278485009a01cc9bd8ff9026a0e040c7944b03de44fc46b92eb049e00747648ed9057e13f4a62401d870253146a38a8d09fa2b842e18f19001e107400e404f826a063c34a804f03da1b542598126809f4dec0c7944b1ff201cc0268695058a4354309832509ee143c027812700f712c40fd404f870224fc02794c51a8e356468b88130b860f0c0e3880880e700041e58e7e80df382c71692b91bc1017e53c8a0104362d72026c18f268a1a549b983c7009a06d43b0861b0c262504093852726d9016e59894151695013602d818f268a501c9ad9373078e512c0268313167e2d545908b5d169608c45b3405ba6e6063c9a2861b0b9a0a140b9805b0e7a159c5c98073037a110a02dc05b00a24dcca03935b031e4d141e3944b009a0e9402f8b450c6617e45578b270ca60d5202fc5f90546017c31983a500de2c4c1998b2480df194c61b405f874a1ff4555405b80a2063c1e3944b09ee016c350864080b70a140b9869501461cf402d85e51fa501460c79345078e186c2e6817300a213dc7e28b4d168213dc2829403078901460288805280e4dcc9ad818f268a) (ReplayFast.packedGroup 6 0x20240078635090a320ca1f807900c629aa032c9f713ce345c4f989f514061284a14404b80ae013407b869f0192061201ac0870b66172c46e81611a3500ce02b8091004a00240244007831e1a541d1839d0c76076c16c8645036a1a5402b94770b420b140328251021e1214026809126b241842c880750b3205b48d883a503020a2426c818f00d6050c8e9814f009600d4088804900ce2e34037800709ee05dc0268039167e00cc0d18b4c800f063ca25800701ad01be048800996ae2d5459b8a7111822d0a003c057009a00e4331800701aa042406880b7127601bc5458d52800f013401c805702120344003806f001238ac71c89ca80df369c6d783571b6d01ae0f68cd10a1d015e03b809f024a01bc0bf8125009a4df403580a51ff201bc99a818f04fe0ed40eb80bf225e015c94d81eb0faa48fc1378238817f186c3098ff900de09fc04f83b50b6a032c160929b017d032e30d861300de013404f85b50d2a17741ae80bf82ba4db2052c3b5266a027c10181030eca0684273936c80d70494026937d266a027c1da806b02061d94010406b824a01bc7fc818f0b6a01349be861b013e4cd4035914b2536184c052817f03d5029604f81911ed2053a04ec0391451024e514827513dd018670a8e471ac602746e24055a1322d7c02a84bb2966430453d4055846e4464501401389fa015427e80cb1fc61ea406583bb0d8214c434f812f07f201840498aa30ca6507c572814101ba295c573815b045e128426b84d1028613649d881e90026044a049c3bf155a470c06c863307562acc25d89e680c3032c03080a501b20102030ca650c6a470c57340559f420122029c6c1024a008e5a5804d0046014c537402396962d0c5748b4d0092008c5a284bb00c1008e01188051e5e0152030c5c701ca2aba02acae9169a2abc0848ff4809f2cfc8228b4a80932c840278a690c6a01240928055162604ac0d5814515c607440c58a2e80ab012458b804f024a015432d8d3301da1b049798ae303a22c6c5e18a2e80ab2c5c58c804f14d22c7c04f8ae300aa2c52027cb1500920184319804e80c304940248b19162e13e49c38ae300c22c7c05f831b047a203c84c809280c301240928b1709424e1c571868b01da1d843608b1b079a033455485230b4e28bc589883d00c102fe58b84a11632192c68e87c30127434458d84bb13e101260248b22809f2c6c31680ed163d012609286a101c6063c0268b21009e02fc1d9831d266a4634049944d0d3e01242d78b171f562c4a05fc0e301d61a84026804f01b64df418980f907762c8406f8b170a6e084405f40df81d22c8206dc0db01cd013e35080df102e1b34071804d1642055402780e901dd013e35080e3009a03ac0aa80930b96063c1d9802f063a50fc8c685a1289a013c34f8f2d201a451a049c0df102e1b3407186a10d8603ec048c093012103ee590809501dd03e658c84fd162d037e07180eb0776013401c80f91f82037c58a40eb81d603ec29b80e3009a4c7c01c40fb9642038c0c790e5102e1b3407480e31e6e439407740f981c60134877803881df2c8406d905113e103ae071804d0d422b32074c63514d1039e5908b170ffa2c4a071caa915c62c84071858314d1038e5548ae31642038c1d580e481c70efc5908b1913e212ec58d86330b4e1dac58b40df8a022afa06dca6917062c8206ac9fb1a2e27f45019443140103464f38aad156a04b455740cf8866130a05cc5c90d82196c35c40b383d6092c06983d08163288c1e88170815f000c03940ad957e2b248298ad28153033409240a5875202c202bc1bf124e015a051c0950d2d027e00e8124813301340924097893612640be81ff10ae51dc9e44093876600ba013c11519221c0c38791332466051c1b58659004d014e5a68ae90b062aba018c0511ab202546dd8a8d1a76025c6a380310126353c0c581ab1b361a6c40786d110161de43cf889b156e014c07040979ab201446dd8a8d012a00c4049869b100a3f3c0a280e11e9e2fea028d4c51ab202545468d3528260382018c6a11ab20f2c09580511ff2366c01840958c5a2e42049cd5901520ea469b4039803a34cc0c78093063a4cd4a1f83b326f616442cc8287051200bca2683bb0d3e062411480870542041c5f881390071024e51e801d1a66286c31a8093077603e440b86cd208628ba049ca3d1ff227641d68a31003a34cc51f8a3d01b228ca048c2c5287d022e27d81210a4101e661a8a9480ef4e0c09240758b32078a039c3b7029501be2da80a480cf167c03a40058ba20012032c10f0501018e284857e80c30c6c0f840558752038a029c62d0942192c0e084dd2272133426a851f0a3a107c0b293ac8067128482d402d9ffa464c58a40298ca22b3a006d13b16cd002e8598be88013057c9554007824a00240148007058e0184031806503ee1c743a283008013002c056802905c2001c0ea80611c0a474c5268daa800f02b40e4800700aa38fca318e49001600a41708e2301a60b1c006800900c2019c032803304d605bc5448e4d1c760c043a186fb0eea00b4331918107de0ca42998133036d00b6030806506021d0c3bf806700a600b42b74033815a072400380551c7e518c724800b00520b8471182c700c2019c0328e2b0066024c0488f710a8a3934332820a806702b40e4800700aa38fca318e490016))) (q (q (ReplayFast.packedGroup 6 0x140c0008125003a0a72018c00100661b0c01d81b3000200cc361801500be012c02880610daa222c01891fb1db1018600086c30066017c025805114a600c476c405f800200ea028c0510096000436180330282372c1948015034e047470b804900be4a4c9fa8f210922509202fc0150daa25b48624051800200cc36186411c9d012e00086408087014476c403b8c82359a019c0010a1d00be36a84b1008900b633d861f0be2025c9fa40278c76173405384e909ce06b401290d701a612a48144025849219fa00ac001004a27e400a8125009a2bac5a18b5716aa2ac42c18a7109762d3c65b8b36804b000400a8125009a2bac012802716862d5c5aa838f102e1a9c2838b36804f00045d6809900290096000866d16ad005600a8134803716d42e5881f01e90056092801500362bac02b89f8802b0054000838b0d0e2cdc5a18a350ca2141c2e186ab102e3e9c81580488037000400a828d013a170c59b8b4315d6141c0c7801b074a009401790c7231a0c7455883bb289a50b434f881b16a2031c0b4401b96862cdc5aa80d9002b2d5c000c001003600545a9401b8cc6000409a4005a1fe3e3c80a40038c7e00ea000c01b000205140924001804e006c000802d0066000c0218b3480071a4c001805f013e12ec03980050e8e2cec59e8a3116721f24556400580be1a4c1e781ab019a1ac459e8a31167200143e48b3a8087009c02485ad0036017c04f80a3101a00b40008043077628c457390f114d9010e3a38b3b146208745734033841e006a016c01b0a1a0492013c001167d006e00a804900022cfc59a8b25167a16b427d84890c5a42dc09091bf27d6022c81e880d101620143fc849f0c0e13643c4874b1f9e4bbc7a9802d07d2431400d8cdf1671006e53680f1167e2cf431688e711c6038436f8669244e15a45404001809200540138b67169241143da880f000242645ad4001804e00545a490450f6a203c5b385ad0b661a7405183a5028212ec006800106a60da4040807f044a01f400d40278092012c02180270cc62d2c5a28a6f006642dc2d9863f10160734557404b8092010c0138b4b168a088425d822a808718bc01384dd0c96198c5a585a7009242dc11085fd10162c9c2ae8779168e133432f92fb081600c41078693000602bc0ba40339696161c04f8ae8804f009c27c803280774b142c692ea804f049426e8ab9004e2d8c01d8b5d0a9201c459887ff028a3e549978a3c80770124092802716c6149455c84a10d1e411439887b116621e949e68116804f049432f802716ba18fc96281dd07e615641fa81450819009e32f812515721284347864b0a4618bc01387ed10a60c6c53c938715e5009e3ce913907f24baa00ac76107763f6400a803b009604940f281e703be018c02486c1019a196c32184e700161a7c15c847f0282136405c8d3306521a4c030848f0922019408c8043094e067c19e8a9712562b1c09b8bed0dee382c6c180271bc1019624285f080c31b0432d864309ce050426c83291fb213dc28e87bd1f4e3d04366806100ca222c2f840658d82196c273800b0d3e13643498043074a129c87f82d915e6158c230406182d604640308dc51bee41144f1400b8016150c396853080c71b0401d86430cb619f2025c3cd009500ee01d805f8d8202a201dc6c10cb600ea021c085037d00ee31d8be91ca619f430f809b011217c2015c69f095600ea00acfd909ee03b436085c90776012c69980cd079a077c02f8c33009200ac03185a50b6a005457e8b03161228a45538afb0126196402140638a6246b4217943880572bac51a8b290b8a2d0c5aa8b3714e200ac5a8405f9a662bac05c86c1019a34cc7ec865b01da172402484f7002a0edc0a081bf0186029c27484e727ea048a00acc87002a018c02f8b4e80c717ec18d80ad15b5017e5aa86330276414c5074015970e2ea45d38ad3149e10ec2e28c570029012e7ec86c101521442019d041009100260da9484800f0494019876100961a540c78009000e184c30d81270c36184c273805b19a207a417285f080b700640104009809600cc0c7944b0cea19bc0348695024e002403d81ec801307d434a86750cde00cc093867b26f61d8402584d9009206d40cb82150012042402d400980ae002202dc18f28960134127803926f6015c28f87bd1f4e016c03182bf21c2411459f405b94b60342019c0490192015c09280330cf6454c699805b00130094004405b824a34cc1dd84d900c6042402d4033824a34cc02683bb0096136402b8033012200d4024805f09ee016c031c05700c6019459f87bf16d50196420823a80c730d45a5405f80ae0494026804b009200d40488d330066063c1dd84d90212016c1d2918d046639bc02b805f186a2104260405b8092013401c805700b6019418a80630c6e148c2d4806b169a1e8c5a0406b809a00e42bd8067967e1efc5a5406396ba2d7c5a280631671019653c8a7b14da29bc031c25d0665016e4f38ab300b61f1c2a68a5f04ea3cf414f844b15762abc2fa8ab880b71ecc02d8b4d20562b4202dc81b21dd012e092800f9a66003a022cf0f1ace112c790400f809613640268039001e05a45ab8b37168614c42e180aa801f015c026806509b2015c320804d008a003c59f805b16d5003e0268039001e2d344ce8b32801f16bc026803900ae170c32983c32236) (ReplayFast.packedGroup 5 0x3c026804a806700fc261402f801213a400d400980660022014c6530051007600e805f1082171a015cb3510820092008c0430042018402f8051005e00ac25084bb0cb20c6c3e18010804316b4420865121b62ba42e386330b0e12ec5a2401d80ce007a007c60d008e0082005ca0d00c10026007812501220054004800b0daa007404d8684801f0054004800b00ca0074005801500121b5400786850bca17342f0803d00ba4182000c00100a9008e000802280d7000406a4065800202c2031c001025101860008b4c80bf000411b40418002010202ec0010319016e000810880a30004a59404b80023442023c001011d01160008c2080870004511403f8002047201dc001277500de00086c2806300045b2402f80022aea016c00116d100ae0008af4804b00045a0402180022c4200fc00116d500660008a7a802f0004501401180022d7a007c5cd003a4ab400a800900161b54092856d0d0a51dc31d808301360504862837b0022300406980372229002e0008009024a007427680150c82001c31d811d09ce12c4024900d001e197434f802b024e009429d800b267a12bc059830b004e069c1dd805d05fa000411b89f50f7e27da007c001003a12c480684e709d2001c3208125009617340d6800f0be24cf49fa888b185a0ee48a0808d12fa0172007c001003a18ec274811d09ce06b400785cd003a17c4a3b8021185a02ec29d82f2801f17342768673005a17c4a3b82d906f6007c0624009800206d400e81af002e006465f819d0012003c162839f0366030487686410095005e000819d001206d400e81250406003c162839f0be206bc00a8d9500621a1413890611eda288c194853b0b9a0be4513819a801f00740928205005e06bc9478010801300740d981af036a003ca3b93a7002e006402d8cbf001202f200bc00f003a0494102802f0be206bc008c49d0c76033a007c125003a004402b804d28e2003c3424011800204940e781cb003a080c102802f036606bc33180150d9e0f4416f81ad0d3e105c320803b009218ec27384c31f0a00fc00b8491091237f478c80111b221b1c6e540179bea005c6e1403f9b8e3a6c6b28d8d1bf23c74792825902ae011a01dc309035a00749fa803f08660b2c31e40318c26186c33e402f8c2200642b6401d824a0074000802f00661b0c01d804a805f0004019803b0d86010c0008049007600c405a80330d8600bc94984b127ea0112017c001023a00ec36180330282372c19482c7009200c405a8125002a3c9c86281630b1a04dc78c86f719221c0c67e86c51b2237f451380d312d200ba025c00101e5010e0008381008500ee00094c5002a)) (q (ReplayFast.packedGroup 4 0x16029800a80070124000801509fa40f47d086a30b8621047f1800d0006026451c4003801200dc00a8001108200340038695077613f481e863b0a62197434f80030d060a6c0028033093e1892002c0051e720e940c98ea900b20d4c12e40038cba18ec034869f0b664034043800307e6083409e400d808600040048037002a014c009812480030124030843d002a007c0068001100a3f3c3eb8024801b0184092804d0072002401b801500ae005c006943f063a0ecc143944d004a1a7c018812d0091003602b8017003e005400c8f45100a3f3c024904500490026004803d002a016c00d8049001a010c0158011003b43fc278880500c22ba40368a32801b00f400d80490b5a003431d801500ae001c01a8083024a024401c825d01a201ac821878304ea203403088cd0061006e00d80990039006e2e5800d0c7613b42da801b005e0dd4183881f027e00cc956928a803b00f400a80c1003a0494011804909e20104015401d801a00541d28125004e0eec00e8048804f0504013861b0cba42c45418a87044e0b14991400d807600f400a8b49005a13f40248fa1108240f41dd86a30b8628ec59e91c301b218cc04a83a516b64cfca02800c807700ec331809f007a005401f909b00920104420403f8cc6027c022403d824a012400f801500ce) (q (ReplayFast.packedGroup 2 0x14000801500064f54014800f0d4e205c7d3804e800b000c0028099147900160008003167e194400a93d50b864f7c3514003801200dc00080150006001402b805b166a014c51989f70ca2170c35188170d9a3d145378141076602840408062800b005402480030002002401b805b166a014c00280210039) (ReplayFast.packedGroup 0 0x92)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30279 : (runProg 6 (evenMask 217) (s30279,get4 s30279 0) p30279).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [1] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 38] [2] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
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
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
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
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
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
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h64 h78 h91 h96 h106 h107 h110 h112 h116 h120
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u110 (R u106 (R u78 Z2381 78) 106) 110)
  have u102 := (R u110 (R u106 (R u78 Z2392 78) 106) 110)
  have u126 := (R u110 (R u106 (R u78 Z2393 78) 106) 110)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s30279 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3866,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z784 u14 14) u32 32),(R (R (R Z5125 u32 32) u96 96) u126 126),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1787,(R Z6100 u64 64),Z1787,Z1787⟩,⟨(R u57 Z2922 57),Z7317,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z163 68),(R (R Z4264 u32 32) u96 96),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u117 Z1059 117),(R Z5360 u102 102),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2028,Z6366,Z2028,Z2028⟩,⟨Z3101,Z7585,Z3101,Z3101⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4458 u32 32) u96 96),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R (R Z1207 u32 32) u56 56),(R (R Z5557 u107 107) u126 126),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2407,(R Z6597 u64 64),Z2407,Z2407⟩,⟨Z3420,Z7784,Z3420,Z3420⟩⟩,⟨⟨Z619,(R (R Z4668 u112 112) u126 126),Z619,Z619⟩,⟨(R (R Z1442 u91 91) u96 96),(R (R Z5718 u107 107) u112 112),(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨(R u53 Z2728 53),(R Z6981 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z3922 u32 32) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z888,(R (R (R Z5209 u32 32) u91 91) u96 96),Z888,Z888⟩,⟨(R u4 Z1831 4),Z6170,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u121 Z2941 121),Z7429,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z202 65),(R (R (R Z4320 u32 32) u91 91) u96 96),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1102,Z5407,Z1102,Z1102⟩,⟨(R u57 Z2095 57),Z6422,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3211,(R (R Z7632 u64 64) u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z418 65),(R Z4491 u102 102),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1271 121),(R (R (R (R Z5596 u32 32) u96 96) u102 102) u126 126),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6666 u116 116),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3488,(R Z7841 u64 64),Z3488,Z3488⟩⟩,⟨⟨(R u78 Z684 78),Z4728,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1498,(R (R Z5801 u107 107) u112 112),Z1498,Z1498⟩,⟨(R u117 Z2751 117),Z7079,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3722⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4102 u15 15),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z941,(R Z5255 u102 102),Z941,Z941⟩,⟨(R u117 Z1909 117),Z6234,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u121 Z2981 121),(R Z7472 u116 116),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u78 Z262 78),(R Z4374 u102 102),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1126,(R (R Z5449 u91 91) u102 102),Z1126,Z1126⟩,⟨(R u106 Z2182 106),(R Z6489 u64 64),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u120 Z3295 120),(R (R Z7687 u64 64) u116 116),(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),Z4534,(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨Z1326,(R (R (R Z5624 u32 32) u96 96) u107 107),Z1326,Z1326⟩,⟨(R Z2610 u116 116),Z6787,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3546⟩,⟨⟨Z732,(R (R (R (R Z4989 u15 15) u32 32) u96 96) u126 126),Z732,Z732⟩,⟨Z1568,Z5962,Z1568,Z1568⟩,⟨(R u53 Z2820 53),(R Z7157 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3763⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4196 u91 91),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u4 Z987 4),(R (R Z5318 u91 91) u107 107),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1998,Z6302,Z1998,Z1998⟩,⟨(R (R Z3050 u91 91) u107 107),(R Z7520 u116 116),(R (R Z3050 u91 91) u107 107),(R (R Z3050 u91 91) u107 107)⟩⟩,⟨⟨Z329,(R (R Z4428 u32 32) u96 96),Z329,Z329⟩,⟨Z1161,(R Z5500 u91 91),Z1161,Z1161⟩,⟨(R Z2264 u42 42),Z6546,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3359,(R Z7740 u64 64),Z3359,Z3359⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4624 u109 109) u112 112),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1363,(R (R Z5644 u32 32) u96 96),Z1363,Z1363⟩,⟨Z2670,(R Z6868 u64 64),Z2670,Z2670⟩,Z3591⟩,⟨⟨Z748,Z5077,Z748,Z748⟩,⟨(R u65 Z1698 65),(R Z6028 u64 64),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u120 Z2899 120),(R Z7247 u64 64),(R u120 Z2899 120),(R u120 Z2899 120)⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3875,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z811,(R Z5135 u102 102),Z811,Z811⟩,⟨Z1797,Z6118,Z1797,Z1797⟩,⟨(R u57 Z2929 57),Z7350,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z167 68),Z4290,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u117 Z1069 117),(R (R Z5383 u107 107) u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2032,Z6382,Z2032,Z2032⟩,⟨Z3105,(R Z7596 u64 64),Z3105,Z3105⟩⟩,⟨⟨(R u68 Z373 68),(R (R (R Z4463 u32 32) u96 96) u126 126),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u120 Z1215 120),(R (R Z5570 u112 112) u126 126),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z2415,Z6618,Z2415,Z2415⟩,⟨Z3427,(R Z7795 u64 64),Z3427,Z3427⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4676,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R Z1446 u96 96),(R Z5726 u109 109),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u117 Z2737 117),(R Z7021 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4063 u15 15) u91 91),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z905,(R (R Z5222 u32 32) u96 96),Z905,Z905⟩,⟨(R u4 Z1837 4),Z6186,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u121 Z2945 121),Z7439,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4336 u91 91) u107 107),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1107,(R (R (R (R Z5431 u32 32) u91 91) u96 96) u102 102),Z1107,Z1107⟩,⟨(R u106 Z2164 106),(R Z6442 u116 116),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R Z3235 u64 64),Z7649,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4504 u102 102),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1288,(R (R (R Z5601 u32 32) u96 96) u112 112),Z1288,Z1288⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6682 u116 116),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3495,(R (R Z7848 u64 64) u116 116),Z3495,Z3495⟩⟩,⟨⟨(R u110 (R u78 Z688 78) 110),(R (R (R Z4939 u15 15) u32 32) u96 96),(R u110 (R u78 Z688 78) 110),(R u110 (R u78 Z688 78) 110)⟩,⟨Z1507,(R (R (R Z5821 u109 109) u112 112) u126 126),Z1507,Z1507⟩,⟨(R u53 Z2759 53),(R Z7106 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3729⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4138 u32 32) u96 96),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z966,(R (R Z5278 u107 107) u112 112),Z966,Z966⟩,⟨Z1931,Z6250,Z1931,Z1931⟩,⟨(R u57 Z3001 57),Z7480,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z291,(R Z4390 u109 109),Z291,Z291⟩,⟨Z1134,(R (R (R Z5474 u91 91) u107 107) u112 112),Z1134,Z1134⟩,⟨Z2196,Z6498,Z2196,Z2196⟩,⟨Z3323,(R Z7704 u64 64),Z3323,Z3323⟩⟩,⟨⟨Z517,Z4552,Z517,Z517⟩,⟨Z1335,(R (R (R Z5629 u32 32) u96 96) u109 109),Z1335,Z1335⟩,⟨Z2634,(R Z6805 u64 64),Z2634,Z2634⟩,Z3551⟩,⟨⟨Z736,(R (R Z5028 u15 15) u107 107),Z736,Z736⟩,⟨Z1594,Z5978,Z1594,Z1594⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z7166 u64 64),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩,Z3784⟩⟩,⟨⟨⟨(R u4 Z150 4),(R (R Z4203 u32 32) u96 96),(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u68 Z1002 68),(R (R (R Z5340 u32 32) u96 96) u102 102),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2008,Z6316,Z2008,Z2008⟩,⟨(R Z3074 u64 64),(R Z7538 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u4 Z335 4),(R (R (R Z4436 u32 32) u96 96) u107 107),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1167,(R (R (R Z5513 u32 32) u96 96) u109 109),Z1167,Z1167⟩,⟨(R u106 Z2284 106),(R Z6564 u116 116),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3378,Z7751,Z3378,Z3378⟩⟩,⟨⟨(R u4 Z566 4),(R Z4638 u109 109),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1396,(R (R Z5651 u32 32) u96 96),Z1396,Z1396⟩,⟨Z2681,Z6898,Z2681,Z2681⟩,Z3596⟩,⟨⟨Z752,(R (R Z5090 u91 91) u102 102),Z752,Z752⟩,⟨Z1712,Z6042,Z1712,Z1712⟩,⟨(R u120 (R Z2906 u116 116) 120),Z7254,(R u120 (R Z2906 u116 116) 120),(R u120 (R Z2906 u116 116) 120)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3879,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z845 65),(R Z5164 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1815 u107 107),Z6134,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u121 Z2933 121),(R Z7369 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z171 68),Z4303,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1087,(R (R Z5390 u109 109) u112 112),Z1087,Z1087⟩,⟨Z2045,(R Z6400 u64 64),Z2045,Z2045⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7609,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z387,(R (R Z4467 u32 32) u96 96),Z387,Z387⟩,⟨(R Z1229 u96 96),(R Z5586 u126 126),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R (R (R Z2449 u107 107) u109 109) u112 112),Z6630,(R (R (R Z2449 u107 107) u109 109) u112 112),(R (R (R Z2449 u107 107) u109 109) u112 112)⟩,⟨Z3443,Z7820,Z3443,Z3443⟩⟩,⟨⟨(R u78 Z631 78),(R Z4688 u126 126),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1470,Z5738,Z1470,Z1470⟩,⟨(R u117 Z2741 117),(R Z7035 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4072 u15 15) u32 32) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z914,(R (R (R Z5238 u32 32) u96 96) u107 107),Z914,Z914⟩,⟨(R u68 Z1853 68),Z6202,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u57 Z2950 57),Z7455,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4344 u91 91) u112 112),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1116,(R (R (R (R Z5436 u32 32) u91 91) u96 96) u112 112),Z1116,Z1116⟩,⟨(R u110 (R u106 Z2173 106) 110),Z6454,(R u110 (R u106 Z2173 106) 110),(R u110 (R u106 Z2173 106) 110)⟩,⟨Z3244,(R Z7666 u64 64),Z3244,Z3244⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z4512 u102 102),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1305,(R (R (R Z5606 u32 32) u96 96) u126 126),Z1305,Z1305⟩,⟨Z2572,(R (R Z6710 u64 64) u116 116),Z2572,Z2572⟩,Z3503⟩,⟨⟨(R u78 Z692 78),(R (R (R Z4966 u15 15) u32 32) u96 96),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1531,(R (R Z5826 u109 109) u126 126),Z1531,Z1531⟩,⟨(R u53 Z2763 53),(R Z7127 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3737⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4154 u107 107),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z970,(R Z5289 u109 109),Z970,Z970⟩,⟨(R Z1948 u46 46),Z6266,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 Z3011 57),Z7490,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z307 u15 15),Z4398,(R Z307 u15 15),(R Z307 u15 15)⟩,⟨Z1146,(R (R Z5480 u91 91) u107 107),Z1146,Z1146⟩,⟨Z2210,Z6514,Z2210,Z2210⟩,⟨Z3337,Z7720,Z3337,Z3337⟩⟩,⟨⟨(R (R Z544 u91 91) u107 107),(R (R Z4596 u107 107) u112 112),(R (R Z544 u91 91) u107 107),(R (R Z544 u91 91) u107 107)⟩,⟨Z1339,(R (R (R Z5633 u32 32) u96 96) u112 112),Z1339,Z1339⟩,⟨Z2659,(R Z6828 u64 64),Z2659,Z2659⟩,Z3577⟩,⟨⟨Z740,(R (R Z5035 u15 15) u109 109),Z740,Z740⟩,⟨(R (R Z1601 u91 91) u96 96),Z5994,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u117 Z2844 117),Z7212,(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z3792⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4224 u109 109),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u68 Z1013 68),(R (R (R Z5345 u32 32) u96 96) u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2016,Z6330,Z2016,Z2016⟩,⟨Z3085,(R (R Z7566 u64 64) u116 116),Z3085,Z3085⟩⟩,⟨⟨(R u4 Z345 4),(R (R (R Z4443 u32 32) u96 96) u112 112),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1177,(R (R Z5518 u32 32) u96 96),Z1177,Z1177⟩,⟨(R Z2316 u46 46),Z6578,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3385,(R Z7762 u64 64),Z3385,Z3385⟩⟩,⟨⟨(R u68 Z581 68),(R Z4648 u109 109),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1409,(R (R (R Z5678 u102 102) u107 107) u126 126),Z1409,Z1409⟩,⟨(R Z2692 u56 56),(R Z6916 u64 64),(R Z2692 u56 56),(R Z2692 u56 56)⟩,Z3620⟩,⟨⟨Z756,(R (R (R Z5115 u32 32) u96 96) u102 102),Z756,Z756⟩,⟨(R Z1738 u42 42),Z6062,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u120 (R Z2910 u116 116) 120),Z7275,(R u120 (R Z2910 u116 116) 120),(R u120 (R Z2910 u116 116) 120)⟩,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3883,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z864,(R Z5177 u112 112),Z864,Z864⟩,⟨(R u4 Z1822 4),Z6150,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u121 Z2937 121),Z7403,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z175,(R Z4314 u91 91),Z175,Z175⟩,⟨Z1094,(R Z5397 u112 112),Z1094,Z1094⟩,⟨(R u120 Z2062 120),Z6412,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R Z3180 u64 64),(R Z7622 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4478 u102 102) u107 107),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u57 Z1245 57),(R (R (R (R Z5591 u32 32) u96 96) u102 102) u112 112),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2463,(R Z6650 u64 64),Z2463,Z2463⟩,⟨Z3470,(R Z7831 u64 64),Z3470,Z3470⟩⟩,⟨⟨(R u78 Z679 78),(R Z4704 u126 126),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1487,(R (R Z5793 u107 107) u109 109),Z1487,Z1487⟩,⟨(R u117 Z2745 117),(R Z7052 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4090 u15 15) u109 109),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z928,(R (R Z5242 u32 32) u96 96),Z928,Z928⟩,⟨Z1871,Z6222,Z1871,Z1871⟩,⟨(R u121 Z2974 121),Z7461,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z249 u14 14),(R (R Z4364 u91 91) u126 126),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1120,(R (R (R (R Z5441 u32 32) u91 91) u96 96) u126 126),Z1120,Z1120⟩,⟨(R u106 Z2177 106),Z6474,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3259,(R Z7677 u64 64),Z3259,Z3259⟩⟩,⟨⟨(R u78 Z472 78),(R Z4524 u109 109),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1316,(R (R (R Z5619 u32 32) u96 96) u107 107),Z1316,Z1316⟩,⟨Z2605,(R Z6730 u64 64),Z2605,Z2605⟩,Z3539⟩,⟨⟨(R u110 (R u78 Z696 78) 110),(R (R (R (R Z4984 u15 15) u32 32) u96 96) u112 112),(R u110 (R u78 Z696 78) 110),(R u110 (R u78 Z696 78) 110)⟩,⟨(R (R Z1548 u96 96) u126 126),Z5895,(R (R Z1548 u96 96) u126 126),(R (R Z1548 u96 96) u126 126)⟩,⟨Z2806,(R Z7144 u64 64),Z2806,Z2806⟩,Z3756⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4179,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z980 4),(R Z5297 u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1984,(R Z6286 u116 116),Z1984,Z1984⟩,⟨(R u57 Z3015 57),Z7501,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z321,(R (R (R Z4423 u32 32) u96 96) u102 102),Z321,Z321⟩,⟨Z1156,(R (R (R Z5486 u91 91) u109 109) u126 126),Z1156,Z1156⟩,⟨Z2242,Z6534,Z2242,Z2242⟩,⟨Z3352,(R Z7731 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u4 Z551 4),(R Z4612 u107 107),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1347,(R (R Z5638 u32 32) u96 96),Z1347,Z1347⟩,⟨(R Z2663 u116 116),Z6845,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3583⟩,⟨⟨Z744,(R (R Z5060 u32 32) u96 96),Z744,Z744⟩,⟨(R u1 Z1663 1),Z6010,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2848 117),(R Z7226 u64 64),(R u117 Z2848 117),(R u117 Z2848 117)⟩,Z3799⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4252,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u53 Z1038 53),(R (R (R Z5350 u32 32) u96 96) u126 126),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2024,Z6350,Z2024,Z2024⟩,⟨Z3094,(R Z7577 u64 64),Z3094,Z3094⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4449 u32 32) u96 96),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1181,(R Z5534 u109 109),Z1181,Z1181⟩,⟨Z2402,Z6590,Z2402,Z2402⟩,⟨Z3413,(R Z7775 u64 64),Z3413,Z3413⟩⟩,⟨⟨(R u68 Z589 68),(R Z4653 u112 112),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1420 u32 32),(R (R Z5687 u102 102) u112 112),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u53 Z2724 53),(R Z6945 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3641⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R (R (R Z5120 u32 32) u96 96) u112 112),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1765,Z6078,Z1765,Z1765⟩,⟨(R u57 Z2917 57),Z7284,(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3868,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u78 Z785 78),(R (R Z5126 u32 32) u96 96),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1788,Z6106,Z1788,Z1788⟩,⟨(R u57 Z2926 57),Z7329,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z164 68),(R Z4266 u102 102),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u117 Z1062 117),Z5368,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2029,Z6370,Z2029,Z2029⟩,⟨(R Z3102 u116 116),(R Z7586 u116 116),(R Z3102 u116 116),(R Z3102 u116 116)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4459 u32 32) u96 96),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R (R Z1208 u32 32) u56 56),(R (R Z5559 u109 109) u112 112),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨Z2409,Z6602,Z2409,Z2409⟩,⟨Z3422,(R Z7786 u64 64),Z3422,Z3422⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4669 u112 112),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R (R Z1443 u91 91) u96 96),(R Z5719 u107 107),(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨(R u53 Z2729 53),(R Z6991 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3950,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z895,(R (R Z5214 u91 91) u109 109),Z895,Z895⟩,⟨(R u4 Z1833 4),Z6174,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u121 Z2942 121),Z7431,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4322 u91 91) u102 102),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1103,(R (R (R Z5418 u32 32) u91 91) u96 96),Z1103,Z1103⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6426,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R Z3232 u64 64),(R Z7641 u116 116),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4492 u102 102),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1279 121),(R (R (R Z5597 u32 32) u96 96) u102 102),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6670 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3489,(R (R Z7842 u64 64) u116 116),Z3489,Z3489⟩⟩,⟨⟨(R u110 (R u78 Z685 78) 110),(R Z4732 u126 126),(R u110 (R u78 Z685 78) 110),(R u110 (R u78 Z685 78) 110)⟩,⟨Z1499,(R Z5802 u107 107),Z1499,Z1499⟩,⟨(R u117 Z2752 117),Z7084,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3725⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4112 u15 15),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z942,Z5263,Z942,Z942⟩,⟨(R u117 Z1913 117),Z6238,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z7473 u64 64),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u78 Z268 78),Z4380,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1127,(R (R Z5451 u91 91) u102 102),Z1127,Z1127⟩,⟨(R u106 Z2186 106),(R Z6491 u64 64),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R (R (R Z3313 u96 96) u112 112) u126 126),Z7688,(R (R (R Z3313 u96 96) u112 112) u126 126),(R (R (R Z3313 u96 96) u112 112) u126 126)⟩⟩,⟨⟨Z493,Z4536,Z493,Z493⟩,⟨Z1328,(R (R (R (R Z5625 u32 32) u96 96) u109 109) u112 112),Z1328,Z1328⟩,⟨Z2611,Z6790,Z2611,Z2611⟩,Z3547⟩,⟨⟨Z733,(R (R (R Z4990 u15 15) u32 32) u96 96),Z733,Z733⟩,⟨Z1571,Z5966,Z1571,Z1571⟩,⟨(R u53 Z2821 53),Z7160,(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3776⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4198,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u4 Z989 4),(R Z5322 u91 91),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2003,Z6306,Z2003,Z2003⟩,⟨Z3052,Z7528,Z3052,Z3052⟩⟩,⟨⟨Z330,(R (R (R Z4433 u32 32) u96 96) u107 107),Z330,Z330⟩,⟨Z1163,(R (R (R Z5509 u32 32) u96 96) u102 102),Z1163,Z1163⟩,⟨(R Z2266 u42 42),Z6550,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3373,Z7745,Z3373,Z3373⟩⟩,⟨⟨(R u4 Z561 4),(R Z4626 u109 109),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1365,(R (R (R Z5645 u32 32) u96 96) u126 126),Z1365,Z1365⟩,⟨Z2674,(R Z6873 u64 64),Z2674,Z2674⟩,Z3593⟩,⟨⟨Z749,Z5082,Z749,Z749⟩,⟨(R u65 Z1700 65),Z6030,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u120 Z2900 120),Z7248,(R u120 Z2900 120),(R u120 Z2900 120)⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3876,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z814 1),(R Z5137 u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1803,Z6122,Z1803,Z1803⟩,⟨(R u121 Z2930 121),(R Z7352 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z168 68),Z4291,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1070,(R Z5384 u107 107),Z1070,Z1070⟩,⟨Z2035,Z6390,Z2035,Z2035⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7597,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z377 68),(R (R (R Z4464 u32 32) u96 96) u126 126),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u120 Z1218 120),(R Z5571 u112 112),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2418,(R Z6622 u116 116),Z2418,Z2418⟩,⟨Z3428,(R (R Z7796 u64 64) u116 116),Z3428,Z3428⟩⟩,⟨⟨(R u78 Z626 78),Z4682,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1447,(R (R Z5730 u109 109) u126 126),Z1447,Z1447⟩,⟨(R u117 Z2738 117),(R Z7026 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4069 u15 15) u32 32) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z908,(R Z5227 u109 109),Z908,Z908⟩,⟨(R u4 Z1838 4),Z6190,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2946,Z7441,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4338 u91 91) u109 109),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1110,(R (R (R Z5432 u32 32) u91 91) u96 96),Z1110,Z1110⟩,⟨(R u110 (R u106 Z2167 106) 110),(R Z6446 u64 64),(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,⟨Z3237,(R Z7651 u64 64),Z3237,Z3237⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4505 u102 102) u126 126),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1299,(R (R Z5602 u32 32) u96 96),Z1299,Z1299⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6686 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3498,(R (R Z7852 u64 64) u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u78 Z689 78),(R Z4941 u15 15),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1509,(R (R Z5822 u109 109) u112 112),Z1509,Z1509⟩,⟨(R u53 Z2760 53),Z7115,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3732⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4139 u32 32) u96 96),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z967 u91 91),(R Z5282 u107 107),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1937,Z6254,Z1937,Z1937⟩,⟨(R u57 Z3002 57),(R Z7482 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z302 u15 15),(R Z4392 u109 109),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1135,(R (R Z5476 u91 91) u107 107),Z1135,Z1135⟩,⟨Z2198,Z6502,Z2198,Z2198⟩,⟨Z3327,Z7715,Z3327,Z3327⟩⟩,⟨⟨(R Z518 u15 15),(R (R Z4590 u107 107) u109 109),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1336,(R (R (R (R Z5630 u32 32) u96 96) u109 109) u126 126),Z1336,Z1336⟩,⟨Z2635,Z6809,Z2635,Z2635⟩,Z3566⟩,⟨⟨Z737,(R (R (R Z5029 u15 15) u109 109) u112 112),Z737,Z737⟩,⟨Z1595,Z5982,Z1595,Z1595⟩,⟨(R u120 (R u117 Z2835 117) 120),(R Z7171 u64 64),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩,Z3786⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4204 u32 32) u96 96),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u68 Z1004 68),(R (R Z5341 u32 32) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2010,Z6318,Z2010,Z2010⟩,⟨(R Z3075 u64 64),(R Z7551 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u4 Z339 4),(R (R (R Z4438 u32 32) u96 96) u109 109),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1172,(R (R (R Z5514 u32 32) u96 96) u112 112),Z1172,Z1172⟩,⟨(R (R Z2293 u107 107) u112 112),(R Z6566 u64 64),(R (R Z2293 u107 107) u112 112),(R (R Z2293 u107 107) u112 112)⟩,⟨Z3380,(R Z7753 u64 64),Z3380,Z3380⟩⟩,⟨⟨(R u68 Z574 68),(R Z4640 u109 109),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1397,(R (R (R Z5652 u32 32) u96 96) u126 126),Z1397,Z1397⟩,⟨(R Z2689 u56 56),(R Z6900 u64 64),(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3603⟩,⟨⟨Z753,(R (R Z5102 u32 32) u96 96),Z753,Z753⟩,⟨(R Z1734 u42 42),Z6044,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u120 (R Z2907 u116 116) 120),(R Z7256 u64 64),(R u120 (R Z2907 u116 116) 120),(R u120 (R Z2907 u116 116) 120)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3880,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z849 65),(R (R Z5165 u109 109) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1816 u107 107),Z6138,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u121 Z2934 121),Z7380,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z172 68),Z4309,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1088,(R Z5394 u109 109),Z1088,Z1088⟩,⟨(R Z2053 u56 56),Z6402,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7615,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4468 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1235,(R (R (R Z5587 u32 32) u96 96) u102 102),Z1235,Z1235⟩,⟨(R (R (R Z2450 u107 107) u109 109) u112 112),Z6634,(R (R (R Z2450 u107 107) u109 109) u112 112),(R (R (R Z2450 u107 107) u109 109) u112 112)⟩,⟨Z3445,(R Z7822 u64 64),Z3445,Z3445⟩⟩,⟨⟨(R u78 Z633 78),Z4690,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1473,(R Z5745 u126 126),Z1473,Z1473⟩,⟨(R u117 Z2742 117),(R (R Z7036 u64 64) u116 116),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4076 u15 15) u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z915,(R (R (R Z5239 u32 32) u96 96) u109 109),Z915,Z915⟩,⟨(R u68 Z1857 68),Z6206,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u57 Z2951 57),Z7456,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z225,(R Z4346 u91 91),Z225,Z225⟩,⟨Z1117,(R (R (R Z5437 u32 32) u91 91) u96 96),Z1117,Z1117⟩,⟨(R u110 (R u106 Z2174 106) 110),Z6462,(R u110 (R u106 Z2174 106) 110),(R u110 (R u106 Z2174 106) 110)⟩,⟨Z3247,(R Z7672 u64 64),Z3247,Z3247⟩⟩,⟨⟨(R Z464 u42 42),(R Z4518 u107 107),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1310,(R (R Z5607 u32 32) u96 96),Z1310,Z1310⟩,⟨Z2576,(R (R Z6712 u64 64) u116 116),Z2576,Z2576⟩,Z3505⟩,⟨⟨(R u110 (R u78 Z693 78) 110),(R (R (R (R Z4979 u15 15) u32 32) u96 96) u102 102),(R u110 (R u78 Z693 78) 110),(R u110 (R u78 Z693 78) 110)⟩,⟨(R u78 Z1532 78),(R (R Z5830 u109 109) u126 126),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u120 (R u117 Z2780 117) 120),Z7128,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩,Z3738⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4158 u109 109),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z973 4),(R (R Z5290 u109 109) u126 126),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1977,Z6270,Z1977,Z1977⟩,⟨(R u57 Z3012 57),Z7492,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z315,Z4402,Z315,Z315⟩,⟨Z1148,(R (R (R Z5481 u91 91) u109 109) u112 112),Z1148,Z1148⟩,⟨Z2212,Z6522,Z2212,Z2212⟩,⟨Z3339,(R Z7722 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z4598 u107 107),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨Z1340,(R (R (R Z5635 u32 32) u96 96) u112 112),Z1340,Z1340⟩,⟨(R Z2660 u116 116),Z6836,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3579⟩,⟨⟨Z741,(R (R Z5036 u15 15) u112 112),Z741,Z741⟩,⟨(R (R Z1602 u91 91) u96 96),Z5998,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u117 Z2845 117),Z7217,(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3794⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4236,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1023,(R (R Z5346 u32 32) u96 96),Z1023,Z1023⟩,⟨Z2018,Z6338,Z2018,Z2018⟩,⟨Z3088,Z7567,Z3088,Z3088⟩⟩,⟨⟨(R u4 Z346 4),(R (R (R Z4444 u32 32) u96 96) u112 112),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1178,(R (R (R Z5519 u32 32) u96 96) u126 126),Z1178,Z1178⟩,⟨(R Z2318 u46 46),Z6580,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3386,(R Z7766 u116 116),Z3386,Z3386⟩⟩,⟨⟨(R u68 Z583 68),(R Z4649 u112 112),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1415 u32 32),(R (R Z5681 u102 102) u109 109),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u53 Z2721 53),(R Z6931 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3633⟩,⟨⟨Z757,(R (R Z5116 u32 32) u96 96),Z757,Z757⟩,⟨(R u106 Z1746 106),Z6066,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u120 (R Z2911 u116 116) 120),(R Z7277 u64 64),(R u120 (R Z2911 u116 116) 120),(R u120 (R Z2911 u116 116) 120)⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3884,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z882,(R (R Z5195 u32 32) u96 96),Z882,Z882⟩,⟨(R u4 Z1825 4),Z6158,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u121 Z2938 121),Z7408,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u1 Z176 1),(R (R (R Z4317 u32 32) u91 91) u96 96),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1097,(R Z5402 u112 112),Z1097,Z1097⟩,⟨(R u120 Z2066 120),Z6414,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R (R Z3181 u46 46) u64 64),Z7624,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4484 u102 102) u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1248 57),(R (R (R Z5592 u32 32) u96 96) u102 102),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2472,(R Z6652 u64 64),Z2472,Z2472⟩,⟨Z3471,(R (R Z7832 u64 64) u116 116),Z3471,Z3471⟩⟩,⟨⟨(R u78 Z681 78),Z4708,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1495,(R (R (R Z5794 u107 107) u109 109) u126 126),Z1495,Z1495⟩,⟨(R u117 Z2747 117),Z7065,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3716⟩⟩,⟨⟨⟨Z35,(R (R Z4092 u15 15) u109 109),Z35,Z35⟩,⟨Z935,(R (R Z5244 u32 32) u96 96),Z935,Z935⟩,⟨(R u53 Z1874 53),Z6224,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u121 (R u106 Z2975 106) 121),Z7465,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R Z250 u14 14),(R (R Z4370 u32 32) u96 96),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1123,(R (R (R Z5442 u32 32) u91 91) u96 96),Z1123,Z1123⟩,⟨(R u106 Z2178 106),Z6481,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z3260,Z7679,Z3260,Z3260⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R Z4526 u112 112),(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨Z1317,(R (R (R Z5620 u32 32) u96 96) u107 107),Z1317,Z1317⟩,⟨(R Z2607 u116 116),Z6745,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3540⟩,⟨⟨(R u110 (R u78 Z697 78) 110),(R (R (R Z4985 u15 15) u32 32) u96 96),(R u110 (R u78 Z697 78) 110),(R u110 (R u78 Z697 78) 110)⟩,⟨Z1553,Z5903,Z1553,Z1553⟩,⟨(R u53 Z2817 53),Z7147,(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3758⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4184 u126 126),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z982 4),(R Z5305 u126 126),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1986,(R Z6290 u64 64),Z1986,Z1986⟩,⟨(R u121 Z3026 121),Z7509,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z322,(R (R (R Z4424 u32 32) u96 96) u102 102),Z322,Z322⟩,⟨Z1157,(R (R (R Z5492 u91 91) u112 112) u126 126),Z1157,Z1157⟩,⟨Z2247,Z6538,Z2247,Z2247⟩,⟨Z3353,Z7734,Z3353,Z3353⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4616 u107 107) u126 126),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1349,(R (R Z5640 u32 32) u96 96),Z1349,Z1349⟩,⟨Z2665,(R Z6847 u64 64),Z2665,Z2665⟩,Z3585⟩,⟨⟨Z745,(R Z5061 u102 102),Z745,Z745⟩,⟨(R u1 Z1672 1),Z6018,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u120 Z2893 120),Z7235,(R u120 Z2893 120),(R u120 Z2893 120)⟩,Z3800⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4256 u91 91),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 Z1053 117),(R (R Z5351 u32 32) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2025,Z6354,Z2025,Z2025⟩,⟨Z3097,Z7578,Z3097,Z3097⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4450 u32 32) u96 96),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1182,(R Z5535 u112 112),Z1182,Z1182⟩,⟨Z2403,Z6592,Z2403,Z2403⟩,⟨Z3415,Z7779,Z3415,Z3415⟩⟩,⟨⟨(R u68 Z590 68),(R Z4656 u112 112),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1435,(R (R (R Z5691 u102 102) u112 112) u126 126),Z1435,Z1435⟩,⟨(R u53 Z2725 53),(R Z6958 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3642⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),(R (R Z5121 u32 32) u96 96),(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨Z1770,Z6090,Z1770,Z1770⟩,⟨(R u57 Z2918 57),(R Z7290 u116 116),(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3873,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u78 Z786 78),(R Z5127 u102 102),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1789,Z6110,Z1789,Z1789⟩,⟨(R u57 Z2927 57),Z7340,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z165 68),(R Z4282 u109 109),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u117 Z1064 117),(R Z5371 u126 126),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2030,Z6374,Z2030,Z2030⟩,⟨(R Z3103 u116 116),(R Z7587 u64 64),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4460 u32 32) u96 96),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1211,(R Z5563 u109 109),Z1211,Z1211⟩,⟨Z2412,Z6606,Z2412,Z2412⟩,⟨Z3424,Z7788,Z3424,Z3424⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4672 u112 112),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R Z1444 u91 91),(R Z5724 u107 107),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R u53 Z2731 53),(R Z7000 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4052 u15 15),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z899,(R (R Z5215 u91 91) u112 112),Z899,Z899⟩,⟨(R u4 Z1834 4),Z6178,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u121 Z2943 121),(R Z7433 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4328 u91 91),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1104,(R (R Z5423 u91 91) u109 109),Z1104,Z1104⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6430,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R Z3233 u64 64),(R Z7642 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4496 u102 102),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1280 121),(R (R (R Z5599 u32 32) u96 96) u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6677,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3491,(R Z7846 u116 116),Z3491,Z3491⟩⟩,⟨⟨(R u78 Z686 78),(R (R (R Z4908 u15 15) u32 32) u96 96),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1500,(R (R Z5814 u107 107) u126 126),Z1500,Z1500⟩,⟨Z2753,Z7098,Z2753,Z2753⟩,Z3726⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4116 u15 15) u126 126),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z950,(R Z5266 u126 126),Z950,Z950⟩,⟨(R (R Z1919 u102 102) u109 109),Z6242,(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨Z2999,Z7476,Z2999,Z2999⟩⟩,⟨⟨(R Z277 u102 102),(R Z4386 u107 107),(R Z277 u102 102),(R Z277 u102 102)⟩,⟨Z1128,(R (R Z5456 u91 91) u109 109),Z1128,Z1128⟩,⟨Z2191,(R Z6492 u64 64),Z2191,Z2191⟩,⟨Z3319,(R Z7696 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R Z514 u15 15),Z4542,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1329,(R (R (R Z5626 u32 32) u96 96) u109 109),Z1329,Z1329⟩,⟨Z2613,Z6795,Z2613,Z2613⟩,Z3548⟩,⟨⟨Z734,(R (R (R Z5021 u15 15) u107 107) u109 109),Z734,Z734⟩,⟨(R (R Z1574 u15 15) u32 32),Z5970,(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R u53 Z2822 53),(R Z7162 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3778⟩⟩,⟨⟨⟨(R u4 Z146 4),Z4200,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u4 Z990 4),(R (R Z5327 u32 32) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2005,Z6310,Z2005,Z2005⟩,⟨Z3072,(R Z7530 u64 64),Z3072,Z3072⟩⟩,⟨⟨Z332,(R (R (R Z4434 u32 32) u96 96) u107 107),Z332,Z332⟩,⟨Z1164,(R (R Z5510 u32 32) u96 96),Z1164,Z1164⟩,⟨(R Z2268 u42 42),Z6558,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3375,(R Z7747 u64 64),Z3375,Z3375⟩⟩,⟨⟨(R u4 Z563 4),(R Z4628 u109 109),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1367,(R (R Z5646 u32 32) u96 96),Z1367,Z1367⟩,⟨Z2675,Z6875,Z2675,Z2675⟩,Z3594⟩,⟨⟨Z750,Z5083,Z750,Z750⟩,⟨(R u65 Z1703 65),Z6034,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u120 Z2901 120),Z7250,(R u120 Z2901 120),(R u120 Z2901 120)⟩,Z3808⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3877,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z840 65),(R Z5146 u126 126),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1813 u107 107),Z6126,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u121 Z2931 121),(R Z7361 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z169 68),Z4292,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1076,(R Z5387 u107 107),Z1076,Z1076⟩,⟨Z2039,(R Z6394 u116 116),Z2039,Z2039⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7602,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4465 u32 32) u96 96),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u120 Z1221 120),Z5572,(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z2447,(R Z6626 u64 64),Z2447,Z2447⟩,⟨Z3430,(R Z7802 u64 64),Z3430,Z3430⟩⟩,⟨⟨(R u78 Z627 78),Z4683,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1450,(R Z5731 u109 109),Z1450,Z1450⟩,⟨(R u117 Z2739 117),Z7028,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4070 u15 15) u32 32) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z911,(R Z5228 u112 112),Z911,Z911⟩,⟨(R u68 Z1848 68),Z6194,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u57 Z2947 57),(R Z7443 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4340 u91 91) u109 109),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1113,(R (R (R (R Z5434 u32 32) u91 91) u96 96) u107 107),Z1113,Z1113⟩,⟨(R u110 (R u106 Z2169 106) 110),(R Z6448 u64 64),(R u110 (R u106 Z2169 106) 110),(R u110 (R u106 Z2169 106) 110)⟩,⟨Z3242,Z7657,Z3242,Z3242⟩⟩,⟨⟨Z436,(R (R Z4506 u102 102) u126 126),Z436,Z436⟩,⟨Z1300,(R (R Z5603 u32 32) u96 96),Z1300,Z1300⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6702 u116 116),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3500⟩,⟨⟨(R u78 Z690 78),(R Z4951 u15 15),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1518,(R Z5823 u109 109),Z1518,Z1518⟩,⟨(R u53 Z2761 53),(R Z7117 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3733⟩⟩,⟨⟨⟨Z88,(R (R Z4140 u32 32) u96 96),Z88,Z88⟩,⟨(R Z968 u91 91),(R (R Z5283 u107 107) u126 126),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1940,Z6258,Z1940,Z1940⟩,⟨(R u57 Z3003 57),(R Z7486 u116 116),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4393 u112 112),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1137,(R (R Z5478 u91 91) u107 107),Z1137,Z1137⟩,⟨Z2204,Z6506,Z2204,Z2204⟩,⟨Z3331,(R Z7717 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4592 u107 107) u109 109),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1337,(R (R (R Z5631 u32 32) u96 96) u109 109),Z1337,Z1337⟩,⟨Z2639,Z6815,Z2639,Z2639⟩,Z3574⟩,⟨⟨Z738,(R (R Z5030 u15 15) u109 109),Z738,Z738⟩,⟨Z1599,Z5986,Z1599,Z1599⟩,⟨(R u120 (R u117 Z2836 117) 120),Z7191,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩,Z3787⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4212,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u68 Z1008 68),(R (R (R Z5343 u32 32) u96 96) u107 107),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2012,Z6322,Z2012,Z2012⟩,⟨(R Z3077 u64 64),(R Z7556 u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u4 Z340 4),(R (R (R Z4440 u32 32) u96 96) u109 109),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1174,(R (R Z5515 u32 32) u96 96),Z1174,Z1174⟩,⟨Z2306,(R Z6568 u64 64),Z2306,Z2306⟩,⟨Z3382,(R Z7758 u64 64),Z3382,Z3382⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4642 u109 109) u126 126),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1398,(R (R Z5674 u102 102) u107 107),Z1398,Z1398⟩,⟨Z2690,Z6904,Z2690,Z2690⟩,Z3611⟩,⟨⟨Z754,Z5104,Z754,Z754⟩,⟨Z1735,Z6054,Z1735,Z1735⟩,⟨(R u120 (R Z2908 u116 116) 120),(R Z7264 u64 64),(R u120 (R Z2908 u116 116) 120),(R u120 (R Z2908 u116 116) 120)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3881,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z851 65),(R Z5169 u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1817 u107 107),Z6142,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u121 Z2935 121),(R Z7387 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z173 68),Z4310,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1090,(R (R Z5395 u109 109) u126 126),Z1090,Z1090⟩,⟨(R Z2055 u56 56),Z6406,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7617 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4470 u102 102),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1239 57),(R (R (R (R Z5589 u32 32) u96 96) u102 102) u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2459,Z6642,Z2459,Z2459⟩,⟨Z3446,Z7824,Z3446,Z3446⟩⟩,⟨⟨Z637,Z4692,Z637,Z637⟩,⟨Z1475,(R (R (R Z5789 u107 107) u109 109) u112 112),Z1475,Z1475⟩,⟨(R u117 Z2743 117),Z7038,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4086 u15 15) u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z916,(R (R (R Z5240 u32 32) u96 96) u112 112),Z916,Z916⟩,⟨(R u68 Z1859 68),Z6210,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u57 Z2953 57),Z7458,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z228,(R Z4352 u91 91),Z228,Z228⟩,⟨Z1118,(R (R (R Z5438 u32 32) u91 91) u96 96),Z1118,Z1118⟩,⟨(R u110 (R u106 Z2175 106) 110),Z6466,(R u110 (R u106 Z2175 106) 110),(R u110 (R u106 Z2175 106) 110)⟩,⟨Z3256,Z7673,Z3256,Z3256⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),(R Z4520 u107 107),(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨Z1311,(R (R (R (R Z5617 u32 32) u96 96) u107 107) u109 109),Z1311,Z1311⟩,⟨Z2582,Z6716,Z2582,Z2582⟩,Z3531⟩,⟨⟨(R u110 (R u78 Z694 78) 110),(R (R (R (R Z4982 u15 15) u32 32) u96 96) u107 107),(R u110 (R u78 Z694 78) 110),(R u110 (R u78 Z694 78) 110)⟩,⟨(R u78 Z1534 78),(R (R Z5835 u109 109) u126 126),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u120 (R u117 Z2783 117) 120),(R Z7136 u64 64),(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩,Z3739⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4166,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z976 4),(R Z5293 u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1981,Z6274,Z1981,Z1981⟩,⟨(R u57 Z3013 57),Z7498,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z316,Z4420,Z316,Z316⟩,⟨Z1151,(R (R Z5482 u91 91) u109 109),Z1151,Z1151⟩,⟨Z2213,(R Z6526 u116 116),Z2213,Z2213⟩,⟨Z3341,Z7724,Z3341,Z3341⟩⟩,⟨⟨Z546,(R Z4604 u107 107),Z546,Z546⟩,⟨Z1344,(R (R (R (R Z5636 u32 32) u96 96) u112 112) u126 126),Z1344,Z1344⟩,⟨(R Z2661 u116 116),(R Z6838 u64 64),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3581⟩,⟨⟨Z742,(R (R Z5041 u15 15) u112 112),Z742,Z742⟩,⟨(R (R Z1604 u91 91) u96 96),Z6002,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u117 Z2846 117),Z7218,(R u117 Z2846 117),(R u117 Z2846 117)⟩,Z3795⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4244,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u53 Z1027 53),(R (R Z5347 u32 32) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2021,(R Z6342 u116 116),Z2021,Z2021⟩,⟨Z3090,Z7575,Z3090,Z3090⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4446 u32 32) u96 96),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1179,(R (R Z5520 u32 32) u96 96),Z1179,Z1179⟩,⟨(R Z2319 u46 46),Z6581,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3390,(R Z7767 u64 64),Z3390,Z3390⟩⟩,⟨⟨(R u68 Z586 68),(R Z4650 u112 112),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1418,(R (R Z5684 u102 102) u109 109),Z1418,Z1418⟩,⟨(R u53 Z2722 53),Z6940,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3635⟩,⟨⟨Z758,(R (R (R Z5118 u32 32) u96 96) u107 107),Z758,Z758⟩,⟨(R u106 Z1752 106),Z6070,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u57 Z2914 57),Z7280,(R u57 Z2914 57),(R u57 Z2914 57)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3885,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z885,(R Z5201 u112 112),Z885,Z885⟩,⟨(R u4 Z1827 4),(R Z6162 u116 116),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u121 Z2939 121),Z7420,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u1 Z180 1),(R (R (R Z4318 u32 32) u91 91) u96 96),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1098,Z5403,Z1098,Z1098⟩,⟨(R (R Z2078 u102 102) u112 112),Z6416,(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7626 u64 64),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4486 u102 102) u112 112),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u121 Z1268 121),(R (R (R Z5593 u32 32) u96 96) u102 102),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6654,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3472,Z7834,Z3472,Z3472⟩⟩,⟨⟨(R u110 (R u78 Z682 78) 110),(R Z4722 u126 126),(R u110 (R u78 Z682 78) 110),(R u110 (R u78 Z682 78) 110)⟩,⟨Z1496,(R (R Z5795 u107 107) u109 109),Z1496,Z1496⟩,⟨(R u117 Z2748 117),(R Z7067 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3718⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4094 u15 15) u112 112),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z938,(R (R (R Z5245 u32 32) u96 96) u126 126),Z938,Z938⟩,⟨(R u53 Z1879 53),(R Z6226 u116 116),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u121 Z2976 121),(R Z7466 u116 116),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z251,(R (R Z4371 u32 32) u96 96),Z251,Z251⟩,⟨Z1124,(R (R (R Z5445 u91 91) u102 102) u107 107),Z1124,Z1124⟩,⟨(R u110 (R u106 Z2180 106) 110),Z6482,(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,⟨Z3261,(R Z7681 u64 64),Z3261,Z3261⟩⟩,⟨⟨(R u78 Z478 78),(R Z4528 u112 112),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1319,(R (R (R Z5622 u32 32) u96 96) u107 107),Z1319,Z1319⟩,⟨(R Z2608 u116 116),Z6761,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3543⟩,⟨⟨(R u110 (R u78 Z698 78) 110),(R (R (R Z4986 u15 15) u32 32) u96 96),(R u110 (R u78 Z698 78) 110),(R u110 (R u78 Z698 78) 110)⟩,⟨Z1564,Z5954,Z1564,Z1564⟩,⟨(R u53 Z2818 53),(R Z7151 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3759⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4186,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z984 4),(R Z5310 u126 126),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1990,Z6294,Z1990,Z1990⟩,⟨(R u121 Z3027 121),(R Z7510 u116 116),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z327,(R (R Z4426 u32 32) u96 96),Z327,Z327⟩,⟨Z1158,(R (R Z5493 u91 91) u112 112),Z1158,Z1158⟩,⟨Z2248,Z6542,Z2248,Z2248⟩,⟨Z3355,Z7738,Z3355,Z3355⟩⟩,⟨⟨(R u4 Z555 4),(R Z4620 u107 107),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1353,(R (R (R Z5641 u32 32) u96 96) u126 126),Z1353,Z1353⟩,⟨Z2668,Z6853,Z2668,Z2668⟩,Z3586⟩,⟨⟨Z746,(R (R Z5075 u32 32) u96 96),Z746,Z746⟩,⟨(R u65 Z1689 65),(R Z6022 u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u120 Z2894 120),(R Z7237 u64 64),(R u120 Z2894 120),(R u120 Z2894 120)⟩,Z3801⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4262 u32 32) u96 96),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u117 Z1056 117),(R (R Z5354 u102 102) u107 107),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2026,Z6358,Z2026,Z2026⟩,⟨(R Z3099 u116 116),Z7579,(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4452 u32 32) u96 96),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1203 u32 32),(R (R Z5552 u107 107) u112 112),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2404,(R Z6594 u116 116),Z2404,Z2404⟩,⟨Z3417,(R Z7781 u64 64),Z3417,Z3417⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4665 u112 112) u126 126),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1436,(R (R Z5705 u102 102) u126 126),Z1436,Z1436⟩,⟨(R u53 Z2726 53),Z6962,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3644⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),(R (R Z5122 u32 32) u96 96),(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨Z1771,(R Z6094 u116 116),Z1771,Z1771⟩,⟨(R u57 Z2920 57),(R Z7291 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3874,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z809 u96 96) u112 112),(R Z5133 u102 102),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1790,Z6114,Z1790,Z1790⟩,⟨(R u57 Z2928 57),(R Z7342 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z166 68),(R Z4284 u109 109),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u117 Z1067 117),(R (R Z5382 u107 107) u109 109),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2031,Z6378,Z2031,Z2031⟩,⟨(R Z3104 u116 116),Z7588,(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨(R u68 Z372 68),(R (R (R Z4462 u32 32) u96 96) u126 126),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u120 Z1212 120),(R (R Z5564 u109 109) u126 126),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2413,Z6610,Z2413,Z2413⟩,⟨Z3425,(R Z7790 u64 64),Z3425,Z3425⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4674,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R (R Z1445 u91 91) u96 96),(R (R Z5725 u109 109) u112 112),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨(R u53 Z2736 53),(R Z7015 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4055 u15 15),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z903,(R Z5217 u91 91),Z903,Z903⟩,⟨(R u4 Z1836 4),Z6182,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u121 Z2944 121),Z7438,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4334 u91 91) u107 107),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1105,(R (R Z5424 u91 91) u112 112),Z1105,Z1105⟩,⟨(R u110 (R u106 Z2163 106) 110),Z6438,(R u110 (R u106 Z2163 106) 110),(R u110 (R u106 Z2163 106) 110)⟩,⟨(R Z3234 u64 64),Z7643,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4502 u102 102),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1282 u91 91),(R (R (R Z5600 u32 32) u96 96) u109 109),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6678,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3493,(R Z7847 u64 64),Z3493,Z3493⟩⟩,⟨⟨(R u110 (R u78 Z687 78) 110),(R (R (R Z4924 u15 15) u32 32) u96 96),(R u110 (R u78 Z687 78) 110),(R u110 (R u78 Z687 78) 110)⟩,⟨Z1505,(R (R Z5817 u109 109) u112 112),Z1505,Z1505⟩,⟨(R u53 Z2758 53),Z7104,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3727⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4130 u91 91),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z964 u91 91),(R (R Z5277 u107 107) u109 109),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1928,Z6246,Z1928,Z1928⟩,⟨(R u57 Z3000 57),(R Z7478 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z281,(R Z4388 u107 107),Z281,Z281⟩,⟨Z1129,(R (R (R Z5473 u91 91) u107 107) u109 109),Z1129,Z1129⟩,⟨Z2194,Z6494,Z2194,Z2194⟩,⟨Z3321,Z7702,Z3321,Z3321⟩⟩,⟨⟨(R Z515 u15 15),Z4544,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1331,(R (R (R Z5627 u32 32) u96 96) u109 109),Z1331,Z1331⟩,⟨Z2623,Z6803,Z2623,Z2623⟩,Z3550⟩,⟨⟨Z735,(R (R (R Z5022 u15 15) u107 107) u112 112),Z735,Z735⟩,⟨Z1593,Z5974,Z1593,Z1593⟩,⟨(R u120 (R u117 Z2833 117) 120),Z7164,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩,Z3780⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z4202 u32 32) u96 96),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u68 Z999 68),Z5329,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2007,Z6314,Z2007,Z2007⟩,⟨(R Z3073 u64 64),Z7536,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z334,(R (R (R Z4435 u32 32) u96 96) u107 107),Z334,Z334⟩,⟨Z1165,(R (R (R Z5512 u32 32) u96 96) u107 107),Z1165,Z1165⟩,⟨(R u106 Z2282 106),(R Z6562 u116 116),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3376,Z7749,Z3376,Z3376⟩⟩,⟨⟨(R u4 Z564 4),(R Z4632 u109 109),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1394,(R (R (R Z5650 u32 32) u96 96) u126 126),Z1394,Z1394⟩,⟨Z2680,(R Z6882 u64 64),Z2680,Z2680⟩,Z3595⟩,⟨⟨Z751,(R (R (R Z5089 u32 32) u91 91) u96 96),Z751,Z751⟩,⟨Z1706,Z6038,Z1706,Z1706⟩,⟨(R u120 Z2905 120),Z7252,(R u120 Z2905 120),(R u120 Z2905 120)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3878,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z843 65),(R (R Z5158 u107 107) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1814,Z6130,Z1814,Z1814⟩,⟨(R u121 Z2932 121),Z7367,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z170 68),Z4296,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1081,(R Z5389 u107 107),Z1081,Z1081⟩,⟨Z2041,(R Z6398 u64 64),Z2041,Z2041⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7604 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4466 u32 32) u96 96),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u120 Z1224 120),(R Z5584 u126 126),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R (R (R Z2448 u107 107) u109 109) u112 112),(R Z6628 u64 64),(R (R (R Z2448 u107 107) u109 109) u112 112),(R (R (R Z2448 u107 107) u109 109) u112 112)⟩,⟨Z3441,(R Z7816 u64 64),Z3441,Z3441⟩⟩,⟨⟨(R u78 Z628 78),Z4684,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1469,(R Z5737 u112 112),Z1469,Z1469⟩,⟨(R u117 Z2740 117),(R Z7030 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4071 u15 15) u32 32) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z913,(R (R (R Z5235 u32 32) u96 96) u102 102),Z913,Z913⟩,⟨(R u68 Z1851 68),Z6200,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u57 Z2948 57),(R Z7452 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4342 u91 91) u112 112),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1114,(R (R (R (R Z5435 u32 32) u91 91) u96 96) u109 109),Z1114,Z1114⟩,⟨(R u106 Z2171 106),Z6450,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3243,(R Z7659 u64 64),Z3243,Z3243⟩⟩,⟨⟨Z440,(R (R Z4508 u102 102) u126 126),Z440,Z440⟩,⟨Z1302,(R (R Z5605 u32 32) u96 96),Z1302,Z1302⟩,⟨Z2560,(R Z6706 u64 64),Z2560,Z2560⟩,Z3501⟩,⟨⟨(R u110 (R u78 Z691 78) 110),(R (R (R (R Z4953 u15 15) u32 32) u91 91) u96 96),(R u110 (R u78 Z691 78) 110),(R u110 (R u78 Z691 78) 110)⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z5825 u109 109),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R u53 Z2762 53),Z7125,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3735⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4142 u102 102),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z969 u91 91),(R (R Z5285 u109 109) u112 112),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1945 u46 46),Z6262,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z3010 57),(R Z7487 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z304,(R Z4394 u112 112),Z304,Z304⟩,⟨Z1141,(R (R (R Z5479 u91 91) u107 107) u126 126),Z1141,Z1141⟩,⟨Z2207,Z6510,Z2207,Z2207⟩,⟨Z3335,Z7718,Z3335,Z3335⟩⟩,⟨⟨(R (R Z543 u91 91) u107 107),(R (R Z4594 u107 107) u112 112),(R (R Z543 u91 91) u107 107),(R (R Z543 u91 91) u107 107)⟩,⟨Z1338,(R (R (R Z5632 u32 32) u96 96) u112 112),Z1338,Z1338⟩,⟨Z2658,Z6826,Z2658,Z2658⟩,Z3575⟩,⟨⟨Z739,(R (R (R Z5034 u15 15) u109 109) u126 126),Z739,Z739⟩,⟨(R (R Z1600 u91 91) u96 96),Z5990,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u117 Z2843 117),Z7204,(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3789⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4220 u107 107),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u68 Z1010 68),(R (R (R Z5344 u32 32) u96 96) u109 109),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2013,Z6326,Z2013,Z2013⟩,⟨Z3084,(R Z7565 u64 64),Z3084,Z3084⟩⟩,⟨⟨(R u4 Z341 4),(R (R (R Z4442 u32 32) u96 96) u112 112),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1176,(R (R Z5516 u32 32) u96 96),Z1176,Z1176⟩,⟨Z2308,Z6570,Z2308,Z2308⟩,⟨Z3384,Z7760,Z3384,Z3384⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4644 u109 109) u126 126),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1403,(R (R Z5677 u102 102) u107 107),Z1403,Z1403⟩,⟨(R Z2691 u56 56),Z6914,(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z3613⟩,⟨⟨Z755,(R Z5108 u112 112),Z755,Z755⟩,⟨(R Z1736 u42 42),Z6058,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u120 Z2909 120),Z7269,(R u120 Z2909 120),(R u120 Z2909 120)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3882,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z859,(R Z5171 u109 109),Z859,Z859⟩,⟨Z1818,Z6146,Z1818,Z1818⟩,⟨(R u121 Z2936 121),(R Z7396 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z174 68),Z4312,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1093,(R Z5396 u109 109),Z1093,Z1093⟩,⟨(R Z2056 u56 56),Z6410,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R (R Z3179 u46 46) u64 64),Z7620,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4472 u102 102),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u57 Z1242 57),(R (R (R (R Z5590 u32 32) u96 96) u102 102) u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2461,(R Z6646 u116 116),Z2461,Z2461⟩,⟨Z3469,(R Z7826 u64 64),Z3469,Z3469⟩⟩,⟨⟨Z639,Z4700,Z639,Z639⟩,⟨Z1478,(R (R Z5790 u107 107) u109 109),Z1478,Z1478⟩,⟨(R u117 Z2744 117),Z7042,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4088 u15 15) u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z922,(R (R Z5241 u32 32) u96 96),Z922,Z922⟩,⟨(R u68 Z1862 68),Z6214,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u57 Z2955 57),(R Z7460 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z244,(R Z4360 u91 91),Z244,Z244⟩,⟨Z1119,(R (R (R Z5440 u32 32) u91 91) u96 96),Z1119,Z1119⟩,⟨(R u106 Z2176 106),Z6470,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z3258,Z7675,Z3258,Z3258⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R Z4522 u109 109),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨Z1315,(R (R (R (R Z5618 u32 32) u96 96) u107 107) u112 112),Z1315,Z1315⟩,⟨Z2585,Z6725,Z2585,Z2585⟩,Z3538⟩,⟨⟨(R u78 Z695 78),(R (R (R (R Z4983 u15 15) u32 32) u96 96) u109 109),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u78 Z1543 78),(R (R Z5837 u109 109) u126 126),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u117 Z2786 117),Z7142,(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3741⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4167,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z978 4),(R (R Z5296 u112 112) u126 126),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1982,Z6282,Z1982,Z1982⟩,⟨(R u57 Z3014 57),(R Z7500 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z317,(R (R (R Z4422 u32 32) u96 96) u102 102),Z317,Z317⟩,⟨Z1155,(R (R Z5483 u91 91) u109 109),Z1155,Z1155⟩,⟨Z2215,(R Z6530 u64 64),Z2215,Z2215⟩,⟨Z3351,(R Z7726 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R u4 Z548 4),(R Z4610 u107 107),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1346,(R (R (R Z5637 u32 32) u96 96) u112 112),Z1346,Z1346⟩,⟨(R Z2662 u116 116),Z6839,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3582⟩,⟨⟨Z743,(R Z5042 u15 15),Z743,Z743⟩,⟨Z1659,Z6006,Z1659,Z1659⟩,⟨(R u117 Z2847 117),Z7224,(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z3797⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4248 u126 126),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u53 Z1032 53),(R (R Z5349 u32 32) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2022,(R Z6346 u64 64),Z2022,Z2022⟩,⟨Z3091,(R Z7576 u116 116),Z3091,Z3091⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4448 u32 32) u96 96),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1180,(R Z5529 u102 102),Z1180,Z1180⟩,⟨Z2401,Z6584,Z2401,Z2401⟩,⟨Z3412,(R (R Z7768 u64 64) u116 116),Z3412,Z3412⟩⟩,⟨⟨(R u68 Z587 68),(R Z4652 u112 112),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1419 u32 32),(R (R (R Z5685 u102 102) u109 109) u126 126),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u53 Z2723 53),Z6943,(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3637⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z5119 u32 32) u96 96) u109 109),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R Z1761 u102 102),Z6074,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u57 Z2916 57),(R Z7282 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3886,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z887,Z5202,Z887,Z887⟩,⟨(R u4 Z1828 4),(R Z6166 u64 64),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u121 Z2940 121),Z7428,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u1 Z186 1),(R (R (R Z4319 u32 32) u91 91) u96 96),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1101,Z5405,Z1101,Z1101⟩,⟨Z2083,Z6418,Z2083,Z2083⟩,⟨(R Z3183 u46 46),(R Z7631 u64 64),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4488 u102 102) u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1270 121),(R (R (R Z5595 u32 32) u96 96) u102 102),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6662,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3475,(R Z7836 u64 64),Z3475,Z3475⟩⟩,⟨⟨(R u78 Z683 78),(R Z4724 u126 126),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1497,(R (R (R Z5800 u107 107) u112 112) u126 126),Z1497,Z1497⟩,⟨(R u117 Z2750 117),Z7071,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3719⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4100 u15 15),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z940,(R (R Z5246 u32 32) u96 96),Z940,Z940⟩,⟨(R u53 Z1885 53),(R Z6230 u64 64),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u121 (R u106 Z2980 106) 121),Z7471,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R Z254 u14 14),(R (R Z4372 u32 32) u96 96),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1125,(R (R (R Z5447 u91 91) u102 102) u112 112),Z1125,Z1125⟩,⟨(R u110 (R u106 Z2181 106) 110),(R Z6486 u116 116),(R u110 (R u106 Z2181 106) 110),(R u110 (R u106 Z2181 106) 110)⟩,⟨Z3263,(R Z7686 u64 64),Z3263,Z3263⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z4530,(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨Z1325,(R (R (R (R Z5623 u32 32) u96 96) u107 107) u126 126),Z1325,Z1325⟩,⟨(R Z2609 u116 116),Z6785,(R Z2609 u116 116),(R Z2609 u116 116)⟩,Z3545⟩,⟨⟨(R u78 Z699 78),(R (R (R Z4988 u15 15) u32 32) u96 96),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1566,Z5958,Z1566,Z1566⟩,⟨(R u53 Z2819 53),Z7155,(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3762⟩⟩,⟨⟨⟨(R u4 Z143 4),Z4188,(R u4 Z143 4),(R u4 Z143 4)⟩,⟨(R u4 Z986 4),(R (R (R Z5314 u32 32) u91 91) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1995,Z6298,Z1995,Z1995⟩,⟨(R u121 Z3036 121),(R Z7511 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z328,(R (R Z4427 u32 32) u96 96),Z328,Z328⟩,⟨Z1160,(R Z5494 u91 91),Z1160,Z1160⟩,⟨Z2259,Z6544,Z2259,Z2259⟩,⟨Z3357,(R Z7739 u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4622 u109 109) u112 112),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1358,(R (R Z5642 u32 32) u96 96),Z1358,Z1358⟩,⟨Z2669,(R Z6855 u64 64),Z2669,Z2669⟩,Z3589⟩,⟨⟨Z747,(R Z5076 u102 102),Z747,Z747⟩,⟨(R u65 Z1692 65),(R Z6026 u64 64),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u120 Z2895 120),Z7238,(R u120 Z2895 120),(R u120 Z2895 120)⟩,Z3803⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4263 u32 32) u96 96),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u117 Z1058 117),(R Z5357 u102 102),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2027,Z6362,Z2027,Z2027⟩,⟨(R Z3100 u116 116),Z7580,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4457 u32 32) u96 96),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1205 u56 56),(R Z5556 u107 107),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2406,(R Z6596 u116 116),Z2406,Z2406⟩,⟨Z3418,Z7782,Z3418,Z3418⟩⟩,⟨⟨Z599,(R (R Z4666 u112 112) u126 126),Z599,Z599⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z5717 u107 107) u109 109),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u53 Z2727 53),(R Z6970 u64 64),(R u53 Z2727 53),(R u53 Z2727 53)⟩,Z3645⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z5124 u32 32) u96 96),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1782,(R Z6098 u64 64),Z1782,Z1782⟩,⟨(R u57 Z2921 57),(R (R Z7292 u64 64) u116 116),(R u57 Z2921 57),(R u57 Z2921 57)⟩,Z3862⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30279 ok30279)
