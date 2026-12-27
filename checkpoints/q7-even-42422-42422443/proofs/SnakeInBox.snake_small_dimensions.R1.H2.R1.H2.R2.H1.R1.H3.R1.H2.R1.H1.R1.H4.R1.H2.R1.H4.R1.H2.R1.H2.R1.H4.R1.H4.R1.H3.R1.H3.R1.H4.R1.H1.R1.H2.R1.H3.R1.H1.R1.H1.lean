import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s25812 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506547) (lf 90117) (lf 90117)) (node (lf 8412526040113556504708) (lf 1135033562820296768) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7047028805) (lf 1022431477910601798) (lf 7047028805) (lf 7047028805)) (lf 8523735119)) (node (node (lf 11476787339) (lf 138552290631758) (lf 11476787339) (lf 11476787339)) (node (lf 11142328842871013457958) (lf 9150621013826612281444) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 8191291231262545068174) (lf 6936651389728249266190) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 8523800663)) (node (node (lf 12147957909) (lf 9150422824656682041388) (lf 12147957909) (lf 12147957909)) (node (lf 136902151184565) (lf 138001461182484) (lf 136902151184565) (lf 136902151184565)) (node (lf 12691760790363645214744) (lf 7969714098252183502870) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3195149)) (node (node (lf 12684894349) (lf 136351522422836) (lf 12684894349) (lf 12684894349)) (node (lf 4362575905) (lf 1022431475763118118) (lf 4362575905) (lf 4362575905)) (node (lf 107598678076773038304280644) (lf 8117414159328276348964) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3195197))) (node (node (node (lf 1335443) (lf 3506559) (lf 1335443) (lf 1335443)) (node (lf 7046766631) (lf 119860592590926) (lf 7046766631) (lf 7046766631)) (node (lf 6107537483) (lf 5903597691702104670220) (lf 6107537483) (lf 6107537483)) (lf 15973613744)) (node (node (lf 25840603766799) (lf 17046757502) (lf 25840603766799) (lf 25840603766799)) (node (lf 12953460881) (lf 1022413881831981068) (lf 12953460881) (lf 12953460881)) (node (lf 941365585509941392) (lf 7969822180245194080270) (lf 941365585509941392) (lf 941365585509941392)) (lf 66527500640313)) (node (node (lf 2214797335) (lf 126455380754476) (lf 2214797335) (lf 2214797335)) (node (lf 1414197357163462698) (lf 1022425977131155478) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 12765696388745191374922) (lf 972881983183716374) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 3277079)) (node (node (lf 12819112095) (lf 16912121910) (lf 12819112095) (lf 12819112095)) (node (lf 869299194305118368) (lf 1130524464560963632) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 8781695141208057757862) (lf 972881985465417784) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3211601))) (node (node (node (lf 581639) (lf 1105966) (lf 581639) (lf 581639)) (node (lf 15637881001) (lf 2064468) (lf 15637881001) (lf 15637881001)) (node (lf 51132727140365) (lf 7969714092754625363980) (lf 51132727140365) (lf 51132727140365)) (lf 2007219)) (node (node (lf 2214731789) (lf 9371756724247253647390) (lf 2214731789) (lf 2214731789)) (node (lf 33538661720085) (lf 1130485979371716622) (lf 33538661720085) (lf 33538661720085)) (node (lf 48933972254741) (lf 855766402504769556) (lf 48933972254741) (lf 48933972254741)) (lf 1040507)) (node (node (lf 12416458905) (lf 13690830894) (lf 12416458905) (lf 12416458905)) (node (lf 103916399665325) (lf 138001461280800) (lf 103916399665325) (lf 103916399665325)) (node (lf 52232909938719) (lf 8191147090228696973344) (lf 52232909938719) (lf 52232909938719)) (lf 3309863)) (node (node (lf 1318945) (lf 1135012671696404538) (lf 1318945) (lf 1318945)) (node (lf 97926681115941660810297348) (lf 1044959920468590648) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241449) (lf 8191246184813662093372) (lf 15638241449) (lf 15638241449)) (lf 3359067))) (node (node (node (lf 1646725) (lf 12483338298) (lf 1646725) (lf 1646725)) (node (lf 90673421238059478307651620) (lf 125358956118106) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 990906280989720716) (lf 7674692288364302270476) (lf 990906280989720716) (lf 990906280989720716)) (lf 7852564565)) (node (node (lf 1543675923) (lf 125354929586206) (lf 1543675923) (lf 1543675923)) (node (lf 9002857884217955877012) (lf 1022425976594284558) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804653084887) (lf 8117396136133673811988) (lf 135804653084887) (lf 135804653084887)) (lf 1148555360443547838)) (node (node (lf 14698373267) (lf 102266661453876) (lf 14698373267) (lf 14698373267)) (node (lf 106115691405471) (lf 1022425978070679588) (lf 106115691405471) (lf 106115691405471)) (node (lf 140202699579551) (lf 7969876233336327274528) (lf 140202699579551) (lf 140202699579551)) (lf 3522869)) (node (node (lf 11476983971) (lf 1135032462905999418) (lf 11476983971) (lf 11476983971)) (node (lf 127008023060679) (lf 124807724646468) (lf 127008023060679) (lf 127008023060679)) (node (lf 1958115) (lf 8191345269503022563398) (lf 1958115) (lf 1958115)) (lf 3457383)))) (node (node (node (node (lf 286739) (lf 3408249) (lf 286739) (lf 286739)) (node (lf 56628540203047) (lf 13690896460) (lf 56628540203047) (lf 56628540203047)) (node (lf 13490512069) (lf 1044959921408114758) (lf 13490512069) (lf 13490512069)) (lf 2089199)) (node (node (lf 1155085) (lf 1106004) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 9372063008604333998182) (lf 1450033) (lf 1450033)) (node (lf 8781650092016033906830) (lf 6493974567954688507918) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 7986667575)) (node (node (lf 84022336846697872777953286) (lf 8486367059599694495788) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 136902151184537) (lf 1022438071625023508) (lf 136902151184537) (lf 136902151184537)) (node (lf 136903762043081) (lf 855774099220496406) (lf 136903762043081) (lf 136903762043081)) (lf 3162383)) (node (node (lf 14832607373) (lf 9371981916323250487348) (lf 14832607373) (lf 14832607373)) (node (lf 4362477601) (lf 1022418282294476848) (lf 4362477601) (lf 4362477601)) (node (lf 1099005867797004484) (lf 855787294433968166) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3195205))) (node (node (node (lf 106501) (lf 10604306462) (lf 106501) (lf 106501)) (node (lf 3825606697) (lf 136353267253326) (lf 3825606697) (lf 3825606697)) (node (lf 13758980291) (lf 6124985642184786214924) (lf 13758980291) (lf 13758980291)) (lf 958515)) (node (node (lf 81605370723237347941498886) (lf 138553901244518) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 3959857203) (lf 138001461116940) (lf 3959857203) (lf 3959857203)) (node (lf 6107619411) (lf 8117414147233648443406) (lf 6107619411) (lf 6107619411)) (lf 136905775325369)) (node (node (lf 3825410069) (lf 1135033561478119468) (lf 3825410069) (lf 3825410069)) (node (lf 9224227824150620029098) (lf 1022438071759241238) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14967070923) (lf 7674728322658879438870) (lf 14967070923) (lf 14967070923)) (lf 3440927)) (node (node (lf 122606352326799) (lf 15301640246) (lf 122606352326799) (lf 122606352326799)) (node (lf 4765294659) (lf 846777891659677752) (lf 4765294659) (lf 4765294659)) (node (lf 57731273498697) (lf 8117504242315940200504) (lf 57731273498697) (lf 57731273498697)) (lf 3375445))) (node (node (node (lf 1630343) (lf 98964972421172) (lf 1630343) (lf 1630343)) (node (lf 3959808043) (lf 138553900974164) (lf 3959808043) (lf 3959808043)) (node (lf 114912724082885) (lf 7969732107153134878732) (lf 114912724082885) (lf 114912724082885)) (lf 2023603)) (node (node (lf 5436088337) (lf 8412553054010376405022) (lf 5436088337) (lf 5436088337)) (node (lf 103916265447603) (lf 1022408384407977998) (lf 103916265447603) (lf 103916265447603)) (node (lf 1761367) (lf 6789122476433113088020) (lf 1761367) (lf 1761367)) (lf 2089211)) (node (node (lf 1302675) (lf 14630469678) (lf 1302675) (lf 1302675)) (node (lf 139100906021037) (lf 972865487086747680) (lf 139100906021037) (lf 139100906021037)) (node (lf 69825364418639) (lf 8191183119025716002848) (lf 69825364418639) (lf 69825364418639)) (lf 3522861)) (node (node (lf 1297071879269629976) (lf 12482936890) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 8412634141899923931268) (lf 1022424880169648188) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16712016041) (lf 972885284402954308) (lf 16712016041) (lf 16712016041)) (lf 3490139))) (node (node (node (lf 1384601) (lf 963875882433953856) (lf 1384601) (lf 1384601)) (node (lf 103915728511141) (lf 139652607492186) (lf 103915728511141) (lf 103915728511141)) (node (lf 52232238784527) (lf 990896381022142476) (lf 52232238784527) (lf 52232238784527)) (lf 16712114405)) (node (node (lf 1220755) (lf 139648580960286) (lf 1220755) (lf 1220755)) (node (lf 11437512781245968695318) (lf 1022438071222370318) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 122609976631447) (lf 8117414150532183326740) (lf 122609976631447) (lf 122609976631447)) (lf 25770786880)) (node (node (lf 1319053) (lf 1135012671293751348) (lf 1319053) (lf 1319053)) (node (lf 105565935583390) (lf 1130525563267301412) (lf 105565935583390) (lf 105565935583390)) (node (lf 1144036915530088606) (lf 8117504229121800667168) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 3522871)) (node (node (lf 55528894341157) (lf 9150503900445091135552) (lf 55528894341157) (lf 55528894341157)) (node (lf 7896134315035445444742) (lf 138002669486160) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1859787) (lf 3309929)))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 1204357) (lf 1204357)) (node (lf 1035920284480454790) (lf 126457528238156) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14027399365) (lf 1022438076188426328) (lf 14027399365) (lf 14027399365)) (lf 17114718415)) (node (node (lf 9887797121270128132100) (lf 14630821978) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 11215908654132681310224) (lf 124809334710364) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1513254010252492816) (lf 7674566188674247294990) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 17114783975)) (node (node (lf 118208171548823) (lf 1135020367338389548) (lf 118208171548823) (lf 118208171548823)) (node (lf 1116994424494424216) (lf 1022405086409916438) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 136354006220952) (lf 6936804516513626652694) (lf 136354006220952) (lf 136354006220952)) (lf 3195157)) (node (node (lf 52229017165847) (lf 12885426230) (lf 52229017165847) (lf 52229017165847)) (node (lf 106115691389105) (lf 1022424879364341808) (lf 106115691389105) (lf 106115691389105)) (node (lf 57731273252903) (lf 1044939578295517222) (lf 57731273252903) (lf 57731273252903)) (lf 3211591))) (node (node (node (lf 1155205) (lf 810742499986800684) (lf 1155205) (lf 1155205)) (node (lf 11879653543) (lf 1144052857642664014) (lf 11879653543) (lf 11879653543)) (node (lf 14698537163) (lf 855766401967898636) (lf 14698537163) (lf 14698537163)) (lf 811091)) (node (node (lf 927820697673220230) (lf 1144050653854679160) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 12148170899) (lf 1022435872064864268) (lf 12148170899) (lf 12148170899)) (node (lf 14698569923) (lf 999903580411117582) (lf 14698569923) (lf 14698569923)) (lf 136904835801273)) (node (node (lf 5973155865) (lf 98961684070446) (lf 5973155865) (lf 5973155865)) (node (lf 33539064504365) (lf 1022408385615937568) (lf 33539064504365) (lf 33539064504365)) (node (lf 139103053766861) (lf 7969930271034297679894) (lf 139103053766861) (lf 139103053766861)) (lf 3211553)) (node (node (lf 14966579351) (lf 17046683702) (lf 14966579351) (lf 14966579351)) (node (lf 13624729795) (lf 1022424879901212728) (lf 13624729795) (lf 13624729795)) (node (lf 13282196222757233557544) (lf 972881985733853244) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3408215))) (node (node (node (lf 79791760605869320014184452) (lf 1035926879268028468) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12550758563) (lf 1135026967226826838) (lf 12550758563) (lf 12550758563)) (node (lf 121510062301381) (lf 6936804511016068513804) (lf 121510062301381) (lf 121510062301381)) (lf 1859795)) (node (node (lf 11879456911) (lf 1135012669817356318) (lf 11879456911) (lf 11879456911)) (node (lf 103916265447589) (lf 828740403405979662) (lf 103916265447589) (lf 103916265447589)) (node (lf 48934106488855) (lf 7674566191972782178324) (lf 48934106488855) (lf 48934106488855)) (lf 139105000128700)) (node (node (lf 1532051) (lf 17046683694) (lf 1532051) (lf 1532051)) (node (lf 12953559213) (lf 1130525562998865952) (lf 12953559213) (lf 12953559213)) (node (lf 122610245099727) (lf 8191201133424225517600) (lf 122610245099727) (lf 122610245099727)) (lf 3506479)) (node (node (lf 106113677910169) (lf 119859250413626) (lf 106113677910169) (lf 106113677910169)) (node (lf 1630279) (lf 1130517868296405052) (lf 1630279) (lf 1630279)) (node (lf 892971) (lf 990906279982235728) (lf 892971) (lf 892971)) (lf 3375461))) (node (node (node (lf 1138699) (lf 1035933476472012864) (lf 1138699) (lf 1138699)) (node (lf 846773498580123812) (lf 16913301604) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 122609573945547) (lf 5534689832924518449166) (lf 122609573945547) (lf 122609573945547)) (lf 16443547829)) (node (node (lf 1466515) (lf 7527082324569524437036) (lf 1466515) (lf 1466515)) (node (lf 66524279136309) (lf 1044959917650018318) (lf 66524279136309) (lf 66524279136309)) (node (lf 9076798002144061571270) (lf 972881983049498644) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3547567)) (node (node (lf 1548437) (lf 12080283700) (lf 1548437) (lf 1548437)) (node (lf 139650863194270) (lf 1022418281623388198) (lf 139650863194270) (lf 139650863194270)) (node (lf 827491) (lf 6936768495413189017636) (lf 827491) (lf 827491)) (lf 3309881)) (node (node (lf 125905692565667) (lf 117660629778496) (lf 125905692565667) (lf 125905692565667)) (node (lf 8486466157489704943750) (lf 122058542178398) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1663147) (lf 3457387)))) (node (node (node (node (lf 1597575) (lf 3383707) (lf 1597575) (lf 1597575)) (node (lf 1384489) (lf 13825114190) (lf 1384489) (lf 1384489)) (node (lf 15638077641) (lf 1022439175968505948) (lf 15638077641) (lf 15638077641)) (lf 15638077617)) (node (node (lf 13758505101) (lf 15436144742) (lf 13758505101) (lf 13758505101)) (node (lf 106114751766673) (lf 1022399588180606988) (lf 106114751766673) (lf 106114751766673)) (node (lf 14027448521) (lf 6789149494732342476814) (lf 14027448521) (lf 14027448521)) (lf 8121147497)) (node (node (lf 963857191877664902) (lf 117659287601196) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 11585104750433446281258) (lf 1130500273559961622) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 1794139) (lf 8191183113528157863958) (lf 1794139) (lf 1794139)) (lf 3326229)) (node (node (lf 1288081172622204942) (lf 1035940071326974006) (lf 1288081172622204942) (lf 1288081172622204942)) (node (lf 106115557171361) (lf 1022431476434206768) (lf 106115557171361) (lf 106115557171361)) (node (lf 135805324288167) (lf 7231970454783723536440) (lf 135805324288167) (lf 135805324288167)) (lf 3457357))) (node (node (node (lf 1105927) (lf 1144008872278605868) (lf 1105927) (lf 1105927)) (node (lf 12416524453) (lf 14630469716) (lf 12416524453) (lf 12416524453)) (node (lf 8043708269824413548682) (lf 8117243009348296425484) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2023669)) (node (node (lf 1140973581) (lf 1135001674700914718) (lf 1140973581) (lf 1140973581)) (node (lf 1482805) (lf 1044959917515800588) (lf 1482805) (lf 1482805)) (node (lf 48933972369477) (lf 8117504219226196017166) (lf 48933972369477) (lf 48933972369477)) (lf 9187586568371679461560)) (node (node (lf 14563877015) (lf 12482723886) (lf 14563877015) (lf 14563877015)) (node (lf 106115557187765) (lf 1022418281220735008) (lf 106115557187765) (lf 106115557187765)) (node (lf 138553297944780) (lf 6125057710773940551712) (lf 138553297944780) (lf 138553297944780)) (lf 3195173)) (node (node (lf 105014031999119) (lf 138553900974134) (lf 105014031999119) (lf 105014031999119)) (node (lf 1613893) (lf 1022435875017654328) (lf 1613893) (lf 1613893)) (node (lf 15638257865) (lf 7969876248729490063420) (lf 15638257865) (lf 15638257865)) (lf 3211609))) (node (node (node (lf 1646727) (lf 126452763508790) (lf 1646727) (lf 1646727)) (node (lf 33538393350181) (lf 16913186902) (lf 33538393350181) (lf 33538393350181)) (node (lf 990906280989769924) (lf 8117396131735627300876) (lf 990906280989769924) (lf 990906280989769924)) (lf 2007157)) (node (node (lf 11879587985) (lf 10603888670) (lf 11879587985) (lf 11879587985)) (node (lf 6936804533563976614036) (lf 1130506870092955662) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122610110882003) (lf 855774099086278676) (lf 122610110882003) (lf 122610110882003)) (lf 14093884496544902529118)) (node (node (lf 1794235) (lf 98961684086836) (lf 1794235) (lf 1794235)) (node (lf 139100905971885) (lf 1022420480512458788) (lf 139100905971885) (lf 139100905971885)) (node (lf 122610245034143) (lf 972881983854805024) (lf 122610245034143) (lf 122610245034143)) (lf 3309873)) (node (node (lf 2617548835) (lf 136351925076026) (lf 2617548835) (lf 2617548835)) (node (lf 98530627489893313900199942) (lf 1022438074309378108) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 811083) (lf 7674737355146901635140) (lf 811083) (lf 811083)) (lf 3506533))) (node (node (node (lf 1155211) (lf 927853682484691020) (lf 1155211) (lf 1155211)) (node (lf 846773498580074636) (lf 139653412798566) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 122609573945487) (lf 8191020979543525720078) (lf 122609573945487) (lf 122609573945487)) (lf 8121147495)) (node (node (lf 10182981044251920580612) (lf 1135006073687015468) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 94300641405253634983526424) (lf 1022408384810631188) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 9076798002144061472918) (lf 6493974572352735019030) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3227913)) (node (node (lf 1810621) (lf 119858847760436) (lf 1810621) (lf 1810621)) (node (lf 35738222010401) (lf 124807321796646) (lf 35738222010401) (lf 35738222010401)) (node (lf 1859779) (lf 855785095276462116) (lf 1859779) (lf 1859779)) (lf 3440955)) (node (node (lf 125906229502117) (lf 126456722931776) (lf 125906229502117) (lf 125906229502117)) (node (lf 5973286983) (lf 1022438074846249028) (lf 5973286983) (lf 5973286983)) (lf 7315497005) (lf 3359091))))) (node (node (node (node (node (lf 155653) (lf 3539315) (lf 155653) (lf 155653)) (node (lf 8412526040113757855876) (lf 9371981922920320254016) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 5973352521) (lf 1022435875957178438) (lf 5973352521) (lf 5973352521)) (lf 8523735087)) (node (node (lf 13624270987) (lf 688133) (lf 13624270987) (lf 13624270987)) (node (lf 11142328842871013457934) (lf 1135033565236215908) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 8781587041621250719886) (lf 855766402102116366) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 8523800631)) (node (node (lf 810731505810817156) (lf 1135009372221947948) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 136901614280873) (lf 1022424877485293588) (lf 136901614280873) (lf 136901614280873)) (node (lf 103972048106303450790821912) (lf 8117288050842128351254) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3244301)) (node (node (lf 14832377997) (lf 16912908340) (lf 14832377997) (lf 14832377997)) (node (lf 35737953509409) (lf 1022435873809694758) (lf 35737953509409) (lf 35737953509409)) (node (lf 107598678076773038304280612) (lf 882809991575666724) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3309885))) (node (node (node (lf 1597587) (lf 3539327) (lf 1597587) (lf 1597587)) (node (lf 3288670245) (lf 1135026966689955918) (lf 3288670245) (lf 3288670245)) (node (lf 5167996939) (lf 7674485122781442850828) (lf 5167996939) (lf 5167996939)) (lf 15570960560)) (node (node (lf 43433863667727) (lf 1035953267547095140) (lf 43433863667727) (lf 43433863667727)) (node (lf 864788446778294416) (lf 1130500272888872972) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1728595) (lf 8191183109130111352846) (lf 1728595) (lf 1728595)) (lf 113643491687329514818043960)) (node (node (lf 3825410071) (lf 136350985551916) (lf 3825410071) (lf 3825410071)) (node (lf 12819341499) (lf 1022431474689376278) (lf 12819341499) (lf 12819341499)) (node (lf 12765696389844703002698) (lf 990896381693231126) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3293463)) (node (node (lf 88521357582479) (lf 14362001462) (lf 88521357582479) (lf 88521357582479)) (node (lf 869299194305052832) (lf 1022439173015715888) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 9076870067985174806694) (lf 990896383974932536) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3244369))) (node (node (node (lf 1171591) (lf 136348502523950) (lf 1171591) (lf 1171591)) (node (lf 1400875) (lf 17046683732) (lf 1400875) (lf 1400875)) (node (lf 51132458639373) (lf 8117288045344570212364) (lf 51132458639373) (lf 51132458639373)) (lf 2056439)) (node (node (lf 3288473613) (lf 10603642910) (lf 3288473613) (lf 3288473613)) (node (lf 93091568025198314593337380) (lf 1022405085873045518) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 51132995510293) (lf 7674521155976508391444) (lf 51132995510293) (lf 51132995510293)) (lf 1007707)) (node (node (lf 14563942553) (lf 13825065006) (lf 14563942553) (lf 14563942553)) (node (lf 12685107381) (lf 1022424878290599968) (lf 12685107381) (lf 12685107381)) (node (lf 69825364451407) (lf 6936804522011184791584) (lf 69825364451407) (lf 69825364451407)) (lf 3375405)) (node (node (lf 35736342749201) (lf 112162668904506) (lf 35736342749201) (lf 35736342749201)) (node (lf 125907840311491) (lf 104466221916220) (lf 125907840311491) (lf 125907840311491)) (node (lf 136904835899593) (lf 8191291220809935880252) (lf 136904835899593) (lf 136904835899593)) (lf 3391835))) (node (node (node (lf 1253521) (lf 12483354682) (lf 1253521) (lf 1253521)) (node (lf 90673421238059478307651596) (lf 126458467762266) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1695823) (lf 7969840193544191967244) (lf 1695823) (lf 1695823)) (lf 7852564533)) (node (node (lf 3422724115) (lf 126454441230366) (lf 3422724115) (lf 3422724115)) (node (lf 9002857885867424645268) (lf 1130512367651176462) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122610110881943) (lf 855787293226008596) (lf 122610110881943) (lf 122610110881943)) (lf 1148555359906676926)) (node (node (lf 14698373259) (lf 9150422829054728552500) (lf 14698373259) (lf 14698373259)) (node (lf 140200686117051) (lf 1022431475628900388) (lf 140200686117051) (lf 140200686117051)) (node (lf 140202699514015) (lf 8117450185926272122912) (lf 140202699514015) (lf 140202699514015)) (lf 3408183)) (node (node (lf 8338730055520019054755) (lf 1135043458022441018) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 118211393151171) (lf 107764891213892) (lf 118211393151171) (lf 118211393151171)) (node (lf 2056431) (lf 8191345275000580702288) (lf 2056431) (lf 2056431)) (lf 3539303)))) (node (node (node (node (lf 548883) (lf 3424633) (lf 548883) (lf 548883)) (node (lf 88859811084653856798556166) (lf 117661435084876) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027399367) (lf 1022435876628267088) (lf 14027399367) (lf 14027399367)) (lf 1958095)) (node (node (lf 42334217707533) (lf 126452897726548) (lf 42334217707533) (lf 42334217707533)) (node (lf 35737416622125) (lf 1144052859253276774) (lf 35737416622125) (lf 35737416622125)) (node (lf 1712209) (lf 6789122473134578204686) (lf 1712209) (lf 1712209)) (lf 17114800375)) (node (node (lf 84023517438318590189256710) (lf 1135012670756880428) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 864792845361676440) (lf 1022439171136667668) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 136903762043033) (lf 6789149499130388987926) (lf 136903762043033) (lf 136903762043033)) (lf 3211535)) (node (node (lf 990895282853150860) (lf 1144052855897833524) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 106115691421881) (lf 1130504673351368752) (lf 106115691421881) (lf 106115691421881)) (node (lf 1099005867797004452) (lf 8191201136722760400934) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3260741))) (node (node (node (lf 172037) (lf 1035914784774340638) (lf 172037) (lf 172037)) (node (lf 7046832169) (lf 16913121358) (lf 7046832169) (lf 7046832169)) (node (lf 14698520779) (lf 7231790286609372577804) (lf 14698520779) (lf 14698520779)) (lf 974947)) (node (node (lf 113810124972175) (lf 1144040758115811430) (lf 113810124972175) (lf 113810124972175)) (node (lf 3959873587) (lf 1022424876948422668) (lf 3959873587) (lf 3959873587)) (node (lf 14698602707) (lf 8191201123528620867598) (lf 14698602707) (lf 14698602707)) (lf 136905641238745)) (node (node (lf 5972893717) (lf 9371981911925203976236) (lf 5972893717) (lf 5972893717)) (node (lf 1548349) (lf 1022439171270885398) (lf 1548349) (lf 1548349)) (node (lf 9224371956933029675210) (lf 7969876227838769135638) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3490079)) (node (node (lf 122608365609119) (lf 15435874358) (lf 122608365609119) (lf 122608365609119)) (node (lf 13356277955) (lf 1022420481854636088) (lf 13356277955) (lf 13356277955)) (node (lf 66527500738633) (lf 882809993186279484) (lf 66527500738633) (lf 66527500738633)) (lf 3424597))) (node (node (node (lf 204817) (lf 12080685108) (lf 204817) (lf 204817)) (node (lf 11611234467) (lf 1144040757645852756) (lf 11611234467) (lf 11611234467)) (node (lf 121510062301387) (lf 6936723446222775697420) (lf 121510062301387) (lf 121510062301387)) (lf 2056419)) (node (node (lf 5436219409) (lf 9150422816960100646942) (lf 5436219409) (lf 5436219409)) (node (lf 101716973740181) (lf 1130494775464869902) (lf 101716973740181) (lf 101716973740181)) (node (lf 48934106587159) (lf 6936696429023057936404) (lf 48934106587159) (lf 48934106587159)) (lf 2056411)) (node (node (lf 1302667) (lf 15301640238) (lf 1302667) (lf 1302667)) (node (lf 16980091067) (lf 1022435873407041568) (lf 16980091067) (lf 16980091067)) (node (lf 52232641437727) (lf 855787294031314976) (lf 52232641437727) (lf 52232641437727)) (lf 3408175)) (node (node (lf 1297071879269629968) (lf 138550948036666) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 1026930679425286276) (lf 1022425979681292348) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9150634525732254580904) (lf 990899682912469060) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3539291))) (node (node (node (lf 1646745) (lf 981890280943468608) (lf 1646745) (lf 1646745)) (node (lf 97318390243469) (lf 1144052858447970394) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232104501263) (lf 8191237151226128269324) (lf 52232104501263) (lf 52232104501263)) (lf 16712114357)) (node (node (lf 12013707411) (lf 11543101484) (lf 12013707411) (lf 12013707411)) (node (lf 11437512780695877238806) (lf 1130524462279262222) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 135804653068487) (lf 8191201126827155750932) (lf 135804653068487) (lf 135804653068487)) (lf 3416479)) (node (node (lf 1548449) (lf 112162266251316) (lf 1548449) (lf 1548449)) (node (lf 139650863194298) (lf 1044959919126413348) (lf 139650863194298) (lf 139650863194298)) (node (lf 1144036915530023070) (lf 8117540257918819696672) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3211577)) (node (node (lf 88253503491431971867082756) (lf 113262583201856) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8486430125394151096454) (lf 118760007295064) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1859755) (lf 3359083)))) (node (node (node (node (lf 1138823) (lf 3219847) (lf 1138823) (lf 1138823)) (node (lf 1035920284480454790) (lf 136353133035596) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14564270277) (lf 1022439175700070488) (lf 14564270277) (lf 14564270277)) (lf 16040927441)) (node (node (lf 9887797121270329483268) (lf 14630838362) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 11215908654132547092496) (lf 1022395190134030348) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1513254010118275088) (lf 7969714093854136991758) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 17114783959)) (node (node (lf 711652314142883974) (lf 963864884029325356) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1116998273120665752) (lf 1022407285433204758) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 1117012018962432152) (lf 855785094336938006) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3227925)) (node (node (lf 52229017165839) (lf 138551350526006) (lf 52229017165839) (lf 52229017165839)) (node (lf 106115691389089) (lf 1130511270421233712) (lf 106115691389089) (lf 106115691389089)) (node (lf 108203214782563847118798918) (lf 855787295105056816) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3260743))) (node (node (node (lf 1220741) (lf 94567060373548) (lf 1220741) (lf 1220741)) (node (lf 12416524455) (lf 14362001492) (lf 12416524455) (lf 12416524455)) (node (lf 13893197963) (lf 7231799293808627335180) (lf 13893197963) (lf 13893197963)) (lf 811059)) (node (node (lf 927828394321764486) (lf 139654889267326) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 12550824099) (lf 1022438071088152588) (lf 12550824099) (lf 12550824099)) (node (lf 14698569875) (lf 7969876223440722624526) (lf 14698569875) (lf 14698569875)) (lf 1121531563521933528)) (node (node (lf 10268893333) (lf 12080021550) (lf 10268893333) (lf 10268893333)) (node (lf 35738221977645) (lf 1022413883174158368) (lf 35738221977645) (lf 35738221977645)) (node (lf 14832853197) (lf 8117504223624242528278) (lf 14832853197) (lf 14832853197)) (lf 3244321)) (node (node (lf 12819095695) (lf 1035953265466703926) (lf 12819095695) (lf 12819095695)) (node (lf 14161600707) (lf 1022425979412856888) (lf 14161600707) (lf 14161600707)) (node (lf 15638257893) (lf 990896384243367996) (lf 15638257893) (lf 15638257893)) (lf 3424599))) (node (node (node (lf 1187975) (lf 138550545801268) (lf 1187975) (lf 1187975)) (node (lf 12550758539) (lf 125358687682646) (lf 12550758539) (lf 12550758539)) (node (lf 114912724033677) (lf 855785093665849356) (lf 114912724033677) (lf 114912724033677)) (lf 1859763)) (node (node (lf 14026940559) (lf 112160789856286) (lf 14026940559) (lf 14026940559)) (node (lf 103916265447573) (lf 1022418280012775438) (lf 103916265447573) (lf 103916265447573)) (node (lf 52232641372183) (lf 7969714097152671875092) (lf 52232641372183) (lf 52232641372183)) (lf 139104999932092)) (node (node (lf 1794195) (lf 138553900974126) (lf 1794195) (lf 1794195)) (node (lf 139101174472877) (lf 1044959918857977888) (lf 139101174472877) (lf 139101174472877)) (node (lf 140202699612375) (lf 882809991307231264) (lf 140202699612375) (lf 140202699612375)) (lf 3522863)) (node (node (lf 12953329817) (lf 1135026965347778618) (lf 12953329817) (lf 12953329817)) (node (lf 47834058006599) (lf 972880880249536572) (lf 47834058006599) (lf 47834058006599)) (node (lf 909411) (lf 990910678028746840) (lf 909411) (lf 909411)) (lf 3391845))) (node (node (node (lf 1006739467) (lf 138551351107648) (lf 1006739467) (lf 1006739467)) (node (lf 792728653582860428) (lf 139653278580836) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 122609573945543) (lf 5903624714399380570126) (lf 122609573945543) (lf 122609573945543)) (lf 1135043461982748852)) (node (node (lf 1728659) (lf 810742496564248620) (lf 1728659) (lf 1728659)) (node (lf 66524816023607) (lf 1022399588717477908) (lf 66524816023607) (lf 66524816023607)) (node (lf 8191327264458147414166) (lf 990896381559013396) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3383707)) (node (node (lf 1810581) (lf 1026919677798547508) (lf 1810581) (lf 1810581)) (node (lf 139650796044446) (lf 1130504672680280102) (lf 139650796044446) (lf 139650796044446)) (node (lf 843875) (lf 855780697229885476) (lf 843875) (lf 843875)) (lf 3326265)) (node (node (lf 125906229436579) (lf 1135024766727143488) (lf 125906229436579) (lf 125906229436579)) (node (lf 1646665) (lf 1022425980218163268) (lf 1646665) (lf 1646665)) (lf 1126030763894587562) (lf 3539307)))) (node (node (node (node (lf 1204363) (lf 3408255) (lf 1204363) (lf 1204363)) (node (lf 2751782949) (lf 138552290213966) (lf 2751782949) (lf 2751782949)) (node (lf 15638143177) (lf 1130525567025397852) (lf 15638143177) (lf 15638143177)) (lf 15973810384)) (node (node (lf 13758734477) (lf 2064517) (lf 13758734477) (lf 13758734477)) (node (lf 12953460909) (lf 1022405085738827788) (lf 12953460909) (lf 12953460909)) (node (lf 14027448465) (lf 855780695753490446) (lf 14027448465) (lf 14027448465)) (lf 8121032793)) (node (node (lf 963857191810515078) (lf 119858310889516) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1414197357230645298) (lf 1022420479572934678) (lf 1414197357230645298) (lf 1414197357230645298)) (node (lf 104576584825608357357961290) (lf 855787293360226326) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3162391)) (node (node (lf 1288081172555022350) (lf 13825065014) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 106115557105825) (lf 972874283179769904) (lf 106115557105825) (lf 106115557105825)) (node (lf 128108608413863) (lf 8117414170323392626744) (lf 128108608413863) (lf 128108608413863)) (lf 3490125))) (node (node (node (lf 122887) (lf 1144008872412823596) (lf 122887) (lf 122887)) (node (lf 15637749925) (lf 15301640276) (lf 15637749925) (lf 15637749925)) (node (lf 1679437) (lf 8191029985643268849676) (lf 1679437) (lf 1679437)) (lf 2056437)) (node (node (lf 2214731791) (lf 6862999530218191224862) (lf 2214731791) (lf 2214731791)) (node (lf 33538930286629) (lf 1022398488803180558) (lf 33538930286629) (lf 33538930286629)) (node (lf 48933972369429) (lf 8191345238716696985614) (lf 48933972369429) (lf 48933972369429)) (lf 1121531562716496056)) (node (node (lf 10805780629) (lf 138550947823662) (lf 10805780629) (lf 10805780629)) (node (lf 106115557187757) (lf 1022420480244023328) (lf 106115557187757) (lf 106115557187757)) (node (lf 1826911) (lf 8117306070738196004896) (lf 1826911) (lf 1826911)) (lf 3260709)) (node (node (lf 122608365592727) (lf 1144050653250650166) (lf 122608365592727) (lf 122608365592727)) (node (lf 55531042054213) (lf 972878682836893752) (lf 55531042054213) (lf 55531042054213)) (node (lf 15638257833) (lf 8117450201319434911804) (lf 15638257833) (lf 15638257833)) (lf 3227993))) (node (node (node (lf 1187973) (lf 126452897726518) (lf 1187973) (lf 1187973)) (node (lf 26941055082509) (lf 139652339056726) (lf 26941055082509) (lf 26941055082509)) (node (lf 936861435992506508) (lf 8191183108030599725068) (lf 936861435992506508) (lf 936861435992506508)) (lf 8121131109)) (node (node (lf 14027071633) (lf 138549068988446) (lf 14027071633) (lf 14027071633)) (node (lf 9002857885867424759972) (lf 138001461133326) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441748167) (lf 8117306064141126238228) (lf 119311441748167) (lf 119311441748167)) (lf 140204310257855)) (node (node (lf 12550660243) (lf 12080037940) (lf 12550660243) (lf 12550660243)) (node (lf 16980091061) (lf 1130506871569350692) (lf 16980091061) (lf 16980091061)) (node (lf 140202699612319) (lf 990896382364319776) (lf 140202699612319) (lf 140202699612319)) (lf 3375413)) (node (node (lf 11208532131) (lf 16912957498) (lf 11208532131) (lf 11208532131)) (node (lf 98531217785703672605851654) (lf 1044959920737026108) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 811051) (lf 8191291225207982391364) (lf 811051) (lf 811051)) (lf 3539301))) (node (node (node (lf 11476770955) (lf 13691297868) (lf 11476770955) (lf 11476770955)) (node (lf 26941189349391) (lf 16913465464) (lf 26941189349391) (lf 26941189349391)) (node (lf 122609439695047) (lf 6124994650483552600078) (lf 122609439695047) (lf 122609439695047)) (lf 8121147479)) (node (node (lf 10182981059645284720644) (lf 11543167020) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 94300641436780481776779288) (lf 1022413882368851988) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 9076798001593970114710) (lf 6789122477532624715798) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3260681)) (node (node (lf 10805747853) (lf 1135026964945125428) (lf 10805747853) (lf 10805747853)) (node (lf 4362575929) (lf 138001461329958) (lf 4362575929) (lf 4362575929)) (node (lf 1859747) (lf 8117396144929766834212) (lf 1859747) (lf 1859747)) (lf 3473723)) (node (node (lf 6641602578041397330052) (lf 136352327729216) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7047028807) (lf 1022439174357893188) (lf 7047028807) (lf 7047028807)) (lf 8523735143) (lf 3391859))))) (node (node (node (node (node (lf 155655) (lf 3252619) (lf 155655) (lf 155655)) (node (lf 1368103) (lf 113263388508236) (lf 1368103) (lf 1368103)) (node (lf 7047094345) (lf 1022438074980466758) (lf 7047094345) (lf 7047094345)) (lf 7449731119)) (node (node (lf 1400971) (lf 1089620) (lf 1400971) (lf 1400971)) (node (lf 11142328842871013425166) (lf 9371981942711529554020) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 8781650092566125297806) (lf 8117243010447808053262) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 7986798679)) (node (node (lf 1237015) (lf 105564659515436) (lf 1237015) (lf 1237015)) (node (lf 136901614280857) (lf 1022425976996937748) (lf 136901614280857) (lf 136901614280857)) (node (lf 12691900403601495359512) (lf 6125057705276382412822) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3293453)) (node (node (lf 14832607393) (lf 139650057355316) (lf 14832607393) (lf 14832607393)) (node (lf 4362543153) (lf 1022438072832983078) (lf 4362543153) (lf 4362543153)) (node (lf 107598678076771388835266596) (lf 990896382632755236) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3350935))) (node (node (node (lf 1597603) (lf 3178881) (lf 1597603) (lf 1597603)) (node (lf 3825541157) (lf 125358150811726) (lf 3825541157) (lf 3825541157)) (node (lf 6107553867) (lf 5534689831825006821388) (lf 6107553867) (lf 6107553867)) (lf 974965)) (node (node (lf 81604190059559036492267526) (lf 1035953267681312868) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1466419) (lf 1022418279878557708) (lf 1466419) (lf 1466419)) (node (lf 5839167571) (lf 855787292823355406) (lf 5839167571) (lf 5839167571)) (lf 136905775456473)) (node (node (lf 5972893719) (lf 16912842796) (lf 5972893719) (lf 5972893719)) (node (lf 12819325107) (lf 972859989528608790) (lf 12819325107) (lf 12819325107)) (node (lf 14967087323) (lf 999903580947988502) (lf 14967087323) (lf 14967087323)) (lf 3326231)) (node (node (lf 105014166282391) (lf 138552827101238) (lf 105014166282391) (lf 105014166282391)) (node (lf 869299194036617376) (lf 1130525564072607792) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1908841) (lf 7674728341350577111096) (lf 1908841) (lf 1908841)) (lf 3260753))) (node (node (node (lf 1237127) (lf 16912539694) (lf 1237127) (lf 1237127)) (node (lf 3154485291) (lf 138553766740052) (lf 3154485291) (lf 3154485291)) (node (lf 100344827939109294114947140) (lf 8191075021639542636556) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 2023651)) (node (node (lf 5435957261) (lf 1026907583170396190) (lf 5435957261) (lf 5435957261)) (node (lf 93091568025198314593337364) (lf 1130491476929937422) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762974726248130400632900) (lf 7969669061156398088212) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1007675)) (node (node (lf 14564139161) (lf 688174) (lf 14564139161) (lf 14564139161)) (node (lf 139100906021045) (lf 1022425977802244128) (lf 139100906021045) (lf 139100906021045)) (node (lf 52232909873183) (lf 7231952427191074488352) (lf 52232909873183) (lf 52232909873183)) (lf 3440941)) (node (node (lf 10625612834976808763408) (lf 1135019268766269498) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 125907840344261) (lf 124807321976892) (lf 125907840344261) (lf 125907840344261)) (node (lf 136904835899561) (lf 8117540273311982485564) (lf 136904835899561) (lf 136904835899561)) (lf 3440987))) (node (node (node (lf 1384593) (lf 138550948454458) (lf 1384593) (lf 1384593)) (node (lf 97318390292645) (lf 136354072559706) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232238784583) (lf 8191201122429109239820) (lf 52232238784583) (lf 52232238784583)) (lf 7852433461)) (node (node (lf 5570207763) (lf 136350046027806) (lf 5570207763) (lf 5570207763)) (node (lf 31339772698647) (lf 1022431474152505358) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441649815) (lf 7231970434992514236436) (lf 119311441649815) (lf 119311441649815)) (lf 9408965512754617893054)) (node (node (lf 981886983952547978) (lf 1135009372758818868) (lf 981886983952547978) (lf 981886983952547978)) (node (lf 140200686117023) (lf 1022435873675477028) (lf 140200686117023) (lf 140200686117023)) (node (lf 1144036915530088654) (lf 7969885240535582031904) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3424567)) (node (node (lf 1351717) (lf 1144052856300486714) (lf 1351717) (lf 1351717)) (node (lf 127008023044291) (lf 138001864179780) (lf 127008023044291) (lf 127008023044291)) (lf 1958091) (lf 3211625)))) (node (node (node (node (lf 548899) (lf 3449251) (lf 548899) (lf 548899)) (node (lf 88859811120682653817520134) (lf 119860458373196) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14564270279) (lf 1022438075651555408) (lf 14564270279) (lf 14564270279)) (lf 17114718439)) (node (node (lf 9887652990688889487364) (lf 14362402902) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 91880723694654925561987088) (lf 1144052860461236344) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 12396576851988690042896) (lf 6936696425724523053070) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 16712130791)) (node (node (lf 84023517546404981246148614) (lf 112161729380396) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1116998273120764072) (lf 1130525562193559572) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 136354006221000) (lf 855780696290361366) (lf 136354006221000) (lf 136354006221000)) (lf 3244303)) (node (node (lf 1302559) (lf 12482723894) (lf 1302559) (lf 1302559)) (node (lf 106115691421873) (lf 1022420481317765168) (lf 106115691421873) (lf 106115691421873)) (node (lf 1099004218327990436) (lf 972881984257458214) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3342661))) (node (node (node (lf 303109) (lf 138549069406238) (lf 303109) (lf 303109)) (node (lf 7046897705) (lf 139651802185806) (lf 7046897705) (lf 7046897705)) (node (lf 13758980235) (lf 8191020978444014092300) (lf 13758980235) (lf 13758980235)) (lf 974931)) (node (node (lf 711647915559436422) (lf 1144040758250029158) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 12550840499) (lf 1022425976460066828) (lf 12550840499) (lf 12550840499)) (node (lf 14430134467) (lf 882809990099271694) (lf 14430134467) (lf 14430134467)) (lf 136905641238713)) (node (node (lf 3825475609) (lf 1144052855360962604) (lf 3825475609) (lf 3825475609)) (node (lf 35738222026805) (lf 1044959918186889238) (lf 35738222026805) (lf 35738222026805)) (node (lf 1810525) (lf 8117450180428713984022) (lf 1810525) (lf 1810525)) (lf 3522847)) (node (node (lf 10671546511) (lf 16643981366) (lf 10671546511) (lf 10671546511)) (node (lf 13624713411) (lf 104465953480760) (lf 13624713411) (lf 13624713411)) (node (lf 108807751456828358694338600) (lf 891817192441036860) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3473749))) (node (node (node (lf 335889) (lf 12080701492) (lf 335889) (lf 335889)) (node (lf 12550774955) (lf 1144050653250650196) (lf 12550774955) (lf 12550774955)) (node (lf 114912724082829) (lf 855780695619272716) (lf 114912724082829) (lf 114912724082829)) (lf 2056403)) (node (node (lf 9731956877) (lf 1135009371282423838) (lf 9731956877) (lf 9731956877)) (node (lf 103915996995749) (lf 1022413881966198798) (lf 103915996995749) (lf 103915996995749)) (node (lf 52232775721031) (lf 855771900062990356) (lf 52232775721031) (lf 52232775721031)) (lf 2056379)) (node (node (lf 1532063) (lf 16643981358) (lf 1532063) (lf 1532063)) (node (lf 12953559221) (lf 1022438072430329888) (lf 12953559221) (lf 12953559221)) (node (lf 69825364418591) (lf 7969840204539308245024) (lf 69825364418591) (lf 69825364418591)) (lf 3440943)) (node (node (lf 1297071879269580816) (lf 117660227125306) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 1026932878448541828) (lf 1130512370738184252) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 893027) (lf 1044942878441013316) (lf 893027) (lf 893027)) (lf 3318163))) (node (node (node (lf 1646761) (lf 12885991488) (lf 1646761) (lf 1646761)) (node (lf 103915728511117) (lf 126459138850916) (lf 103915728511117) (lf 103915728511117)) (node (lf 100949364644900102929465358) (lf 8191291194421656813580) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16980549861)) (node (node (lf 14161191059) (lf 138550008201260) (lf 14161191059) (lf 14161191059)) (node (lf 1515577) (lf 1022439170734014478) (lf 1515577) (lf 1515577)) (node (lf 122609976533143) (lf 882809990501924884) (lf 122609976533143) (lf 122609976533143)) (lf 3449251)) (node (node (lf 1810593) (lf 113261777895476) (lf 1810593) (lf 1810593)) (node (lf 1144019871287689374) (lf 1022413883576811558) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1144036915261587614) (lf 8191345248612301635616) (lf 1144036915261587614) (lf 1144036915261587614)) (lf 3227961)) (node (node (lf 88255274414891845003001860) (lf 12885590080) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8486466154191170060422) (lf 138003206357080) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 2056395) (lf 3391851)))) (node (node (node (node (lf 1204359) (lf 3416479) (lf 1204359) (lf 1204359)) (node (lf 126455112851590) (lf 16913104972) (lf 126455112851590) (lf 126455112851590)) (node (lf 15638012101) (lf 1044953867785887832) (lf 15638012101) (lf 15638012101)) (lf 16040927409)) (node (node (lf 13758472331) (lf 15301910628) (lf 13758472331) (lf 13758472331)) (node (lf 106114751766697) (lf 1130481581190922252) (lf 106114751766697) (lf 106114751766697)) (node (lf 14027448525) (lf 8117288046444081840142) (lf 14027448525) (lf 14027448525)) (lf 16577781975)) (node (node (lf 7895918115861830975622) (lf 11543412780) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9150449853405299277976) (lf 1022408384944848918) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1117012018962432152) (lf 7969822184643240591382) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3277077)) (node (node (lf 52228882882575) (lf 1144019866924613686) (lf 52228882882575) (lf 52228882882575)) (node (lf 106115691323553) (lf 1022425978875985968) (lf 106115691323553) (lf 106115691323553)) (node (lf 108203214782563847118798886) (lf 7969840213335401267248) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3293511))) (node (node (node (lf 1351813) (lf 11543814188) (lf 1351813) (lf 1351813)) (node (lf 15637749927) (lf 1026938369496236116) (lf 15637749927) (lf 15637749927)) (node (lf 14698504387) (lf 7674521151578461880332) (lf 14698504387) (lf 14698504387)) (lf 679987)) (node (node (lf 927828394254614662) (lf 6862963501421172195358) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 12550824083) (lf 1022439170599796748) (lf 12550824083) (lf 12550824083)) (node (lf 981902380672499858) (lf 8117459183229922230286) (lf 981902380672499858) (lf 981902380672499858)) (lf 1121531563521933496)) (node (node (lf 10805780631) (lf 442414) (lf 10805780631) (lf 10805780631)) (node (lf 11658630518499585720364) (lf 1130500274231050272) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 16980353243) (lf 8191291199919214952470) (lf 16980353243) (lf 16980353243)) (lf 3277089)) (node (node (lf 14966579343) (lf 1117018059967332406) (lf 14966579343) (lf 14966579343)) (node (lf 14161633475) (lf 1022431476971077688) (lf 14161633475) (lf 14161633475)) (node (lf 136904835916005) (lf 999903583498125372) (lf 136904835916005) (lf 136904835916005)) (lf 3473751))) (node (node (node (lf 1253511) (lf 1105974) (lf 1253511) (lf 1253511)) (node (lf 837764100167843978) (lf 126458199326806) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 121510062301325) (lf 7231952416195958210572) (lf 121510062301325) (lf 121510062301325)) (lf 1728691)) (node (node (lf 11879456909) (lf 113260301500446) (lf 11879456909) (lf 11879456909)) (node (lf 101716973625493) (lf 1130504671069667342) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038939215151174) (lf 8117288049742616723476) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1139548161054572732)) (node (node (lf 1532043) (lf 1144050653250650158) (lf 1532043) (lf 1532043)) (node (lf 16980123837) (lf 1022408385884373028) (lf 16980123837) (lf 16980123837)) (node (lf 122610245099679) (lf 891817190561988640) (lf 122610245099679) (lf 122610245099679)) (lf 3211569)) (node (node (lf 12953329809) (lf 125356808634426) (lf 12953329809) (lf 12953329809)) (node (lf 56630687899719) (lf 1022435875286089788) (lf 56630687899719) (lf 56630687899719)) (node (lf 909387) (lf 999917877283504216) (lf 909387) (lf 909387)) (lf 3424613))) (node (node (node (lf 5033287691) (lf 1144019867394883648) (lf 5033287691) (lf 5033287691)) (node (lf 846773498580123788) (lf 136354877866086) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 114912858267791) (lf 855765302590472206) (lf 114912858267791) (lf 114912858267791)) (lf 2023543)) (node (node (lf 1220629) (lf 8043591158634331406380) (lf 1220629) (lf 1220629)) (node (lf 66524816023605) (lf 1022405086275698708) (lf 66524816023605) (lf 66524816023605)) (node (lf 9076798002144061571222) (lf 999903580813770772) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3178761)) (node (node (lf 1548429) (lf 117659824472116) (lf 1548429) (lf 1548429)) (node (lf 1581121) (lf 1022420480646676518) (lf 1581121) (lf 1581121)) (node (lf 1876195) (lf 7969786163542802956324) (lf 1876195) (lf 1876195)) (lf 3359035)) (node (node (lf 125905692598437) (lf 119859653066816) (lf 125905692598437) (lf 125905692598437)) (node (lf 4899528773) (lf 1022431477776384068) (lf 4899528773) (lf 4899528773)) (lf 7315693645) (lf 3285391)))) (node (node (node (node (lf 1335435) (lf 3441023) (lf 1335435) (lf 1335435)) (node (lf 3288670247) (lf 117661569302606) (lf 3288670247) (lf 3288670247)) (node (lf 1663051) (lf 1044959922884509788) (lf 1663051) (lf 1663051)) (lf 15973810352)) (node (node (lf 7527046280383705464964) (lf 2064519) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879686289) (lf 1022407284762116108) (lf 11879686289) (lf 11879686289)) (node (lf 14027432137) (lf 8191147080333092323342) (lf 14027432137) (lf 14027432137)) (lf 8121032761)) (node (node (lf 1253401) (lf 1135026964408254508) (lf 1253401) (lf 1253401)) (node (lf 1414197357230645290) (lf 138001461198870) (lf 1414197357230645290) (lf 1414197357230645290)) (node (lf 12765696389844770185298) (lf 8117414151631694954518) (lf 12765696389844770185298) (lf 12765696389844770185298)) (lf 3211543)) (node (node (lf 10805829783) (lf 688182) (lf 10805829783) (lf 10805829783)) (node (lf 106115288670369) (lf 1022435874480783408) (lf 106115288670369) (lf 106115288670369)) (node (lf 9076870068535266394310) (lf 8191201146618365050936) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3457359))) (node (node (node (lf 188423) (lf 9060384814) (lf 188423) (lf 188423)) (node (lf 12416589993) (lf 15435874388) (lf 12416589993) (lf 12416589993)) (node (lf 51132727140421) (lf 7231844329804901122060) (lf 51132727140421) (lf 51132727140421)) (lf 2007267)) (node (node (lf 3288473615) (lf 98966650126366) (lf 3288473615) (lf 3288473615)) (node (lf 33538930286613) (lf 1130484879860072462) (lf 33538930286613) (lf 33538930286613)) (node (lf 51133264076869) (lf 5903633724897170210836) (lf 51133264076869) (lf 51133264076869)) (lf 1121530463204868280)) (node (node (lf 12416393365) (lf 12885426222) (lf 12416393365) (lf 12416393365)) (node (lf 12953559227) (lf 1130506871300915232) (lf 12953559227) (lf 12953559227)) (node (lf 52232909938767) (lf 6789149504627947126816) (lf 52232909938767) (lf 52232909938767)) (lf 3309861)) (node (node (lf 122608365592719) (lf 139654889193526) (lf 122608365592719) (lf 122608365592719)) (node (lf 55531042086981) (lf 990893079735795768) (lf 55531042086981) (lf 55531042086981)) (node (lf 16712016101) (lf 8191237177614407335996) (lf 16712016101) (lf 16712016101)) (lf 3277145))) (node (node (node (lf 1253509) (lf 16912539702) (lf 1253509) (lf 1253509)) (node (lf 33538393350157) (lf 8486529212276024311894) (lf 33538393350157) (lf 33538393350157)) (node (lf 990906280989769868) (lf 855787292689137676) (lf 990906280989769868) (lf 990906280989769868)) (lf 8121131093)) (node (node (lf 14027202705) (lf 117658348077086) (lf 14027202705) (lf 14027202705)) (node (lf 9002857885867424759956) (lf 1022424877082640398) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441748119) (lf 855775198597922836) (lf 119311441748119) (lf 119311441748119)) (lf 1148555360443678942)) (node (node (lf 12550660235) (lf 138550545137716) (lf 12550660235) (lf 12550660235)) (node (lf 16980091053) (lf 138001461313572) (lf 16980091053) (lf 16980091053)) (node (lf 140202699579599) (lf 999903581619077152) (lf 140202699579599) (lf 140202699579599)) (lf 3424565)) (node (node (lf 11476967587) (lf 139650460008506) (lf 11476967587) (lf 11476967587)) (node (lf 98531217821732469624815622) (lf 1130531062436134972) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 614443) (lf 8191345268403510935620) (lf 614443) (lf 614443)) (lf 3408231))) (node (node (node (lf 13624254603) (lf 13691314252) (lf 13624254603) (lf 13624254603)) (node (lf 26941189316623) (lf 139654620758136) (lf 26941189316623) (lf 26941189316623)) (node (lf 122609439662223) (lf 6493929531958414721038) (lf 122609439662223) (lf 122609439662223)) (lf 8121147447)) (node (node (lf 10268876947) (lf 138550008266796) (lf 10268876947) (lf 10268876947)) (node (lf 94300641436780481642561560) (lf 1022418280415428628) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 1777753) (lf 6936696430122569564182) (lf 1777753) (lf 1777753)) (lf 3293449)) (node (node (lf 12684894357) (lf 125356405981236) (lf 12684894357) (lf 12684894357)) (node (lf 35738221944865) (lf 1022424878693253158) (lf 35738221944865) (lf 35738221944865)) (node (lf 1876069) (lf 855787294299750436) (lf 1876069) (lf 1876069)) (lf 3506491)) (node (node (lf 8412490009117514285188) (lf 16913006656) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5436416069) (lf 1130525565414785092) (lf 5436416069) (lf 5436416069)) (lf 7449927759) (lf 3424627))))) (node (node (node (node (node (lf 155659) (lf 3375481) (lf 155659) (lf 155659)) (node (lf 30239724216359) (lf 963882476215369804) (lf 30239724216359) (lf 30239724216359)) (node (lf 7047159881) (lf 1022439174492110918) (lf 7047159881) (lf 7047159881)) (lf 1958119)) (node (node (lf 1663115) (lf 688135) (lf 1663115) (lf 1663115)) (node (lf 11142328842320922066958) (lf 1144052859119059044) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 8781650092566125265038) (lf 8191029986742780477454) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 7986798647)) (node (node (lf 47832447049751) (lf 8412580083304722071596) (lf 47832447049751) (lf 47832447049751)) (node (lf 136902151184553) (lf 1022435872601735188) (lf 136902151184553) (lf 136902151184553)) (node (lf 12691900403601361141784) (lf 6936714444521079078934) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3326221)) (node (node (lf 12684796045) (lf 1135033562014990388) (lf 12684796045) (lf 12684796045)) (node (lf 4362543137) (lf 1044959919260631078) (lf 4362543137) (lf 4362543137)) (node (lf 128108474179749) (lf 855785095410679846) (lf 128108474179749) (lf 128108474179749)) (lf 3547567))) (node (node (node (lf 7158066364012550996100) (lf 3277185) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046766629) (lf 126457662455886) (lf 7046766629) (lf 7046766629)) (node (lf 13893214411) (lf 6051198665889813790732) (lf 13893214411) (lf 13893214411)) (lf 958547)) (node (node (lf 81605370651179753903570950) (lf 1117019160485757030) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 3691421747) (lf 1022420478901846028) (lf 3691421747) (lf 3691421747)) (node (lf 6107603027) (lf 7969840194643703595022) (lf 6107603027) (lf 6107603027)) (lf 136905775456441)) (node (node (lf 2214797333) (lf 139649520484396) (lf 2214797333) (lf 2214797333)) (node (lf 12819325099) (lf 1022435872735952918) (lf 12819325099) (lf 12819325099)) (node (lf 14967070931) (lf 1044939577221775382) (lf 14967070931) (lf 14967070931)) (lf 3408159)) (node (node (lf 122606352326807) (lf 14630469686) (lf 122606352326807) (lf 122606352326807)) (node (lf 869298094524989600) (lf 1044959919931719728) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 66527500755045) (lf 8117450199120411656248) (lf 66527500755045) (lf 66527500755045)) (lf 3342673))) (node (node (node (lf 1368199) (lf 139647037456430) (lf 1368199) (lf 1368199)) (node (lf 3959791659) (lf 1144039658134208596) (lf 3959791659) (lf 3959791659)) (node (lf 100344827939107644646129676) (lf 855774098549407756) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 2023635)) (node (node (lf 3288604689) (lf 102265185058846) (lf 3288604689) (lf 3288604689)) (node (lf 93091568025196665124454420) (lf 1022407284896333838) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 102762974726246480931749908) (lf 8191029990041315360788) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 2072827)) (node (node (lf 7969822190145161576596) (lf 16912121902) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12685107373) (lf 1022431475360464928) (lf 12685107373) (lf 12685107373)) (node (lf 69825364451359) (lf 8117396142730743578656) (lf 69825364451359) (lf 69825364451359)) (lf 3457325)) (node (node (lf 1297054836638023696) (lf 113262180548666) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 918844288368394372) (lf 138001461510204) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16712016073) (lf 8191345264005464424508) (lf 16712016073) (lf 16712016073)) (lf 3473755))) (node (node (node (lf 1646737) (lf 927847085414924352) (lf 1646737) (lf 1646737)) (node (lf 97318390292621) (lf 16913219674) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535523106831) (lf 882809989965053964) (lf 44535523106831) (lf 44535523106831)) (lf 16980582645)) (node (node (lf 10134659219) (lf 16912728094) (lf 10134659219) (lf 10134659219)) (node (lf 11437512781245968695334) (lf 1022435872199081998) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 122609976631495) (lf 7969840197942238478356) (lf 122609976631495) (lf 122609976631495)) (lf 8523817025)) (node (node (lf 1319061) (lf 105565196386356) (lf 1319061) (lf 1319061)) (node (lf 140200551866527) (lf 1022438072698765348) (lf 140200551866527) (lf 140200551866527)) (node (lf 1004422578034032798) (lf 7969930276531855818784) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3473719)) (node (node (lf 55528357437477) (lf 112163071557696) (lf 55528357437477) (lf 55528357437477)) (node (lf 127008023109831) (lf 124808529952848) (lf 127008023109831) (lf 127008023109831)) (lf 1958059) (lf 3260777)))) (node (node (node (node (lf 1138821) (lf 3539321) (lf 1138821) (lf 1138821)) (node (lf 92370185240710) (lf 125358016593996) (lf 92370185240710) (lf 92370185240710)) (node (lf 15638012103) (lf 1044959922079203408) (lf 15638012103) (lf 15638012103)) (lf 16040911055)) (node (node (lf 9887797105876965343236) (lf 138552827502678) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11215841098488869093392) (lf 124807724097604) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12396576851988690042896) (lf 855771899660337166) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 16712130775)) (node (node (lf 118207768879251) (lf 113261241024556) (lf 118207768879251) (lf 118207768879251)) (node (lf 1116998273120764056) (lf 1044959918052671508) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 119311374549144) (lf 8191147084731138834454) (lf 119311374549144) (lf 119311374549144)) (lf 3178773)) (node (node (lf 18144022421519) (lf 138550947823670) (lf 18144022421519) (lf 18144022421519)) (node (lf 106115691421857) (lf 138001461411888) (lf 106115691421857) (lf 106115691421857)) (node (lf 1892455) (lf 990896382766972966) (lf 1892455) (lf 1892455)) (lf 3162439))) (node (node (node (lf 565253) (lf 810742499852582956) (lf 565253) (lf 565253)) (node (lf 11342766245) (lf 8486529207877977800782) (lf 11342766245) (lf 11342766245)) (node (lf 13893198019) (lf 5903633720499123699724) (lf 13893198019) (lf 13893198019)) (lf 974899)) (node (node (lf 7600770206283894702214) (lf 1144050653720461432) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12148170915) (lf 1022431474018287628) (lf 12148170915) (lf 12148170915)) (node (lf 14430134419) (lf 990896381156360206) (lf 14430134419) (lf 14430134419)) (lf 136905641107641)) (node (node (lf 5972959257) (lf 837768490630152238) (lf 5972959257) (lf 5972959257)) (node (lf 35738222026797) (lf 1022407286104293408) (lf 35738222026797) (lf 35738222026797)) (node (lf 51133398294605) (lf 8191246163922941165590) (lf 51133398294605) (lf 51133398294605)) (lf 3178785)) (node (node (lf 12819095703) (lf 2064438) (lf 12819095703) (lf 12819095703)) (node (lf 14161584323) (lf 138001461477432) (lf 14161584323) (lf 14161584323)) (node (lf 13282196222757367775272) (lf 936853188714823740) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3359063))) (node (node (node (lf 598033) (lf 1026919680013271092) (lf 598033) (lf 598033)) (node (lf 11611234443) (lf 119861129461846) (lf 11611234443) (lf 11611234443)) (node (lf 121509793849541) (lf 7969786150348663422988) (lf 121509793849541) (lf 121509793849541)) (lf 2056371)) (node (node (lf 10805715087) (lf 105563719991326) (lf 10805715087) (lf 10805715087)) (node (lf 103915996995733) (lf 1130500273023090702) (lf 103915996995733) (lf 103915996995733)) (node (lf 52232775720983) (lf 7231844334202947633172) (lf 52232775720983) (lf 52232775720983)) (lf 139105000128732)) (node (node (lf 1794207) (lf 2064430) (lf 1794207) (lf 1794207)) (node (lf 139101174472885) (lf 1022439171941974048) (lf 139101174472885) (lf 139101174472885)) (node (lf 69825364353055) (lf 8117414157129253093408) (lf 69825364353055) (lf 69825364353055)) (lf 3457327)) (node (node (lf 12953329823) (lf 1135024766324490298) (lf 12953329823) (lf 12953329823)) (node (lf 1026932878649892996) (lf 1022431477239513148) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1007725) (lf 990900782424096838) (lf 1007725) (lf 1007725)) (lf 3514795))) (node (node (node (lf 7379454317793767374980) (lf 1026926277083037760) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 103915460010125) (lf 136354743648356) (lf 103915460010125) (lf 103915460010125)) (node (lf 100949364644899552838074382) (lf 8191345237617185357836) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 16980549813)) (node (node (lf 1237139) (lf 6862999537914772619308) (lf 1237139) (lf 1237139)) (node (lf 35737953558581) (lf 1130525561790906382) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804653068439) (lf 891817189756682260) (lf 135804653068439) (lf 135804653068439)) (lf 3514795)) (node (node (lf 1220749) (lf 1135020367875260468) (lf 1220749) (lf 1220749)) (node (lf 1144019871287689374) (lf 1130500274633703462) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1859683) (lf 6936723459416915230756) (lf 1859683) (lf 1859683)) (lf 3277113)) (node (node (lf 99517413499043) (lf 1116998268757901376) (lf 99517413499043) (lf 99517413499043)) (node (lf 8486466157489772093574) (lf 120959030550620) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 2056363) (lf 3441003)))) (node (node (node (node (lf 1335431) (lf 3359103) (lf 1335431) (lf 1335431)) (node (lf 126455045701766) (lf 139651667968076) (lf 126455045701766) (lf 126455045701766)) (node (lf 14564335817) (lf 1044959922616074328) (lf 14564335817) (lf 14564335817)) (lf 16040730801)) (node (node (lf 11611021453) (lf 15301927012) (lf 11611021453) (lf 11611021453)) (node (lf 11879686313) (lf 1022398488668962828) (lf 11879686313) (lf 11879686313)) (node (lf 114912858316945) (lf 6125057700878335901710) (lf 114912858316945) (lf 114912858316945)) (lf 2039929)) (node (node (lf 963853893275631750) (lf 138550008512556) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1531963) (lf 1022413882503069718) (lf 1531963) (lf 1531963)) (node (lf 136354006106264) (lf 8117396137233185439766) (lf 136354006106264) (lf 136354006106264)) (lf 3293461)) (node (node (lf 1288081172622204950) (lf 13690830902) (lf 1288081172622204950) (lf 1288081172622204950)) (node (lf 106115557171377) (lf 1130512369932877872) (lf 106115557171377) (lf 106115557171377)) (node (lf 108203214782563297027211302) (lf 855787295641927736) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3342663))) (node (node (node (lf 1613957) (lf 138550008930348) (lf 1613957) (lf 1613957)) (node (lf 11879653541) (lf 1035945568885194836) (lf 11879653541) (lf 11879653541)) (node (lf 14698504331) (lf 7969669056758351577100) (lf 14698504331) (lf 14698504331)) (lf 111830139851395718072385586)) (node (node (lf 1187857) (lf 94568603549726) (lf 1187857) (lf 1187857)) (node (lf 837768498751226002) (lf 1130525561656688652) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 51133264076883) (lf 7969930266636251168782) (lf 51133264076883) (lf 51133264076883)) (lf 1121531563521802424)) (node (node (lf 12416393367) (lf 16911876142) (lf 12416393367) (lf 12416393367)) (node (lf 1423172670715281460) (lf 828750299010629664) (lf 1423172670715281460) (lf 1423172670715281460)) (node (lf 16980353229) (lf 8191345243114743496726) (lf 16980353229) (lf 16980353229)) (lf 3326241)) (node (node (lf 14966841503) (lf 1117019159478976566) (lf 14966841503) (lf 14966841503)) (node (lf 8338874188302428700867) (lf 972878681226281016) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16712016103) (lf 1044939579771912252) (lf 16712016103) (lf 16712016103)) (lf 3490135))) (node (node (node (lf 1384583) (lf 125353251864630) (lf 1384583) (lf 1384583)) (node (lf 1417261) (lf 136353804124246) (lf 1417261) (lf 1417261)) (node (lf 121509793800333) (lf 7674674273965792755724) (lf 121509793800333) (lf 121509793800333)) (lf 9224480056518695862450)) (node (node (lf 14026940557) (lf 8486430102297896402974) (lf 14026940557) (lf 14026940557)) (node (lf 134702591025301) (lf 1022420479036063758) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511432038939215151126) (lf 8191075026037589147668) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2089087)) (node (node (lf 1794187) (lf 139654889193518) (lf 1794187) (lf 1794187)) (node (lf 12685058221) (lf 1022418281489170468) (lf 12685058221) (lf 12685058221)) (node (lf 140202699612367) (lf 936853186835775520) (lf 140202699612367) (lf 140202699612367)) (lf 3260721)) (node (node (lf 864779649745617040) (lf 126456320278586) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 56630687948871) (lf 1130522266342981692) (lf 56630687948871) (lf 56630687948871)) (node (lf 909355) (lf 999920076306759772) (lf 909355) (lf 909355)) (lf 3457381))) (node (node (node (lf 9597722763) (lf 1144019867529101376) (lf 9597722763) (lf 9597722763)) (node (lf 846771849111306380) (lf 16913317990) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 131406606508239) (lf 7674512145478718750734) (lf 131406606508239) (lf 131406606508239)) (lf 8523817079)) (node (node (lf 10182836929063844724740) (lf 98967589650476) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 94298575369917379513745432) (lf 1022407285298987028) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 9076770979996205891734) (lf 1044939577087557652) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3211529)) (node (node (lf 1810573) (lf 9150548929844295155764) (lf 1810573) (lf 1810573)) (node (lf 35738222010417) (lf 1130506871703568422) (lf 35738222010417) (lf 35738222010417)) (node (lf 1892579) (lf 6936804524210208047140) (lf 1892579) (lf 1892579)) (lf 3391803)) (node (node (lf 125906229469349) (lf 125357211287616) (lf 125906229469349) (lf 125906229469349)) (node (lf 5436416071) (lf 1022435875822960708) (lf 5436416071) (lf 5436416071)) (lf 7315693613) (lf 3482023)))) (node (node (node (node (lf 1597579) (lf 3473791) (lf 1597579) (lf 1597579)) (node (lf 3825541159) (lf 1135024767666667598) (lf 3825541159) (lf 3825541159)) (node (lf 5302231115) (lf 1044959923018727518) (lf 5302231115) (lf 5302231115)) (lf 130857454665904)) (node (node (lf 1171471) (lf 17046741118) (lf 1171471) (lf 1171471)) (node (lf 12953460905) (lf 1022408384273760268) (lf 12953460905) (lf 12953460905)) (node (lf 14027432081) (lf 6936804512115580141582) (lf 14027432081) (lf 14027432081)) (lf 8120901689)) (node (node (lf 1677910037) (lf 125355869110316) (lf 1677910037) (lf 1677910037)) (node (lf 11585104750433446281258) (lf 1022424877619511318) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 12765696389844770185290) (lf 8191201127926667378710) (lf 12765696389844770185290) (lf 12765696389844770185290)) (lf 3227927)) (node (node (lf 10805829775) (lf 126450682986550) (lf 10805829775) (lf 10805829775)) (node (lf 869299194305118384) (lf 1022438073504071728) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 9076870068535266394278) (lf 882809992917844024) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3490127))) (node (node (node (lf 319495) (lf 1089582) (lf 319495) (lf 319495)) (node (lf 15637815465) (lf 16643981396) (lf 15637815465) (lf 15637815465)) (node (lf 44535388872717) (lf 7674566187574735667212) (lf 44535388872717) (lf 44535388872717)) (lf 2007251)) (node (node (lf 5435957263) (lf 1135006072747491358) (lf 5435957263) (lf 5435957263)) (node (lf 31339638464533) (lf 1022399588314824718) (lf 31339638464533) (lf 31339638464533)) (node (lf 51133264076821) (lf 6789077440436839301140) (lf 51133264076821) (lf 51133264076821)) (lf 2056315)) (node (node (lf 14563877013) (lf 138551350525998) (lf 14563877013) (lf 14563877013)) (node (lf 139101174472891) (lf 124807321747488) (lf 139101174472891) (lf 139101174472891)) (node (lf 69825364451415) (lf 855780696961450016) (lf 69825364451415) (lf 69825364451415)) (lf 3211559)) (node (node (lf 8191210140627843072142) (lf 105565599039546) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 97926090784102505085681668) (lf 1022438074040942648) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638241481) (lf 8117459208518689669180) (lf 15638241481) (lf 15638241481)) (lf 3342681))) (node (node (node (lf 1384581) (lf 139647037456438) (lf 1384581) (lf 1384581)) (node (lf 33538124849165) (lf 1144052858179534934) (lf 33538124849165) (lf 33538124849165)) (node (lf 990904631520952460) (lf 7231970430594467725324) (lf 990904631520952460) (lf 990904631520952460)) (lf 8121131061)) (node (node (lf 1204243) (lf 119857371365406) (lf 1204243) (lf 1204243)) (node (lf 9002839869819446395028) (lf 1130511268139532302) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122610110881991) (lf 855785094202720276) (lf 122610110881991) (lf 122610110881991)) (lf 1148555360443678910)) (node (node (lf 14698373279) (lf 7600896326860307644468) (lf 14698373279) (lf 14698373279)) (node (lf 9298023808194401697964) (lf 1022424878559035428) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 122609976598687) (lf 7674728328156437577760) (lf 122609976598687) (lf 122609976598687)) (lf 3473717)) (node (node (lf 12013838499) (lf 9150611983537613340730) (lf 12013838499) (lf 12013838499)) (node (lf 98531217821735768226848774) (lf 107764891017284) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 109412288176133264657432618) (lf 8117504250012521594950) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3424615))) (node (node (node (lf 1171595) (lf 13825515598) (lf 1171595) (lf 1171595)) (node (lf 61026184060943) (lf 17047715966) (lf 61026184060943) (lf 61026184060943)) (node (lf 8781650092566125297862) (lf 6789077437138304417806) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 8523800679)) (node (node (lf 12147925139) (lf 102266124582956) (lf 12147925139) (lf 12147925139)) (node (lf 106115288703129) (lf 1022420479438716948) (lf 106115288703129) (lf 106115288703129)) (node (lf 66526426882133) (lf 855771900197208086) (lf 66526426882133) (lf 66526426882133)) (lf 3326217)) (node (node (lf 14832378005) (lf 126455917625396) (lf 14832378005) (lf 14832378005)) (node (lf 4362575921) (lf 1022425978204897318) (lf 4362575921) (lf 4362575921)) (node (lf 57731139018789) (lf 7969840206738331500580) (lf 57731139018789) (lf 57731139018789)) (lf 3522875)) (node (node (lf 8412526037914533249156) (lf 139650862661696) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5973286981) (lf 1044959921273897028) (lf 5973286981) (lf 5973286981)) (lf 7449927727) (lf 3473779))))))
set_option maxRecDepth 524288 in
private def p25812 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2fa45a08b1d1602100c06480e105a609a45e383810b27280449f820913250b4e580802b007e095c2be8b5d05a6086c136805115521bdc40987010e22024c54580f885a72d045ae8b01178e0e04160896885a319fc2fd84f709ea14ec1e886d91caa164a0f3c5b70c8618ec35b81e707223aac70a887283cf17242db86430c761adc4ab861903ce3854447806f01a2036406a80b705a23b0c5008ebd13250b4636486cd06d60ae42be8ebb17da2fa45a08aa915b600fc2018381025e00a40398bc705a20b4c5ae8b010436014437b88130e021c4404780fb151710ec1de83cf17c9223e36486cd06d621ce4548845179a21720f3c6190b4a15c435f864d0c8617b42f186cd03ce01bc710804500862194454884510e6214c27b84830bf619fc124832d0552223c44083191d1226f63f0877a83cf15f436680b7053a0364068835f0406079c4e0890312ca07a41998b5a83cf1b341af81e7121625a41988ed083cf1b341af89250d921b341978b3d17a22f5c5ad8ad9178e04bc201802d03ce00ec1b78051031a1be44028733038d255e36488b31da63aac3648957151622cc75e89bc9da71b244ab8a8b0d9a0c2470a89bd06d62f32768c1e916b5393e3648e4f14fd3b3e3d08ecd90261c02727c6cb14ce2f7430c85b70b922ddc2b88ec90d7e17b42f186cd13b629dc2fd867f1c9e142c52c8a410a7e12a433086d9103a20343fe86371d970aac4d74e4f913a01bc0688e4f0a76150c2428a2a9c9f227475589fd00de253c14e89250cfe17ec7278209135d3b0e755893e9d83050c756c0d900dd2f7676486430bc618ec30e861b0d6a3b0411e80dd113622740374bcd84122dea5bbcec90c96190c2f1863b1d5a3b0c53885bd0c3a186c2c486b50b1608f406e803700de389400b8bdd0bc6192c321859f00921b34454886510e62f345bb4bdd847a0c0414d81fa979b0cbc196883703f2214a5bbcbdd16ee16445e64ec98c86178c31d85c70c363b1e20b86b29d8b036c0374097853a025c13a4ec39d8216f45384ec18c8618ec35981450d693afe44a889700dd3ab67568a709d7b082475dc6c90d9a0dac10a8b7a9d7337bc3b146fb80a21bec3de4eb789263ad63dd88050f453ace14e806e9d5b192c32185e30d9a18ec2de8ead0c3a1ad42c5839704d20d7a758c0d300dd3abe0a2806e943f150c50f4ead8c96190c33585bd0d6a0b442c54eab85420a7c0374ea9863a3a8c2914ea782d605e46ad4ea58d860aac190851d1d471dfc3c387ca9d431b24348860d0dbd3a2e3448e8a9d3f03640eb4e779cee1b7a3d9c80d0f653a763e7879e9d37051411e8e9981ba01ba74bc7870efd3a563b387e18fee1f82749c28b05053a461f3859c9c971b147254e878d9a3a1a747ce570be5165e2b985969d1b03440574e8b820e0baa744c3d70b253a1e19486410da13a1611e83149d0712542414e818b4a186a73fc6cd0da539f639a8e7b8df6014273cc7330edb20143b647718f9a1dc23a1c4a909ad166e2cd85ca8de71bcc3a14e778c920ca23f8c7f10bbd39d630486dc9ce710c47334e71897e3752737c24d068e39b604d82749cd7180c7044e698c16186a371c34b0d9a14dc36945118c121b8a08dc0ef02351436286806b0a2102ae05582a289f308fc15144f389f2191c2794e678c1617ca219c433085e009a732c5770c1e0f9c34a85a29cc7109c7144e618d261b72108c5770af608423f5c6f30fd6177a3e4c5df05021fb440a874a8ddf1bbc3e44e5f813609da72ec8150f85396e2168429004d37f66fe87c29cb3021c1da80f3004d395672a881c9caf15e42bd80268f331fdc3cc4e51894e14bc28d47538aea38a2378c6f10ea5393e36082451ca11bb62fb85de8dd71b0436c881d0dda1d9440d86eb0eee09241558e4f06320ddc173474d8b2a1d3472ac80d0fbd394e1248280861f0c3c2ef459787ae165a728c28b1c9f1b6472382809c9b177c3e387f70fe1392e15583189c93092415583208e9f1fdc3a74e478e9e1fdc40f4e4581ce040a107c047041d0bee17d80510ede1bee3fa86fa85c700d411781db03fd0b6616c864105c5390e0238231041d39063888e3f90261cc2076c0c1038903ae07680eb0cad38f6156832889c3136427086569c7700cc09e806e9c73076c0fe4e378476172a71ac0490762109c1f44e339c5217cc36581649c6308c411782709c5f38ac71683ef07da11cc1d584589c5b102420584589c5711ec6f24e298d9a09342f94e2787220da2712c047046601ba711c42b0be513ae27584e70cad3886024840f00dd387e2bb86c90d22195a70ec313061619ac1704e1b87160b441854e1982f60604170473990261ce270bc22f008e076c1094e15808e08c410a478f90221e3a709c777102a1c9a708c0a30331383e126817704ed3836363866d0da1382e183830900dd382636086830db1174620c806e8b9b17342e88e078c6e0c64702c7fd101a1de2701c0630a1d3806347850909e137fe40c87749bfb1bac40d4dfb86a609d26f5c5710cc617dc6f547c18f82129c1de86f30f5213126fcc5750b11098e14482629bef0c0416e4df588261aca0cbc107032d37ce36584ab0aa210c42954df1903637be40a87769bdb0aa418c4deb83d21612187c8150fd90c361878069061937a6361831c902f206440b4de78dde20826f2c3b107e1) (q (ReplayFast.packedGroup 6 0x2ba04ec0310139040e019810282270114089458b8aea162a2d0c5770b41167e2bb859e8b3b15dc2ce41fb806a07ea101c035040507fe01a81fe840300d410043c9806e0f221e3c037078d0f3601b83cc879700dc1e543cf806e0f3a194c6cd065116362ba858c8dab1b1c36a46d38d8e1b4a368c6c70da11b3e36386ce8423011c1084b8b906e0a1a5bdc0ad0102020e04185f296ef0fb42bc83b30cad2dce2f5825304a2195c257c4ad095e009a35fc12b0d7d2dbe0c5807901391e7e360860108da1b646f3879e96d30ec41f54b5d8c7a19143594b5b8d861b144e94b518c06153c0518e091c8e0a1a5a0c6690b7a1aca59ec5f703d2098259aca670a8e239a535c6c30d8229aa58ec68f0c1615dc2db8e9095c72b8c02484f2963315c42b98a82961b0a7455b4b019456152452c45898cd237d42c44aef8d1e13d431f86b692a7180c2fd895295d709341a3816904e92b8e34784f309ea0ecc1f546bd9456150c53346bb8d7618e435e4adf8d5a1aac0a34adb895e2b3a56cc40d08260eda56ac139026e1ada567c50b09ed2b2e35986b5028a0c2a562c60b084e1212560cd55191e119c6ab4abd8c1612543104ab78c16126c3104aa98c16171c24c861a902f205c3e845958ae617fc34382090b291dd614d82788de71bcc3ba44dd8c7e137435b4aa38ae21f443ad85830586169417686b4943f15dc50f4a958d161fea545c5a50512187252fcd771a0e0b946b7475f8ebe1d1e3fb874694a3182c30e4a31849237b250fc5b70d1a1fb24dcc289050125ee2db896f8c0e187248ec91d1b6d1e763fb879c923b15fc6d5491189b6195a3a2c1e90e89223e15482c290cb0adc32b43198d8a092418c47d78fae1fdc3af485d848e0cbc72547458cc615c42fb828b048a0ccc2c182610faa20343a248538bce188241bc74f0ef5209e67682bf1b3d1d367028636850b17fc34382090e9a0a12412c21b170d204624a861a8ff7182436f47ed8c0e167a3efc5611ce91dde2ba86690b7a162203ac89b00e91c6e3fb87d68df3201437c80508e2304dc037470990221c6a380c1411d591bb640a87fb0c6d1ba606381cc8d7f00bc260850701f21ee4326c8130e21141e1ff85068c871ccc0e645e381c2042a169c2d3145a14f452d42d38a7e150c50e42d194d2079e5108549149d01d65ee85b70b9216945bb8ec90bc6079c31082d100ea0b4a31dca67142a14bc52042d385a61b24366836a8b2704e4089407586ea190c31d86b7113a15f44a7807501a601bc08e850b028604fc2c986cb0d9217b653f8a670a7e29622c9c6cb0b26125423c83cf0a722c345fe8c1b098629022c9c0d30d961b2405880b3094215940388077031a10ec5d28b51161a2adc063802b011e071471f870080eb190c31d86b705a61b24365889d042a0dd42be869700ea164c2f6806f016e035c06d849b093e193413e8b8b174a15ac2b281bb09be2c641e782e50d7d193601f86cb0d921a5c5628ad515de2a54096821f0ad6159401481bb09be2b041e78ae305ca193456f45ed807e1b2c3648697023a142c0a18139027e17b45628ad5159e2b045778abd018e087c172856508e600ac4dc89a515c60f5417d45ed8d961b2413e8b8b166a2e9458c80bb0aca11cc1728495079e1afa2c9c6430c761adc36585ed0bc614ec3768593092a126c244806f07da050c1d583a70a7205d437446ed8d96142c03780d7093e0f3c29c86e98dda09f45d08b930dd22a8a376ca9515d62b7c374c44314291afe01f8b8b166a2e4c5cb821f025a00bc326c3f505f509fe00e827b8042059203ac6c916e62dbc565822904fe09ec53f86cb14ce1afc34b8a77017a00ec2b8867f0b2a1f743ef8815101a1fb440e86d90a8e150c3748825104e20443fa87090eae029c14980750dd90b4e321863b0d6e2e3c16983a50286036c0378043008e2b6c5bd827d10890b4e5d78b8f070a27f2168cbdd0d62178c0f386210b6e17242d28b770afa3b242f782d306020c24168864d1c16389400b88a910ba07fc422827104120e2c5bd464d8bc618842f780d701a609d4139838b05c62e3c5bd8adb04fa253a168c57d04060b443668865106e294442942d18afa080c2b886c90d7e1934321806f01ae126c44783ef12221ddc082891d12f6262c1688986923b24a4168892c92231b2c364896f12f624744968543122125ee5288a3092df1b2c364898b12f6150c4b7488f8c9a190c44781050eee14ec27885928eef0bb436486bf0d9a287c5188a511316261c33f877694a30cc40f48b5b07162d72518c6cd13b51dde51182470d921afc4d782e90ec61da440a87870eee208c18c8331131617ec36c4a2385520aac4ae4a1f920624a447e892d0d060aac2fd86d905d2255e40e8765901a1d92447c6cb0d9219343218a1f09ee15945b48ba5156e096c49242d397ba079c2db85c91d920b4c4ab888e943f1934321853b09ea164a169c1e70bc6188406d805317ba16dc2e482d2911f01bc712888e9403198c3fec80d0ffa18da4abc05502820b4a3ddc8050f7524fe397887390221c222c9c6cb0d92164c5358a310a7a297a2c9c593143e29422c9c53f0a92288a169c6c90d9a0dac75d8b8f16820e242c941e797ba16dc2e48b771d921b2432186cd0c76186472786b703ce0154031811d060a050409e8309026e0a8c1b58ebb17da) (ReplayFast.packedGroup 6 0x3dce0398f729ef303dc7a9810a9eef018c2504f7583c2083a054c07301513dce053870b1d9a023a057c077019a02ba7b8c23703fd3dbe11c81fc9edb0a9c17782c29ed703647b04f6992d2242c19889c09ecf259419788f89ecb01dc04e49a58cfa19ec4d24f638e3e04227b0c14103ad3d7e09e82e09ebb1bf43e685b09eb712bc27a428384920a0a409c40910253d660ec81ea9eaf09ac0fe4e1384923844709831c96a308245a84f55826a04627a9c64d0e393d4630785f29e9f180c36c4f4d894a3c127a5c5f51e3d3d26154832d06353d1e08386891e853d161a486d09e870bbc7a0c2a705d13cfe1228ef49e7b09341a383289e7709246f44f3986d21b7a79bc3530da13cd6307869507ce1672799c1e90cc6160a798c68f0d653cbe15387fc9e5b17741904ed98c5e1b6219dc33b1db13cae33786d09e530d8c19f8e8f9d1e1b42793c6790ff90d3e337834f0da13c9606080929e4707a41614f21894e147278fc3bd0b093c760fc82e09e370ab45b98ba09e331094302846e9e2f10cc2f94f158de2177a789c6950cad3b263078ec89e2319c46fc4f0f81460a12786c5fb1df220747044f0b8d1e3c0a784c6011c113c1e3458f029e0b041c27f84d69e0719ac18086b69e0304cc0894eff83f2162a77ec6830f8a1bbc3fe88210ba6382277dc6870412165474ace9505cd3be62b986870ff93bde0838d209deb028c30282829cfb39f40e24e8b85563a2a779c06d00d2145a3a1c1070e8537de3358df69de317c413a446d884a028c302846c9ddf0aac18d4eed82720462752c2491d491d863b086369dd7109c2b34ee984660852747c6390c821b7c2f3832882c7058c0b083271d1d3b9e0a083129dcb0ab416e4ee3826a044a770c1f90b193b7e03185169dbb10ac7564edb865e091c18e4ed9849a0ca276bc2ad0cad3b5604080b49da709345d04ed183de09c2764c3e708fd3b0e19c8ba09d7b195c1d783c69d771a4430686dc9d5b026c22e4ea98cca1ff2748c3bd0bea1f1c38d85808f5b198425284c50f5a1ea438d87af0b0213542d283d10b393a360ef81fa9d131edc3fc465b8cb612a427f8e509cef08d41074051877e1e140284e758cda1b3a730c5cf090516262e18588878b0f146fc4e558dde1fe2728c3bd17d1393e03f80ac9c8f03bc722c13702251f0e21284a90f861f7271fc77f17b938f60f4880c9c7301fc05a4e2f8dfa1d641484e2b8b4e2b3e2fa8ace97d314bc5f487ee9c4b206c72e87ee9c370d541a583689c0b0d543694df58d161b726f6c3551c19379e29886ce9bcb0cfc7064d778f3a1f1a6b7c611178d355629b86d29a0f14dc36742fb84520bea60dc23704052ff633386b497db129c14cc4250a350a5614c829500dd2fa626287ab0f892dee077811285271bf43ac829295b712ac2954acf877a1602551c249064128c634588198c221b7240ac0d1016512062f2848090270eac1f647ef88421fba406c6631545202e3628ea88b9f010c5bd45cd8b9e17322c4c5750b110a162b98284900b1a1474448038d9239da400c0491c5d1ffe0878ada89bb191c26e47f78d8a28c22f1c03d0bc51f7e36487de8e0308f438047f58d1e2b3a3f8c13706151fbe3618e508fcf08e470d431d8d8a0c722c0c5710b0103de01580f683db00b40f641eb805a07aa1dfc02f077d0f0601783c0812300a4048408d80520232047c029011d024e0148092821b00f4086410b807a042a084c03d0211029601d80a4815300ec05440a78076029a105c03f0415083601f820c81f700ac07d40f9805603e21edc04107b50f7602083dc87b301041ec43df80820f7a3e9c8150fa51f3e40c87ee8f5f20643d7478b8fea1e2a39dc7f50e751e963fa87e68eaf1fd43ab47938fea1e923c3c7f50f251c7e402871e8e27201438947698f0e1da23b0c7870ec11d263c387488e5b1e1c39647b78f9e1eda3cdc7cf0f351cae3e7872a8fd31fdc3f847d5901a202a3aec80d0eb91eae40687aa8f1b20343ea47858f0a1e323dfc7850f7d1e9e3c287a68f2f1e143cb47cd8f9a1fa23c1c7cd0f051d663e687588e831f343a0473d8f9a1cf23c4c8130f111e0640987808c6f200c31b47f9900218da3f9c7ff0c6d1fbe3fc86368bbf1fcc2ef46ff8fde177a028c6ff00a11bf637e80508def1bdc02846f58dea0142223c3bd0bea1984223808904ee07942c2477f8efe1e1c5f2c8230db12f762a3831b0c6a1b0418e85dd0c5e175c36c8bd790361f0e40a87c30a450c86362832086371b1418d431f8d8a0c7a36cc6c10db1147e361851e8a471b0c291451b8d86146a28ec6c30a39148636185208b0715c42c145858ae216125b4c04916d12b662bc8ad88b2701142c94a958d922a523fdc6c90ff52f460218e8c8fdb15dc3f64ac5892a2b1203ac6c700e914463648510979b1b2473a4bc78d9239825d7c22f041d2e960198e448237011408d4ba18d9a38f25cbc0491c552e4e1178e388427011c1094217808e085a1f6c04907d90fc602483f087d701241f543e980920fa21f7c04907dd2e3e0248de48dc31b2437046df8d921b7a36ec6c90db91b9636486e4842b011c10a41fd806a07f2295c6cb0a55078e2bd81e2876f15e41db40b1808602c205ac0430169168e2bb85a2822b011408a4117808a045a08cc045023102ce02180b2815b010c05640af8086))) (q (q (ReplayFast.packedGroup 6 0x12825d7c1db175d3b1623c80d309413ae630584270be505860b080268f1704d476242eb85560bac75c831e877f1e2c1df509f8d261fea76bc6cd1dad427615782b108653e4e29b8f92a13738a484cc15502a2395a84bcac5212b03442e750938c7e191c35b44dd89e61a3c26e84f0a123102c1f5508f84720e6413c410990e61c2405380070211423636a86670cde2602845c1970e5a208c70450898b6e1aea738ce71033141b625585530a5539c6395882099eb39c467a4f8d8c8e18fc3594d7183d235c256dc55515b53e0e08f8f8c8f7b39ec3de850492ef1a8415f897685f30be4836810880fb0fa403e83ec81e703cc7c1408f80e602e40475087805e0ff473d5085881a01ba841c2a71d11420673d8735038d41fe0a185168dfb1bf41ee507d8836145a3c5c78b0a013e1e0a28f86a0f710541e55029881e0fb27c0d02909f5144e0a286b10836144a281c5031f021ee283cc3ab08120f1a83bc4130a1d41d6062843f011d41ce09381911c811b96349855d0dc941c6120806ea0df11e4059506d8ee21c8a835c41b082e188a834c0730172029a833c5bd0c3939060708e40a0cb08ec7104f9580823e52831c66b055a1382008c011002a01ba830c1df056d417e007801300dd41760d8905c9f133b347c443c9875a0f22307c7a30f421c4c7668f7f01ed014602083a900a10b5e12085ca8597040c16582d70cad01f6307859e80f701ec03e85f2a0bb138c7764fe7882e04e4271850e8b0f10542c3422f845e3f9a1edc3a90b220f6a82dc1b31c9d1b9630886e4a0b30cb43fb4d6f8aba35ba7c2c4d1021502460488f851eb100860128021079601ac081505781de164a701c0671c05415610d81d903d9414e12082390b15414623e80b2a09f117c2504e41838e390407c45d181ba1742826c66f0cda07fa825c63d20930d743684b8d89a22cb23e9c7d30fb90e0e8248b8d07062eaa824c37906fa2e22823c07f1cad41062f59040a08b01140778e570296044a5abd02f16ae2eac1608afca08702ec572504184ee40cc13a503f95ea04ac5a5503d857a04a407b503b882e145a816c40517fe0ff46074825a05a20945b5503985823d6281bc12f024e2c1a066c0cd206b01dc05650338aea15ec7b85031827e145a4acc2e512b140be8178aff05762bda817c2bd057e2d627afc30d1ebe0c4a816c22704422d52202c40508022fd2815c0c101922aba7c4c64d1f110b5616a8ffc974f40ac5d3821d170d40ae115822116d940462069010a05305142068516a04f2c142688af2862b01ac0368314a04b0bcc4ad4ffd8aea15ec7fe50239bfe1d6a810cbb5176210fc552501f8afe2d0a51bc121021528d62ba8577146e169c51a501d8c8a19442bb857909ee13d423983eaa037406c34d869d1771406e5e0869f182d40662ba857b047607fa80bcb4309822d2a80ac29d0c41404e2ba8579079540462bb857909be0fb2147c27d051d403e14b82410c393fde0198ff6a01b2dac58782bf1781402e5ab857f1761401e0a2806f047a401a804c20916f1401e11c8272a00b035c25050038b8e186a763c6450c7a106476350018a9223527ffc54f14393ff611c81fe8daf198c2bf82c283cf1b5c16981e69ff72ce459782bf15e9301e6038b39070a2cca603c38707122e22595cc07182613445954ff98462084a7fbc0e900f2395a7fac63d0d9d0c6e3e58e9706353fce33686d49fe3055c0a980269dff19c477f4fef8a7e27322cdc40f0b351bee37d85008b3708d42cd4fed87560f2a3c5c78b0f793fae21884849fd308cc1094ba582662e927f3c1db03f53f961598251065139de2d18e770b393f8e1e1858c9fc3036c06e83a29fbf035406e845a9fbb033c7274fdb8c2e17ca7ecc4a90a453f5e705806f0b921aea7eac427092a3b227e9c42b0a553d163338f449fa3181c2db861a9f9f06dc2b54345868a3caa402c57310093f3633386d09f97018c0894fc987ce1a5427846438df2190a7e3c3b90b013f1611b82a29f870374151488f85ea223a7e0c4450916186a7dfc5b30c0e186a571c609178d1fc634d84c48fcf1fa43f947619eda0a9c3b045b58d1e1acc2da85c30d6e09042ba8a310dc22b8c1c58ad50fe21f9c1648ebd0b193ef638d87c68fb31604222879b0fb118a611d82028c4f10541e74625854e1f3a26bc6290c4a189c32c87650f660ba426b82ed09fa1ada7ddc247063d3ee62c283b908bd3ede32482da9f6b0c0435d4fb382863ec606d81d69e371b3478d4faf8b2a08243f1876905d53eb62e48f5b913601ba352c6ab0d4a195a087c0210036043c7ad4f5187da0fa471a8f509f57068c0564fa98bca116a7d3c0f705ee1dc438b4f9987ea0ea407c8f99077d3e962c8820a8f2f04dc11983108c27184c2f9475987020732392c6b1083616342e546fd8f2e1c92243c0f5057e130416f897289031204243428f8dfa1d641474fa3877e1e143834fa180d214527cfc419082e01b40358313061619ac3594f9d881e0fba7cdc5e508b93e663c287189f2f050c28a4f9587f61be27c9c66f0da9113622685f29f231f843f94f65819a3d927c7c0790139161e2c383ca9f1b038407c4f8b81d2040a7c4c0f7000e02327c3c6b106213e1639e87049f0703c432b4081810202c27c0c64d01f13dfe003808e9efb0b940ec820c9ef70eac40985b50795) (ReplayFast.packedGroup 6 0x24944a78d1f848a0a2c68f514b894e44448a587cb048e3a5c7a488f6a2c7299c29b8e752186457a8adcd6f22ba3e4c29b86d31cea430c195915f22b61df4377911122c325b448790d51449457e4bc891b21aa29828aeca671456253c708c4a7049238428add12f1e9224ca76aced51c4545662a98bc69d0312547405157a27e445c04c82a2a2ab176c3765119829e14cc88b855722322b1288bc495222d3bde27f8ef6a2a705344735151a21a328a8a7c495084e116a8a6c89b113a426c4ed4e11a22215148a58d1f0f960df43968e10a29710942a2880aa29309244a7513f892a109c756509b86ae093484d8e5f03de396a892c3bd13a943ce27f913e9ddf1b1433e82ab224a3bba73bd0f31ced451e0a181d68c4b19f431251458c1a167237fc413079d1316210852f094e15c42fa83bd098a1bfa88fc4a7223d00de01b80350b19450e29d851aa04b0bd48124e51894e39428a0c9c30a5e274289fc3d709a91eae215845c898b1eac2624f278ae63c9a89ec14d06e144ee83c8df88f7b101c3de4633a14a195a2edc5db0c660c7a89cc68d0b3944de30287e8a26b011c02485a2a26715145f64ecf9d9e1232432c023004a2192898c6c505562174344874c8f6f1edc3be512f84920c726b5c4c11ad544b63d584c68faf17e4196865d03d20ef444787d70b0944ae2b985fd0fd144a62558656a24f17f43f54261848e0cb4130875f111d447632e911c98af0f2c2304c5598ae10f462a51259dfe1de429091238bb21ff2890c3bd1b31447e77f88048f1b1e3437f511d8ae619e48784ee1855e3b82871c60d0d22167a77fc6c50f8a1f2c3fe8e970bb60c82402c52f22051f0e3e188049a931b1429784211a913b8612590e2875b15d477083ad1dfd3956155867d1ca9446e01a803104f1446604c809501593bfe7708eff082a0f1a88bc42708b93c7601181649b5319c478e4c599b5210fc62c5115975a42e2797c67d1e5d441e2b99106a22701a403182a299fb15c467e4e4d81aa02726a4ce4d2205347e77a91111cba1d2a67ec5f71e29335e2fc87e8994708f41514c8d991a33f40ca8d50992b325468181951ad9322e1bc8c819916347c0c98c80991706440c78caa98ff31cc6a48cfb032a322a639cca31a32064c63f4c45997a335c0ca8c72985f31146108195185d3b4e1a08ed2a223129c2a284250a45443e2a287ee98fb064c63e510d80ca018c189510b898633c2884c5730d0e441e10490b8a1ff19841de90ff2207129c88151058f8e1c6c3cc8446a207108429051018f9e1f4287fcfbd0b090eb61d685f2a1fb179422c43cd875a0f3287dc23d062543e620983ca9a9f1a342cf4ca99952353c0c78d1ca1ef062c87ac13f020543ce02483e5004d35c61998d709cc3179c2f585f11cc116660228043037d08be11785990b1543c636184a70dd943be14d8620a1db092415590eb84121d9e17382810e9e1d9a7dbc6391f6d3b461258ed0822b039c08a4f158c0a0a2c1228f1482c710ac0b150e99fe212c625884350a55439e215809b08bd439601a805f0066017470e82d8876700941d990c0a1c707bc0f150e186e205341b550df8556437612490db903637bc1904f15884a3c5477a50d98ff6435e31c86d0a1ab0cb40f48fbb2046223a59ec3330516091459e50d384123a54868c5a70b2939c6301854f014639c436c4f7184ee3dc413a50cf8d82180c12487e90ef61f1c19086350a41432e19890caa19b09347434fbb85520cc47dd45838cc61dec3bc871b0eba160c34e82c2a1970aa4123831f0ef61de43a3875d0cc607a459e82c305120bb41cf4fad8b8e3eb20b1c6cd02c50efe1ff83be9c83048472045038256140a028c3f500a10be609182f88123086c04842cb827a0b2a7d3c1291f4d1f0e2a287c29e0b1a247824efd8d823bf2786c6c11e192dce3668b7296ef01245bb46eb8c061baa127c357049d42c61fc90b09ee702e47b950638d9a418a845c54d21153fbe7f789d0832f15340cb410f80ba043a392c2410e493ebe3438fae9e9b1a247a64e3f8a8e38fa5f4c4a717d139463308e50a1930aac7dd50c18c1a430207dc12901f51e2e022878aa11f08f484743db88020f6a7c2c1251f0940e610d90389f4b08847d24f7b882a3dea863c6e713f93e4e1ad8f929f0f09047c34f5984363d62828c1b520a120162fe8804815302e40544f57846e3d5a784c54f1e111ffe34787fe8bc7047c2f147df8d261f7a724c6c51c913fb62048feca18b104c8094ee18ce23b825c9c035172543063488e769947063c0c88ca2a14b0ac4852488f8cbe223a72dc1511cb542f685e90c106ba2902860d0bd218a290429b90c1141111b62a2846ca18b2904861c35d0da53f8e3458bcc849f19c40fc8e5f1fc6093c1258027056203fc17050c18bea3cae7068a3a86b30d6479550bfa0f2167285ec9150bee28ec52085f9141214dc73a44518b663efc2288df8a1770d543684eaf847a3aba0fdc23703f542e6376876305cd42de2c583caa16b01b4033826b1eae007404e4f1183f63c440fe40838cd2162a040c0d10162020404144f38abe13ca859c0d308f206d405950b1899a1412857c0d11c9d03ee15f80fa9ee7110c7b950ad80320f2a855c387039942a62f38270a14f1a3c27d45d1847e1742851c087214542961578026a14702142f950a181ba)) (q (ReplayFast.packedGroup 6 0x14ec47387ef0f8e1f143a787b31dea3d34515855d14b12ea61458f3e8a37181c28d4315930a0bd429784a7049e0dd432e86971fe60c5453983bd0bea201487f87c5058244b23e4c5730bfe08243e44a0583ca17d487f488f84c2093c447834b1429223e1278a0d094e1b0c50b82610cba28544a089970c12383486c867d05e61b4c1a286d1141e0d9c296896b0c7215c446982a71e5e1b7487890b921a61f1429d87b1040a28445f68f4d0b4628141f38a0a84c31b9c13048078b4a16cc56789d48d3316cc79a465b877a25f22edc53f0cb5146e2d990bf1bf10b162a68a4e84c3093c32e9163058a285c53489dd0d86129c28d835b130a0d7449385f90fae29cc336895105524164145877904c23c9c0f2915514f1146e53484a70d86093c50b865d1c1a29cc1de85f50da219bc4c282a9097641644a844bb8ae21dec3bc871b0ffa1a642c04315942e3fcc6cd8a73062a0ef41e78dba858b458c5d482c5049e45041ba86970c120d6c4b082f5061a05e44e18e7522ce27541de8da6858b2ea48b186c506ea197434b835b061a409416284a7097639d43678639179a14ec28d852f1b321fbc5de88068a37093c4b58a0f21aa0d7448644bb858a129c127835b204a1a5c1ba830d0d8a0cac32e852d06ba12ec210888f0552146c33a86930d22176c3bc87f71f7623aa2edc6970a1a197479387fd14aa13fc5db451b8d8a2f3429d851b0f8a1f2c74b85db1f763cbc47d488f8cba129c777895a89773bbc4cb42c586b64094362832b0cba269c4bc867d05560d748af891b0cda21743bc875d0faa223c16281e50b1616942d986a314c612ec77c4ba9a2c6093c32e8e0d22ca18e45d4914113a2270c4ea8d998bea0ef42108609179a14ec3f787c70e361e647e08ace975319bc31c90250d2e0dd418686c51c1a093c32e8609179a14ec8b39169094e1d6c196896b12fa256c3f785711ca91d6e25390250d2e0dd4186865d175236643ad87ef077a201e3e289a91e5e25f23add025049e19744b58997141e0a9c312867d0ec21d6c403857f22a60b128b4ca0d12f229841969120a2cf189c1e784110c353f062d28fc0a2cb1b448b1c24f0cba26bc50a8a6713b619f4155911ea2c33d8406d90149d033a044ed51498c6e3a5c8a48e4aa2bb150c5f651578c16125430f51558b66162a800c6c51bde45527ffcfff0a9a40027ffcfff11b9250e3018942a2a33ae4515424f849e1b8c8a8424fa2a2093c8ab86e713ba261429b8e750da629cc1ae90d5124d37f66fe8298a2b73c9c3bc51579f2645428a9c4c10d4545461278ed4a29b43c440d5083a10645342a785471441453653485451459452e0df807f0161250e3008942a24725e44c2854312d944664c183331249420e47488df0a86235276dc6bd14fd3b561ba90c714fd3a4e84b8abc9d030cbc4924e1b8d26154c3704de98aae206268fc53b1d75329e2b086e08f5f2584797898c8e5313fc48c424f8e521824127842b0d9214cc3d78de70da639d4861863d0696329a67ec02504a91ebe0ac89da8e531ca4127814f0a660c5c34b860922b214341ba87af09fe0c3481283691b41329e711808504aa05d4012845d1943117c3dac49d07951ebe52c8e7521862e6a394c24f0d2e18248ac850d1f26296427f86091f26053c473853308561b241ba9119129e28ac0518729065e24947568e39093e0dec1c08ca11ec2324a394cf93129e239c51580a30c0a09243948357124a3a4c3a58def1db51ca65ea8ed5194d093e39483750cba1a5c3d7824f22ce1b0c25387b5061a409456885370da639d4861832b0696275447f89cd131a25842b881e90cf61d82568c6970a1a276c52c88e709fe0d9c6d047b59f26454c4ed424f8e521ebc12787b50a6e39d436790c30c721fec5e681b715a12e6e4ba8a5321aa2462568c8bd11c2435445b47b58d8a1a5c28683750cba299c4c18a59094e0bd419684ff061a26bc5db8f2f0ef21fdc4a7424f8d8a1a5c39487af0a1a19747c9889b113a299c52c84a709fe19ec4a789af05e60aac3da824f14e215c486986ed217229dc40482050d221a8c40ac5a50fd91ed64d7894f06ea24941459131173645445db47af8fbe239c7c98537117a1b4c73a90c30696238445b90d5118d1d1631e86d08e532054394818d0c12459c3d787430a6e1b4c73a86cf21860d2c4ea863911fe258449c8745179a169440885668e87129c36186970a1a0dd432e898314b20bd427f867b0a820c344d78bb721061d0a3d7c6090cba3e4c8a68a59124a13fc33d8541135e253c122828b05e61d0c3da87af0e9e201c77a86a31d0228aa40ac7290c120dd432e8815094e2b4467e85370da639d4861832b2296458424a8abd22ae08fc30d4cfd8d8a260c52c894f05520cb47a4867b0a8209243bc912310152b4640a87290c120dd432e8f9314b213fc33d8541129e09248ae8495157a186c2d2823f22ae14b479087c50f961f5474b86a306f637a240aca671f26458a394d15b213e18245e3853b1ade06348b2916719fa1ca429b8e1b0da51ca6812869706ea0c3425386c3031a19745158983129e26bc0518d1f06662494737881515a20e0479787290331347e515894f0146063468f8925068e39bc40a8c9e99fb1b0c4ed89c7127214dc73a90c313aa33f447f516794ce1b8c4e851658c123e4c5338a2b229a) (ReplayFast.packedGroup 6 0x449c4c8867d0cba0d2c3718f6d219a383473f89e7120a27dc29684210bf215c41de87f90f9e1bbc3cd87d122ba111456789eb0916169473451218dca449c747c34b1d1d3db61538967127a05347c988cf209a279a66bc6c5048e335a56dc42b0a622b6a66bc41f19ad1b9612786e513ea3db44df4ef9894a13fc5f587fc8dcb093c37289ff226e14fc4f8854313d614ec89389bf094e264415586c50cfa197477c89f91faa3cd44f385a50b6627dc2b89101159d3be615586c51df21de489089670cde0d64368890506564322890c6c5055615cc33e82f1224242e289bd127049e26fc3729137132227fc155867d0cba1a5c8a4850d13e213fc6868967061a0bc46d05149894e1b148a089eb0abe2fc487887fd10361f1436c87ef0bf6279c7ea89f8a283129c30086d910363974800915d065614b43694e2b8cba38aa89bc24f119e19744c8867d137e1b944ff8eff13ea3db67b69126a20b436c70450f38d2a0f9c7e4905709f53db6686853512ce1b4c73a835d1eda27da77fc5470bb91b9612789bf220a093c37289f5213e3bfa782c23504291b96372824f13220aac2538ea113f244743d88511049e264433e85610ac627c487989ea8dcb093c4c8867d0cba233c2ee89f51dfe1b942a989eb127a028c71c8cb09dff1b1412786970a1a3c144f845dd85561b142538eff0a4617742ec912d8e9a0c82893c24f13f94486104893ca20b14ec2884f05849e264427f8e89119e156c6ea4e89855613fc252867d0cba3c145f58e889dff0aac77f50e792c23ca44c250bf8a5a39d2847c2a90e9941b64a588e1209b20142a386ef10423d3a812c6e313cd3f4e7068a609f8327d40ac89be8fd725ac49984c58bea10842b886c10cba180c12484c50fd61a6c3e88ace9f030cc47034f6d920a3d362fb84c68b0717d478f8acf03ca1694854861c898f0aa41988fbb03d2160a25dc5f5077a15c415486770d8219743f987cf09761c6c3d487f71e3e0b042634f3f86aa38345308d0d12f21b4c36890cb12360a6c59b839f0306423c3ba8dfb049641323f8c3bd0fe22b3a777c6c10ae617ec3f34e078552091c33b86c10ae2381a72ac3550cde19b44c28a730bee07a43718e7f142e14b487f4d459bfe1f4269fc355069e3834369898514e614b429a853714d2285c2fa90ff03ca07a4493829b166e060c13c4d158cde0d6c36a4d0d8cde0d6c3684ca58c021b625cdc3311735326e6da8d4b032632925e9d09509052ef62d9861c9777181420f87ea97372fac7034b49884a44da59bc35115a30a6c1d148ff82da37ca42ec5e704e91f6e2998fd28f6f0f0c1db475b8ae6449a3a4c53f11b90eb67c084f484c314cc873424f8e92098412789da84c31d6c1d6824f849e1d8413043ad875a409434b8375061a1b14286865d1306288c4d28a59094a13fc5db87fd0ef241644a7475b84c2093c3ad876186ba0f321d6c24f06b209840ac8ed5075a26bc179867d049e09841ba865d0d2e1d8428689db0d8a0aac52c84a509fe0e041bf86090f6e156c75d894f14ee1f5e2ff90ec8f6f239c08382e90ec61bb45db916116911d863ad8260875b3b5412783570cba1a5c1d6850d13b61b144d789a514b20aac25284ff17a645221d6c26106ea053c1d6458b8cda162a3adc7991da91d0e3498656875b0da470d424f875a098412787430eb60d2c29a835b0dce39d44ee8927142e26143eb8a728eb73b543a1c749075a0cac13083750cba1a5c3db830d204a0d7c29a875b0a1a1d0c47f8961139a263425284ff0cf62eec5db876103d239d44ea47438f6e09841ba83ad06be14d434b90250eb61434186814f02361d0c47d88b71232041c27f8d148e871a5c2868375075a0d7c812830d049e197473a8b9b094a13fc5db87432262256c3eb89a88eb70d7c29a875a8f6f0eb41ad8925075a0d6c32e87db13b61b143db8ebb135e296453b82ab10ba129477c87788f6f098429d855b135e2964473885d094a1edc7824a05859a195a447c1790a551f6e13087998aa62b8a3add06d0bca45621d6c3ad0e93056413043ad8dce0eb23a1c997141612948984447806a00cc17043ad849e0eb450b89dd1daa249c7068a730da21f5c3378984875b0eb413083cd8a6a1b4a1d6c2610cba1a5c74089db124a18248ac850d14b2129427f8bd3226226ba08ac133022909863738260862b34fc686818f19350986130865d111e0eb45348ed50a5e0d141e689270692383418a8a73140a383a1e6c34b0bf20d144c28e0d14e607a478f87db0e922cf44a843ad911e09841ba865d0d2e0eb43a183cd0d86129c210852f15a238343ad830d204a09343698e0f100a05b40f287c70f8a1c6c3cc875d088e25f44d48f6d1e5e0e0459b4ad18e860d2c130475b9c1a14bc361824f0cba18248b386d10c721b746cc853b12fa247c199875a879b1d0c1d6888f04c2093c1ba869712f20bd4304830d177a246c1a4904b1c5238343698ad1079a29841c083bd02da35125dec33306962b467069167224229823a1c3ad111e098418b824f06ea197434b863b0a72299c4c186c3094e0bd418689af177a3cbc3e287ef0a762b8c3a18ad0875b09841a283ac8f67079487f43ad911e0984366824f0c76299c30484210f660d0412683ad14e2441440247b3935e24944a785f908421b0c14582450f9229dc7508ebb06ce)))) (q (q (ReplayFast.packedGroup 6 0x1146278844521de186c2d2845089e3129c2528a4e88a30f3c26282f1055619dc22889cc898b1a5c286857117d613fc52944518d8a197487887fd10121de43518fbb0e510a0e34b850d0cee25d44bc89330ff214fc301881d0db1079e34b850d079e19dc26a865d0aca079c6ea84ff149e295450e422f8396181c2bb844509aa0d3c3638283086217cc12184b708a219b42d9851b1e6e08bc89d85a088a31a5c28683cf055619dc362865d22ce11443bd87790e361fe45058a53077a2b3c34d8dc888a30f3c26a8e4b06560f32141c1cb0c0e111426a834f079e1a5c22883a505360a84141866d0b66146c7df822f09890a0e2228697074a250c150829b055619dc32e828309e212945058a53123217d426344f185e21a5c28682ab0d8a19742788a531296247c27f8249173513c615586070d8a15c431b90b90b4a081430d84c58b42102c250428392ea25b4252828288a31a5c0e5850d079e0aac33b86070aee135436286c7085614c46f38e230da618fc121832b0a56392c29d87791d2e1fe44118ca51439072e1e782ab0cee181c22284d5069e1b1432e86970d2a072c2aa84511e6a0f9c2af85a50b66168c7ea8205098a0bc41738769101e1a8c27e84f109e6128c3cb9114898b24cc4bc896b098a25f2228c1cb0d2a19dc22284d51d420d3c1e7865d0d2e167c228851b0f5e0e92228c4d5100e19b42288e74900f197426a83cf088a0d3c75086770396167c40387af85361ebc33b84d5079e19744e68a551759201e26a83cf088a072c2aa86070d2a44d430e86210b7216ec24f887e8b3f0aac891896d228225e22aac1cb0d2a0f3c15586770c0e111426a8ea1069e1b1432e859f1e6a0f9c2d988068397181c34a9135088a13541a78697039626f456d855507ce0f8483c851b074a0a7c15088f71d560c4475f884b10f60bc41de8d9e91ef04440e8914a8c6f1b142b887cf0c6e1f4474b8acf1f762432141c6c5126623dc4be896b049217dc2b8841f0fcd072e34a83cf0c0e15dc22284d5069e1b1c34b81cb128612dc28d9167074a0a2414d829f212a080c141896d144a243c17890cb03d20e5c6bc428396a20a0c46988b70bf2131c47042839e12207c40d874f1bde3eec47580a305052eb65128f81121d2d4649988bd12fa25ac05183bd19590e96303861d0c4216e42dd83a5094121fe3d78677088a13541a783cf0cba273452a887f12da28940378f8103a2243c1a983a294ab0aac2a19140939b0f3c2228f3f09a9201e2d182051e7e3bfc45e88e105e215c425390b88b3f15ac8418bf10b3e1ebe2538f3e8b3f0aac36286370ffa3a5c40e86d90bae0c821d2c06301b60c441d244b78a6238121e7c44509aa0f3c1f2c35521b10f3e4ee84d5088a0f941e784b687cb27741f2898d088a13541a78961054e1b0433e86970a1a27347f787f9103a1b643018938879f111426a834f07ca27442cf88c7094e2584360865d0d2a24e430187af138e157c79a8fd50b7216cc4e183cf13aa12e41de8bde8f5f1b044c6867d0a861b6440e881b0f5e39742b88299217e27522cfc4a7131a258415386c10cfa19742a38efd12723d3c40e87af0bb2148a1f2c4d5088a0f9425bc9d7127226341a78961054e0bc433e90d31bda27521f2c98d088a13541a78961054e0bc4360867d0cba1a5c30383e50a1a273425284ff17d6368437690b91012081435185a50c3a167c1cb90d687cb1b041f2814f096d146e336851a8973263415382f10cfa197431290b90fa2081440387ec896f263446381cb1e12271a1f2c6950c0e263422284d5069e258415382f10cfa197440f881d0e361d943ea82e7040a168c3f683e50b4a16cc83d86a313aa15c456787af138612e425b85311b95072e255855121e507260e4804b039526f634a8555095613ec278859d0fb7044483e47b19c9226f42ca44d589aa276a3cdc24516a119c605790b308b913563cd86970d8a3b2c26a89af14fe19f4338850d14b21fe440e87b10a9a053c47347b189fe26bc33e86c51d121b646ea88e70c0215645154671935e19f426a8a7f088a19c44928b370382073c47f88e7145639c44a7467189aa29fc4d78ecb088a091c52a8a770d2a1ec43038a2b0c021f6c50a85f90ce20cac1a690c913061dec17884c719ae2eb45388397177919c650a8a7f145618041238e1b19ae15c45e18a710662146c33889828fb712ac3ed853b2209295626a8a7f135e3b2c52a817909aa29fc2fd89af0cfa111473488ff07420e8c176828921da253a734cecb135e135453f8a550a6628542fd8573048e28ac66b8e1b8ef60c8252ac2471be6053c51588e721b63c224d2c4190941135676586c50cba3a8470d8a55135e29644d284a50dda13523fcc65d1df11ec62558551029e43ca3cdc9db135e19f43fc8b5b088a197453384a70f6229fc77f88e7039e2cdc4928f6d1cd23f042b98bef14ee1e6c29c4fc1848e129c8964f6d91ce073c59b8925048e29fc533867d0c7639a43cd832122b629da2e9c5d30db139a64a7860321be1b623d8c4a71d4229dc88e84d58f623a8453b867d0d2e427c2888a590a1a14ec27f8e8909aa239c1eb85631455295634b850d0ae62fac27f8a548ff326bc15589da8f3729fc29d8edb0a7e3f5452c46e59d9a024a222c24f0dca111428c83171f811116127912113fe27d425386c30dca) (q (ReplayFast.packedGroup 6 0xaa414143e386c20f921e7c3cd049e0c4425b8990879b26bc188c3cd09720d2c188824f03960f341f18367119e12e470689f7079e27d426389eb1ade1352263c24f06220f3c4fa84b91c1a27dc0e583cd07c60d9c467865d0a8a131c4f38e51221e1a6c74844d593e213fc2a08e512049131e1e686e309710f8e25c83cd06960c4412784b9079a27fc1a28967079e27d425386c10cba383436989f70a5a15c431287d10f520f8c81244c585e23d0225dc24d05450f3e0ac83cd879a0cac25c8311049e26fc155865d06ba0d6c482896705e23eec3bc877d0eba1bbc16181e913ee39d429685350a6e27d488189e6879b0c4412784b91c1a27dc2b883cf137e0aac362867d0cba35544f383cd13ea129c3fe87cf0f8a1f443f78e2b0a763aec4fc43cd879a12e6127831113f90f3e188836b03950eb62bb83ce8623072c188836309760eb40ac8a69094e1b0c4a8833d062e19f432e86d10da638341a786390a6e29cc8738a170ae20bc415386250bea0ef425c90b90fa2160453c8205102912ee25d83ad06220cf40e583610cfa1b44369834f0cda14b429b851b098a41b450744c5894e1b0433e865d0ae23cbc312881d0fa21ea41f1894111a6151c7a744bb875a0c4419e81cb06c219f432e84b70da21b4c7e988911292237c31c863d0c7e14b429b8a0d0bea0ef425c8a630c0e131452786cd064e05540a884bb0be5131627f854d0f5912ee73b802508723cd487985a50a762b3c40b8f4e897343443e98e2a88a3182c74943ad83960c441b183ad14fd0f8e32e87f0875b072c188889d075a14641b0867d129e239c59a904d1e9e285440d8e5d11361b34193815502a2444472b9150875b0c440ac8a66862319f432e83e306aa12e41888451062212e415583e306aa3554706867d0396197436886d3069e18e431f852d06e6073c1d6911f141d0eb625382ab0d8a19f432e86970ae243c43e787fd0ec6206c3e887a90ef212ec1788fbb05d204143f88a1712822434301829b0db20e9c29d853f075a282a25dc7eb13090c4625c82ab07c619f418886c506aa355432e84b71fa628344a4834f0ae217d41248979098e246c14d84d50b0613c43e88d6f17762882188c4b905560f8c1aa8d550cfa072c34b84b70da21b4c7e98a0d14d20d3c31c863f0a5a0dcc4a485f512f2073c30182f1098e12ec86f90d3123613c436c8a63053614ec303861d074e16ec1d68111062112e61f183551aaa270c26289d10d86129c70689d50ae21974368834f0c72258425c862513ae1f4471544c5896e0f8e1f189db098a0aac25386c30cfa19744a78aa30bba1de429d8f271d7629da262c2ab0cfa1974262911f14291316155867d0396197434b8a7f1dfe239c4a78603098a167c2868a5909fe14fc2aa914d0db1167e3058427092a2af42af861b05122b1476485a5013e0a1453b44c594fe129c28c8edb14561b642128bd687c719f40e5865d0d2e276c36284c506ca299c4a788e70f320f8a2aac5710aaa29c21f1c50d14b2129427f810707c513162628a668aab15cc53b8607177a16cc1c88c150d3a2eda26ac5712202160a262c14f06e6072a228c6d10c722f3429d85dc888b15042ee43e38556046c7248b250e99072e22281cb07c626bc79489b10cee12dc4d38f2913621b8c4cb814d07cb24d482688c287c7072c1f1909f029a072c22283e31e5213521f1c1cb088a0f8c19f90cd07ca249c22281cb07c60cfc0ac8a691caa1b421f2c44503960f8c33e865d07ca114419f8e7f0a5a1b8c70690cd094e053428d82a7098a234c45b88e10a6317e40f490fe8a3725ac499904d117913162a3851a88a30f940e5844507c60cfc7f290cd1cfe3834371853514c208044bc8a0d123607a41de8e870bce459c6c143e583960d141f1ca7f098a14641f18983054e072c222833d1fca226c0aa814d02a22cd426a83e508a10f8e0e58445067a3f944a786031136227428c867d0d9a2e840a6825302a2239c59a84d5004e3824826881b142a39748888a2b157a12541f182a11cc1146e77e851c89e70f8c1db44d591ce1a5c286811b1dee2962228c67d1306253c4a98a7705e2082422886d8898b299c0ac81ca87cb181c1f2445192ae0b9a1f2c6951ced0f3e2558f1283cf41e46e541cb888a13541f281cb09aa34fc22241cb8d2e111426a8451069e0f3c32e84c50396256c47d89a7094e3e046f689a88397111426a8ded079e131433b8697088a135422881cb03ce0aac1a7897f12f225f488e87dd21a224ca262c44509aa12de29a8e0488a30d3c1a9829b07460e7c0a08311074b08e4854900e83cf0bc415581e714da247c4a58fbb045f08243bc876505cd079e17882ab1e9a248486988ea8397111426a8ea11a7e111426a834f079e1b1432e86770396256c15481e7134e129c11783550a6e38344cb89a9050715c47c087cf11f61f4414d858283cf0f3c22284d5039619740f389a3094a14d4117c34f12b61b4c73a832b06a626a470388fa83cf0d3c4ad86970d2a12dc0f3851b11f63d344d441e78956181c1a78353053643bc1d183a5093241fc2a88fc88397111426a8ded039608bc278844509aa3a840f383cf055619dc303834f0d8a197426289cd0ffa1de41418fbb08a2126424d849509e60d4c79b829b22360e8c1cf86390282403c89a806e89e7247c48c85db1219) (ReplayFast.packedGroup 6 0xa6453e82630a8628a429889d90b06295c53d86c5094e1764140835d06b6248c4c08fbb055219943bc87fd0ae215cc537869914e90a06131829914fa150c514854711ca160c52b8a7b050229d41f3863f0da10a064a6829914fa17ec2b9853113b227ec2ec89ad0556129c3628249041218c437691070e9a1d2c1bb82808c6329ec3308e0d14dd176614c8a7d0d0626b2131ca3f14f6282c37787ef14263e4c29b89810da639d41318a6e8b070a6453e8a7b14161bbc29f85830c6a248a2c1c53113b20a6453e8a7b0d021b146538d0d0b0626021a9c5450a3d0a6653d8631124632b429889d90d8a282c377835913020aa414c85d9084a28a41a98a3f129a27ec25390590ef21ff433a88190a7618d631a90c2853318c44918a0b0dde1f4c514829914ae1f7c68f429994f6282c37782990fb714b486147d38a622764318892314f60d644c082a9195a1b146b78a5709520d4c4fd87d311ca158c2aa89ad1d7619d41778a75220e25323e9ca570952282c3778acf0a450d4e6b78a57095229ec79b83530c7214b43ed4631995a29ec29889d9048e1f4c4fd834f13020aa41988bed0c62341c5148cf50ef20c7a683c7d313f6282c3778d0714ae1e5c68fc8e5222228fa683ca7b14161bbc14c852d1c0933d629889d90d8a35bc52b84a90ffa1a244d64bed94f61084405c7af14251f4e29889d9195a1f4c2ec8425145235bc67a47d3995a1f4a318ca7b14161bbc2b885730c6229bc53a8e751d7614b48a147d38a62276419782470fa614c44ec85730c6229d468f880a8fa7282c3778d0711ca2fb43e985229a0f14c44ec87df19eb295c4d684a9226132b653d8ca79a1a26043328a3e994b025422f4c9f8c62148a60ac5770aea172a5f8ce790399282e3be8531141520de3b48209106e0a025a4c23b03f914c65a48531069629ea119c2db04663d7a298c53114f51ece64f818f1a2114c63d989231c1a1b8c1a286d314de284c51f89810a5a14c23e4c24505161f222cbc5fd0b2d1ece3d98a6f14f60d2470647d3894e28fa3d9c3470fa6284c2fa8a7b02b21b4c5328a3f0a5a1ecc7074bed8a762b8c56747d39aaa29ea3bfc079004d18d62968f21147d18b6365912886a70d4c36945858c6a18b43bf8aa2858f153c36c4263865619941a5835d13b2248c7dd82a9048e17dc0f4877b0ef21df438d87470eba1bbc1318585058e28a42618bec8b073eec15485828f9719ac01a803305bd1cb667384c31b7116ae21387d2842b38c410a45818d8a1cb21ddc3bb0b5616020cdc19b0a451cb62a2842515b61dec3e385230c6a2a8a0cdc7cb0e5a066a3cec0a3226615143ce4beb881e0faa50ec42b14392f0e0ee8254977b11640c4845a9777112c30d4bb78c36428430e4bad8396290a501c205140519be4e48519133919ae33581cb0cdd2e6e1028e528cdf19bc52043e78abe0f9a5a8c17708b12d260ac8a64964b13046714adb84922d22567c54114ad29b6751911094ab0d8c3fd44458d121112527c483212a2af2512d0a90c41247648e8d7c943b14cc22c47e98d82180420f87e90ef6207c76c831e8e9b1b04155874d1c95282e4ec894d1c9226b23edc61110321b7c4a6853b06c6276475289ac8cd719bc3358a7a8aab158c40c43e79e6a15543ed83e68f3b1f1c3ce8f1894070a2472949f986ca1fea4e2c9e11ca227124eac66913a927c62de862293ab18243458588939b1fbc7de8814937f14cc6f949bd881a0fb24d5c4310aae14aa4d1c351053639b2174c2f305d116262de90671682162430d8e9b0d6925f620c90708ab7156c7f149578cce341a4a9c5631461252e1b28a949293199c85d49418ac22f1a48cc2311ee9029603980a4921f3b5453d490d8cce1b3a47dc427092a116247bc209140518de89e8f3c853312a429e829884c717dc2138495222e182c31b808904c523ae21087e8874b0a5c1d248918cc23c7a43fc6cb1c45043e02a810e90f714cc76e48158cc23d2a408c693194d203e2fb8f32890f0bb424345b58cd216d2404d14b01a206fa117c2ab045e1da2403c14506251fe61d3829b16dd1fc61b2855b0a211fae20b84a08fcf1a448a247dd884a091c3f347d3892a11fa3d7c3551aa91eb6198892c8dc30da437047a980ce3b7a3a8ce9d0ea11e5e3498365194d1da615583188e5303847bc43e78d2a0f9a161c32d058517766f78e5d0bb91c8e30584828c6f187c22c85a51f8d18963058f168bbb3cb429145db8ae217d42e9c6c50c0609243f445558abe3f2228cc5190aa9168671286d88a3713c42a18dfc8a331b9c28c851b1c1a35541888a0914761b4c25b85710a5a28e421090bd219e25122cfc7230215167674b88230efa1bbc254853f0db2175429145839d2e208c3bc84a90a7e174c3fe451b8a3615561888a408a370d543738519862227b21f3c3e709f513fe305881089e318042a186d889ab33d46eb44c78bca187225cce43074d0f9607490f487c715cc7c8859487c316e434a860707c216721e7c37307410f3604a842d08b90a0e0998116849f028c2a78cb08397093c188899103960d541e641cb849e0c444c8865d079a0f3c4d38e0d135215c46aa89970a5e17d40e589b11e52263449a82491a9217fc4d586911b31072e18883cd1aaa265c70689a9079e269c25386c3049e26440e5865d0cee0d3c4ad83e3131a))) (q (q (ReplayFast.packedGroup 6 0x45a575c6530aea15ec31e80c9018a2d0c5558f571c312a360228a64834f013410d821d04422d7c5c88bff04d2069a4d8c18d13622a2456e818f168526c60c68a891686031c37b90b317ea41444d84a898726075a542c4c90aee15e426784d317ee26f45f9469987221a6456e8a6f81a2416a34cc18d031e3dac5a141a781ea08f43dc87311792194c3ac8b4302820e7406c830b1c3a439487d869914de1a5c3588bf317ee42c45fd85050992134458f81a7023129be2bd8575047207f42f0840517fe186480a8bf50d3226c2202c407080a0fec06e863317e526d642f89b4937708fc06c863d182a39c47d649b187ee2fca4c4c0bb01822b7455581b900ee02dc056495587e6101c1fd84e589ca2fca495c6530c7a09a416e903291ef16445ff48c18bd22fb47b248b19c0a095c04648af96ee2fca456c25f1eb1052e0a58e568b53241c2d48292915702ec0638acc90ef17846dc8beb0c3921d653786e713ed21ce11a8a2890bf169c13148478bc2188406d8fac8427084c4d84839806615ec2bc807f01d2009a406cdff10191f864918a4c838b21cc39781c48f5b27943d6898a8427084c4a84679962a2cb42c88b20842715dc2bd82170cf2084c1b58b790412392a109c6790aee15ec10b821310ee21d447b8e5106e22de2109c6790aee15ec10b8213108e2dc45bc8371064606845ba8379166119e62bb857b042e084c33c87e110be0cf45ba83a716da2bac0b4883904ba2a7a42fc679108f08242bb88ab108e42623f0c6790aee1f844238209115642623f0c5770af6085c1098b7116f21f841b0838d072a42bc564885f116222bc84c485f96622dd41098b710c8a194c31e86b720ae0a6c58a8e05031e0b6c4608b548cf319e44ee47e18d2e1a7434f8b871c562e0a33cc679055615dc42f832b06321dec3f0859514f1217e109831710be18f436882130cf215dc2bd82170ca615d414d8e0505b622b41048d0716a922b62ba8577150a24ac407898890bf0e9c1cf81cf06e519e62bb857b042e084c32285e10c7a169435a861d0cf22dc45bc869d071a1b4454646798c8a18f410985a50d6a15dc4aa83111159084e10985e10cf218723ebc6870fad19e633c81451376217c31e86d10426178430d889b082e22cc75549bb90be084c6f64955951226ec10489548cf318f432282130d66217c17685e10bd6194c2bb8ded0c3a0a241c8829b0cf13a46035806d06253a26035806d06153a1e329863d06b63a1c68a4c019d123002741ce8316893a26607859117013a1e0bf82e09d072cc42c88b52880f10042038bf69cff15dc2bd8fe896c30fac5f94a4b97e615fc5b04a4795562ac42608a96915b15d42bb8a4b148d217e10985e10c3a08f473f8d0d115a22cc42f48ad8426191431e86b3121d217e10985e10c3a191430d8f9f01ba226c757484790be22b410488469cff191431e8acb061939e680b8af49ce31b440c286ce9cd3347c5a94e5586fe0e045994e5182b6057472b4ca789822bfa4cacca7173923de47b89949c930e245a1438b826e00447224213871615dc2bd8241042639221c5d0e10c7a0e2c3688a7e9c9715dc53c4e4994f2254480489b08cf30ca4131892714f227744a889b10cf20aac12385ff21d5351631e90ba901f203c6a28fba9c6318f436781790da138ae20d8e1a9c4b178430e8621180e388e1208a289c3708fc60a4e078bc2186a702c5750af62eb26fecaab08822fd26f6c5e1072e1872683cd07131520ee5538bc9087e2f3a41cc83b107242626f3c2f52041378620d8c14842308c41084dd580be016c1514dbb973e2d9c12d8ab29b7315dc2bd829f042536862f0862086a710941a94d998c8a18f435b4d8196e216445d94d498aea15ec01a82371d6607f2272c5770af213941f64acf81b22b3a69fcb550afe2df2526c5e10c39292e52585a71499347e80f8b2e9a0f2a1c0f4892c99eb00b41128642994b17a465248c185762302656c57b0af23fc2653cafb09822e425f6c18308b12fae11a8210870715dc2bc8bea86ef0e0c59d8b3906ee2cca134c5750af609a45d6c23703f92b3e0d281d694fb118c0594a7b8c7a1ae453ad01b04c52996077904694af0af415f8d8093ff2eb4131490f921e27fa51fd0c704c528a620c8c149427179c30e44478cd6111c78d4a0b8182049c0e249fb839627b24ecc0d9194526b620b8eb09303072c131494d8cfe146a491c5c70b9201ba472cde31976119c6f0489180aa01647f18516906f182c0248043084e3a0a405c60d0d2244d23e9c60b08e2186a379c5b722711a6601a9064875b012425586cb0cae0eb42bc8e5700c20faa33ad0dd1e9d18d60738f008c67012484243ab884e114c1d584828c6336ec67484c11b89177640d8def1f75176682c86f31679175e2ff88368b3b14fc254859d0bba0c8440d85d70db1162e2d9858a8b2f102c1f642eb820e0baa298c6850b2d10de33586cb0bd210dc319426384c6299429889d914f614d48618e75124629bc2fb85d9142618c47dd81e90ef61c6c4488a3e8c63098c5328a7b0a6a26041ad908c8bb329ec1318a650a6a430c4918e7514de17dc29889d91aaa3e4c2158ca713023eec0f4877b02ea1c6c7dc45838cfe1b621f3c6470a4e1b7214cc5350d9d08be343822e84c7098c53d8a3f14161bbc402880a8503129c7544263947e) (ReplayFast.packedGroup 6 0x1c240c08bff048228a444d83091cfe41145be80cf043a190a050c3750dd102366a2800d80fe2e440548b43018e049c02d848b001a3b3401585eb0aea0e241c5852d02ee05e41158aab04ea02844838093011a3e2433184230bea1f621c5c63d0d9e27f2115cb910456031c08c85eb0aea15dc0bb817915562f2413a80a106fa16a4484426d88c60f620c0c07f172208ac0548b43018e049c08c802b0e3e1be44aa80ce815301fc5c8805b001a3b342f486510c7a05ac0b4816d17922aac22f8bf90daa0974061808d00e62b74859852b0c7501fe006864d0aea15ec03f8aab006201e47ab817516be2f2416081691686049c07b80df01c2395c0228b1e80ff0f4c0068ecd00fe2b74039808d04ae016c06e823d1c0a2d7c12f826d179101fe1e980a9001a1934021818100fe2d7c1c58b43024e3e2407b825704be037c5e48e57072e37521e9c0c101722d0c56e838b82820e740cf8e9e81530ae47fe8b5f05822f2405480c1052305ac5a140a980b603740068ecd0522023403980a915b90a4615c8ffd16be016c30c8bff044e046401581e9052204740a28bf7080e1a6c7ae429185723ff45af82c117920e5c02d823d0c3207a45ff8227023200ac2ba8e850d2e05ac5a181271eba2254202426d872e0a8a0d3cb910c322ffa08cc03f1cfe2df2069c4630921016e02d8da0814315d42bd825704b63dbc5af405b801a1ce473f8b7d014a3b340508add01a62aac039805b1686023412b8e0502322d7a02dc0a115ba034c5558073001a1ce473f8b7d014a00fc02d8ecd0056049c4588b5f04361be439981c717c2063434c8e47163d034e11e80d501a60e5c13682a281a715ec2ba8f5716be39fc5be800d0e722f2481c825700f217a45a88e4c8143003439c8e7f16fa0294326804303022d7c0508b43024e034c01880771cae037c0d38bc9058203da0d3c5e904da062422c8f6481a739fc5be800d0e7202940c08b5f01422d0c7668aab01a62f241cb81a704ae3c94105cdfd037305e45fc41a781a2328a0c0c043047a00342ba857b006a3ff40fe8f570572095c5558f89023e299458f40a1801a1ce473f8b7d16be0284555811982d62f24069c25f207102860c088c101422f22052cbf50aea15ec06580bf018a03245c88add15562d0c0c08f5711822f245af80a184ae40e202dc3f30231003673f871d01ea00ac5be803f00b62c7c08f81a7019e1bdc0068bf5018a06e4555400d801a2df402d8b1f023e069c015803f0e3a033c37b80b701c202840698aab0186030405c8b9116862b7411e8141073a2764021904b1eb5028605b871d0f22105c205841917ee2fcc5ff8f8509a216440c680a107be29f456e400d96fa016c58f811f034e00ac01f871d019e1bdc05b80f5014a2aac0dc800d17e906e632985750af6032c0648b91168608f47ab818102820e7470e400d814a2aac38e805b019e2c7c5be873f0f22034c20b840b08322fdc5f98bff09a23e942c8800d07b9034e5be805b163e047c0d3802b007e1c7406786f701c21914329864b0aee18f40698bf7203a2ddc5f98f8517c21a645c880c7034b05a45a140d396fa016c58f811f034e00ac01f871d019e1bdc3f286450ca6192c2bb863d028a034c5ff81a509922ddc5f985910a2a1a5c2d741a5828a178c0c68be10d320a445c840cf963e15dc2bc83f30232033c0698bff07f62fcc1f583ed08e611d42648bfb15ba06542f140d384821ac451440cf87e61914329864b0aee18f40698bf6814b2df402d8b1f023e069c01f802b0c8a194c32585770c7a0294067806b028a05045fb8b4301821bdc08c80d387f2407445740a58e16019c05b86f70232034c06d8add1686063c05241198aea15dc5ba8bf4819f2df402d8b1f023e069c070803f0056033c5c88be102322b7406186f707e61c7432286530c9615dc31e81a5021613245428b7717f62fcc0de83f707aa0f4c5fa847911ad0696061875513622fec0c88b4302d62f2412e837f05190466061870b014a06545f089b117f5033e02d8b1f0e1602a456e80b9014a1a645f040a9a0b62f8202dc70b026e2f84067805b172202a40d28aab02322b740dc80ad0036044a0d2c70b17c2033c02d8b91034a0fcc03080a9047a04dc1c8830b21f601145be803f0e7e00ac2ba857b1eae2d7c0ec821b0416248c5ff859117e610342058bf717ea04ac57586f682331c2c5f080cf00b62e440d283f3026e0e4487d8b7d007e00ac05c80a5031a04642848bf702562de20d2c0a9047a04dc022838b00de06340d281b900622d0c56e8aab13120292054c5770af2019c06880dd01aa2b745fa8aab0152118c2338b608523031c5448b4280b72f8402d80b70186031c05e8aab16862b7403b81a50159016e5be821d17c204dc01f802b00b60a4437b812716860694544429187e625545ff8241035e0e2a02dcb7d043a033c3aa805b00ca019c1448da105221e2c72440cf97c204dc5be803f005615d42bb8b151722087413e8add0372044c00d80ad00ce02dc06780d316862fd409386f716eb100c8168bf70d620b5a58acbe107222dd458a86450bc21b725bac1af06e12c5611e813716fa00fc3f2802b06160c4c58a8bf515d62dd45fb812b08062de60d386f696eb1a5c80886b117e62ffc8168591044216ba58ac137047a0c4c32286191f3e03745ae801109c6)) (q (ReplayFast.packedGroup 6 0x70e390878707b1031e063822b038605dc5cf41c3818e22ac1158043000a070c2618ff715f5070e063822b115603245cc80b705ee0e2c0e182f8871706340c880af08f22e8a17cc2f7008600c403b8e5701be0be45d1847901610be60e4872f0e1228dc26484d300fe2e520e1c8ab0456070c46c8043006201dc0a48e5685ef002458b42e395e242cc60f429187ee39ea147c3fb1cf50a362ba857b174e3d5c412426f9cfe082a115c0c701822a82105c041007e2dfa072c0e5180907b60968bb883d7032482141b9947a169c51d41a7839625c20d2cc17171a30220d1c2411c75067634e8262830f191432880431d56075c0d481a309f500160029013082215e42ba907b1c0d06066078467181105f608f872882972d5c426411985ca3e9a08ac0fb03ad0436556846b156903fe0d586de81f705240a540f5826a03bc0ce811281cb30442688b2881a71a7c13140a98bc2386c31040a5983230142698b2881132cac04484cd099e2c82044cc0309a62c9a004c04501de038a002c005160605cc0028b030012039c09980f5011202340198bf9195a05f2004c0f50112023432285e90ca218f427b800901ca2fe408686d50c761164716901c811b19143288045009213da044c0f5011215dc80884e317e62c7c046804716fa02945a180a901f62ffc2c880d3105503ee046804716fa015c02c80f50112138c58f85750aee172c3588bb105ca2152052c00502ce2c0a046c0f50112138c58f80e500122fe40028b03027e13240be80df014a2d0c054808d0242167a046c005160603d404484e3163e00245fc80e5014a2d0c09f817d01fe04548088bf30bd215dc3b880fb14ee18ec08c845908be2ec420b81870a2e2f2434b808c814b17a431e80a482fb00cc72b8103194a345431d411581ea02242718b1f01ca00245fc901117e60014581813f006617a42ba85770af615e431e810d17921b5453b863b08b2329422f8417004e05ec06b809b0a2e037c07f8b4300de080434b8115023339fc7c388f716f90456054821916be2ec415d82f8821b00140b88b0281f700247fa40f5800a2c0c07a813f01f503d60028b0301a6045458f803317ee03d4656804902ce2fcc5a184d10152237207dc005160600cc07d8cad00b2143a07dc00917f217a431e850f082e1164367863a81eb0014581800917f217a431e80f5168602960bd817d08be029207ac0051606034c08a8b1f00122fdc5fc80890aee02a446c88df11ba14bc26888d310022fca072c005160600cc65640d3811206dc5f0408d824215dc1728379011a2df417e8e1705762d7a067c417206102a60028b03031e028456e4089800a2c0c044816f155502260028b030bd21944004852b17f218f4044845f02e2029636a863a8143010c41c407f8aee15e42cb400d8a02072c2824009800a05cc5814005800a00345d880f5045208945c8892b16bd001603f8bf5001a2ec40948005163e03840508aab015203dc38a80090e760292054c00d176215d42bd82b9057e0af45af8bc904de0802050c005163e038401e807f17ea00345d8812901ea00ac2ba857b018a002407b82b9057e2d7c495901904022e448168257070a0a4a004c0e1007a2fd40068bb1025200ac2bb85790e1e1c543848e7b07e640b41fb8bf307da132408682e517d62df2002c07f17ea00345d881290056011405080a90e2a033c0028add00761bdc766873901a62d7c15f80f701be00240f580e31556023c12f8dfd03722f22071c57b0af200c43bf40d380fe2fd4067802b014200345d88129000a2b7401d86f71d9a02a438a804501ea194c2bd85790c7a00d406982b905ba03dc06f802700f22aac105808e81a7003407a892b172200ec5d88129005615d42bd82e304022df412b828e800b01140028b5f006a2992002c0a90e2a034c5c8807f17ea033c0508045001a2ec4094802b057e03dc002800914ca1bdc01887391556096c0f540d3835a42ba067c0b7017e03140648add15562d0c03b8faa815301fc5fa873b0152029606580a5172208445be40a980fe2fd4050800d176204a401586450c7a39ec0208bf3015210342078bf717fe1ae43508262815300ac03f8bf5014200345d881291cf601045f987930aee15e406983ea81430fcc20183f709ca2fda03fc00d176201fc5a180a1057a05ac5e440a180fe2d0c00680f50bd2194c2bd85790c7a028455580cf16be0b7c0548bc92082097c418882f02da3fc45fc845f11ea23cc29788f0819f01fc5a180a1001a03d42f585750af624ac067820102d609d2067c00d0ca603d431e82dd015301fc14840a1834a01fe0068bb1025203d403f80c7018202ec5c88aab15ba24ac0188175008642cc5328b5717f62c7c54281910e5101fe0068bb1070e01fa046c22d0452069a03fc00d176204a40e6800d176204a407a802b151e15bc2ba85770e621ccc39a864d0eda1d5c02d8b5f12562e44114807f057203dc17e80050d2e1a7437c8bff07e638da03fc00d176203d44958b91045204a401585750aee15ec2bc901904020b8c0ff8bff04ae2df40368f95051a2fcc13e83eb08ea2b7202dc7330eda1cc439c864d025200ac11282bf01f603dc17e82f7000a002407280e30cfa197437c81eb03da1f3c2fb87d107750036015805b023201fc5c880a91686049c063800d06ea0234050872f0e66) (ReplayFast.packedGroup 6 0x17842f4847f03523a7c1ce8115083626ea08ac04d018603145cc8211180202c2007c033009a03140618b9901722b94108804300ee2d1c0a180b7001e018420d840d180202c41ce81148163013406280c3173208445c08b23000a0ee42f4845b0aea15dc5da82e5136626641de899e801f08445c0804302862c8c00285750aee15e41f5800f1d5e01bc5da8237047e0b945b18c0f180215fc4d94033809a030c05c80b7082e04640a18033159a010c0a4907f0fc2003e00780b0829300cc02680c301722b3405281190286105c322865108f213ec28740338232050c20b804d017202dc00285750c3200cc02480a5157e2bc40a48ad304222b2417281870c6608dc563857f1351061e0028575006a070c42b4149828602dc0028575047a3abc01a8ac70afe3afa019c1d90066084430c8417029207aa019c1d90c32084433c8033030e07ae5788ae10b222b22019c2110ca615d401a80330f9607ac17c8d81109e215c81782ef073621ba0f5c6530f9600cc01a8b87201a2f04172884883b3186420b86530aea15dc10881d903d6061c01a803311461f2c42c8851201a00141dc857f1a7e402c1728b12830f18640a184170c8a18f435a81871f2d07ae00285750aee2afc5788ac915a60b9442d89b310b215fc7608237158d076630c8417028615dc0a48af1113200142ba85771d5e352445181c38afe2b1a0a4c143073a08f40218eaf1a920c2c743889a8233105c02680c3017201dc05b8005077215d42bb8ac31666010c052861904222cc474181191d5e00d473488a282332d4c58886450aee18f459c86b505ca1a744db410d888612f450340a188164072026c0771536059c0268aad0aee15e40508ab5021a01fc08c83f0821b01340868aac823311f455780bf1525043603b8a9b000a0ee432285e90ca618f40b6816b08be2acc36a863b02a6055c6f983ac81432a5c0268aad153201dc54d804b009e001432286510aee15e429d80a1099213d420683eb103223fc109810d098605b4559410d952e03847c1870f0e12042c2a38a3881432a5c070800507721914329864b0aee15e431e902916ee2ae42068a471562133c0ec404d953200141d480a1152e038402684d3021a0464549819508d6070a08cc0771fba2a6a086c4d30a7600141d483d100ee2a6c0c681c3021a067c549404d81422a6403b8a9b156a052454981a903d62abc0658aa104222a7c0268a97153200141dc86530c7a05040a1892b154a291c54e82df057e2562026ca9701c201dc54d804d016e075c1ba839d073624ac5528b57023107ae55a80771536052454981a9016e41ba0ecca350a0505260508a97000a0ea454c80771536013c05b83b90bd202fc05e8aaf1542186455c814903d6076422f8ab3041a15fc54e892b1c0a0e7482581d7029e18ea106c00509860f043c287191f0507ae30c8ab9152e1914329863d00d605040a1901d12562a9416f86b9156225dc54e41d980ee05b454d4149817e2abc03b8a9b0992134455881338286031e20b850e814301dc0b38a9a80ef013c06080bb018e01dc8158a930c32084455c8a9f014a2ab42c88133153200140528aad075202848598a97156a064426986fd0bc504ce0608077018e40ac30c8ab901762a4c1088a9f014a2ab42c88a8d000a15d42bb8035114615fc54e4077819201dc0f580b720b62f9a03bc57b018e15dc7fc80bb00ee04cc573814915c20014063861915e215ec2ba8f57158e15fc32285770c7a2b242c881d90d662a020ecc6190d362bc2099c0bb00ee05245708005018e1864578857b0aea3d5c563857f006202dc2bb841702662afc1088ac90b2222947578ad305ca26ca099c4170266001405d807702922b841d480c70c322bc42bd85751eae2b1c2bf8031009e02dc3228577008a04e4757806f15a608c45648591145e07647f38bcd0f2a2bb4109854907b907660ec804f009a1d0439e87cd041a415417885ac826702ec03b8149018e15ec2ba8f57158e00c42f085e909120b8c7f3803100ee15ec06385751eae02ec563814905c601142318ae1000a1864578857f009e02dc329863d15ce12641c58ac9046239fc0378ad30266121c55d438b800a0ea42bf83db0f221ce43c4905507820ae42608ba515750b8e23180bb15c20014063861915e215fc32286510aea2afc171841715ce13dc2688a5285c702ec55f8005018e1864578857f0aea15dc1718ae7203a134452e859104222b22171c0bb157e00142bf80c7009a02dc2ba857704222b241ed85910f2a22943a08eaf1efa2b4a0e1c04b009e070a0a4c0b70176031c03b80050c322bc42bd85751eae2b1c2bf807f081608ac239804900122bb401886450ca215d455f84f503223abc569821115920b94462814901c501de03b80a588ea08aa03bc0c702ea18f40bb86d5000a010c7fb86512166002401880771cae037c10886190af615d47ab80bb009619142bb84fb0716118c17180a507762bcc5858af715f22c142bf859109a62972052cb291832064405243bb809600142ba84c301f21c3c3c78a45000a0ee452583db1a7d0b8e5968b6b05c62c3c5ed8c090322134c16087288717031c021803100ee395c0a48bd085f300141dc8a4b0b2234fa17bc68305561672115c5770af242420e1c1c302150296082804b009e0014231847908ea0294602810b0752))))) (q (q (q (ReplayFast.packedGroup 6 0xeee1dd83c108a11db66be8d97057e338a3abc2af03f91d5610485ff04920aac5c583208e9b0194107443785520cb418f4435886a10da031c06306151bb615386c30952041c37687631e850cfe126833f0da60a6c0bb8dfa8e7f2e4c39f8e168e8708ec12082de8e830d346fb40ab855202aa39fc5b31bf114fe29f8a66882b0d2c7f943af882a0ebc1e5473d847a08e413c473b85b60abc107472b81c240f2394c12507f213440064721a0ea10fc7d1471f8a8e147238ec5750cd2195a38cc13f20ed1c5611b82da8e23199c2db897b1fa244d45fe86b3082e05140ec45838bf6160a363c6c70c0e17ca387c07b01390d0611f82310fd907e61a0824d055a36a40fc816f04ed1c2e2138fdf01a2204c24147018d8623aa37ec36315291be60ea81d30d711bde2de861a8de70bb435d46eba0720b0439d871507e100de01b87e081f700dc07d46e9806e26b236bc03721311b3e01b8cac8d7300dc4914437806e10da319c0370c651a8601b89d48b1300dc2c4469b806e1fe234cc0371ced19e601b909a8ce700dc8744163806e058a338c0371cb519be01b909c8cbb00dc852464f806e3aba312c0371fe1174601b85d08bdf00dc7eb45d9806e41122ebc037200d12be01b84ae8b7700dc5b945b9806e2dba14ac037052916d601b8e588b5f00dc76045ad806e1c022d4c0371d5510ce01b84328b3f00dc7104027806e009a037c03700dd165e01b8e0a8333059c0cc41a1887e30e20ccc1a10332165c06c80db0b2218822cbc1990cd606840b585970b3e1a2c7b086b48b3f06840cc816b06da3d8423e4597806e19ac2cb8923060a050c16e859d8c921ada2cbc1a1033201540eb438f8146066a0ccc0370cd606840e0838f072a0d3c1c981671bee11f416c82a50c92195415782b11e061ad40a1823b0b8e16f45a481d520be248c0b2886302da05a413a837313562244121853b105a0c843be872b0332211405188808b2318241b84585810e10e22a4c037213211e2280c6c90e8513ee01b864f056a0acc126862489eb15c433182a70dd913ce01b84171d310a46020829085031b0c1404447855a111a272c6810b39135e09690aa89a7072c33742e98cfa0ba2267c6c315b513362f78e6082c302140b04491872a2b3a243c6030b090b1e30082c687e3047c1f8431b82820c6a23fc4ad09e511f63358ee488f319ac76b42db8cd60b6a170c66b05c10b7633582dc88eb19ac339419f833e3f72239c6c90b6911b60da8670888b19fc777442d8d863c52211c68721a5101e305909680a300bc02844058d061baa1fdc037083608fc76043f181c203da148c0c905210f8e37389fa87bf199c36a43dd8d2a44d21edc4c301c2047c7cc43d98c7218fc27b43d5988635a421f8d6287a730cc2208d28879b012402284ab214d058601b825102c10f0627f8abd092a109c30585790aee001481483b90906453c7ef9034877700dc27f8abd047e12543058427158a11fc74980d1081e388431e86510c8a30542858ad509e90eb627f8abd047e12543058427222e116406a83b9000a398c151438b81de3f2c72742df8cd60b7a18dc39d1d3d0be64c088d88293032c50f857700ea25ec7e88149123238d47ed42e38b7625ba161c03712f90a6609480c100b603b2048c25f012109b6123832f063d083651f890e83d700dc0378eaf047e1ad20ecc03701ba174475786b4838716f404141a9806e011438841879ba231a421f8dca830b11b46bb911082ff007c2168ca107990526303849d0b72186a08cc2a920b2408c16141159f7607a44064037806e226a026c1e914bd00de0268fcd06b600dc026410d8492175a01bc34b006d0186333829880bb198c7914037806e0d5402e805f86d22a5202ec0370d16199c1aa805f00ba0c2c35b80610fbe143a01bc89f113600dc08686e7112a20fc1318fcd1a1a0d741a5884b106a1764430410d913621b41aa8fcd009903e65dd8bb68197181c37940bd854e02aa058c6830e9902be36b8dea815715c450040a586361472045c445020e135a027cd631ad63352026c981110900de33680368097023c2338ece80631a1c1f1400f80ee003c0188169162100ce239822a8063003c0b7800f006201dc025804f000a05a40ba817715ea2d3407084c301f21c3c3c78033166602f40658ac3168e010c05290b301f62d145a780af0752134c136403380ee2cec57a800f000a0ee432985750af618f47ab8033165e0b8456182c1017e25cc5a386191cd100ce0078031016e010c07d8e4e801f01dc0258005077217ac02680c3001e00cc01a807f01562e545998b17173a1344058817f030a2bec4ca827501c23e640458912816300141dc85e908be04345cf40ab8066003c02680b900ee02dc05580b11586416c59f40b18c3205041ce8b5d21f502ae019800f0143191430c8a7a806b191432880a109ed00ce007804d018602e40628077016e2d1c5728b9900662ed460586450c7a1adc069403382820e740cf81d6801f013406180b9018a01dc05b865300662d1c5728b990286010c0078115081a02c411e839d1d5e38ec0eb80351c3a02ac1ab830a8163191431e8115081a0134062803301862e6405c8ae504222e040218077168e050c5918575176a0b944dd8c0f01621ad434e89b4822b003c02680b9018a00cc572804300ee2d1c0a180c31732) (q (ReplayFast.packedGroup 6 0xb3603a8669059a414c4aa4019867a0d441a689490d1e142400c862313e21aac1e58a15130624942fc88c0822b17dc08a43cb93e201d4311833d069a18842f28bbd075e21441e5428192d6283c5068a11055215c41404019911e006419e8351069a252436387eb163a0c7c49289491306299c50a8a4113b629dc15486650842129c2fc824708891e362fc8421094e1112363c88f003201d41a889490d1e1424032849b059a2494360833d069a25245158983142a29044ed8a710c02107c2fc83bd048e15c43c68dea8b9b18042fc82471f761fa474b862b17c9121e4e289d2863f05e46f942cd838619a43bb82cd1d79006619e8351069a2524285868f0a120cac03a849f12f6173425587f90a6610ac29d817502a6117c1dc88b30d8e0f2c00c85970d6a0c7c32c86c11632205c48888ed125223e489784870cfe423a488c247063a1dec74b871b1046160c4c38deb1505205e481896513ae27842c188171bd51b1e0e186c70e3922ce2de90ad0d710c7e4a4898b125a279445982a9048e165c037831f12aa1dec543871b1bd5173655e833d06a20d34195888f12f62524515898314ce29044928a7713b610941548665094e091c33f85cd0889223e4a48a7e82fb340c66a8d3b02fa351a22ec88f08b9034602180d0911f10a462b48498956223a3fcc4ab0856223a3dbc68f0a160312242cc95090a34dc0c78cba8f13098c0e58a088d8f1e54830410b838e1cbc39887091d9a3dfc085424f9456239c53f824f129d13ee367863a82ff194c27d4095812a05fa025c3f700951a666408c8c8d2b3ba4489452f8a5e1e222e2c849127d16ae09387f8892315dc363447f88521eda1c5c60b0b5506b60d6838a885f04d424840838b8a020a0ecc42f08fd031620b81d880970314025466f8d2a1a62242c1910326321215fc48112221214024866e82fb0afc0be49558cd2171435a41f783ee0d7a269c26309a627fa4a9c26307c627fa488c481122224fe2f485e1090901f67a881e100f917c62f881e3086524d6616808f18f123de47b8de318de10fc6ee4791825a048468c43d58f220f52220cc550882110c6d248f791ee31ac21e8c6c91ef11042218dda8f2323dc3c84923825a048468b491f829a05642b44913975e085c15782da86db0c941b64203846e080a487cce919c20aec66d41f5824e3382041c1f50105080e141820288d711ac6ef490b86020e9a484c4a7014920d60a2850e836706cc71c482f905e20d463e8d0e88d711ac65c4907882e118247bc441087a30f247acc35031e308a42cc6db10b123ce1c087b291e305d41d043b3876612d2164c2c906bd23ae1c986b491af266c0518934918b10ac775405b80b60732460c9db022a29c2165c6b501d60b2a458c0d503d522be32b86b505922b2a068c0d103d50b361668e8c9157431444f48a583063ea2451c5250a71227e2f484588eaf17a422f428385ba1d5c16c40e781ce0a0a44dc05900aa143a258c4b110b5225609c8116912301b47d04849a022140a13bc5eb04ed099e13385f2906320c44244885881a0fba440c01120be0592437d11913f921b643689e1120635c44e0486d865a0cc44854029805600bc0148c2a9093212465e81231991212e0e6884b038d219642d843890c300ac0168029184d216e00f8f1c90b30c9432b485792ea041c4ad427b84f60952428c57910c900f610f9086807700f401d484f890a120421783ec9063049c41840ed81da24fc8344787a146009a100c787040215ec32b403b807e00ec63d484d808e08c4037484b991631ca3a0c7410c923c0a424c129024e047c67d483f8cde120a05fc83f1092031405f8c20909330fc05c8c90907f030406480bb184520e61728c28906b063c0c88c9c906304b40908cbe8fcb1f9463a482f991233e40ca8d408dc310ec04746118dc2159c30889531e7120b66688cc3031e31da415c3a70286075403741c5824e0712204c049081201ba406c0471019206612d891e8037006c04e480d8cba009c0ed82e0900b064c0c78cc6838b04ac08f8d00814f071405347f9824204bc66247e5831e33023f0c57b0ca63c4416f428f80820a3a08bc0ef022d06be0d7811a8bc7178c7a98f828fb317a422d47d1857a0b046bc433586f20af419a47cf825a33d23e6c78306691c864c08a390a8e2362173c2f104120b9a005c6bf0982001c00587208f973d840eb81430d6d03fe07f86dc83a304440e847c18c92190435a85c30b8a01ba388c3010741162633485888d1b1a3438845418282036c161451d8952150428e47958cd62812374c0430dd1140e2f485e10905000601e8109014e000437a44d189a2038428147938286143a11acbaf046a1cea3c8cd5f088630fa011cb7700460fb23c7c5f9022907460e88146858b0b144748a5b0a8229a23c5c67f1c7d0a0633f828080630a9c0184629840618a418386ba8f1319843e088048f0f077c100411585520cc408a4749836e15a2162c749058a237a3a4c5470e9102be19880ae8f0b08b40968bf105f91d7651e8a19146628e43e188d88aff097c2bf891e8de7096c63142e78d060b9a176c5f71c790b4e2d286f2815f0aa44078fbb0b4a1dec3bc86bb0e361d7417680ae85a30b4c168477f99ee15fc6764771803e33f2011c023004a0ada034c06d00d2143a2edc57f08023d721e0c4210bb5) (ReplayFast.packedGroup 6 0x7bc1258ed105b60c545e88e27049d100629d8a5913b629fc4a786811d9619d21eec14f05d90f461828486879b1ae435943038b920c0c35d43ad893e1274037435f80d63dda1a0c2270bb50c563658e7285db0bb415f8315123e371c18fc14d05890c5617682bf0bda27f41c0891f1ad90c3e06b870e85db18ec52c8a7f0d0214fc53384a9057e0eb451582cf884a2f5c27842cd836e3b4a164c5c70d550afe52c89db14ce29fc17b89ae854b276c4c1832d13f90a763058495149d0a5e226862080c3276c0308a7e850f0014221843d155d02a62f080a90c350a0600283b901361d5a136c6090c4103be13f885b01de1e1a100ccf31ab6390469141f79d4e348c0c78cae83d7182c244417d8826241a068c00508020fd460440618a3226ba01bc981148100664448897077a21f2009c019002605e47fa4019913a07ac00981790d9e1424809850b0d1e05f431d8019006e2f3460c8b35042500de36785090d1e142c809817d0c76001431e84e309be018460280d10f6e22c45748c0d156610fc0254019800a194432585750aee15e431e837500320d441a685a910ee1ad45df8201006e2e14423875516ce02dc01f8b4d07d61f3c1fa8c0483d703ec009417d8bd218f40be8fdf03d505f62f0861d050218820b5c0d10dd21882030c5e10c3a188435888470d563b14603863b15d22344594818f169900663588dec802f14941e6401380260184009801902b2005a00cc5531fc5005e284850b002e006444e808280331a3c00985090a16005c0b5835f0cd618b415289db13fa22744928a7f003209b429d84df1d2e032c41181f682d70a2419582a10b52213443188551082287c08688988027004c1a58a41113a005c284850b00261a3c041816b14ce005c009817d067a29fc4fe86cd124a2cd4143860b163a29dc33f85fb0b4228542038495084e137c5e9428791ce2cd4515829714ee160c40f874f1752253a0bec14d00270adc0be80170d1e004c3fd838d06d1004e44e85090a16005c009817d050e15ac26f84d901060d7c335860b0a161a3c28480750f6e034441f865682fb0adc44e850b0a12005c2d4808306be19ac009856113fa063427184d90d1e132403a81eb02f2195c3ca80d905da0b3c164817d06d60e1c6d14013856e0a7415f8013002a059215fc29d0a12142c00b8287057e1a3c5e685090a16005c041828706be19ac068836f049d0a7652085090a16005c14e817905da0b3444e82bf8c1601d4285868f0a12020c1af866b01a21edc15f42ed8a161a3c284889d0c76020c1af866b0f6e22c417642cd913a1a3c5e680170a161424041835f0cd607ac03282cd14fe299c2538a77129a28aa176cf9b0d56186a166c66b00ea1a3c06585b709b622ba14ec39b071a16642d442978a161a3c1a0860707ba13cc7e8428785420a7c4404083852e0a7403740198956020c1af40178d1e006400b816b86461fea00bc0190fbe005c0b54281893e3eb20b5c68f06d21fea041c43510910066041806101060b3400c816b063e0a0453f8a1511ce28ac2a78601083e1b041a389250bf2253c051824517520a1c3a58a770ae60c3a140c08302d60c7c25586cb059a0cac53f88e70d1e28544ed8a2b129e107c2a786010492028c1438a770ae6160c3f4881b0bea37bc538828106310a1e50f80cb040a0f44143875108dd05ae041815902d6020c19587f90a76137c06589db14ee1b1c2c14281854a1c720b5c08302b22af451682cd010610ac00c801706561fe429d84e30a6611b40b589dd11d20dbc4a883150712384a041c08305020d2c520428181060d2c53382cd01060a04473854705da28ac58e8abd14ee2854222c5fb0cfe1682176c2cd0a12142c041828111ce151c212889d05da14b431d86ab12f6188c53b848b0cfe1e7c051894e85db129c28d867f14ee032c4a783d10f390a061a58a7e81070b3419582ed010625ec4e48a3911b214bc51e408385da0b3400b850b0d1e142419584fd01062434296897b0c3e224c14084451441187e4bd84a70c3e18ac28d862f17ba3a8c38f462f90c611144e3462b8a8e18bc33f890913ad187e4bd882911c619fc28d844511a914be2fd878a8107299c2858509065613f42978817010514be47389db14da2f72176c50b0d1e142453f82ed11421d6a176c97b13ba29a41768a78859b053415b861e85032434296866706b60d7429b82cd0a5e0a044bc8a6112361e3c50642818c02129c8ae851b0f8e1f14315867f0502335c490452f93a225844e1852f0a8619945f4475b888a28b2176c4250d8a199c486832b06b60d7429b8985124e0b3450b82a9048e29cc2fc875b05d91a9622586208c3f29040a780170a16142427e86a5102e020c533452fa24a270a041ca15113a28ac305852f14e2070c2de80830c3e126c0374817957a28aa3aacab70d711a9653f8a670656150c4ed86a50d8f206c6f7894f0ed226ba355c5bd0d72127c04c845c8d4b25ec0fbc58314ed020e04181f6890f0c0c03744458c162adc35c861c856f05e4486401993fa005e34784fd129200646b78797002e18245e68a5520ce456429d84df01960cac1a682b7128e286c46d89cb134229240518754856f18ec2438a231212299a00bc0190d92142c34785090c122f3452a861d09b218842e486a5093e1ae40088017069a0ada1e5cdf11e9d))) (q (q (ReplayFast.packedGroup 6 0x17a42ba817902ee116c2b0800b07020bb20ddc1bb06e5137e26f80048a0f00141dc883b179e2a9c56b804b1795086e34b8005005e073432187330f76141c5b2821b1705002e2cc8697000a2f545e78aa700162bfa1bec6bf1611093e32982e10bd615d41388f691ece093c436837d0a9507b634b800517aa1afc57f4131826207b45a545618b321a5c0028b4b168e158457a43578aea15ec80c83571691166600283fd07fe302a2bfd037207d15860058a9a8a9f1a5c0028c11181a2c240058ab28a9700141dc8e788447088c4ca4531800a0ee42ba85771d0639a4541452f84760b6a294cb2f16762a6c2bf8b528a4700144448523111904c6098812f1671148e26090268447088c10e8b548a2b09ac7e241b984c6072c0dc446da0d61452179c263039611b4179899c8a3719ac023873f0cba0b6a28cc263112e169c44c44f98bc213e430e44fd80b2015c60a44f99c461882277c4ef09d211e21a0c69d0681133630a85f288071b2430486a50be5077615085e70b52077430d84111bf1083e20184cc83c3078410744e58c1617cc238862089c71ecc6a144df87ea0ffc601443188620d7a226c7b50899136e2b3909f0ad512368a7842710260a720aec15d004d01962018eb700c91226560848c88d7004c35b4469836e0ca2232cd971a360b946c442e39072309210bc68f212613da107c20f05c6085a0fac465025a07d2232cd4702523352092c5ab02490afe13181cb1106221c24441c588d611942348cb4824b071415f81251979136626c8d6707fe357a26cc40307fa3582266c3f907fe3762246c403091a3ad403244b38a16142403743c387863ea2245c48b199604ac6a6448b825e049c67342bb8fa2336415d8cde834f069c131448988061bea032c4030a09018e0328062879f15941e744878c0e1a32241c5a9073d0f1633485c3078907ae021804903d511de27c861a837f045c0df446f8cd60f4435b43ef9c5a0fba055c4a501550ec61d8858488db26044f6445986ca1442228c68904123a5429842d385a64422086c22f070a04321e5c3cb0fed1136215845e886b179430d43cf85a2371a1c5c66b05ba192435a431f8c7e191c35a41e783ce364a18ac7d30e450afe2d581c519a509ee14d861c849700141dc87d88403194c70282e0810b021413d41ffa2ae0e2c7bd914e83cf24746be881918b907762e085bf00dd07260ee8bac836b191c31f86190d65029e05388be8213217483381fe816b1ab43538656814f22e419888cc80f7201463c400380f6000c07d863d0daa0014162856918320c54609407b8d9e000e369800300f6056418f407b816a01ec00181590212029c01b410994fe296450a8a670d0212a421085230dde20847a7894e817732c4692818f1ab9029e0a481088007000c05a807b806e0c043a086bb074e04042e385a8800710d40a780028047008c3184003816a000c01b8301079d000e05a800300e601e403d800706e636d203dc0b5000601cc218852b0966182c3658037057e3fac228846d1eca062a039c37315a1001e7ff8a5b11d2152c51640038da6001c001856508c615a40c6807b016a0dd448f8749049606d46d98dd31ab6348c6578079025e072405d82b90e62029c326807307e231a40b78cf2800f02d4001807b06ea15942318569031a1d2412581b51ba6356c6918caf025e072405d80a70e5e001c039870918d23e140b7809b1b9e080467984c103cd054e35d86b70cd2189a001c14f0ada054c23780b502b201ec08d84d3089a239c15f80791952000c6d98a6f031611641d3446f816a053c2b680370c160afc877446d8c8e424c78184598612040a03dc07b08b2159488b863a88b3247c05a814f089a1162060c0c10f0911361b9844c88b3053c03d818b123e116405a4109821229fa22cc0e9020604f41e7443593b6260c53f82a90869113638884d282132964520898314ee26bc2528665054e3c3203dc10900f615a42b281b50c76109c30588fb09063fb47df8812886b299c2728a5880f7042400140799306249419889da80471cb425e84bf19c9000e0a7856d0a521b2c48f8079016a182c8778003013201ea001c60b21de05bc00180cd090616e403380230e82134a011c0370c460e9c2db86a70d5a008a200c9db124a29c440789828213247c05a81090aca0afc1eec06104c50ede8858dc886df34ac0c78cb28213053c2b683b70d96247c05a849507ba0dba001c0d504ce3e3a000c10900021bd438680031ec50eae1d58d7f0de636521eec29b061d092e0d8856883ff0a6c3ba82750e7a092c0ff43b788ee15b21d5c3ab189e097c6ba43ab84ba0964624436f86e60e8a18ecf030c9237da03ec41108160eda03dceb90c161164066807b04aa13341d588011c5a3fb42d9807d0c7242da03dc5f300f62f0a15fc4990936165c35d82af8c320e9a05ac0b50dae0abc05a863d0daa0afa18ac4bd14810bb64fb89ed077a279a157c6cf016b02d415783df04c61b9c4ff42af93da0f7c4c040ab8d8a02aa152c18f196d093e48b832f139502d6176815907ba276c47380b5049e296453f89250a9a091c15240b5849e0bb41578673003a092c18a836f016a326c4748fff1b690abe12782ed0d9614ec2b684311cce090c152ca5913b629fc4a7868107960c72127c2ed029e27f415282ed08023a04339801d055e) (ReplayFast.packedGroup 6 0x2c32985750b4a28a43a18017067a0d441aa8400802f004400585751c4a178432286dd0426001410688750a6e0f8c4f783bd13d100460b68041002e002c01a8011019e0282008c035008224ac07d8375002e186401980d1011215dc2bd81791ff200440bb807f03d6006207dc0350082005c30c800b01f6033c53a40fb806a0104495865305be005c01980890c320014017863d02f21b440bb827700fe21bc03b81eb16b22f6c1a08baa806b1914020812d0bc20e4436f8017024e149407d8569006a04dc2ec412d82f21d1436b8005077205dc096852501f6453c1b484da802f18f400b86d10281005e020800b000a0ee42f48189177a05041aa835b002e3a140058005077215d413181f50f12379c1764141801600da093c0dd082e193a06fc07116da08a45b8404182e60102054c00b08363bcc60a40418bc218740bc800b0bc2194c31084f914520b7411d8b570016069a00cc005005e01dc3214017801601ac054400b8bd2006400283b90082002c22f8016801705a400540c582d21d5a020c16d0015006600580190c8a18f40208143018a049c00580df0082050c322863d0da2211c35a41278016006406d85e102820b0c09384170b5a1872093c00b0282006406d82c316b9006600c800b1b420fec70340df801601040a18013018e381c02080130016106c3c9404196ba002c00c86450c7a150435b40198c8a18f435b8da1001618f406c864502820f3200acb9f170a09f45744011802208b41108b7080232f0410f8b868017004410580410c8a194c2ba857b0c7a1ad430c80df00160b6c7ab824b0031002e06f800b002a43d410590330022037c020814a81bf082c322863d00221ad411f86190016106c02086d10bc2059481980df024e04fc0b580830b5222c42e2838310de141a093c0050772227c09341658ca60b7416d813f1a91037e10586450c7a004435a8619000a0ee42f480df02ee116a093cb5703e9037e31e80410da204b200cc005002f15d400c40118016051406f8011041608f406e86b105aa105c31e80410da2178400b8375072209ec32985eb065200141dc85751d7e024448e401785aa08f40b7827705450046020820b0ca615d42bd801105c23d5c0c5820b0aea15ec020865300220b847ab863d0016051400283b90c8a17a400b845b018a18f4368889c8023010431e800b0da2082c11e86b1028a001401783b90bd240cc00881651fbe227c31984171cfe09bc06881a9104a14c400781270502328c1ba864282cb082c31e800b028a0014322857501be00640624011841640cc11e800b0d6205140208005005e0ee42f485eb0ca6084400b8fdf0c6609bc068821b01be105c22a8e7f002206a482f807f104a003c6518391065214cc09381ed02c9086e10580172066010404d8276802f010431e800b0da2037c20b801710690846105823d00161ac42f0837504223f0c30d421184160104819817704ed082e020820b00161ac4526420b86ee18f436883a713f9005e29c8017025907d6002857512e2196c4b5412d8af615e4143404182e201040bc800b0026191431e812d1156186435a8417106904b6020800b002619142f0863d113604b435a8145106a0314801412d82f2002c009889b121a010413486b10d9e18ec5488b4d025a07d2093c12702422bca096c387177d01060bc8041000a0ee40ba87568083002c00981791136243427d8179173e002c0098b4d0bc2082c30e80050aee15e44de8c0507ea010403b8697005e1ac45df812d05f608a473e8beb031a2e1477682e51651082e5a68389173d07d62b78b4d177e2c245b381f500ee016a0f6c18d1cf907ae093812d15f9037e00586b11c0d002e0058d98811308441054071843e08745c4400b80e2002c09e8f8b0112176401a8005077217a40b7845f060205c432286510aea0064367854901f61844001409180f20c044fe407180160b5409e8005077215d42bb857b0af205c40748f8b05723fa4044889f07be05bc00c86cf004e18ec0388c0d16ce2acc5ec8b85087e0242044c173001501fe13b80050aea14a2005c1eb0016086c0f5800b031615d4322863d0d661864486857b0012037c01a81ed157a01fc04482811691022600485eb0ca60b84138807902b21b5c19480e30112223210dc6450c7a1acc30c890d000a0ee42f4857502ea117c00c86cf0c76304458484c106ae17ac1398dbb122907ae115821b0016191431e86b30c322ccc2ba8ec70b4a05dc54d854b0bd615ec0bc8b3b04ea07ac72a825d1692127c11188330b2d07b657f81ed01c22c6a0f5c5e90af615e429c88a30c4a07ac02c80530941086e10d822b82f23f32111c577049e05640a686d70a7221ac468808d106e21a443387c310e1086e00586450c7a1acc2bd857502ee18642f5817904ea2d2476382410b4a01dc2bf8005005e0ee41be8533093e2af40d4822b006a09bc26f83ab06ea39fc321822304350eae32982e10bd609d42918bd5075644644824523800a15dc29186d701f6093c653875c86fb00142ba857b0af20064143c6250a71038e2b383670ac9002e00283b90b32002c44f80df0a9e0a1c50484bd09862c1a06fc0050aea0064367869702ea038c1ef80df0c760df460845619fea18ea005c5610602252400283b90bd215d40bc817708b6002c82080190dae01e22b0c0050772)) (q (ReplayFast.packedGroup 6 0x29419f89c88427056429c4189892a10ac7e883bb026e28742a88812823325147a785830cee28f42438262814b29040528d0d12e1029618b80a5023229044a484d28233029485e8609031228f42b982130f2e35bc8ac894511b2046450c42139466086c10988d8843728cc052899d031228f4343857305521b1485e836508b21fc40e7894b0ac628e459b8263143212a448a865f0bfa1f72109c189147a02944ce82a9020e084c48a833104162512109c99d0c1209ec2d28faf128906260528189147212dc5204189814a1a444a2824913f2236475d853b133a0aa485e83210ef61de43be87650dde06245198d6f1432133c2128c9e8313041c7458189040a287c13141198b0228e2052c6c5217a29040528a43023224547dd82471d2e084c4868487147a15cc2fd89570a6a177c50484211471084e52080a512a50466520821b014b27b408c80a504c623641098a19044228e42a284251e921df4377851f0a5a39d451d90d521862452110c9ed0232029446c82230ef61d3c1318213143225145d4822084473eec110c7611229084e32f832d055235bc519867b133a3d1c3b18def20023eec25489150ec228e2052c32d05521a2c1098a19146235bc6f4853b146628e425480a50a5a2432109c66704421dec36290bd12ae282420f8487147a44ac1248944823327b419682a90d8a42f408c868b0aaa255c4a28a1914120c64124841f0ef644ac2438a3c823327b4196826305ea267408c8a190ac63aec4a2822f14790466304899d128228cc33d82f50cbe0cb415486c5128a0c64302845102321dec3bc8a3d03ca1d3c3b287d50d22084c2c582e90b4a28ec35184cb017908867dd9049122903ee34780fa843b0d2c706421b86ba3f344a9421986963f32109c6070fda280c30e42118a8e1112105c2490d0a082417542018a12004c285848283eb2ebc39d41ed8cd61a3c1808f030d6a142c35c41eb889201620f0c3a114de0e9a0e4d113175a43ec16d41b98b96186a0d4c5710cc600420d3c34308f906961a8885c80630a9c1698030831319f426241818d1e12bc062416f820e264a0b5c4bb014105961c883970651000600084ee82bb0004266414b8002100a0a0c001091904e600084e4816b000405a413780020a72098c00104cd04b6000830e81df0004077412b80020a5a090c001059503fe000850081f7000431640f38002398a075c00121450396000909481bf000443f408180020202068c0011d71033e0008406818b000423c40c38002418a054c00101e502860008fda811b000430940898002173a043c00101d501fe00084ea80f700042704077800238a2038c0011c65016600085f280af000432b40558cd607cc2c640538bce186a028c33908f9012600086c910b1011e1248245116901167f2815c808701ec62240418c82167201cc315090100d65c783ee80670a9c173402f9232078200cc2ab0641005e13281c8802b004c23940118d121bb2007c4970e15002e06481cc8013021c432400587f21342000c00b0002016402a8517002e00060088ff5001200443678001000a0ee4062863a8013002400880a90002050c00586450bc23fd430d861d082e16a410680ff1f6100260008011000a0ee40628011001615d42bb80350002059c0088c11161204ac0078ab3001600140088c1107fe00243c4400f82d20002004c43f181a18647118a2910e62e7c5df82190476030c1c280148003002c2bb8009008e012427e80011d062262000c009001615d42bb85190016002427e804901a201140078053008e00e402180590022001401783b90bd230745968af1003204840c7800108c6413c14690808003002c27e8045165a010c578818f0242011c5c38011183a0124068800f00aa00e402b8005005e3dcc55c828d1cfa00041ba82e506262f02004c011001600141dc85750af600240208051113e105c140903100e23bcc28b8af500663c440a284c316a61f8468f8ffb12e501c60088051000a0ee4004889f082e10ec020800b0aea15dc0dc8077001600147798517006604e45878b2d098641cc1ed8c1f20223022028c051001615d42bb81b880a301040048011001614343d48ef30066014460787eb1be61582028c00b000a10f43c4401580222e1401f8b9f000a00bc1498e2f04ae36ec7b2801480830044004800b0aea15dc7798033006b06e460e403380163782004c00b0aee15d40dc80090022001460e8c17097a38c452040098022002c00283b90aee15e4004843b113e127447d86191c4621cc1f5813101be098c0e58a3d143200cc1d4805107ae01dc1df8b4a8067300c34f8bb28013004400580091c463fd413184fb0022304434f8bbe8013002471884fa8013002c00887890aee15d42bc8b4d1822303403b812f001240a4207859b0992386c16b8b8500e20afa004c011000a002c13181cb087e2acc3228651006628cc00484f680670044002843f156600240724019808601242818011000a0ee444f800b09fa303c578843d030221e2008c0110016015402c85170022005e00584fd009201142ba8577011a223428c81a4802305cc0b6863d02f21b440bc8011002e1b5c329801912560b745ab89828033178432286dd001608341c8829b178a080403c4017802219142f086dd1b42005c30e863d0da2002c71182af0419005e2f0861d1b42) (ReplayFast.packedGroup 6 0xf40498c7f0e0a0af41bd87cc830b39bc0418347017a09347f2814d003a03540a880710042041c0a690030109041e737809b068e112c30c818b06360e547d9810680c702f406a801d049a05340a8807100c6112c86188e680c70d1c05e824d029a00847f28e5f03e239bc04d80630217062c22e839500d63a7a031c14d0a6e239a014c347017a035400e824d029a05440388021013607040c585370896113c01488e71cde09341a38e5f017a077c0b2801d029a054406a807101e642bc0128237013610ec12b803d118a1324744830b00c60c342eb811d1fa21a5c1f5810b0263083c1b783fd0231042e0e080bf0216046424987a10f4e3b3439b80930eb2318a08cc2a51a61042e0e080bf001a01943dc86e511e900f6737824d068e397c05e81df02ca18dc7f1830c80530d1c0ac80bd01aa03cc00e824d029a05440388021038220c404d818b089e00a473790af089602fc2968e5f03b600ec7f2843b04ae0c5c04281310ad623141b184c900ba042c08c8731007a3b343c08379066a024c1718990807b1cc439a8ecd0126317c625803d18c1042e0e081851a22138c0858c50830b07041c08759132227d44f588cf127a1cd410d8207030a0a443ce413d894e0e3a098c1c1017e37d40e088312106212c3988ecd0c9a024c49a8c3b18b61cac6324021868e0534737824d1cbe07c404d815102e6040c09e802121ea118430c8106823307340e384d711e503561a380bd029a39bc1268e5f03e2077c012809b01aa3ea42c390f90c12093431b8165020f1aec04240d58c2e39ba05ec09b068e09347b886710ea639bc0a88155004e185c1e1408b8c2a04c2026c0d50a29012e6438c3b1a5e012c69a401182ba1aca004c00906ca00444a482f8802300241b288e68013022c008868b1bd225240268009051202f44a740a5853601e2045c0111292002402682ab0512041c08c824915461dec3bc874f1dea1a2c0528a2b1ade28c452c853b011504660088949129d041e008894914cd02f612482ab15461dec3a78ef51455027e03c8698809b01344a489ae809b0d9400888c280130d8c4c680090d1604641c8838d05360a8414f86a1009a19ac78382830d6a04fc35c404d8536046400486a118360d8c1ca8365071a0e4405e89d71c2a0a7c15089490d92063c35d85c7039618d402681071ade085c5b4809f07d5072e150800902320e4435d86b90d161adc1ca8adf00120e4435d85a506c60e541b2838d023202f44eb8949020a046c1448d6f03ea072c45d41f5854e3ebc49d41cb925e3c3c4af418f929212cc776804d020f2584481893b13c2273c10481e9020e3412026c8b5119222ec053804c817b3f8c14f82a10c1216dc6a780cb211212e420684b3004a0fa42ab827e813f1dc40ae4047846207d2004c11906ca0d8c0238008810b0be4008c01104c5011e4ed86090d9212dc077401183960042004c36306ca011c4eb829b00120d8c4ed40099d761ebc25b827f010a4304248847b0011011e1b189390b1e38541c6836506c60e54104804713c6232c70689df013e0a6c1a780bd1202306c4b181e91a7102f64ef829b069e240460d896303d234140c78c96813f0a2404f885f0509011e2ff820907220e341b28363072a08744668e0d119243443f186f1017a0a6c023421d8b1e38541c8838d06c60e5453785ff0412086c178869d0b2a1f8c37880bd048a0a6c481834f11dd086e69e8c99031e342a08cc36310c60e441c6839510aa202c08c821d0436210c188883c843b229c188888a84370924155821a82330aac40589491152211410485ff0492046210dc2090bfe046605e874b1bde2a8a08ac6f911d502f64dc83a6802b017405e81cb04c6199c34588c712ae04641ad835d117a22dc08a821b11c214ec73a8015146214d446e88d50a7a237a10dc2470396098c4ab88d31292233c3338437022a1df447086ef1cea1fbc29a88de8233072c7e68262817b072c10c826280bb02944e4821b002302944e48a410696355405289c902b228e450484210232290c05289c9133a290479489ed128a004448a80bd082a28ec68a897106660a9c1778b3d0ebe017205ec0a5139205440aa8119148626745208f2913da251485e815914721b0c00889150f9228f4306834b0a5a05cc05e866f004a08843e3821d0e9e25c45d4880d1cca2862110c18d06a6147c2908a190a76128c879421d8232290c05289c914823ca44f689450f8e1d1c59e8f2a817b02944e48151043a0c9408c8a430d222674520815914721b0c51983b30d1214742548e1f018a1f143368971017a28ea10ec119148602944e48e8f148100465208119148602944e48f4504c60d644b8865f133a0a9c0ac8a391e520bcc1a4894513da1b443718e0d218618e451d85710846004451e8a330c1a35bc366824d00b2383c5d783b10b45086e0a688d88233046446c80a5029a272208cca41014a27240ac8a390a8e046440d8e5d0436245410e8a0908421f6c28f421d814a1b8c4e4421b8232207c3a380a51392056451c821b13da251430190bd048a087451d85710e022cf45048f9312e1046605289c902b228e42a38118843b029410e89c8843725140c68603014a272452081591292098c39086770db2207c10d89150442379451d4221928a091405289c902b228e485e85710e021ebc504421b9482)))) (q (q (q (ReplayFast.packedGroup 6 0x82453b40a5873a036414f83dd2112032c0a18632808f08041cd839d072a0a240238225014a0aac18c877b0e9e02e41188205175e394c11a8603130902e67508e150461029606c8961046a08dc5d784651b1204d47aa820900aa0f844eb4047808e0292038c21f057a04a40958d210d3e098c17e876b0e72067c64180711a1222b40b48c3080e301c42de820280e3095c1358c3101723e22023c07f07360e741ca8375008e01c4122822d033a349c09580d31a4108b615e812901c20b9411d823f1b2208b417e876b0c9a40f211fc12b01a6363211dc69d0d3e36440958d8c8403253c1cd839d072a38344a4823f044a08041018235047509161cd839d071604ac18e423f80fe0e6c1ce8395040238344a4820305b21f4411dc263062224c2118c0f508c908961cd839d072a01c411f846482470104320864902561ad203fc0f5073a0e5411d8231073603641ce839506ea337c6608123175e08d466c8225048a0bf4131876f0ee61e943df807f19e21aec39481d30b3e33ba03fc07f0256104c1f98cf70efe16c2122c69d0d3e33dc0958cf0847f0e6c1ce80468477337c66e82e5198108d615d876c80e318d40388ee2845f170c35d422b9b1e348c1728da284531a3c23542238a1e1a3c28b422181ae015210ec7e5199907ae5928daa82b71a3c335830103d61ada022c15b0089086e24a860b08ee2af210cca7f030a27fa10bc5470029081e790805c84030d747e6813c83eb04d474f410384f610648774087810e040a0f9c85303b6284a0f8c60900ed07b615080fe83130cc41e540218312008208ac189022907ae0c4820083bf06240f6418183120602022c1890089049e0c4812683bb06240ee41db831215020e5c189096507260c483cc838f06241e840038312000a0dcc189075903be0c480ee836b062416440838312020a0d1c1890be105fe0c487c082c706242c44161831220aa0a5c1890df104de0c4817e82630624279412b83120fea092c189058504660c481a281ff062435c40f983121a82079c1890cf103ae0c4864e81cb06242e840c5831217ba05bc189088d02a60c485ba8133062414a408f831216d203fc1890b5d01be0c485ac80cf06242d44065831210ca013c189004d01560c4806e801b06242cb4001868606241a282ad0cd60ae421d86090d92015405484c90fbe2b8c84f8693000203fc03f80e500f6002433c91131d3e019c34b86a1079a1acc0da83af016e02641648173024a00545208065001a046409884930f4e1cdc04781cd0702339a047c7a30e26183c1f88c36801b324c620800d011d019610780650a0a20b43dc84c10c9a0fc4694406783120ab402a80a9213e002430486930cd61b2433c911315c601fc03390fb0b4608d43f3405583121824156866b0d9218743108abd0832127c06280f315c6427c34985bb01fe01fc1b180590256052c0f584ad01d616d4778805501f2146c16d85a31c6d03e60c482411dce068c0c540f38312182455e861d0c42106424f80c50d9203e428887fb1d42200c7f286471f3a03ac07982d708fe0584013815b09b503e63048abd0c3a188420c849f018a0d9c04240f383120ab416e82db047604041d640c583120ab433586c90d163f8c54a80c508de01ec29380e281530ab433580f306ce02a43458fe30292031446286950a4e071a054c18901e60ab433586090d920c9c0b180590852019c3488e1f015212d2033c1890d9218241938059085203ac00482ad0cf2062488990fb05ba0b6c0748237004e0a8c1d681f300ce06e2079ca950a2205340ac86c90ace231409b83430d920344128802f09fe103c30480f3157a03e4348814102ee200207cc2ad0cd61b2452a8b7701f207220e3c6c90d163f8c50f856715522ddc09b41c58322323a0cdc28f0e69063e72e8fd8831304f444e8185856e3f3209ec98100b9042e0e288e4820f0f940c5410585561f5c5458efa81f316cc87140d59122201a05ece03228d028e03a8569031215b200ac0a3118e239c0428fcd121a121c1ad835d0a6e14d447188bd116e017400a88d311be0aa433282470f1a23a2051c0850432239a049c949010901c615882dc80c7097c375403d87ee4202014c60b2009008605e801d049a0d1c0a6815101aa01c420e80f31fca39bc72f81db03e20a240ac809b004200a40828e45085e062c29b803d0a7615ac46286db20ba13a427680490b4611d435d85a500ba239c0318093129e03e40514093934e235c04940f9854e3eba051ca27027a298a049c4a70335018e499896d12fe3c3c4ad403d817a00741268347029a054406a80710136056407980211fca39bc014842f031614dc20e803d11ce39bc217809b068e062c29b852d020a0534841805d14ce129c0cd8a2b0146254428f86ef1042180470489ae807b2f1c08d4029868e056405e80d501e60074126814d02a201c40108e6f1fca397c0f8809b0052018c083810b02da024c1b1856b0079024e1a38e6f017a3f940a6801d0d9a42bc06a80f300c6026c1268e5f03e205440388021020e042c29b816d030a0474035844f0052077c21d825701f200f446284c9031e051c18680b50d2e139c05f800d012630fc0328c40801b136438187070f761e9c0068d6719263594233848e831f142c23a807a807b026c1a3814d1cde42bc05f843b04ae0c5c6178699188a) (ReplayFast.packedGroup 6 0x6c0bc801c800f016c003833d0039001e00f8065029210ec02d801b008e0a84005807501460eec059806b00e20e340318015000e012c35d81ed0236051a025ceed110a31fc34c804302ee0af442b804a80e3002c19e803a80d701d4032800b0036112c050832700cd019600d800b129214e40a7806500cf05e401d406582b20dca031c1730035016e00d8173053e002c14d834d00c900ae180802a8053114c0144051808e07d201ec0471d3d0086079802080770e7c02383a0807309e40f34035889a1eaa015c29b02110076005804707420d8400d801f0536252400e81bd0056156429c807502921254068842715521c8c3b883ec8057007400d801f0aca14cc023800b003a14ec1d083610536252403c89db1306249453f8a150b9a28aa00ec00b008e0e841b0829b129201e400f80470016063400d894906ea07840b98177029e00741688ac50a7100766328ceb1aa232ac50587311d9a1b8429c401b808e0a84005801f05362524031803907420144083801d143e006c34d805b03c206bc08e803b00ce06341b0814f036e2b1401a82d10056114c5208079079e33ac2618dbc805701e41688dc319d635446ce8d8b1b820324015821f0079019e00f800b008e00e41d0806300a20a84083801b035e078434d894906e6028c0ac82c5002a1a6463f8043057a260a00dc2a1053604fc87a805b00350146005804700720e84150829f00c6007c03a829b12920dd4335806501ce04fc38c806703da0144319805b0eee0c7c09084351f6e42d40f0872300e20dcc2b68159058a18ec65d8c6f1ada1214491806a80e306340a781b705a218ec6b68791197631bc035c10b01d9019614185bd071500e601c800b008e0e34478405b853e019c028841321fa400a00ece431c2a00740a4809c8073018c01c81710016011c00f8895069a0e34150829b12920dd402d806b002a053c03f8a6b222e01943bb8c1b1b46356c6c28bef18d20a64679406b831a393c0fb405b80c6007c0238895071a0a8402d911700fe01c4727806a80ff20240a7856480e32524473406b831a028c00380ba80b7018c01c81710016007c44a834d071a0a8414d89490c76053c0ab80ad11ce016c032c06b078e1bfc01281fb0385016e023821d129220c414d869706ea1ddc60d805b0c3229042618d831aa6209c6cf8c670182373202dc0bf1482130c5ef8be31b06354c02d8d9e8073007c0318895071a0a8414f800b1292019c0f680510c66104c0be831f086a032c70a80650c76053c0ab852b015a00e2032c22b030e265a031c0470542002c35d86192112171c07f8615003e000c1c6894902e2051c520811b036206b40a784d5109e0b42005c2a1001a171c0328053086a0c241c8839700163f9419486410c92195407881c915b20554013400b80ca0a84006830107220e5c00f829b1292011c031800b00e23e3a01cc0390ad901c62e3843500e2104c5a84071800601e422b8a4103d636c2031c30906023e2a005c397008e062c150800d0b8e019421a830906020e441cb801f053e0a6c4a4804706ea018c1e2845b1836104c204886100f236bc6a58d7d1b6e36b4245800b0192089c0cd40638a7200fc0ab8117029e02b4031406585420034184830107220e5c00f8075053e0a6c4a480470262126430b81b9000602040968213005a00fc0df8b7b00ca1eb40538fff0175019634c8014805b05cc001401f80ea0a7c14d82a11292011c0ef868f0396007c1cb800d0612171c0e48f8d005a185c0dc840b025a38041ec8ba5007f228c0c5402d8d1e0a8414f81cb003e0c240e48641001a0f8470a85c707220e5c5a0829b03be18a42648949008e0dd402983290d2e02446d78d4b1b6235f46c48db7025e03240168227007e1ef200fc29f0542072c3478b4100ea011c35d90890c2a03fc30c85c7003e0e84032817103a101961d08089067a23c405f83a1023a1a3c26489490d2e0dd40b88179028e11740778a4102a637cc03284ed00e2073439987bb00fe0edc6e9407f841e1412038c0bf1ab2355c1ea848880cb137425883ea803f0a8414f81cb0d7603fc8448f050b8e01043478b410536077c3148075003e2bbc26e810f02220dcc193815d03c601945b4401f853e0a840e590890d763c1407f804121261a3c5a0829b03be18a403a801f0fea1ffc0dd832702b205740f180651f9d007e14f82a103961aec03a80ff2112171c3478b410536011c276814700e20fac5b4801f004a0574193825480e33fb42af847b03b20dcc0ae825104a603f40134063813e0052023c39d053e04f4091839512920a6c03880470736074c0a5806700a21aec029841306521ddc0318c1b123a26a2038c13d02ce0912031c8fd131e0cc44ae404782ce011a028c0e502621aea023c1cf07360e540238fe51c86011c1cd8395073a01fc028809300c601c411a823705363a32038c395073603d41ce846500e2344c070811f062e0dd407b87170f060cda038c2630d3a1a7c11d82e51a4204ac693406381260e541cd804701ea3f941ce805100fe0dd4194833b02d224640fd846504c601c46298d131af2018c6c3407188ca1a7411d82e500e2349a049c39d02460e541ce839b008e25247f28051067607ec11a8982808f024c1cd839d072a011c6cb80a505361fec32482dd00f102961ce8395008e08040528e151b0e)) (q (ReplayFast.packedGroup 6 0xb3a043c039017900b61a1802c80ff00744bd40758012017a037c01d074d015634786690d6e255400e805480cb10ac756835104c210447f080c880c71a0405540558a120582027c54d032e422c39385d5031d011e4a186d8803f1a6463f82bd003d011606e8088800f073c1b08007074500f603280d08073011c0ea8143018d004e01e813300c601bc0278811007a076c00984c9082e036c0e3814300aa0c1c35486af0472049c03a81c30186021c07a8039095a05344284039831a42dc022803880df013c01e841700fe3e5a027c03d01b6050c20b80550472049c0318fb10732030c0b4804f00f100f605f814300de00f4311406f817e02e406a850900de188a06ac0b900ff073c03f40b981aa02e44a980b91f2e011c83540b9817e188c06c80eb082602e406a8aa9011a053c168856500f605a447b40b9817e188c06c80eb2006104c05c40d580c62a5444881cf1dcd02fe12080bf0d62144c031909f03aa254a05cc8a521f901961e98443087a30d2031c3930286018c0eb814d06d60e4c03180650286075c3ef8fe301a9018e06c80db072644343588622807302e41b58d1b19c636ac01c85e30986060c6d9405380a60242015c02b00c6011c4298ec302ce0e4c0d340e5869a19ac003906b1216050c111811481c3380c07240dd8122027c708808480db056403d406b82a21b2406e84a100da05ac07086090dbe0d9c5e6835f08161fac08981590ace01ac1da84f681cb01a4151400186860002070c68b0279035e003906681a70d0c0cc800081a334cc0d08d2c8087182402140c9801a00ea063c133009611b2061d0a904f228941d2861d08320882060c195038902fe20d814500a901fe3ef89528093012403f403f809200fa030c04900c102e6024886e816b012429f40af809218ea056c049166902a602486bc814f012453540a580922c02051c04914e1028602489fc813f0124533409d809226ba04ac0491305024e0248a76812301244ed408f80922962046c049142902260248a2a810b01244a74081809225a203dc0490a7101e60248924804f0ad4013406583563d8202bc13b02f600f413a40538092249419789fc806b00d4487404f809e014c6268259188d014e12f825d1ae5013e6be8d9304b63172026c04900f1003e3058abd001e086a024c185027900de2208c591b4d005e00b804f1ac212fc6674031836620ba00bc04f097a130c6694001800204f2005c055023214ba000c02b0002002c3104011870227dc4f389cd13e9002e01580010016214c5d0814d0b2100060268063006e0ab4335814d020205cc00080110b7a16dc0da862706e22e847f2801705b61c94018401180020534031802b00a60dc45d04001809a018c01b800102b203a433586cd0c1237d454a8049064e12d41da805880030ab433586cd0d1e03ec02b80a9095a01940008ae31ade161403d801080cb1a3c89e80b6806f0d1401b406380160534042404d855a19ac16e82e1009a059417f81dd002d013615682dd00c600ac33580810c1201341898e91222607e4032861b1c3e172a026c0810c120ab46fa800105c201341a2803e81030ab41708345005644f45d085e7002e1bdc106407f82de27ca035c4710b0900ae015813c80cb0ab43358077011e07bc1198ee0805700ac016c305020211f2015c06506060194156866b0d9a00ac34780a901f6015c25681b90d9a0554798808d01fe126c21c402b80d63f8c0dc8fcd00ca00b4180814d1f6200aa016c06b1fc6019423e807f01b600b203fc06501fe1aea035c2ad0cd61b340358055093201c429380570d16057c2b6406b855a19ac366849b01ba01c4293805700d61a2c16d856d08d20b342f3825120ce07f2038c56501c62a52035c2ad0cd61b3402b80b50d16284c234856c80cb0ab433586cd082e053403282dd05c20514093823900aa126c0358df70d521ac402b8a13174216441b88df507ce01ec071406b855a019416e81452075019609f903b029a019409f81670016031c06180679fc60dc2032c13f082e2e847f282530302143a031c23d0e29016e06e8fc4809703fc3114029882200a2021c0830c4100d652b8d7b0582366a018c17302aa0604001402b8426000a012c0f50c6a062a00fcc45100a31c40c88042803b001c09e400599d2371468e8dbf0046001200dc0b30c160222005c0070672242a004c00902960092004c6fd000e25241ba801b0016007c00e87990012252452c89af129e082c53b40258c12001c30e400b803a1e643458bcd0aae002c30480070b6e44e450f862308160fa425080250e99006e19583a70036024200fc6fd1292276a00ec6fd1292276c00e832b000e0e9c00d86fd12920dd4048401b86121824003801a803b002c4a4863b1292299c3458bcd0a76007479d877d0dde081a00ec68b179a14ec4a48937055624244a3401b84da187401580d70249002e00386090c42127c30e85c7001a0e9c34585c9037216944bd8bcd0dfa03e41a683510016154c28582290cb2252400d893312c2256c3d8897e8037017400d84a716b629dc4a78031135d006e48d89d112f202bc530400b800e182430e8621093e171c00683a706a203e43458075179a252c55e86fd118a159c02c8533012a09540128175006900264a58014800f001c0048a94800f002c00d8007003a0dcc033401d80b6) (ReplayFast.packedGroup 5 0x54027809c801f000c10c809f011e024417b809c800b000c00a826300ba002404f80a1015a00140078093163a0112007c091094e17ec108867f0b06023471f80ab1036014c0448e5d227e14b438f4005800602b404f8015000a003c03c80a10d1e025400880930c0e2c740b18089014615c400d401180f202842c1881f0e8e1d3c0428ba9167a022400880a2801f1a3c1a180d3016d002610c800380be04f404f80f90012000c051800f01421f7c2b88089002a005c03c801b8bee10b404240178012000c3ef805f000a01d2007cfe30aba000e54a8fe3036e000c1b4805f03320002001c0a100be005407c80b880030004001811b002d000e000800f1fc6000c00d8e3880070b1403d80af00060c8c6eb4001802a15a407c80010172028200dc6cd158a033c06681fe802f3f8c0618014801f05340078017152a1b342b482c5077601b40578dd6801f05340338017000a15a4007801b1c063e3a00dc0170ad2003c043800100f6054419190f6802f053400d8a951c06021c7768016803705340348e030096053400a8071010e380c05983230d3200040a890f5000a0384018906b06fe20d400f8080802f02cc03e40118b7a070c3058a5100b61bda002c13d0d2e09341a380970d9a01047f1814d03e2182407c801500420234060806b1fa2400c02183c90022015c0288f6102d205b48a380c5007a00dc0578b97000a0dec0244011827a01047f18609004207c41268347012e1b34060806b2006010c01680f9079205340a880111c8a164c31a80af00f600fc135805d006a008c00b838112cd004605d813d00823f8c304802103e209341a380970d9a03040359003008603e41e48a951fa20854046814d0036005429d8151018a038c04581a303ca01ec0578ca907aa004402e40c58aba2da42c283b50fe902ee09e8041064a2a52020c14d049a0d1c04b813d002a18dc3208649026e15ac062836d016601043e58e47017503161268347012e05442c99147002a09341a380970036030e1b880ba80d711c403540c184da187409c89a4801b00743058621161a040c1a8827b001a052c15740bf803a0d344858027029600e47da40bd8d9602fa009c013027902b60568218811709ac0a881a2801f3f8c2b1855d0d92052427f8abd084e003c045814080bf02f409e815900bd02f6004813c817702f405d40bf81be10c402c405f8ab6017a05ec0c11906064c67f407d802a0b142b480ba8097072c776401b8d9a006a01dc01d1579009e0ad80e51e15004e19e8155003a0e8c01d81d503a6052c00981f3018a012c2638f8d065201f415980268173027c04e808f012a06a405140ab8a86))) (q (q (ReplayFast.packedGroup 4 0x140268095219207a42ee877b1e121c6c0448815137e0232005c159012100160518001000a0d34007830100de01540e981d50072002a007c00300020d3401584d2801705fc35d8741045e002a002c001000a179406b813c800b000c10c80850c06000404e8683000a027c00780110bce182c4d180a9011a168402e40118006000406b807709a5003e0018005012a000403c800f0c16035c13180610d9a01641938012801f000c10c80850c06000404e8683015202247048189103a02443b2800f012601fc09e400f80020cf4019879b04c6001c00a40058002007404e800501ae01fc3bb860b012627c40448029034a01e404280030432053c3cd8014800b000c131815900c10006050800102b2000c002895300020244001808504920864301809d0d060aac0078093021a08241bd837f0ecd003e30380cb143e3f444bd802f081602f404140058006254c10c80850c0601e414580050122014c04e8769021a1dec049874f1736287a002c1590003000c4a980a1000600040028219010a003c049809d04121014054860b021a0dec082400f8006086450f8b1d040a02a4202809c8003024434b814d0001001634b8001000a0024050808f016a021404e8405040a287c1048092800b05340484001800608640028263001e000404f808f0382) (ReplayFast.packedGroup 3 0x198c2b884a501620862009c00d00f1004609e8001017e0252006c00d000202fc09e400d8006003c00580050002086404780950d0204f402e8063001a20740528046801f053c02e80110ef61c6c002800100160c5c09e800f0026023440a81e5002a00740004015800600041a8800b062e09e40b480728027000c299837300c9004604e8001001e0d4409e84ab001600142be80110a66098443d809b1fda104401280190fea02641218e6c80230024001809d0002003c1a8801500160c5c3418011011223fc0394011800a02342fa8571058e107c40f85d30109003e09e8001013a009c00180790432017400a800b062e)) (q (ReplayFast.packedGroup 2 0x2400580a7000a000409e805d017e129c10c8091013a025419e80070d0613d40428217103639aa006c00b013d0026005809f00ba000c04e82ab0016029c00285710002198425380090d061fcc3fe881d09e2021404483c100760232005c09d001e023c001805d000a0044009800b048e003418b82b9009a) (ReplayFast.packedGroup 0 0x3001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25812 : (runProg 6 (evenMask 217) (s25812,get4 s25812 0) p25812).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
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
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5956 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5984 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5996 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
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
  have Z6057 := (m.poolC false [6, 27] [48] 0 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6072 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [30, 33] [48] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6571 := (m.poolC false [30, 33] [60] 0 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6681 := (m.poolC false [43, 51] [48] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  intro h31 h48 h62 h64 h77 h78 h87 h91 h106 h112 h118 h120
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u14 := (R u78 Z652 78)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s25812 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3840,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z915,(R Z5645 u62 62),Z915,Z915⟩,⟨(R u4 Z1834 4),Z6630,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u53 Z2820 53)⟩,⟨⟨(R u65 Z213 65),(R Z4548 u62 62),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1151 u31 31),Z5854,(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2025,Z6907,Z2025,Z2025⟩,(R u57 Z3011 57)⟩,⟨⟨(R u78 Z478 78),Z5112,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1433,(R Z6136 u31 31),Z1433,Z1433⟩,⟨(R Z2264 u48 48),Z7197,(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3373⟩,⟨⟨(R u78 Z692 78),(R (R Z5400 u48 48) u112 112),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u64 Z1622 64),Z6426,(R u64 Z1622 64),(R u64 Z1622 64)⟩,⟨Z2581,Z7527,Z2581,Z2581⟩,Z3599⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3885,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z980 4),(R (R Z5725 u48 48) u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1879 53),Z6716,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R (R u120 (R Z2909 u118 118) 120) u128 128)⟩,⟨⟨Z289,(R (R Z4672 u48 48) u112 112),Z289,Z289⟩,⟨(R u120 Z1228 120),Z5982,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R Z2078 u112 112),Z6987,(R Z2078 u112 112),(R Z2078 u112 112)⟩,Z3072⟩,⟨⟨(R u4 Z551 4),(R (R Z5173 u48 48) u112 112),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R Z1473 u13 13) u31 31),Z6206,(R (R Z1473 u13 13) u31 31),(R (R Z1473 u13 13) u31 31)⟩,⟨(R Z2320 u13 13),(R Z7260 u31 31),(R Z2320 u13 13),(R Z2320 u13 13)⟩,Z3427⟩,⟨⟨(R u77 Z734 77),(R (R (R Z5471 u62 62) u91 91) u106 106),(R u77 Z734 77),(R u77 Z734 77)⟩,⟨(R Z1655 u128 128),Z6480,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2662,(R Z7700 u31 31),Z2662,Z2662⟩,Z3690⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R (R Z4228 u48 48) u87 87) u112 112),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1016 68),(R (R (R (R Z5772 u48 48) u62 62) u106 106) u112 112),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1939,Z6788,Z1939,Z1939⟩,(R u121 Z2934 121)⟩,⟨⟨(R u4 Z345 4),Z4951,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1305,Z6036,Z1305,Z1305⟩,⟨Z2151,(R Z7044 u31 31),Z2151,Z2151⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u68 Z589 68),(R (R (R Z5251 u48 48) u87 87) u112 112),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1531,(R Z6316 u31 31),Z1531,Z1531⟩,⟨Z2414,Z7431,Z2414,Z2414⟩,Z3505⟩,⟨⟨Z758,(R Z5519 u62 62),Z758,Z758⟩,⟨Z1736,Z6526,Z1736,Z1736⟩,⟨(R u120 Z2705 120),Z7751,(R u120 Z2705 120),(R u120 Z2705 120)⟩,Z3733⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4394 u48 48) u112 112),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1098,(R (R Z5817 u48 48) u112 112),Z1098,Z1098⟩,⟨(R Z1976 u118 118),Z6842,(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R u57 Z2954 57)⟩,⟨⟨(R u1 Z389 1),(R (R Z5036 u48 48) u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1339,Z6074,Z1339,Z1339⟩,⟨Z2221,Z7124,Z2221,Z2221⟩,(R Z3260 u128 128)⟩,⟨⟨(R u77 Z644 77),(R (R Z5333 u48 48) u112 112),(R u77 Z644 77),(R u77 Z644 77)⟩,⟨Z1582,Z6374,Z1582,Z1582⟩,⟨Z2446,Z7463,Z2446,Z2446⟩,Z3570⟩,⟨⟨(R u65 Z849 65),(R Z5575 u62 62),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1799,(R Z6570 u31 31),Z1799,Z1799⟩,⟨(R u117 Z2742 117),Z7827,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3859,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z935,(R (R (R Z5665 u48 48) u106 106) u112 112),Z935,Z935⟩,⟨(R u68 Z1848 68),Z6646,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u120 (R u117 Z2834 117) 120)⟩,⟨⟨Z228,(R (R (R Z4564 u48 48) u106 106) u112 112),Z228,Z228⟩,⟨Z1182,Z5867,Z1182,Z1182⟩,⟨Z2029,Z6934,Z2029,Z2029⟩,(R u57 Z3015 57)⟩,⟨⟨Z514,Z5122,Z514,Z514⟩,⟨Z1439,Z6154,Z1439,Z1439⟩,⟨Z2276,(R Z7206 u31 31),Z2276,Z2276⟩,Z3382⟩,⟨⟨(R u78 Z698 78),Z5411,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u64 Z1626 64),Z6450,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R Z2607 u118 118),(R Z7588 u31 31),(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3633⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4096 u48 48) u112 112),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z987 4),(R (R Z5735 u48 48) u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1903 117),Z6735,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u57 Z2918 57)⟩,⟨⟨Z304,(R Z4704 u62 62),Z304,Z304⟩,⟨(R u57 Z1242 57),(R Z5996 u31 31),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2095 57),Z6997,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3088⟩,⟨⟨(R u4 Z560 4),(R Z5185 u62 62),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1495,Z6218,Z1495,Z1495⟩,⟨(R u77 Z2336 77),Z7266,(R u77 Z2336 77),(R u77 Z2336 77)⟩,Z3463⟩,⟨⟨Z740,(R (R (R Z5488 u48 48) u91 91) u112 112),Z740,Z740⟩,⟨(R u1 Z1663 1),Z6493,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2669,Z7719,Z2669,Z2669⟩,Z3707⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4254 u91 91),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1038 53),(R (R Z5781 u62 62) u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1951,Z6801,Z1951,Z1951⟩,(R u121 Z2938 121)⟩,⟨⟨(R u4 Z352 4),Z4973,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1315,Z6050,Z1315,Z1315⟩,⟨Z2189,Z7071,Z2189,Z2189⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u78 (R u77 Z626 77) 78),(R (R (R Z5285 u48 48) u87 87) u112 112),(R u78 (R u77 Z626 77) 78),(R u78 (R u77 Z626 77) 78)⟩,⟨Z1535,Z6329,Z1535,Z1535⟩,⟨Z2418,Z7441,Z2418,Z2418⟩,Z3534⟩,⟨⟨(R (R Z781 u14 14) u48 48),(R (R (R Z5544 u48 48) u106 106) u112 112),(R (R Z781 u14 14) u48 48),(R (R Z781 u14 14) u48 48)⟩,⟨Z1761,Z6538,Z1761,Z1761⟩,⟨(R u120 Z2710 120),(R Z7771 u31 31),(R u120 Z2710 120),(R u120 Z2710 120)⟩,Z3739⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4436,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1113,(R (R Z5822 u48 48) u112 112),Z1113,Z1113⟩,⟨Z1986,(R Z6852 u31 31),Z1986,Z1986⟩,(R u121 Z2974 121)⟩,⟨⟨(R u77 (R u65 Z418 65) 77),(R (R Z5041 u48 48) u112 112),(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨(R Z1364 u31 31),Z6086,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2228,Z7133,Z2228,Z2228⟩,(R u64 (R (R (R Z3290 u48 48) u56 56) u62 62) 64)⟩,⟨⟨(R u78 (R u77 Z680 77) 78),(R Z5350 u62 62),(R u78 (R u77 Z680 77) 78),(R u78 (R u77 Z680 77) 78)⟩,⟨(R (R Z1600 u87 87) u91 91),Z6392,(R (R Z1600 u87 87) u91 91),(R (R Z1600 u87 87) u91 91)⟩,⟨(R Z2450 u112 112),Z7475,(R Z2450 u112 112),(R Z2450 u112 112)⟩,Z3579⟩,⟨⟨Z882,Z5595,Z882,Z882⟩,⟨Z1813,(R Z6580 u31 31),Z1813,Z1813⟩,(R u117 Z2747 117),Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z966 u87 87),(R (R Z5688 u48 48) u112 112),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u68 Z1857 68),Z6674,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u117 Z2846 117)⟩,⟨⟨(R Z253 u14 14),(R (R Z4622 u48 48) u112 112),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R Z1207 u56 56),Z5939,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R (R Z2055 u48 48) u56 56),Z6940,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,(R u121 Z3036 121)⟩,⟨⟨Z526,(R Z5146 u62 62),Z526,Z526⟩,⟨(R Z1444 u91 91),Z6174,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R (R Z2291 u106 106) u112 112),Z7238,(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,Z3413⟩,⟨⟨Z712,(R (R (R Z5436 u48 48) u91 91) u112 112),Z712,Z712⟩,⟨Z1637,Z6462,Z1637,Z1637⟩,⟨Z2623,(R Z7603 u31 31),Z2623,Z2623⟩,Z3644⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4128,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1002 68),(R Z5752 u62 62),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1911 117),(R Z6755 u31 31),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u57 Z2926 57)⟩,⟨⟨(R Z330 u87 87),Z4728,(R Z330 u87 87),(R Z330 u87 87)⟩,⟨(R u121 Z1271 121),Z6010,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2126 121),(R Z7006 u31 31),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3098⟩,⟨⟨(R u4 Z566 4),(R (R Z5198 u87 87) u106 106),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1505,Z6298,Z1505,Z1505⟩,⟨Z2382,Z7278,Z2382,Z2382⟩,Z3470⟩,⟨⟨(R u77 Z744 77),(R (R (R Z5493 u48 48) u91 91) u112 112),(R u77 Z744 77),(R u77 Z744 77)⟩,⟨(R u65 Z1698 65),Z6502,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2692 u56 56),(R Z7736 u31 31),(R Z2692 u56 56),(R Z2692 u56 56)⟩,Z3718⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4294,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 Z1067 117),(R Z5794 u62 62),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1961,Z6829,Z1961,Z1961⟩,(R u121 Z2942 121)⟩,⟨⟨(R u68 Z366 68),(R Z4989 u62 62),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1325,Z6057,Z1325,Z1325⟩,⟨Z2198,Z7076,Z2198,Z2198⟩,(R (R Z3206 u118 118) u128 128)⟩,⟨⟨(R u78 (R u77 Z631 77) 78),(R (R (R Z5297 u48 48) u87 87) u112 112),(R u78 (R u77 Z631 77) 78),(R u78 (R u77 Z631 77) 78)⟩,⟨(R u78 Z1540 78),Z6340,(R u78 Z1540 78),(R u78 Z1540 78)⟩,⟨Z2438,Z7450,Z2438,Z2438⟩,Z3542⟩,⟨⟨Z790,(R (R Z5559 u48 48) u112 112),Z790,Z790⟩,⟨Z1765,Z6548,Z1765,Z1765⟩,⟨(R u53 Z2725 53),(R Z7783 u31 31),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3775⟩⟩,⟨⟨⟨Z175,Z4452,Z175,Z175⟩,⟨(R Z1124 u118 118),(R (R (R Z5841 u48 48) u62 62) u112 112),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2005,Z6884,Z2005,Z2005⟩,(R u121 Z2981 121)⟩,⟨⟨(R u77 (R u65 Z430 65) 77),Z5076,(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨Z1398,Z6094,Z1398,Z1398⟩,⟨Z2236,(R Z7140 u31 31),Z2236,Z2236⟩,Z3339⟩,⟨⟨(R u78 (R u77 Z684 77) 78),(R (R (R Z5375 u48 48) u106 106) u112 112),(R u78 (R u77 Z684 77) 78),(R u78 (R u77 Z684 77) 78)⟩,⟨(R (R Z1604 u87 87) u91 91),Z6406,(R (R Z1604 u87 87) u91 91),(R (R Z1604 u87 87) u91 91)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7502,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3586⟩,⟨⟨Z897,(R (R Z5618 u48 48) u112 112),Z897,Z897⟩,⟨Z1817,(R Z6589 u31 31),Z1817,Z1817⟩,(R u117 Z2751 117),Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3881,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z970,(R (R (R Z5710 u48 48) u106 106) u112 112),Z970,Z970⟩,⟨(R u68 Z1863 68),Z6690,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u120 Z2904 120)⟩,⟨⟨(R u78 Z269 78),(R (R Z4656 u48 48) u112 112),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1222,Z5962,Z1222,Z1222⟩,⟨(R u120 Z2062 120),Z6960,(R u120 Z2062 120),(R u120 Z2062 120)⟩,(R u64 Z3057 64)⟩,⟨⟨(R Z544 u91 91),(R (R Z5158 u48 48) u112 112),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R Z1469 u31 31),Z6188,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2295,Z7245,Z2295,Z2295⟩,Z3420⟩,⟨⟨(R (R Z729 u13 13) u31 31),(R Z5449 u91 91),(R (R Z729 u13 13) u31 31),(R (R Z729 u13 13) u31 31)⟩,⟨Z1644,Z6470,Z1644,Z1644⟩,⟨Z2648,Z7689,Z2648,Z2648⟩,Z3675⟩⟩,⟨⟨⟨Z88,Z4186,Z88,Z88⟩,⟨(R u68 Z1010 68),(R (R (R Z5761 u48 48) u106 106) u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1919,Z6760,Z1919,Z1919⟩,(R u121 Z2930 121)⟩,⟨⟨(R u4 Z335 4),(R Z4919 u62 62),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1288,Z6022,Z1288,Z1288⟩,⟨Z2138,Z7023,Z2138,Z2138⟩,Z3102⟩,⟨⟨(R u68 Z581 68),(R (R (R Z5228 u48 48) u87 87) u112 112),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1527,Z6306,Z1527,Z1527⟩,⟨(R (R Z2395 u106 106) u112 112),Z7398,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,Z3489⟩,⟨⟨Z748,(R (R Z5501 u62 62) u91 91),Z748,Z748⟩,⟨Z1712,Z6514,Z1712,Z1712⟩,⟨(R u120 Z2698 120),Z7743,(R u120 Z2698 120),(R u120 Z2698 120)⟩,Z3726⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4350 u91 91),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1087,(R (R (R Z5800 u48 48) u62 62) u112 112),Z1087,Z1087⟩,⟨(R Z1971 u118 118),Z6835,(R Z1971 u118 118),(R Z1971 u118 118)⟩,Z2946⟩,⟨⟨(R u68 Z377 68),(R (R (R Z5014 u48 48) u106 106) u112 112),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1335,Z6064,Z1335,Z1335⟩,⟨Z2216,(R Z7086 u31 31),Z2216,Z2216⟩,(R Z3237 u31 31)⟩,⟨⟨(R u78 (R u77 Z635 77) 78),(R (R Z5317 u91 91) u106 106),(R u78 (R u77 Z635 77) 78),(R u78 (R u77 Z635 77) 78)⟩,⟨Z1544,Z6362,Z1544,Z1544⟩,⟨Z2442,(R Z7456 u31 31),Z2442,Z2442⟩,Z3550⟩,⟨⟨(R u1 Z814 1),(R (R Z5569 u48 48) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1787,Z6554,Z1787,Z1787⟩,⟨(R u53 Z2731 53),Z7797,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3782⟩⟩,⟨⟨⟨(R u77 (R u65 Z206 65) 77),Z4472,(R u77 (R u65 Z206 65) 77),(R u77 (R u65 Z206 65) 77)⟩,⟨(R Z1128 u118 118),(R (R Z5846 u48 48) u112 112),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2012,Z6898,Z2012,Z2012⟩,(R u57 Z3001 57)⟩,⟨⟨(R Z462 u14 14),(R Z5086 u62 62),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1418,Z6118,Z1418,Z1418⟩,⟨Z2240,Z7190,Z2240,Z2240⟩,Z3353⟩,⟨⟨(R u78 (R u77 Z688 77) 78),(R (R Z5390 u48 48) u112 112),(R u78 (R u77 Z688 77) 78),(R u78 (R u77 Z688 77) 78)⟩,⟨Z1618,(R Z6414 u31 31),Z1618,Z1618⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7513 u31 31),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3593⟩,⟨⟨Z908,(R (R Z5633 u48 48) u112 112),Z908,Z908⟩,⟨(R u4 Z1827 4),Z6614,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u53 Z2763 53),Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3841,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z916,Z5646,Z916,Z916⟩,⟨(R u4 Z1836 4),Z6634,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u53 Z2821 53)⟩,⟨⟨(R u65 Z214 65),(R (R (R Z4561 u48 48) u106 106) u112 112),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1153 u31 31),(R Z5855 u62 62),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2026,(R Z6908 u31 31),Z2026,Z2026⟩,(R u57 Z3012 57)⟩,⟨⟨(R Z490 u106 106),(R Z5113 u62 62),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1435,Z6138,Z1435,Z1435⟩,⟨Z2266,Z7198,Z2266,Z2266⟩,Z3375⟩,⟨⟨(R u78 Z693 78),(R (R (R Z5401 u48 48) u62 62) u112 112),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1623,Z6430,Z1623,Z1623⟩,⟨Z2582,(R Z7531 u31 31),Z2582,Z2582⟩,Z3603⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3886,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z982 4),(R Z5730 u62 62),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 Z1881 53),Z6725,(R u53 Z1881 53),(R u53 Z1881 53)⟩,(R (R u120 (R Z2911 u118 118) 120) u128 128)⟩,⟨⟨Z301,Z4674,Z301,Z301⟩,⟨(R Z1229 u87 87),Z5984,(R Z1229 u87 87),(R Z1229 u87 87)⟩,⟨Z2083,Z6989,Z2083,Z2083⟩,Z3076⟩,⟨⟨(R u4 Z554 4),(R (R Z5175 u48 48) u112 112),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u77 Z1476 77),Z6210,(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨(R Z2321 u13 13),(R Z7261 u31 31),(R Z2321 u13 13),(R Z2321 u13 13)⟩,Z3428⟩,⟨⟨Z736,(R (R (R Z5474 u48 48) u91 91) u112 112),Z736,Z736⟩,⟨(R Z1656 u128 128),Z6482,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2665,(R Z7701 u31 31),Z2665,Z2665⟩,Z3691⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4244 u87 87),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1023,(R (R (R Z5773 u48 48) u106 106) u112 112),Z1023,Z1023⟩,⟨Z1942,Z6789,Z1942,Z1942⟩,(R u121 Z2935 121)⟩,⟨⟨(R u4 Z346 4),(R (R (R Z4959 u48 48) u91 91) u112 112),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1310,Z6042,Z1310,Z1310⟩,⟨Z2154,Z7047,Z2154,Z2154⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u68 Z590 68),(R (R (R Z5261 u48 48) u87 87) u112 112),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u78 Z1532 78),Z6318,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2415,Z7434,Z2415,Z2415⟩,Z3527⟩,⟨⟨Z766,(R (R Z5525 u48 48) u112 112),Z766,Z766⟩,⟨Z1744,(R Z6533 u31 31),Z1744,Z1744⟩,⟨Z2706,Z7756,Z2706,Z2706⟩,Z3735⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4396 u48 48) u112 112),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1100,(R (R Z5818 u48 48) u112 112),Z1100,Z1100⟩,⟨Z1977,Z6843,Z1977,Z1977⟩,(R u57 Z2955 57)⟩,⟨⟨(R u1 Z395 1),(R (R Z5037 u48 48) u112 112),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1340,Z6076,Z1340,Z1340⟩,⟨Z2222,(R Z7128 u31 31),Z2222,Z2222⟩,(R Z3261 u128 128)⟩,⟨⟨(R u77 Z645 77),Z5337,(R u77 Z645 77),(R u77 Z645 77)⟩,⟨Z1583,Z6378,Z1583,Z1583⟩,⟨Z2447,Z7464,Z2447,Z2447⟩,Z3574⟩,⟨⟨Z859,(R Z5584 u62 62),Z859,Z859⟩,⟨Z1802,(R Z6571 u31 31),Z1802,Z1802⟩,⟨(R u117 Z2743 117),Z7837,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3860,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z940,(R (R Z5673 u48 48) u112 112),Z940,Z940⟩,⟨(R u68 Z1851 68),Z6654,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u120 (R u117 Z2835 117) 120)⟩,⟨⟨Z244,(R Z4572 u106 106),Z244,Z244⟩,⟨Z1184,(R Z5868 u62 62),Z1184,Z1184⟩,⟨Z2030,Z6935,Z2030,Z2030⟩,(R u121 Z3026 121)⟩,⟨⟨Z515,(R Z5125 u62 62),Z515,Z515⟩,⟨(R Z1441 u91 91),Z6158,(R Z1441 u91 91),(R Z1441 u91 91)⟩,⟨Z2278,Z7216,Z2278,Z2278⟩,Z3384⟩,⟨⟨(R u78 Z704 78),(R Z5417 u62 62),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1633,Z6452,Z1633,Z1633⟩,⟨(R Z2608 u118 118),Z7594,(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3637⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4104,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z989 4),(R (R (R Z5736 u48 48) u62 62) u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1905 117),Z6740,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u57 Z2920 57)⟩,⟨⟨Z316,Z4706,Z316,Z316⟩,⟨(R u57 Z1248 57),Z5998,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2121 121),Z6998,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3092⟩,⟨⟨(R u4 Z561 4),Z5186,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1500,Z6222,Z1500,Z1500⟩,⟨Z2342,Z7267,Z2342,Z2342⟩,Z3465⟩,⟨⟨Z741,(R (R (R Z5489 u48 48) u91 91) u112 112),Z741,Z741⟩,⟨(R u65 Z1689 65),Z6494,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2680,(R Z7733 u31 31),Z2680,Z2680⟩,Z3710⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4286 u48 48) u112 112),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1056 117),(R Z5782 u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1952,Z6808,Z1952,Z1952⟩,(R u121 Z2939 121)⟩,⟨⟨(R u4 Z353 4),Z4976,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1317,Z6052,Z1317,Z1317⟩,⟨Z2193,Z7072,Z2193,Z2193⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u78 (R u77 Z627 77) 78),(R (R (R Z5292 u48 48) u87 87) u112 112),(R u78 (R u77 Z627 77) 78),(R u78 (R u77 Z627 77) 78)⟩,⟨(R u78 Z1536 78),Z6330,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2419,(R Z7444 u31 31),Z2419,Z2419⟩,Z3538⟩,⟨⟨(R (R Z782 u14 14) u48 48),(R (R Z5549 u62 62) u106 106),(R (R Z782 u14 14) u48 48),(R (R Z782 u14 14) u48 48)⟩,⟨(R Z1762 u106 106),Z6542,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2716,(R Z7772 u31 31),Z2716,Z2716⟩,Z3741⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4440,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1114,(R Z5837 u62 62),Z1114,Z1114⟩,⟨Z1995,Z6860,Z1995,Z1995⟩,(R u121 Z2976 121)⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5066 u48 48) u87 87) u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1367 u31 31),Z6088,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2232,Z7134,Z2232,Z2232⟩,Z3331⟩,⟨⟨(R u78 (R u77 Z681 77) 78),(R (R Z5356 u48 48) u112 112),(R u78 (R u77 Z681 77) 78),(R u78 (R u77 Z681 77) 78)⟩,⟨(R (R Z1601 u87 87) u91 91),Z6394,(R (R Z1601 u87 87) u91 91),(R (R Z1601 u87 87) u91 91)⟩,⟨(R Z2451 u112 112),Z7479,(R Z2451 u112 112),(R Z2451 u112 112)⟩,Z3582⟩,⟨⟨Z885,(R (R Z5601 u48 48) u112 112),Z885,Z885⟩,⟨Z1814,(R Z6581 u31 31),Z1814,Z1814⟩,(R u117 Z2748 117),Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3868,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z967 u91 91),(R (R Z5690 u48 48) u112 112),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1859 68),Z6678,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u120 Z2891 120)⟩,⟨⟨(R Z254 u14 14),(R (R Z4624 u48 48) u112 112),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R Z1208 u56 56),Z5954,(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨(R (R Z2056 u48 48) u56 56),Z6941,(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,(R u121 Z3037 121)⟩,⟨⟨(R Z540 u91 91),(R Z5148 u106 106),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R Z1445 u91 91),Z6178,(R Z1445 u91 91),(R Z1445 u91 91)⟩,⟨(R Z2292 u106 106),(R Z7239 u31 31),(R Z2292 u106 106),(R Z2292 u106 106)⟩,Z3415⟩,⟨⟨Z714,(R (R Z5441 u62 62) u91 91),Z714,Z714⟩,⟨Z1638,Z6464,Z1638,Z1638⟩,⟨Z2634,(R Z7643 u31 31),Z2634,Z2634⟩,Z3647⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4152 u106 106),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1004 68),(R (R (R Z5754 u48 48) u106 106) u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1913 117),Z6756,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u57 Z2927 57)⟩,⟨⟨(R Z332 u87 87),(R Z4732 u62 62),(R Z332 u87 87),(R Z332 u87 87)⟩,⟨(R u121 Z1279 121),Z6014,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2128 121),Z7011,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R Z3099 u128 128)⟩,⟨⟨(R u68 Z574 68),(R (R (R Z5201 u48 48) u87 87) u112 112),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1511,Z6302,Z1511,Z1511⟩,⟨(R u78 Z2383 78),Z7279,(R u78 Z2383 78),(R u78 Z2383 78)⟩,Z3471⟩,⟨⟨(R u77 Z745 77),(R Z5494 u91 91),(R u77 Z745 77),(R u77 Z745 77)⟩,⟨(R u65 Z1700 65),Z6506,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u120 Z2693 120),(R Z7737 u31 31),(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3719⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4308 u62 62),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 Z1069 117),(R (R Z5796 u48 48) u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1963,(R Z6830 u31 31),Z1963,Z1963⟩,(R u121 Z2943 121)⟩,⟨⟨(R u68 Z367 68),(R (R Z4995 u48 48) u112 112),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1326,Z6058,Z1326,Z1326⟩,⟨Z2207,Z7077,Z2207,Z2207⟩,(R (R Z3208 u118 118) u128 128)⟩,⟨⟨(R u78 (R u77 Z632 77) 78),(R (R Z5305 u62 62) u87 87),(R u78 (R u77 Z632 77) 78),(R u78 (R u77 Z632 77) 78)⟩,⟨Z1541,Z6342,Z1541,Z1541⟩,⟨Z2439,(R Z7453 u31 31),Z2439,Z2439⟩,Z3543⟩,⟨⟨(R u78 Z796 78),(R Z5564 u62 62),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨Z1770,Z6549,Z1770,Z1770⟩,⟨(R u53 Z2726 53),(R Z7787 u31 31),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3776⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4464 u62 62),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1125 u118 118),(R (R Z5842 u48 48) u112 112),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2008,Z6886,Z2008,Z2008⟩,(R Z2998 u106 106)⟩,⟨⟨(R u77 (R u65 Z431 65) 77),(R Z5078 u106 106),(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨Z1401,Z6102,Z1401,Z1401⟩,⟨Z2237,(R Z7141 u31 31),Z2237,Z2237⟩,Z3341⟩,⟨⟨(R u78 (R u77 Z685 77) 78),(R Z5376 u106 106),(R u78 (R u77 Z685 77) 78),(R u78 (R u77 Z685 77) 78)⟩,⟨(R (R Z1605 u87 87) u91 91),Z6408,(R (R Z1605 u87 87) u91 91),(R (R Z1605 u87 87) u91 91)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7503 u31 31),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3587⟩,⟨⟨Z899,(R Z5623 u62 62),Z899,Z899⟩,⟨Z1818,Z6602,Z1818,Z1818⟩,(R (R u117 Z2752 117) u118 118),Z3809⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3882,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z973 4),(R (R Z5715 u62 62) u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1864 68),Z6692,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R (R u120 (R Z2906 u118 118) 120) u128 128)⟩,⟨⟨(R u78 Z274 78),(R (R (R Z4666 u48 48) u62 62) u112 112),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u120 Z1223 120),Z5970,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u120 Z2066 120),(R Z6973 u31 31),(R u120 Z2066 120),(R u120 Z2066 120)⟩,(R u64 Z3069 64)⟩,⟨⟨(R Z545 u91 91),(R (R Z5165 u48 48) u112 112),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R (R Z1470 u13 13) u31 31),Z6194,(R (R Z1470 u13 13) u31 31),(R (R Z1470 u13 13) u31 31)⟩,⟨Z2316,(R Z7248 u31 31),Z2316,Z2316⟩,Z3422⟩,⟨⟨(R (R Z731 u13 13) u31 31),(R (R (R Z5457 u48 48) u91 91) u112 112),(R (R Z731 u13 13) u31 31),(R (R Z731 u13 13) u31 31)⟩,⟨Z1646,Z6473,Z1646,Z1646⟩,⟨Z2649,Z7693,Z2649,Z2649⟩,Z3677⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4188,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1012 68),(R (R (R Z5768 u48 48) u106 106) u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1924,Z6761,Z1924,Z1924⟩,(R u121 Z2931 121)⟩,⟨⟨(R u4 Z339 4),Z4938,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1299,Z6030,Z1299,Z1299⟩,⟨Z2140,Z7031,Z2140,Z2140⟩,(R Z3103 u128 128)⟩,⟨⟨(R u68 Z583 68),(R (R Z5233 u62 62) u87 87),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1528,Z6310,Z1528,Z1528⟩,⟨Z2401,Z7407,Z2401,Z2401⟩,Z3493⟩,⟨⟨Z750,(R Z5507 u91 91),Z750,Z750⟩,⟨Z1726,Z6515,Z1726,Z1726⟩,⟨(R u120 Z2699 120),Z7744,(R u120 Z2699 120),(R u120 Z2699 120)⟩,Z3727⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4352 u91 91),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1088,(R (R Z5801 u48 48) u112 112),Z1088,Z1088⟩,⟨(R Z1973 u118 118),Z6836,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u68 Z378 68),(R (R Z5019 u62 62) u106 106),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1336,(R Z6068 u31 31),Z1336,Z1336⟩,⟨Z2217,Z7091,Z2217,Z2217⟩,Z3256⟩,⟨⟨(R u77 Z637 77),(R (R (R Z5320 u48 48) u91 91) u112 112),(R u77 Z637 77),(R u77 Z637 77)⟩,⟨(R u78 Z1545 78),Z6364,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2443,(R Z7457 u31 31),Z2443,Z2443⟩,Z3563⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5570 u48 48) u62 62) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1788,Z6562,Z1788,Z1788⟩,⟨(R u53 Z2732 53),Z7805,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z4486 u48 48) u112 112),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1132,(R (R (R Z5850 u48 48) u62 62) u112 112),Z1132,Z1132⟩,⟨Z2014,Z6904,Z2014,Z2014⟩,(R u57 Z3002 57)⟩,⟨⟨(R Z466 u14 14),(R (R (R Z5095 u48 48) u91 91) u112 112),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1419,Z6122,Z1419,Z1419⟩,⟨Z2241,Z7191,Z2241,Z2241⟩,Z3355⟩,⟨⟨(R u78 Z689 78),(R Z5395 u62 62),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u64 Z1619 64),(R Z6416 u31 31),(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7518,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3594⟩,⟨⟨Z911,(R (R Z5635 u48 48) u112 112),Z911,Z911⟩,⟨(R u4 Z1828 4),Z6618,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u53 Z2817 53),Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3854,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z917,(R (R Z5656 u48 48) u112 112),Z917,Z917⟩,⟨(R u4 Z1837 4),Z6638,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u53 Z2822 53)⟩,⟨⟨(R u77 (R u65 Z218 65) 77),(R (R (R Z4562 u48 48) u106 106) u112 112),(R u77 (R u65 Z218 65) 77),(R u77 (R u65 Z218 65) 77)⟩,⟨(R Z1154 u31 31),Z5856,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2027,Z6913,Z2027,Z2027⟩,(R u57 Z3013 57)⟩,⟨⟨Z493,(R (R Z5120 u48 48) u112 112),Z493,Z493⟩,⟨Z1436,Z6142,Z1436,Z1436⟩,⟨(R Z2267 u48 48),Z7202,(R Z2267 u48 48),(R Z2267 u48 48)⟩,Z3378⟩,⟨⟨(R u78 Z694 78),(R (R Z5402 u48 48) u112 112),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u64 Z1624 64),Z6434,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨Z2585,(R Z7535 u31 31),Z2585,Z2585⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3887,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z984 4),(R (R Z5732 u48 48) u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u53 Z1885 53),Z6731,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u57 Z2914 57)⟩,⟨⟨Z302,Z4676,Z302,Z302⟩,⟨Z1235,Z5986,Z1235,Z1235⟩,⟨(R u57 Z2086 57),(R Z6992 u31 31),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3086⟩,⟨⟨(R u4 Z555 4),(R (R (R Z5176 u48 48) u62 62) u112 112),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u77 Z1485 77),Z6213,(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨(R u77 Z2325 77),(R Z7262 u31 31),(R u77 Z2325 77),(R u77 Z2325 77)⟩,Z3430⟩,⟨⟨Z737,(R (R Z5479 u62 62) u91 91),Z737,Z737⟩,⟨(R Z1657 u128 128),Z6484,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2666,Z7706,Z2666,Z2666⟩,Z3692⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4248 u62 62) u87 87),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1027 53),(R (R Z5777 u62 62) u106 106),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1945,Z6790,Z1945,Z1945⟩,(R u121 Z2936 121)⟩,⟨⟨(R u4 Z347 4),(R Z4960 u91 91),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1311,Z6044,Z1311,Z1311⟩,⟨Z2157,Z7048,Z2157,Z2157⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u68 Z592 68),(R (R (R (R Z5270 u48 48) u87 87) u106 106) u112 112),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1533,Z6322,Z1533,Z1533⟩,⟨Z2416,Z7436,Z2416,Z2416⟩,Z3530⟩,⟨⟨(R Z779 u14 14),(R Z5530 u62 62),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1750,(R Z6534 u31 31),Z1750,Z1750⟩,⟨Z2707,Z7759,Z2707,Z2707⟩,Z3737⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4416 u62 62),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1103,(R (R Z5820 u48 48) u112 112),Z1103,Z1103⟩,⟨Z1982,Z6845,Z1982,Z1982⟩,(R u57 Z2956 57)⟩,⟨⟨(R u1 Z396 1),(R (R Z5039 u48 48) u112 112),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1349,Z6078,Z1349,Z1349⟩,⟨Z2224,Z7129,Z2224,Z2224⟩,Z3263⟩,⟨⟨(R u77 Z651 77),(R Z5338 u62 62),(R u77 Z651 77),(R u77 Z651 77)⟩,⟨Z1589,Z6382,Z1589,Z1589⟩,⟨(R Z2448 u112 112),Z7469,(R Z2448 u112 112),(R Z2448 u112 112)⟩,Z3575⟩,⟨⟨Z864,(R Z5586 u62 62),Z864,Z864⟩,⟨Z1805,(R Z6572 u31 31),Z1805,Z1805⟩,(R u117 Z2744 117),Z3794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3861,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z941,(R (R Z5680 u48 48) u112 112),Z941,Z941⟩,⟨(R u68 Z1853 68),Z6658,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u117 Z2843 117)⟩,⟨⟨(R Z249 u14 14),(R (R Z4596 u48 48) u112 112),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1203,(R Z5872 u62 62),Z1203,Z1203⟩,⟨(R Z2052 u48 48),Z6936,(R Z2052 u48 48),(R Z2052 u48 48)⟩,(R u121 Z3027 121)⟩,⟨⟨Z517,(R (R Z5131 u48 48) u112 112),Z517,Z517⟩,⟨(R Z1442 u91 91),Z6160,(R Z1442 u91 91),(R Z1442 u91 91)⟩,⟨(R (R Z2289 u106 106) u112 112),(R Z7229 u31 31),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,Z3385⟩,⟨⟨Z705,(R (R (R Z5424 u48 48) u91 91) u112 112),Z705,Z705⟩,⟨Z1634,Z6454,Z1634,Z1634⟩,⟨(R Z2611 u118 118),(R Z7600 u31 31),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3641⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4116 u62 62),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z990 4),(R (R Z5737 u48 48) u112 112),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1907 117),Z6745,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u57 Z2921 57)⟩,⟨⟨(R Z328 u87 87),Z4708,(R Z328 u87 87),(R Z328 u87 87)⟩,⟨(R u121 Z1268 121),Z6002,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2123 121),(R Z7001 u31 31),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3093⟩,⟨⟨(R u4 Z563 4),(R Z5192 u62 62),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1501,Z6226,Z1501,Z1501⟩,⟨Z2348,Z7268,Z2348,Z2348⟩,Z3467⟩,⟨⟨(R u77 Z742 77),(R (R (R Z5491 u48 48) u91 91) u112 112),(R u77 Z742 77),(R u77 Z742 77)⟩,⟨(R u65 Z1692 65),(R Z6497 u31 31),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2690,(R Z7734 u31 31),Z2690,Z2690⟩,Z3712⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4288 u48 48) u112 112),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 Z1058 117),(R Z5787 u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1954,(R Z6820 u31 31),Z1954,Z1954⟩,(R u121 Z2940 121)⟩,⟨⟨(R u68 Z361 68),(R Z4977 u62 62),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1319,Z6054,Z1319,Z1319⟩,⟨Z2194,(R Z7073 u31 31),Z2194,Z2194⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u78 (R u77 Z628 77) 78),(R (R (R Z5295 u48 48) u87 87) u112 112),(R u78 (R u77 Z628 77) 78),(R u78 (R u77 Z628 77) 78)⟩,⟨(R u78 Z1538 78),Z6334,(R u78 Z1538 78),(R u78 Z1538 78)⟩,⟨Z2420,Z7448,Z2420,Z2420⟩,Z3539⟩,⟨⟨(R (R Z784 u14 14) u48 48),(R (R Z5552 u48 48) u112 112),(R (R Z784 u14 14) u48 48),(R (R Z784 u14 14) u48 48)⟩,⟨(R Z1763 u106 106),Z6544,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u53 Z2722 53),(R Z7774 u31 31),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3756⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4442 u48 48) u112 112),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1116,(R (R Z5838 u48 48) u112 112),Z1116,Z1116⟩,⟨Z2001,Z6871,Z2001,Z2001⟩,(R u121 Z2977 121)⟩,⟨⟨(R u65 Z422 65),(R (R Z5071 u62 62) u87 87),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1394,Z6090,Z1394,Z1394⟩,⟨Z2233,(R Z7137 u31 31),Z2233,Z2233⟩,Z3333⟩,⟨⟨(R u78 (R u77 Z682 77) 78),(R (R Z5366 u48 48) u112 112),(R u78 (R u77 Z682 77) 78),(R u78 (R u77 Z682 77) 78)⟩,⟨(R Z1602 u91 91),Z6402,(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R Z2452 u112 112),Z7483,(R Z2452 u112 112),(R Z2452 u112 112)⟩,Z3583⟩,⟨⟨Z888,(R (R (R Z5610 u48 48) u106 106) u112 112),Z888,Z888⟩,⟨Z1815,(R Z6584 u31 31),Z1815,Z1815⟩,(R u117 Z2749 117),Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3875,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z968 u87 87) u91 91),(R (R (R Z5691 u48 48) u62 62) u112 112),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨(R u68 Z1860 68),Z6681,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u120 Z2892 120)⟩,⟨⟨(R u78 Z263 78),(R (R Z4650 u48 48) u112 112),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1219,Z5956,Z1219,Z1219⟩,⟨(R u120 Z2059 120),Z6942,(R u120 Z2059 120),(R u120 Z2059 120)⟩,(R u121 Z3039 121)⟩,⟨⟨Z541,(R (R (R Z5150 u48 48) u106 106) u112 112),Z541,Z541⟩,⟨Z1446,Z6182,Z1446,Z1446⟩,⟨(R Z2293 u112 112),Z7243,(R Z2293 u112 112),(R Z2293 u112 112)⟩,Z3417⟩,⟨⟨Z723,(R Z5442 u91 91),Z723,Z723⟩,⟨Z1640,Z6466,Z1640,Z1640⟩,⟨Z2635,Z7647,Z2635,Z2635⟩,Z3649⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4162 u48 48) u112 112),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1006 68),(R Z5755 u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1914 117),Z6758,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u57 Z2928 57)⟩,⟨⟨(R Z333 u87 87),Z4907,(R Z333 u87 87),(R Z333 u87 87)⟩,⟨(R u121 Z1280 121),Z6018,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2131 u106 106),Z7018,(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R Z3100 u128 128)⟩,⟨⟨(R u68 Z577 68),(R (R (R (R Z5215 u48 48) u87 87) u91 91) u112 112),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1521 u14 14),Z6304,(R Z1521 u14 14),(R Z1521 u14 14)⟩,⟨(R u78 Z2384 78),Z7280,(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3472⟩,⟨⟨(R u77 Z746 77),(R Z5496 u91 91),(R u77 Z746 77),(R u77 Z746 77)⟩,⟨(R u65 Z1703 65),Z6510,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2694,(R Z7738 u31 31),Z2694,Z2694⟩,Z3721⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R (R Z4344 u48 48) u91 91) u112 112),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z1070 u87 87),(R (R Z5797 u48 48) u112 112),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z1965,Z6831,Z1965,Z1965⟩,(R u121 Z2944 121)⟩,⟨⟨(R u68 Z372 68),(R (R Z5005 u48 48) u112 112),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1328,Z6060,Z1328,Z1328⟩,⟨Z2210,Z7078,Z2210,Z2210⟩,(R Z3209 u118 118)⟩,⟨⟨(R u78 (R u77 Z633 77) 78),(R Z5311 u87 87),(R u78 (R u77 Z633 77) 78),(R u78 (R u77 Z633 77) 78)⟩,⟨(R u78 Z1542 78),Z6350,(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨Z2440,(R Z7454 u31 31),Z2440,Z2440⟩,Z3546⟩,⟨⟨(R u78 Z798 78),(R (R Z5566 u48 48) u112 112),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1773,Z6550,Z1773,Z1773⟩,⟨(R u53 Z2728 53),(R Z7788 u31 31),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3778⟩⟩,⟨⟨⟨(R u1 Z188 1),Z4466,(R u1 Z188 1),(R u1 Z188 1)⟩,⟨(R Z1126 u118 118),(R (R Z5844 u48 48) u112 112),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2010,(R Z6892 u31 31),Z2010,Z2010⟩,Z2999⟩,⟨⟨Z440,Z5080,Z440,Z440⟩,⟨Z1407,Z6110,Z1407,Z1407⟩,⟨Z2238,(R Z7142 u31 31),Z2238,Z2238⟩,Z3351⟩,⟨⟨(R u78 (R u77 Z686 77) 78),(R (R Z5383 u48 48) u112 112),(R u78 (R u77 Z686 77) 78),(R u78 (R u77 Z686 77) 78)⟩,⟨Z1606,Z6410,Z1606,Z1606⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7507,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3589⟩,⟨⟨Z903,(R (R Z5625 u48 48) u112 112),Z903,Z903⟩,⟨(R u4 Z1822 4),Z6606,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u53 Z2759 53),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3883,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z976 4),(R (R Z5718 u48 48) u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1871,Z6694,Z1871,Z1871⟩,(R (R u120 (R Z2907 u118 118) 120) u128 128)⟩,⟨⟨Z277,(R (R (R Z4668 u48 48) u62 62) u112 112),Z277,Z277⟩,⟨(R u120 Z1224 120),Z5974,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u120 Z2068 120),Z6979,(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u64 Z3070 64)⟩,⟨⟨Z546,(R Z5170 u62 62),Z546,Z546⟩,⟨(R (R Z1471 u13 13) u31 31),(R Z6200 u31 31),(R (R Z1471 u13 13) u31 31),(R (R Z1471 u13 13) u31 31)⟩,⟨(R Z2318 u13 13),Z7253,(R Z2318 u13 13),(R Z2318 u13 13)⟩,Z3424⟩,⟨⟨(R u77 Z732 77),(R (R (R (R Z5466 u48 48) u91 91) u106 106) u112 112),(R u77 Z732 77),(R u77 Z732 77)⟩,⟨Z1649,Z6474,Z1649,Z1649⟩,⟨Z2660,Z7694,Z2660,Z2660⟩,Z3684⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4216 u87 87) u106 106),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1013 68),(R (R (R Z5769 u48 48) u106 106) u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1935,Z6785,Z1935,Z1935⟩,(R u121 Z2932 121)⟩,⟨⟨(R u4 Z340 4),(R (R Z4945 u48 48) u112 112),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1300,Z6032,Z1300,Z1300⟩,⟨Z2147,Z7038,Z2147,Z2147⟩,(R Z3104 u128 128)⟩,⟨⟨(R u68 Z586 68),(R (R (R Z5240 u48 48) u87 87) u112 112),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u78 Z1529 78),Z6312,(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨Z2412,Z7412,Z2412,Z2412⟩,Z3495⟩,⟨⟨Z751,(R (R Z5508 u62 62) u91 91),Z751,Z751⟩,⟨Z1729,Z6517,Z1729,Z1729⟩,⟨(R u120 Z2703 120),Z7745,(R u120 Z2703 120),(R u120 Z2703 120)⟩,Z3729⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4364 u62 62) u91 91),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1090,Z5802,Z1090,Z1090⟩,⟨(R Z1974 u118 118),(R Z6839 u31 31),(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R u57 Z2949 57)⟩,⟨⟨(R u68 Z379 68),(R (R Z5022 u48 48) u112 112),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1337,Z6070,Z1337,Z1337⟩,⟨Z2219,(R Z7098 u31 31),Z2219,Z2219⟩,(R Z3258 u128 128)⟩,⟨⟨(R u77 Z639 77),(R (R Z5325 u62 62) u91 91),(R u77 Z639 77),(R u77 Z639 77)⟩,⟨(R u78 Z1546 78),(R Z6368 u31 31),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2444,(R Z7458 u31 31),Z2444,Z2444⟩,Z3566⟩,⟨⟨(R u65 Z843 65),(R (R Z5571 u48 48) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1789,Z6564,Z1789,Z1789⟩,⟨(R u53 Z2735 53),Z7812,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z4488 u48 48) u112 112),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1135,(R (R Z5851 u48 48) u112 112),Z1135,Z1135⟩,⟨Z2021,Z6905,Z2021,Z2021⟩,(R u57 Z3003 57)⟩,⟨⟨(R u78 Z467 78),(R (R Z5100 u62 62) u91 91),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1420,Z6126,Z1420,Z1420⟩,⟨Z2242,Z7192,Z2242,Z2242⟩,Z3357⟩,⟨⟨(R u78 Z690 78),(R (R Z5397 u48 48) u112 112),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1620,Z6418,Z1620,Z1620⟩,⟨Z2560,(R Z7522 u31 31),Z2560,Z2560⟩,Z3595⟩,⟨⟨Z913,(R (R (R Z5636 u48 48) u62 62) u112 112),Z913,Z913⟩,⟨(R u4 Z1831 4),Z6620,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u53 Z2818 53),Z3837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3858,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z922,(R Z5663 u106 106),Z922,Z922⟩,⟨(R u4 Z1838 4),Z6642,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u120 (R u117 Z2833 117) 120)⟩,⟨⟨(R u77 (R u65 Z219 65) 77),(R (R (R Z4563 u48 48) u106 106) u112 112),(R u77 (R u65 Z219 65) 77),(R u77 (R u65 Z219 65) 77)⟩,⟨(R Z1155 u31 31),(R Z5862 u62 62),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2028,Z6914,Z2028,Z2028⟩,(R u57 Z3014 57)⟩,⟨⟨Z512,Z5121,Z512,Z512⟩,⟨Z1438,Z6150,Z1438,Z1438⟩,⟨(R Z2268 u48 48),Z7205,(R Z2268 u48 48),(R Z2268 u48 48)⟩,Z3380⟩,⟨⟨(R u78 Z695 78),(R Z5410 u62 62),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u64 Z1625 64),Z6442,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨Z2602,(R Z7579 u31 31),Z2602,Z2602⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3890,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z986 4),(R (R Z5733 u48 48) u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1900 117),Z6734,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u57 Z2917 57)⟩,⟨⟨Z303,Z4700,Z303,Z303⟩,⟨(R u57 Z1239 57),Z5990,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2089 57),Z6996,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3087⟩,⟨⟨(R u4 Z557 4),(R (R Z5177 u48 48) u112 112),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u77 Z1487 77),Z6214,(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨(R u77 Z2334 77),(R Z7263 u31 31),(R u77 Z2334 77),(R u77 Z2334 77)⟩,Z3462⟩,⟨⟨Z738,(R (R (R Z5481 u48 48) u91 91) u112 112),Z738,Z738⟩,⟨(R Z1658 u128 128),Z6486,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2668,Z7708,Z2668,Z2668⟩,Z3696⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4252 u87 87),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1032 53),(R Z5778 u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1949,(R Z6797 u31 31),Z1949,Z1949⟩,(R u121 Z2937 121)⟩,⟨⟨(R u4 Z351 4),(R (R Z4972 u48 48) u112 112),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1313,Z6046,Z1313,Z1313⟩,⟨Z2161,Z7050,Z2161,Z2161⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨Z595,(R (R (R Z5275 u62 62) u87 87) u106 106),Z595,Z595⟩,⟨(R u78 Z1534 78),Z6326,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2417,Z7440,Z2417,Z2417⟩,Z3531⟩,⟨⟨(R (R Z780 u14 14) u48 48),(R (R Z5535 u48 48) u112 112),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨(R Z1760 u106 106),(R Z6536 u31 31),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u120 Z2709 120),Z7763,(R u120 Z2709 120),(R u120 Z2709 120)⟩,Z3738⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4428,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1105,(R (R (R Z5821 u48 48) u62 62) u112 112),Z1105,Z1105⟩,⟨Z1984,(R Z6848 u31 31),Z1984,Z1984⟩,(R u121 Z2973 121)⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5040 u48 48) u62 62) u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1363 u31 31),Z6082,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2226,Z7132,Z2226,Z2226⟩,(R u64 Z3271 64)⟩,⟨⟨(R u78 (R u77 Z679 77) 78),(R (R Z5345 u48 48) u112 112),(R u78 (R u77 Z679 77) 78),(R u78 (R u77 Z679 77) 78)⟩,⟨Z1595,Z6386,Z1595,Z1595⟩,⟨(R Z2449 u112 112),Z7474,(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3577⟩,⟨⟨Z877,(R (R Z5591 u48 48) u112 112),Z877,Z877⟩,⟨Z1808,(R Z6578 u31 31),Z1808,Z1808⟩,(R u117 Z2745 117),Z3797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3864,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z964 u87 87) u91 91),(R (R Z5687 u48 48) u112 112),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨(R u68 Z1854 68),Z6666,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u117 Z2844 117)⟩,⟨⟨(R Z250 u14 14),(R Z4616 u62 62),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R Z1205 u56 56),Z5923,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2053 u56 56),(R Z6937 u31 31),(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u121 Z3028 121)⟩,⟨⟨Z523,(R (R Z5141 u48 48) u112 112),Z523,Z523⟩,⟨(R Z1443 u91 91),Z6162,(R Z1443 u91 91),(R Z1443 u91 91)⟩,⟨(R (R Z2290 u106 106) u112 112),Z7235,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,Z3412⟩,⟨⟨Z710,(R (R Z5429 u62 62) u91 91),Z710,Z710⟩,⟨Z1635,(R Z6460 u31 31),Z1635,Z1635⟩,⟨Z2613,(R Z7601 u31 31),Z2613,Z2613⟩,Z3642⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4126,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z999 68),Z5738,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1909 117),Z6749,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u57 Z2922 57)⟩,⟨⟨Z329,Z4726,Z329,Z329⟩,⟨(R u121 Z1270 121),Z6006,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2125 121),(R Z7005 u31 31),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3094⟩,⟨⟨(R u4 Z564 4),(R Z5194 u87 87),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1502,Z6294,Z1502,Z1502⟩,⟨Z2353,Z7275,Z2353,Z2353⟩,Z3469⟩,⟨⟨(R u77 Z743 77),(R (R (R (R Z5492 u48 48) u62 62) u91 91) u112 112),(R u77 Z743 77),(R u77 Z743 77)⟩,⟨(R u65 Z1694 65),(R Z6500 u31 31),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2691 u56 56),(R Z7735 u31 31),(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z3716⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4290,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1059 117),(R (R Z5789 u48 48) u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1955,Z6824,Z1955,Z1955⟩,(R u121 Z2941 121)⟩,⟨⟨(R u68 Z365 68),(R (R Z4984 u48 48) u112 112),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1320,Z6056,Z1320,Z1320⟩,⟨Z2196,Z7074,Z2196,Z2196⟩,(R (R Z3205 u118 118) u128 128)⟩,⟨⟨(R u78 (R u77 Z629 77) 78),(R (R (R (R Z5296 u48 48) u62 62) u87 87) u112 112),(R u78 (R u77 Z629 77) 78),(R u78 (R u77 Z629 77) 78)⟩,⟨Z1539,Z6338,Z1539,Z1539⟩,⟨Z2421,Z7449,Z2421,Z2421⟩,Z3540⟩,⟨⟨(R u78 Z787 78),(R Z5557 u62 62),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨(R Z1764 u106 106),Z6546,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u53 Z2723 53),(R Z7778 u31 31),(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3763⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4446,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1119,(R (R Z5840 u48 48) u112 112),Z1119,Z1119⟩,⟨Z2003,Z6878,Z2003,Z2003⟩,(R u121 Z2979 121)⟩,⟨⟨(R u77 (R u65 Z424 65) 77),Z5074,(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨Z1395,Z6092,Z1395,Z1395⟩,⟨Z2234,(R Z7138 u31 31),Z2234,Z2234⟩,Z3337⟩,⟨⟨(R u78 (R u77 Z683 77) 78),(R Z5371 u62 62),(R u78 (R u77 Z683 77) 78),(R u78 (R u77 Z683 77) 78)⟩,⟨(R Z1603 u87 87),Z6404,(R Z1603 u87 87),(R Z1603 u87 87)⟩,⟨Z2507,Z7491,Z2507,Z2507⟩,Z3585⟩,⟨⟨Z895,(R Z5614 u106 106),Z895,Z895⟩,⟨Z1816,(R Z6585 u31 31),Z1816,Z1816⟩,(R u117 Z2750 117),Z3805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3880,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z969 u87 87) u91 91),(R (R Z5692 u48 48) u112 112),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R u68 Z1862 68),Z6682,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u120 Z2895 120)⟩,⟨⟨(R u78 Z268 78),(R (R Z4652 u48 48) u112 112),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u120 Z1221 120),Z5958,(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z2060,Z6946,Z2060,Z2060⟩,Z3052⟩,⟨⟨(R Z543 u91 91),(R (R Z5155 u62 62) u106 106),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1447,Z6186,Z1447,Z1447⟩,⟨(R (R Z2294 u106 106) u112 112),Z7244,(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,Z3418⟩,⟨⟨(R (R Z728 u13 13) u31 31),(R (R (R Z5447 u48 48) u91 91) u112 112),(R (R Z728 u13 13) u31 31),(R (R Z728 u13 13) u31 31)⟩,⟨Z1643,Z6468,Z1643,Z1643⟩,⟨Z2639,(R Z7688 u31 31),Z2639,Z2639⟩,Z3651⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4184 u62 62),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1008 68),(R Z5756 u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1917 117),Z6759,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u57 Z2929 57)⟩,⟨⟨Z334,(R (R Z4914 u48 48) u112 112),Z334,Z334⟩,⟨(R Z1282 u91 91),Z6020,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2137,Z7022,Z2137,Z2137⟩,(R Z3101 u128 128)⟩,⟨⟨(R u68 Z580 68),(R (R (R Z5220 u62 62) u87 87) u91 91),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R Z1523 u14 14) u62 62),Z6305,(R (R Z1523 u14 14) u62 62),(R (R Z1523 u14 14) u62 62)⟩,⟨(R u78 Z2394 78),Z7287,(R u78 Z2394 78),(R u78 Z2394 78)⟩,Z3475⟩,⟨⟨(R u77 Z747 77),(R Z5500 u91 91),(R u77 Z747 77),(R u77 Z747 77)⟩,⟨Z1706,Z6513,Z1706,Z1706⟩,⟨(R u120 Z2697 120),(R Z7739 u31 31),(R u120 Z2697 120),(R u120 Z2697 120)⟩,Z3722⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4346 u91 91),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1076,(R (R Z5799 u48 48) u112 112),Z1076,Z1076⟩,⟨Z1968,Z6833,Z1968,Z1968⟩,(R u121 Z2945 121)⟩,⟨⟨(R u68 Z373 68),Z5007,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1330,Z6062,Z1330,Z1330⟩,⟨Z2212,Z7079,Z2212,Z2212⟩,Z3211⟩,⟨⟨(R u78 (R u77 Z634 77) 78),(R (R Z5312 u62 62) u87 87),(R u78 (R u77 Z634 77) 78),(R u78 (R u77 Z634 77) 78)⟩,⟨(R u78 Z1543 78),Z6358,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2441,(R Z7455 u31 31),Z2441,Z2441⟩,Z3548⟩,⟨⟨(R Z809 u112 112),(R (R Z5567 u48 48) u112 112),(R Z809 u112 112),(R Z809 u112 112)⟩,⟨Z1782,Z6552,Z1782,Z1782⟩,⟨(R u53 Z2729 53),(R Z7791 u31 31),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4468,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1127 u118 118),(R (R (R Z5845 u48 48) u62 62) u112 112),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2011,Z6895,Z2011,Z2011⟩,(R u57 Z3000 57)⟩,⟨⟨(R Z461 u14 14),(R (R Z5081 u48 48) u112 112),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1415,Z6114,Z1415,Z1415⟩,⟨Z2239,(R Z7143 u31 31),Z2239,Z2239⟩,Z3352⟩,⟨⟨(R u78 (R u77 Z687 77) 78),Z5387,(R u78 (R u77 Z687 77) 78),(R u78 (R u77 Z687 77) 78)⟩,⟨Z1617,Z6412,Z1617,Z1617⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7512,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3591⟩,⟨⟨Z905,(R (R Z5632 u48 48) u112 112),Z905,Z905⟩,⟨(R u4 Z1825 4),Z6610,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u53 Z2760 53),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3884,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z978 4),(R Z5723 u62 62),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1874 53),Z6702,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u120 (R Z2908 u118 118) 120)⟩,⟨⟨Z281,(R (R Z4670 u48 48) u112 112),Z281,Z281⟩,⟨(R u120 Z1226 120),Z5978,(R u120 Z1226 120),(R u120 Z1226 120)⟩,⟨(R u120 Z2072 120),Z6982,(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u64 Z3071 64)⟩,⟨⟨(R u4 Z548 4),(R (R Z5172 u48 48) u112 112),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1472 u13 13),Z6202,(R Z1472 u13 13),(R Z1472 u13 13)⟩,⟨(R Z2319 u13 13),Z7254,(R Z2319 u13 13),(R Z2319 u13 13)⟩,Z3425⟩,⟨⟨(R u77 Z733 77),(R (R Z5468 u91 91) u106 106),(R u77 Z733 77),(R u77 Z733 77)⟩,⟨(R Z1654 u128 128),Z6478,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2661,(R Z7697 u31 31),Z2661,Z2661⟩,Z3686⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R (R Z4226 u48 48) u87 87) u112 112),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1015 68),(R (R (R Z5771 u48 48) u106 106) u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1937,Z6787,Z1937,Z1937⟩,(R u121 Z2933 121)⟩,⟨⟨(R u4 Z341 4),(R Z4950 u62 62),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1302,Z6034,Z1302,Z1302⟩,⟨Z2149,Z7042,Z2149,Z2149⟩,Z3105⟩,⟨⟨(R u68 Z587 68),(R (R Z5245 u62 62) u87 87),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1530,(R Z6314 u31 31),Z1530,Z1530⟩,⟨Z2413,(R Z7425 u31 31),Z2413,Z2413⟩,Z3500⟩,⟨⟨Z756,(R (R Z5514 u48 48) u112 112),Z756,Z756⟩,⟨Z1734,Z6518,Z1734,Z1734⟩,⟨(R u120 Z2704 120),Z7750,(R u120 Z2704 120),(R u120 Z2704 120)⟩,Z3732⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4368 u91 91),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1093,(R Z5816 u62 62),Z1093,Z1093⟩,⟨(R Z1975 u118 118),Z6840,(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u57 Z2950 57)⟩,⟨⟨Z387,(R (R Z5029 u48 48) u112 112),Z387,Z387⟩,⟨Z1338,Z6072,Z1338,Z1338⟩,⟨Z2220,(R Z7119 u31 31),Z2220,Z2220⟩,(R Z3259 u128 128)⟩,⟨⟨(R u77 Z641 77),Z5329,(R u77 Z641 77),(R u77 Z641 77)⟩,⟨Z1548,Z6370,Z1548,Z1548⟩,⟨Z2445,Z7462,Z2445,Z2445⟩,Z3568⟩,⟨⟨(R u65 Z845 65),Z5574,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1790,(R Z6569 u31 31),Z1790,Z1790⟩,⟨(R u53 Z2736 53),Z7819,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3787⟩⟩,⟨⟨⟨(R u77 (R u65 Z212 65) 77),(R (R Z4526 u48 48) u112 112),(R u77 (R u65 Z212 65) 77),(R u77 (R u65 Z212 65) 77)⟩,⟨Z1139,(R (R (R Z5852 u48 48) u62 62) u112 112),Z1139,Z1139⟩,⟨Z2024,Z6906,Z2024,Z2024⟩,(R u57 Z3010 57)⟩,⟨⟨(R u78 Z472 78),(R (R Z5108 u48 48) u112 112),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1432,Z6130,Z1432,Z1432⟩,⟨Z2245,(R Z7193 u31 31),Z2245,Z2245⟩,Z3359⟩,⟨⟨(R u78 Z691 78),(R (R Z5398 u48 48) u112 112),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u64 Z1621 64),Z6422,(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨Z2576,Z7526,Z2576,Z2576⟩,Z3596⟩,⟨⟨Z914,(R (R Z5637 u48 48) u112 112),Z914,Z914⟩,⟨(R u4 Z1833 4),Z6622,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u53 Z2819 53),Z3839⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25812 ok25812)
