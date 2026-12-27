import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s15060 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 15436054630) (lf 155659) (lf 155659)) (lf 91277957943850287122169870) (lf 827491) (lf 3408255)) (node (node (lf 11745222795) (lf 1153012773601722382) (lf 11745222795) (lf 11745222795)) (lf 68723570810925) (lf 16040911023) (lf 112159112151116)) (node (node (lf 14698111123) (lf 8191246172719034187814) (lf 14698111123) (lf 14698111123)) (lf 13758980291) (lf 3178765) (lf 119858445107246)) (node (lf 127005875364007) (lf 122610110881991) (lf 3178833) (lf 12483067962))) (node (node (node (lf 1089541) (lf 123153624596558) (lf 1089541) (lf 1089541)) (lf 97318457409704) (lf 127558852591782) (lf 95666437783598)) (node (node (lf 10805715085) (lf 1153043559927758862) (lf 10805715085) (lf 10805715085)) (lf 17114325175) (lf 8523800631) (lf 139646903238740)) (node (node (lf 12819112087) (lf 17181311024) (lf 12819112087) (lf 12819112087)) (lf 1062962225558880396) (lf 3227927) (lf 963865985285799982)) (node (lf 11879653543) (lf 14564384921) (lf 3440987) (lf 1008908579434659898))) (node (node (node (lf 1630343) (lf 936849884207251512) (lf 1630343) (lf 1630343)) (lf 11363464594523139899412) (lf 614443) (lf 1144014369366392839)) (node (node (lf 83572884127876) (lf 1153035863883120662) (lf 83572884127876) (lf 83572884127876)) (lf 56630687948871) (lf 208915598884972) (lf 1144037459715145824)) (node (node (lf 999903581619568790) (lf 8560226106682844512324) (lf 999903581619568790) (lf 999903581619568790)) (lf 62127843418185) (lf 3457325) (lf 15033172020)) (node (lf 11611234467) (lf 69825498701915) (lf 3408231) (lf 1015886))) (node (node (node (lf 2885787659) (lf 6493974566855176880140) (lf 2885787659) (lf 2885787659)) (lf 101717040758936) (lf 8389501005) (lf 1106004)) (node (node (lf 5973155865) (lf 7231916400593078714404) (lf 5973155865) (lf 5973155865)) (lf 7047094345) (lf 140754602934462) (lf 117659287601196)) (node (node (lf 11476967587) (lf 17181687902) (lf 11476967587) (lf 11476967587)) (lf 48933972254741) (lf 3350935) (lf 12214501430)) (node (lf 130304812916909) (lf 14967070935) (lf 3359091) (lf 123159932829786)))) (node (node (node (node (lf 77978150488493595035746308) (lf 981896874993238092) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 131403519221903) (lf 59930430971941) (lf 95666437472263)) (node (node (lf 2214731791) (lf 7674674275065304383502) (lf 2214731791) (lf 2214731791)) (lf 34638576148527) (lf 62129454063665) (lf 117656670355534)) (node (node (lf 10403094669) (lf 17181229094) (lf 10403094669) (lf 10403094669)) (lf 1679437) (lf 3326221) (lf 139649654702126)) (node (lf 8486322024707362447494) (lf 122060287959190) (lf 3375445) (lf 139650460008506))) (node (node (node (lf 565253) (lf 123153624629344) (lf 565253) (lf 565253)) (lf 97318323159184) (lf 62129454227529) (lf 102263507337268)) (node (node (lf 14027071633) (lf 6789122476433113088020) (lf 14027071633) (lf 14027071633)) (lf 97322144410151951708749891) (lf 2105577) (lf 1035945570965700694)) (node (node (lf 14966841505) (lf 1153030369009254462) (lf 14966841505) (lf 14966841505)) (lf 61029271347279) (lf 3277083) (lf 1008901981559586862)) (node (lf 12416524453) (lf 1794139) (lf 3162463) (lf 119860458373196))) (node (node (node (lf 1187973) (lf 13959454800) (lf 1187973) (lf 1187973)) (lf 65425170178103) (lf 1941675) (lf 12483354682)) (node (node (lf 12282175639) (lf 8191291202118238208026) (lf 12282175639) (lf 12282175639)) (lf 127008023060679) (lf 1711436586065690684) (lf 1144040757645852679)) (node (node (lf 1318945) (lf 1153035867104346182) (lf 1318945) (lf 1318945)) (lf 101553901350691461298454544) (lf 3260721) (lf 1015860)) (node (lf 11745452171) (lf 52232909938767) (lf 3211625) (lf 15033172052))) (node (node (node (lf 11476770955) (lf 7674638245168773726220) (lf 11476770955) (lf 11476770955)) (lf 94905178124558541550665754) (lf 1957999) (lf 14630469639)) (node (node (lf 14563942553) (lf 101166076067876) (lf 14563942553) (lf 14563942553)) (lf 14564270279) (lf 3162371) (lf 11543740460)) (node (lf 55528357437477) (lf 1761367) (lf 3293509) (lf 12214632502)) (node (lf 8707709974640019669132) (lf 1843297) (lf 3449251) (lf 14630748250)))) (node (node (node (node (lf 1597573) (lf 8265123241897275113548) (lf 1597573) (lf 1597573)) (lf 8781505959783715618958) (lf 13134568224772871192612) (lf 11543814188)) (node (node (lf 3288473613) (lf 7305793436785970806798) (lf 3288473613) (lf 3288473613)) (lf 105015911309487) (lf 13577312605488510795824) (lf 123154228576334)) (node (node (lf 12684894357) (lf 1153022671488221232) (lf 12684894357) (lf 12684894357)) (lf 12249124497688531386380) (lf 3260687) (lf 1008901980485697582)) (node (lf 7046766631) (lf 1777753) (lf 3539285) (lf 1008908577555464250))) (node (node (node (lf 1613957) (lf 936826794463068174) (lf 1613957) (lf 1613957)) (lf 3959873587) (lf 909421) (lf 112159112134708)) (node (node (lf 1812127763) (lf 1153018271562596372) (lf 1812127763) (lf 1812127763)) (lf 1613893) (lf 1777849) (lf 1144031962157006934)) (node (node (lf 12819062927) (lf 1153040264614051902) (lf 12819062927) (lf 12819062927)) (lf 100949364581849158054887438) (lf 3277089) (lf 12214255668)) (node (lf 1400875) (lf 104576584825607806998102042) (lf 3473761) (lf 139651667968076))) (node (node (node (lf 1253521) (lf 6493893502061884063756) (lf 1253521) (lf 1253521)) (lf 104465954168982) (lf 130857723052202) (lf 13690830853)) (node (node (lf 1677910037) (lf 7674638256163890004000) (lf 1677910037) (lf 1677910037)) (lf 8486466154191170060422) (lf 14093884496544902529086) (lf 139646433460231)) (node (node (lf 158336117121040) (lf 1153043563685855302) (lf 158336117121040) (lf 158336117121040)) (lf 1008921229187940496) (lf 3522869) (lf 139646433083444)) (node (lf 24741897609229) (lf 12913288357932668993614) (lf 3457387) (lf 1015892))) (node (node (node (lf 9887652990688889487364) (lf 7674512145478718750734) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 104466222637210) (lf 7584210991) (lf 15436128358)) (node (node (lf 1270046982567772170) (lf 17181212708) (lf 1270046982567772170) (lf 1270046982567772170)) (lf 15638012101) (lf 3416479) (lf 11677368366)) (node (lf 774711505958748292) (lf 65427317923927) (lf 3342663) (lf 100061195911222)) (node (lf 34637904994347) (lf 1585320401457315920) (lf 3391869) (lf 15033303136)))) (node (node (node (node (lf 1335443) (lf 117656066375758) (lf 1335443) (lf 1335443)) (lf 62125695688745) (lf 108203214782563847118798886) (lf 819750798618968110)) (node (node (lf 5436219409) (lf 1153030365788028942) (lf 5436219409) (lf 5436219409)) (lf 140200551866543) (lf 811091) (lf 139646903238734)) (node (node (lf 103364831690900) (lf 107763951239216) (lf 103364831690900) (lf 103364831690900)) (lf 1062963875027697860) (lf 3277077) (lf 95665833754670)) (node (lf 3825606697) (lf 12691792317210438467608) (lf 3227993) (lf 963872582355566650))) (node (node (node (lf 581639) (lf 936838889090973732) (lf 581639) (lf 581639)) (lf 31339638464533) (lf 909411) (lf 12214902838)) (node (node (lf 46732801122323) (lf 1153009475603660822) (lf 46732801122323) (lf 46732801122323)) (lf 97926681115941660810297348) (lf 1024123) (lf 1144034161046044762)) (node (node (lf 14966841495) (lf 8191246189211708604484) (lf 14966841495) (lf 14966841495)) (lf 62127843434573) (lf 3260711) (lf 639028)) (node (lf 3020251147) (lf 122060489179290) (lf 3391845) (lf 15033172046))) (node (node (node (lf 1646761) (lf 7674512144379207122956) (lf 1646761) (lf 1646761)) (lf 11511025036863824265240) (lf 7584194605) (lf 1089614)) (node (node (lf 3825410069) (lf 1153030366995988512) (lf 3825410069) (lf 3825410069)) (lf 5973286983) (lf 141304358887647) (lf 102266124582956)) (node (node (lf 1843361) (lf 17181573200) (lf 1843361) (lf 1843361)) (lf 5839167571) (lf 3359035) (lf 139646433460276)) (node (lf 90673421238059478307651596) (lf 140202833862871) (lf 3408241) (lf 14362116182))) (node (node (node (lf 7527046280383705464964) (lf 1153009475066789902) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 1548349) (lf 8523735119) (lf 1089660)) (node (node (lf 1532059) (lf 1153018272770555942) (lf 1532059) (lf 1532059)) (lf 5302231115) (lf 3211529) (lf 112161863598126)) (node (lf 56628540203047) (lf 52232641372183) (lf 3408207) (lf 12482936890)) (node (lf 34637904994319) (lf 123709622460577) (lf 3506557) (lf 917604))))) (node (node (node (node (node (lf 286731) (lf 1015920) (lf 286731) (lf 286731)) (lf 97318524510351) (lf 843875) (lf 3441023)) (node (node (lf 783705509597364358) (lf 7674638246268285353998) (lf 783705509597364358) (lf 783705509597364358)) (lf 12685107373) (lf 17114718383) (lf 963882479369502796)) (node (node (lf 14698111115) (lf 1153030367398641702) (lf 14698111115) (lf 14698111115)) (lf 14698520779) (lf 3195149) (lf 123156980039726)) (node (lf 6715398561535624495238) (lf 122610110881943) (lf 3244369) (lf 126456320278586))) (node (node (node (lf 106501) (lf 139646433361998) (lf 106501) (lf 106501)) (lf 797232803100295312) (lf 130857387475110) (lf 981880385204600878)) (node (node (lf 11879456909) (lf 1153049057485979662) (lf 11879456909) (lf 11879456909)) (lf 17114325167) (lf 7986798679) (lf 981902375437156438)) (node (node (lf 14966595735) (lf 127555697705016) (lf 14966595735) (lf 14966595735)) (lf 1062963875027648652) (lf 3277079) (lf 981880384600621102)) (node (lf 12416524455) (lf 15101272265) (lf 3473755) (lf 13690847308))) (node (node (node (lf 335879) (lf 12617277500) (lf 335879) (lf 335879)) (lf 1499191) (lf 109412288176133264657432618) (lf 12482723845)) (node (node (lf 10256632912558071889926) (lf 1153040261929697302) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 98530627489893313900199942) (lf 1711436586065690684) (lf 139646903238756)) (node (node (lf 999903581619568782) (lf 17181474884) (lf 999903581619568782) (lf 999903581619568782)) (lf 62128917192781) (lf 3522861) (lf 819252)) (node (lf 12550774955) (lf 53332690001999) (lf 3424615) (lf 17046683726))) (node (node (node (lf 5033271307) (lf 1153009474932572172) (lf 5033271307) (lf 5033271307)) (lf 1531963) (lf 8389500973) (lf 14362386518)) (node (node (lf 10268893333) (lf 7674638258362913259556) (lf 10268893333) (lf 10268893333)) (lf 7047159881) (lf 140203706269886) (lf 119858310889516)) (node (node (lf 1351717) (lf 17181769832) (lf 1351717) (lf 1351717)) (lf 1531272257522516036) (lf 3547567) (lf 117659958689846)) (node (lf 6936768500368374268044) (lf 17114587355) (lf 3391859) (lf 14630551642)))) (node (node (node (node (lf 1138821) (lf 1008918473160114252) (lf 1138821) (lf 1138821)) (lf 7010555477762724118670) (lf 57731139018789) (lf 783720902088310828)) (node (node (lf 3288473615) (lf 7674701296663068655630) (lf 3288473615) (lf 3288473615)) (lf 69823216705591) (lf 13577312605488510992464) (lf 117656804573262)) (node (node (lf 12684845205) (lf 1153049059096592422) (lf 12684845205) (lf 12684845205)) (lf 44535388921869) (lf 3162383) (lf 918829986730311726)) (node (lf 1384489) (lf 118761685827734) (lf 3424597) (lf 918836583800078394))) (node (node (node (lf 1155205) (lf 1035951067919859808) (lf 1155205) (lf 1155205)) (lf 3691421747) (lf 62129454227497) (lf 425989)) (node (node (lf 14027202705) (lf 1153012774004375572) (lf 14027202705) (lf 14027202705)) (lf 13356277955) (lf 2105561) (lf 117656670568534)) (node (node (lf 10403111055) (lf 7969930293024530235454) (lf 10403111055) (lf 10403111055)) (lf 52232238784527) (lf 3178785) (lf 1008901982364893230)) (node (lf 15637749925) (lf 12765696389844703002698) (lf 3318163) (lf 123158993305676))) (node (node (node (lf 1253509) (lf 999913473130086480) (lf 1253509) (lf 1253509)) (lf 31339772698647) (lf 1958091) (lf 918836587491065914)) (node (node (lf 118209782145171) (lf 1153035864151556122) (lf 118209782145171) (lf 118209782145171)) (lf 127008023044291) (lf 208915598770236) (lf 8926494832)) (node (node (lf 158331889188880) (lf 1153040265150922822) (lf 158331889188880) (lf 158331889188880)) (lf 123709085556937) (lf 3375413) (lf 17046683700)) (node (lf 12550758563) (lf 69825364451415) (lf 3309929) (lf 819284))) (node (node (node (lf 13624254603) (lf 7674674273965792755724) (lf 13624254603) (lf 13624254603)) (lf 94905178124558541550600218) (lf 7584211047) (lf 15033475168)) (node (node (lf 1269787) (lf 8560118002699601379364) (lf 1269787) (lf 1269787)) (lf 15638012103) (lf 3227907) (lf 139649520484396)) (node (lf 55528894308389) (lf 48934106587207) (lf 3162439) (lf 12214730806)) (node (lf 8707709976289488437388) (lf 53332690018385) (lf 3187075) (lf 139652607492186)))) (node (node (node (node (lf 1204359) (lf 112158508351564) (lf 1204359) (lf 1204359)) (lf 8781505959233624260750) (lf 65427989127239) (lf 94566926385196)) (node (node (lf 5435957261) (lf 7674728318260832927758) (lf 5435957261) (lf 5435957261)) (lf 12819325111) (lf 974947) (lf 8926298190)) (node (node (lf 12684894349) (lf 1153024870511509552) (lf 12684894349) (lf 12684894349)) (lf 12249124496039062568972) (lf 3326223) (lf 95664223141934)) (node (lf 3288670245) (lf 53332287348821) (lf 3424599) (lf 102262098214970))) (node (node (node (lf 122887) (lf 936830092997951508) (lf 122887) (lf 122887)) (lf 31339638579221) (lf 893027) (lf 139646432870405)) (node (node (lf 10134659219) (lf 1153022669609173012) (lf 10134659219) (lf 10134659219)) (lf 55531042021443) (lf 17248886969) (lf 1008926172224684122)) (node (node (lf 14966546575) (lf 17181425726) (lf 14966546575) (lf 14966546575)) (lf 100949364644900102929465358) (lf 3195173) (lf 918834384642424884)) (node (lf 3154485291) (lf 14899962058) (lf 3490145) (lf 688206))) (node (node (node (lf 1384593) (lf 7305550241306580729868) (lf 1384593) (lf 1384593)) (lf 101167352037526) (lf 7584194661) (lf 13691297868)) (node (node (lf 2214797335) (lf 1153018272367902752) (lf 2214797335) (lf 2214797335)) (lf 1035945575462789254) (lf 14093884496544902398014) (lf 95669054717996)) (node (node (lf 1297089471455625232) (lf 1153049061244076102) (lf 1297089471455625232) (lf 1297089471455625232)) (lf 114912656949392) (lf 3227961) (lf 139646433132596)) (node (lf 26941055082509) (lf 123710025195735) (lf 3506539) (lf 17046683732))) (node (node (node (lf 9887797105876965343236) (lf 7305586271203111387150) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 855787295844155546) (lf 8523735143) (lf 917509)) (node (node (lf 1270064574753816586) (lf 6789194543922755797030) (lf 1270064574753816586) (lf 1270064574753816586)) (lf 14564335817) (lf 3514795) (lf 95662746533934)) (node (lf 92370051022980) (lf 48934106488855) (lf 3375437) (lf 100063074959414)) (node (lf 26941189349391) (lf 1585320401457315872) (lf 3416479) (lf 15033401440)))) (node (node (node (node (lf 1597587) (lf 119855089664078) (lf 1597587) (lf 1597587)) (lf 62125695672361) (lf 108203214782563297027211302) (lf 837765197128482862)) (node (node (lf 9731956877) (lf 1153035863346249742) (lf 9731956877) (lf 9731956877)) (lf 17114325179) (lf 13651140118577370775602) (lf 139647037456462)) (node (node (lf 103364831641740) (lf 114361021104176) (lf 103364831641740) (lf 103364831641740)) (lf 936861435992506508) (lf 3293461) (lf 95664223191086)) (node (lf 7046832169) (lf 12691792317210304249880) (lf 3277145) (lf 963872583160873018))) (node (node (node (lf 1171591) (lf 936839988602601510) (lf 1171591) (lf 1171591)) (lf 33538661720085) (lf 909387) (lf 918834388467810358)) (node (node (lf 46732801155093) (lf 1153012774138593302) (lf 46732801155093) (lf 46732801155093)) (lf 109964384813188) (lf 1040507) (lf 123154228707424)) (node (node (lf 14966841487) (lf 8560181070686570725444) (lf 14966841487) (lf 14966841487)) (lf 44535523155985) (lf 3309863) (lf 688180)) (node (lf 3959808043) (lf 1826911) (lf 3424613) (lf 819278))) (node (node (node (lf 7379454317793767374980) (lf 7674521151578461880332) (lf 7379454317793767374980) (lf 7379454317793767374980)) (lf 1405154423445192728) (lf 8389501029) (lf 638983)) (node (node (lf 5972893717) (lf 1153035864554209312) (lf 5972893717) (lf 5972893717)) (lf 7047028807) (lf 140203773386943) (lf 112161729380396)) (node (node (lf 1335331) (lf 1153043564356943952) (lf 1335331) (lf 1335331)) (lf 6107603027) (lf 3391803) (lf 102266795671606)) (node (lf 90673421238057828838834188) (lf 15101321431) (lf 3441009) (lf 14362214486))) (node (node (node (lf 1171471) (lf 7674584203072756809742) (lf 1171471) (lf 1171471)) (lf 33539064504365) (lf 8523735087) (lf 1106044)) (node (node (lf 1794203) (lf 8560118003799113007142) (lf 1794203) (lf 1794203)) (lf 6107537483) (lf 3227913) (lf 11677581358)) (node (lf 88858040197222780681601030) (lf 103367511432038939215151174) (lf 3440975) (lf 117660227125306)) (node (lf 34637770743823) (lf 1013431976446263456) (lf 3539325) (lf 1015908))))) (node (node (node (node (node (lf 548875) (lf 17046683760) (lf 548875) (lf 548875)) (lf 97318524477583) (lf 811075) (lf 3473791)) (node (node (lf 1187857) (lf 96766553096206) (lf 1187857) (lf 1187857)) (lf 12685099180) (lf 62129856913489) (lf 1144026464464650316)) (node (node (lf 14698373275) (lf 1153035864956862502) (lf 14698373275) (lf 14698373275)) (lf 13758980235) (lf 3244301) (lf 11677859886)) (node (lf 8486285992611741450374) (lf 119311441649815) (lf 3260753) (lf 12483166266))) (node (node (node (lf 172037) (lf 139646433460302) (lf 172037) (lf 172037)) (lf 97318457409680) (lf 1908841) (lf 95666437914670)) (node (node (lf 14026940557) (lf 5903633724897170210836) (lf 14026940557) (lf 14026940557)) (lf 1144019321196298414) (lf 7986798647) (lf 1008923973335646294)) (node (node (lf 12819112079) (lf 17181376568) (lf 12819112079) (lf 12819112079)) (lf 52232238784583) (lf 3162395) (lf 1008901980754280494)) (node (lf 15637749927) (lf 15101272217) (lf 3490139) (lf 13690896460))) (node (node (node (lf 204817) (lf 936853182742134846) (lf 204817) (lf 204817)) (lf 34638441930791) (lf 1958125) (lf 12483338298)) (node (node (lf 10256777027746147745798) (lf 17181098006) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 98531217821732469624815622) (lf 208915598884924) (lf 139647037456484)) (node (node (lf 999903581619536014) (lf 1153049061109858372) (lf 999903581619536014) (lf 999903581619536014)) (lf 62128917192777) (lf 3457327) (lf 15435874356)) (node (lf 11745452195) (lf 69825498701911) (lf 3506535) (lf 14362001492))) (node (node (node (lf 1812062219) (lf 7674584201973245181964) (lf 1812062219) (lf 1812062219)) (lf 34638710399003) (lf 7315497005) (lf 14630469637)) (node (node (lf 14563877015) (lf 96768029491236) (lf 14563877015) (lf 14563877015)) (lf 13490512069) (lf 17249067233) (lf 123156845821996)) (node (lf 55528894275619) (lf 1531272257522515988) (lf 3359043) (lf 119858981978166)) (node (lf 8707655931444491223180) (lf 17114587351) (lf 3424627) (lf 126458467762266)))) (node (node (node (node (lf 1204357) (lf 1035940071326990412) (lf 1204357) (lf 1204357)) (lf 8781505959783715651750) (lf 13134568226422340206660) (lf 94566925893676)) (node (node (lf 5435957263) (lf 104463134605326) (lf 5435957263) (lf 5435957263)) (lf 69823216705583) (lf 13577312605488510992432) (lf 119855693643854)) (node (node (lf 12684845197) (lf 101166881374256) (lf 12684845197) (lf 12684845197)) (lf 44535388872717) (lf 3211535) (lf 8265060175009817395246)) (node (lf 3288670247) (lf 999917878962077846) (lf 3473749) (lf 8265060181606887161914))) (node (node (node (lf 1220741) (lf 123153624727648) (lf 1220741) (lf 1220741)) (lf 3959857203) (lf 13282128667113555558440) (lf 1089588)) (node (node (lf 1543675923) (lf 7674638249566820237332) (lf 1543675923) (lf 1543675923)) (lf 13624713411) (lf 2105529) (lf 117656670666838)) (node (node (lf 12819062935) (lf 8191291221909447508030) (lf 12819062935) (lf 12819062935)) (lf 52232104501263) (lf 3211553) (lf 95665833934894)) (node (lf 12416589993) (lf 12765696389844702937114) (lf 3375457) (lf 13691125836))) (node (node (node (lf 1384581) (lf 140751447810128) (lf 1384581) (lf 1384581)) (lf 105015777091751) (lf 1958059) (lf 102263507681338)) (node (node (lf 14429905047) (lf 17181130778) (lf 14429905047) (lf 14429905047)) (lf 963880284776317062) (lf 2089087) (lf 139646903238768)) (node (node (lf 1297089471455625232) (lf 127556637229126) (lf 1297089471455625232) (lf 1297089471455625232)) (lf 123709085556881) (lf 3424565) (lf 112155421147188)) (node (lf 12550758539) (lf 69825364451407) (lf 3359083) (lf 15435874388))) (node (node (node (lf 11476787339) (lf 7674701295563557027852) (lf 11476787339) (lf 11476787339)) (lf 94905178115550791936065562) (lf 8523751535) (lf 819205)) (node (node (lf 50031738707987) (lf 7674701308757696561188) (lf 50031738707987) (lf 50031738707987)) (lf 14027399365) (lf 3260675) (lf 1144008871808450604)) (node (lf 55528894341157) (lf 48934106587159) (lf 3227975) (lf 12214829110)) (node (lf 1433647) (lf 53332689952801) (lf 3219847) (lf 15033204832)))) (node (node (node (node (lf 1335435) (lf 1144026463994871884) (lf 1335435) (lf 1335435)) (lf 1450033) (lf 65427989127207) (lf 94566926483500)) (node (node (lf 3288604689) (lf 8191237152325639897102) (lf 3288604689) (lf 3288604689)) (lf 140200551866551) (lf 974931) (lf 126452763508814)) (node (node (lf 12684796045) (lf 104465416306736) (lf 12684796045) (lf 12684796045)) (lf 12249124497688531337228) (lf 3178773) (lf 1035923578652573742)) (node (lf 3825541157) (lf 53332287348761) (lf 3178841) (lf 102262903521338))) (node (node (node (lf 188423) (lf 10335576090) (lf 188423) (lf 188423)) (lf 33538661834773) (lf 893003) (lf 139646432870407)) (node (node (lf 10403094675) (lf 17181081620) (lf 10403094675) (lf 10403094675)) (lf 46734412161093) (lf 15638143161) (lf 119855693824090)) (node (node (lf 14966841499) (lf 1153049060707205182) (lf 14966841499) (lf 14966841499)) (lf 1712209) (lf 3227941) (lf 12482723892)) (node (lf 3020251171) (lf 14899962010) (lf 3514795) (lf 14362001486))) (node (node (node (lf 1646737) (lf 7674485122781442850828) (lf 1646737) (lf 1646737)) (lf 855785096552431766) (lf 8389533805) (lf 13690830855)) (node (node (lf 3825410071) (lf 1153022670414479392) (lf 3825410071) (lf 3825410071)) (lf 1035945575395639430) (lf 14093884496544365527102) (lf 11543150636)) (node (node (lf 1319065) (lf 8191327260602071187536) (lf 1319065) (lf 1319065)) (lf 123159329734800) (lf 3277113) (lf 1144037459110920244)) (node (lf 33538393350157) (lf 140202833862875) (lf 3285391) (lf 119861129461846))) (node (node (node (lf 9887797121270329483268) (lf 6493974567954688507918) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 103366643761306) (lf 7449927759) (lf 1089648)) (node (node (lf 1270064576834265106) (lf 96768163708966) (lf 1270064576834265106) (lf 1270064576834265106)) (lf 15638143177) (lf 3383707) (lf 100067235512366)) (node (lf 94569074278532) (lf 47834326425623) (lf 3457357) (lf 112162668904506)) (node (lf 34637904994343) (lf 1585320401457250336) (lf 3441021) (lf 139653010145376)))) (node (node (node (node (lf 1597603) (lf 123152013983822) (lf 1597603) (lf 1597603)) (lf 62125695672337) (lf 130857454854342) (lf 11677319173)) (node (node (lf 11879456911) (lf 1153040261392826382) (lf 11879456911) (lf 11879456911)) (lf 12819292335) (lf 8523800679) (lf 117656670355540)) (node (node (lf 12819112091) (lf 118759067680816) (lf 12819112091) (lf 12819112091)) (lf 8707800064226900869260) (lf 3162391) (lf 1035923578652622894)) (node (lf 7046897705) (lf 15101272279) (lf 3359067) (lf 981886981670387770))) (node (node (node (lf 1237127) (lf 936845486160740400) (lf 1237127) (lf 1237127)) (lf 11363464596172608782372) (lf 909355) (lf 100064484245558)) (node (node (lf 10182836929063844724740) (lf 1153018271696814102) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 112163609419908) (lf 1007707) (lf 123154228805728)) (node (node (lf 855771900466610318) (lf 1153030369411907652) (lf 855771900466610318) (lf 855771900466610318)) (lf 62127843434569) (lf 3375405) (lf 14362001460)) (node (lf 3959775267) (lf 53332690034775) (lf 3457381) (lf 15435874382))) (node (node (node (lf 1006739467) (lf 7969669056758351577100) (lf 1006739467) (lf 1006739467)) (lf 1405154423310975000) (lf 7315693645) (lf 688133)) (node (node (lf 3825475609) (lf 17181179936) (lf 3825475609) (lf 3825475609)) (lf 7047028805) (lf 140754603065566) (lf 11543363628)) (node (node (lf 2885984291) (lf 122060286967896) (lf 2885984291) (lf 2885984291)) (lf 6107619411) (lf 3506491) (lf 112162400469046)) (node (lf 97318390243469) (lf 17114603743) (lf 3457393) (lf 14362312790))) (node (node (node (lf 9961448974183116652550) (lf 7674593210272011567118) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 68723570860085) (lf 7449731119) (lf 17046741118)) (node (node (lf 14698373275) (lf 104464745218086) (lf 14698373275) (lf 14698373275)) (lf 6107553867) (lf 3260681) (lf 11677630510)) (node (lf 88859811084653856798556166) (lf 103367511432038939215151126) (lf 3457359) (lf 119859250413626)) (node (lf 34637770711055) (lf 1153045214564909216) (lf 3359103) (lf 17046683748))))) (node (node (node (node (node (lf 286739) (lf 17046683772) (lf 286739) (lf 286739)) (lf 105015240155279) (lf 811043) (lf 3506559)) (node (node (lf 1140973581) (lf 1153018271159943182) (lf 1140973581) (lf 1140973581)) (lf 1564735) (lf 62129722499121) (lf 8926167118)) (node (node (lf 12684894363) (lf 1153040263003439142) (lf 12684894363) (lf 12684894363)) (lf 14698504387) (lf 3260685) (lf 11677958190)) (node (lf 8486322021408760414342) (lf 122060287959238) (lf 3342673) (lf 12483264570))) (node (node (node (lf 303109) (lf 1008923972597448790) (lf 303109) (lf 303109)) (lf 97318457376912) (lf 62129454243941) (lf 1144009971319816199)) (node (node (lf 11879587985) (lf 6789077440436839301140) (lf 11879587985) (lf 11879587985)) (lf 4765294659) (lf 7986667575) (lf 117656670470230)) (node (node (lf 14966595727) (lf 17181409340) (lf 14966595727) (lf 14966595727)) (lf 44535523106831) (lf 3195163) (lf 8486511175887282241582)) (node (lf 11879653541) (lf 1008925627905540248) (lf 3539291) (lf 117661435084876))) (node (node (node (lf 79791760605869320014184452) (lf 972891875365814352) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (lf 34638441930775) (lf 1941707) (lf 12482723847)) (node (node (lf 84023517546404981246148614) (lf 1153012774407028762) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 98531217821735768226848774) (lf 1711436586065690684) (lf 1144040758115811430)) (node (node (lf 999903581216882830) (lf 8560226107782356140102) (lf 999903581216882830) (lf 999903581216882830)) (lf 62128917192721) (lf 3211569) (lf 917556)) (node (lf 12550791339) (lf 69825498701903) (lf 3178857) (lf 14630469716))) (node (node (node (lf 9597722763) (lf 7674593209172499939340) (lf 9597722763) (lf 9597722763)) (lf 94905178124558541550665770) (lf 15906480301) (lf 14630821978)) (node (node (lf 14563877013) (lf 8560081973902582349860) (lf 14563877013) (lf 14563877013)) (lf 14027399367) (lf 17249059040) (lf 11543642156)) (node (lf 29140078370853) (lf 1531270608053633044) (lf 3490115) (lf 123157516910646)) (node (lf 8707709976289488486540) (lf 1144037465621479638) (lf 3252619) (lf 14630649946)))) (node (node (node (node (lf 1335429) (lf 112158508171340) (lf 1335429) (lf 1335429)) (lf 8781505959783715651726) (lf 13134568226422340206628) (lf 837764097616855084)) (node (node (lf 2214731789) (lf 1153025967741452302) (lf 2214731789) (lf 2214731789)) (lf 69823216672815) (lf 111225344864161882050265136) (lf 119855827861582)) (node (node (lf 10805747853) (lf 8560118009296671146032) (lf 10805747853) (lf 10805747853)) (lf 12249124497688531386436) (lf 3244303) (lf 981880382318821422)) (node (lf 3825541159) (lf 122060220711062) (lf 3490133) (lf 918836586081779770))) (node (node (node (lf 1351813) (lf 139646433460336) (lf 1351813) (lf 1351813)) (lf 3557187619) (lf 128108541313192) (lf 1105972)) (node (node (lf 1812111379) (lf 96766955749396) (lf 1812111379) (lf 1812111379)) (lf 13624729795) (lf 1908953) (lf 1144031962022789206)) (node (node (lf 14966546583) (lf 1153035866567475262) (lf 14966546583) (lf 14966546583)) (lf 100949364644900102929465414) (lf 3244321) (lf 1035923580129165358)) (node (lf 15637815465) (lf 12765696388194831515674) (lf 3408225) (lf 13691224140))) (node (node (node (lf 1646725) (lf 5903597691702104670220) (lf 1646725) (lf 1646725)) (lf 104465954168998) (lf 1663147) (lf 102263507779642)) (node (node (lf 7896026202252887867526) (lf 1153012774809681952) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1035937878814244998) (lf 14093884496544902529118) (lf 139646433361927)) (node (node (lf 158336117121048) (lf 17181491270) (lf 158336117121048) (lf 158336117121048)) (lf 123159329734856) (lf 3473717) (lf 1144026463994478644)) (node (lf 1417261) (lf 69825364418639) (lf 3391851) (lf 917588))) (node (node (node (lf 1155085) (lf 17181016076) (lf 1155085) (lf 1155085)) (lf 105016045559963) (lf 7584211023) (lf 1089636)) (node (node (lf 50031738707979) (lf 127554355527716) (lf 50031738707979) (lf 50031738707979)) (lf 14564270277) (lf 3293443) (lf 1008900882853265452)) (node (lf 88253503491431971867082756) (lf 52232775721031) (lf 3260743) (lf 139650191573046)) (node (lf 26941189349415) (lf 53332287299617) (lf 3375485) (lf 126458870415456)))) (node (node (node (node (lf 1597579) (lf 117655261069390) (lf 1597579) (lf 1597579)) (lf 62125695688749) (lf 108203214782563847118798918) (lf 95666437521454)) (node (node (lf 5436088337) (lf 108861181181966) (lf 5436088337) (lf 5436088337)) (lf 12819325103) (lf 974899) (lf 8926396494)) (node (node (lf 87971266199692) (lf 1153025970023153712) (lf 87971266199692) (lf 87971266199692)) (lf 114912724033677) (lf 3195157) (lf 95665028448302)) (node (lf 7046766629) (lf 53332287332377) (lf 3211609) (lf 102262903570490))) (node (node (node (lf 319495) (lf 10738229280) (lf 319495) (lf 319495)) (lf 33538930286613) (lf 892971) (lf 837769595174993974)) (node (node (lf 1220629) (lf 6789122477532624715798) (lf 1220629) (lf 1220629)) (lf 55531042086981) (lf 140753059381432) (lf 119855693922394)) (node (node (lf 14966513807) (lf 7674737355146901635140) (lf 14966513807) (lf 14966513807)) (lf 53331750412365) (lf 3227943) (lf 13690830900)) (node (lf 3959791659) (lf 14698496154) (lf 3375461) (lf 14630469710))) (node (node (node (lf 1384601) (lf 8190993956846249820172) (lf 1384601) (lf 1384601)) (lf 104465886920854) (lf 7584194637) (lf 638981)) (node (node (lf 2214797333) (lf 1153025968949411872) (lf 2214797333) (lf 2214797333)) (lf 4899528773) (lf 115457101795695841518534718) (lf 100067101294636)) (node (node (lf 1319057) (lf 122059750096976) (lf 1319057) (lf 1319057)) (lf 123159329702032) (lf 3309881) (lf 139646433361972)) (node (lf 90673421238059478307651620) (lf 15101321435) (lf 3375473) (lf 123159664394326))) (node (node (node (lf 13758734477) (lf 7674566188674247294990) (lf 13758734477) (lf 13758734477)) (lf 104466155389082) (lf 7449927727) (lf 1015813)) (node (node (lf 1270064576834265098) (lf 8560081975002093977638) (lf 1270064576834265098) (lf 1270064576834265098)) (lf 1663051) (lf 3178761) (lf 102266258800686)) (node (lf 94569275629700) (lf 65427317907527) (lf 3490125) (lf 12482887738)) (node (lf 26941189316623) (lf 123710025179345) (lf 3473789) (lf 15435874404)))) (node (node (node (node (lf 7158066364012550996100) (lf 123152819290190) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 11215841098488869093392) (lf 130857454854310) (lf 11678031918)) (node (node (lf 14026940559) (lf 17181032462) (lf 14026940559) (lf 14026940559)) (lf 140200551833775) (lf 8523800663) (lf 119855693643860)) (node (node (lf 10805764239) (lf 127555160834096) (lf 10805764239) (lf 10805764239)) (lf 1062963875027697804) (lf 3211543) (lf 95665833803822)) (node (lf 11342766245) (lf 14564384969) (lf 3391835) (lf 1008908578629353530))) (node (node (node (lf 1368199) (lf 936845487771353136) (lf 1368199) (lf 1368199)) (lf 11363464596172608782356) (lf 811083) (lf 981884783251111990)) (node (node (lf 10182981044251920580612) (lf 1153030366324899862) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 1630279) (lf 1007675) (lf 1144037459580928096)) (node (node (lf 999887088542466190) (lf 8191291225207982391364) (lf 999887088542466190) (lf 999887088542466190)) (lf 62128917192783) (lf 3440941) (lf 14630469684)) (node (lf 11745468587) (lf 53332690034767) (lf 3506533) (lf 917582))) (node (node (node (lf 1812045835) (lf 8191029985643268849676) (lf 1812045835) (lf 1812045835)) (lf 12416639129) (lf 7315693613) (lf 1089620)) (node (node (lf 5972959257) (lf 6789194542823244169252) (lf 5972959257) (lf 5972959257)) (lf 5973352521) (lf 140754603065534) (lf 11543412780)) (node (node (lf 11208532131) (lf 17181638744) (lf 11208532131) (lf 11208532131)) (lf 46734814781461) (lf 3522875) (lf 12214452278)) (node (lf 103915728511117) (lf 140202699612375) (lf 3482023) (lf 139652339056726))) (node (node (node (lf 9961593089371192508422) (lf 91268994875406) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 68723570860077) (lf 17114718439) (lf 17046683655)) (node (node (lf 12550627475) (lf 1153025969352065062) (lf 12550627475) (lf 12550627475)) (lf 6107521035) (lf 3293449) (lf 117659421818926)) (node (lf 127005338427555) (lf 103367511432038389123694614) (lf 3490127) (lf 123157785346106)) (node (lf 91277957880799342247591950) (lf 1153045214564843680) (lf 3383707) (lf 15435956326))))))
set_option maxRecDepth 524288 in
private def p15060 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x17ae17d896c80eb008c03a45e988fa269a2f3c4bd1345131e25c84c68bc312e44fd45df894627a22eec45513710b9602082e48bab01044c745d3879a25fa2e8c47512c9172e25f89748b7700d44ff426b897e09aa2dcc4bd13dd16d623389aa8b5706a4130440d8802103205ec0250179105e201841682df009c0b742b980520ae2038c02300e101ce0118072818f00d406340c5806a0312061c035018501f6019807c80ff00cc03f417d806e05f20bdc03702f502fe01280be858b00e416242c380720b0a163c039058d134e25d84d28833100c20c45858be616e224dc5ff093513e62ff84f88013175400445398baa14e2283c5d50a0d15262ea85488a231754288456f8baa16122b6c5d50add13ae2f384ea8a6f179c29b45218bce14822b1c5e70ad915462b185508a87158c2a142a98b6a0aa22c7c5b50b1d15de2da85768b53177c2e8458b8bbe17722a6c5e90a99161e2f4858a8ae317a42dd45618ac2161a2b3c5610ae115962d585ca8a7716ac29d45278bda149a274c5eb09d113fe2f585a88937178424d44438ba6110a154c567055113e62b282a8808f13fc02344f789f2011a276c4f7008d0026276800889df13bc00444eb89d600222d9c4bb0b65099e25f826684d312fc134426d897e09b2260c4b90981135e25d84d6875b12f41d643b1897a0ec21d5c4bd07550ebe25e83ae881f1004207441188021042157c041055d15560168554938311e44e04183807e060a0c2c03f0309061e01f818685a3010416842d580820b52167c041059d0b3602082cc85a701041694189807e0622041c03b0105033e01e80ce80f300ac03c40c1805a03020b8c02f02e105de017817682e700bc0b94175805e05d215dc03105750af601882bc92f712e44bd42ab80620aaa274c4e90011094e4018707042e1ba2127c24f0272094a4cbc99703c90abe15782ce9427117c0b681d694230a4c4e74a0f85f20cdc1994a0d87b62622447c88f03ee23fa12fc03d007e095a064c25f019209422acc4b90ab1282e0dd89ed851a282a2f8c9ed0be1282e23d84d18972134212dc0d904b5132622d84b90991282622d84c38972130a2a7c54f0a83177c2a04a0785fa25b24cec52501e1131625c84c492eb06ec4ba44d189862674268457d8bbe15f24c9c3cb099d15664c98558940b12fc0dd828904cd2806500804680eb011c5008074940702ec12d459d8b3a17fc2d683f08b87170c2f4857a8b7b177c2de44fb8bce13ec02345838692160c02347358b7617a42fa46d987020e140a2451d8bd614722f1c5f30bc6126a36ac7350db209f436a473584fe0a0439a45178bda145a500c50309f1054e297815293ff02b406246c5900e0a3438345e58bd2179424d45998bce1662306c52b0a1717ac28545038bda140a27ec27f04fa18321cdc39b008e13f42cd458389f6179c2c145358bce14d2361c6c30d8a016a4fec09f00b509ae0db827f04d527ee4b68435098127e607c85a7850625ba2afc55f0ac6169a4fbc47f09bd0d561fa83550b39164e2f485928aff16d42bf49a98ac6157a2fec4bf051626a2268c5fd0ab212ec268849704cd27d64c685ee93e7123410a820c93e30a8427149ef86ba0ef41d549ed8be616ba20dc403083527ae24e8473099d27a6160841693cf277c13a49e58a5614962f5852493c714c44f0c4fd008d277e22783b68aa7179c2a945578b56155a4eec46d099d17462e8844293b703f41da44f189e217c24ecc3390921274607c89d093af119c03b81e693ab17fc2ce44d5897613524e9c5af07e916ce23c84d489e713cc2d949d1852609c2263c463098e133a112c29b09c5088611280530441270e08289c2939f033412b49cd88f612ec250828f09a1272e25d84c1135e12ec24e847309a1132e23084ca898f26bc26345cd853e137a27ac4f50b9a110a4e4c4430bde17fc2e645a589e616924e3c461138b0f3425d84c10bde13d42ce85fd12fd167e2f9859e93870f841dc49c1893e0f3c26749bf8bee15d62ef8574937b12344ddc5f10be617624dcc4bb0bfa13d42f784c0936f11b44dac4bb09a1083e0e3820e9367033412849b180ee07924d7c99d0bf926b62f485c28b9f173c221441b8582106a4d5c07703d126a61188266934f10dc220849103e60cca4d2c3e1019a0e3a267c4bb099d268e1d58311134316742ff8572933f16744cec5ff0bdd15162ef85448aab02cc060425b84b6011c2aa84fd8baa13f24cdc02f033e057c0b940f78a2e17b429640f581ee000407a4967811e052a172c96705a60b941738318933306fc233830308a114ce2f68532932f067c01f815f030d15ae2f5856a932b05641ee83fc932713d4264c5ef0991264602883a6820715dc22184f30ba504060808103003d263e1dc8307059d26362ff855892fb25f41f843558bfe16b21a7c34f00aa0d524c5c33705f20c424b9c40108be25ca4c4c0cd0711261e0a08207027d26161c983f0930714842f3850e93030c0c1db497f897611e417e84cf092a0eaa4bec96b0b5925ee2318281098525e625d84d50862130a4bbc6010ab717cc2ad4975845a099a4b9c16d082125c625d859d0b3e13d427885ef0c02130421884ce92df070c13945cf8be6173a4b6c4bd06b60eaa155c2ab05ca0aea4b5c5ff0bf925a624081810845259e15782d492cb0f0c17c82c1065d) (q (ReplayFast.packedGroup 6 0xc3a586c29d04ad2a5e54b8a5a87af03ec1eb83b4961711d427a4b0987b603340a04b0588de2c12583c2bb06352c1619c848a96070f5c5194b018abe2bc2534c14102861554534811695ff128c2f24afd88fe107a080c3d502012bee17e83ae95f3111c22781e8853f120c14f84e286170c2c248434b86960aea409c45708a6204a57bc2f906252bd623285a895e701dc08d49d988de276252ec277089a138a14cc29914b92bb615b8aed15e30d6c17d83ae95df126c2db4aed95361042575c44508960c62574c2ef05752b9e238848c8597039c060401f80820b2c00f4ae583460612571c33506352b861ad83ae951703e45454acd81f20a421b0c91d115e0d8448c4a8b852609da50cc1c7052e09da183c99306ba0f2c50c8600841b12041068a8b083d0406183810107690c1e18383b295970c0c03b8467064127ce0d98a1292d312045398181084a27ca175c96905d629ca536c467156629b40f345fb850206cc10b897b1426150e2a185fa944b28944da4abf8aae27d452a4a8d845a09ec54649a988aa26a24bbc45512ed2a3e1df8a8e84b3036412c45e785f6179a556c46d155929be0468aca802b027400a44f9810e29ba154c40509f1077620282a88147028c0ee43f787ee2b32228c3f908a1177e23a85de91a302344684a638132298a2ddc0d10b752a260cf8a8880db02740364a3b8066227a173c09b157d0abe17382ae935328ec5564977944a2ab20abc9a90bf613120aac15702aa016a2afc55f04d910c6218843712ed2b7e1f28a8283bb069c0ee8228871b0e741c645498a9214c256ec46105f60c3a56dc4830546137a56cc2f9061d08464dd849084170844226820a95af17dc2de841095ab11542ab4ad387c20eca568c3e309c1166e4f0859b0731097602e808700e507ae11c825c83c7078c22481ea85d70bac1664013802602f2567c2ef074d29c602f80728a2f0174043807e8027145c296814a801b0034009805a88a30bcc054835080d7035c538406980d201ac2284acd85e603941c183a695970cac03f4171833e05c2564c05500a60aec00e817293230b4c16a8055002e020a101c055132101b60368203010500561028185002a020a563c06500f92a961ad8aa4958b162c2d14ac380be01c2560c12704252afe0338082818b148c0624abd931a152a4f4c45d056e27a2023c565008d16162818070881b16142064a8785da02945434abb81560d5a55cc1a5096d1556071855482e3057c0b84ab782e6266c0d5841e956b0d0c19f870a9567119c0f44ab1807a00ec0a34aaf852a138a54cc2b7153128a61ad83cd14512ab625089b4835306a40bb4aab893e0d7421d4aa9944a133a553c35d133d177e20185de933f13044cf8964954b16744b24aa387be138a550c2e705a52a7e2fb858b0915264e24f899282a713ec0a94a9d9386041422782768a8f024410f80710a06151a54dc5bd0b452a66206830f152f15dc2df4a9587aa1372549c1ab02ed2a4617882bc951f28544b24a8d836e099a545c425042a1232544c15f030516162c285d88acf25ac4da455784fa130a28dc2a1019d144e2b3851286471114225831c86370c8c223831a84eb072c13a4259817a09642ab851a950f0c5c1a84a858892113c18f4a8388fe138a0d7c0a506ad014602b8050800f030c003817a835b089c0d681af096d2a0617582d294ff1114225831e94a7119c5294a7d80b2014c1ab4a7b844e29e60d381e8937b11544de4a7781560d5c53ac059044d29ce2408181083d1a7e34383cd0d3d29a604d8a688a6b14d4282807094e302bc05f4a6f80ba29ba286c5030a1929be03f850d0a0601ca4bbc9b512ee099a536c1a702e526f64de84c094d71b543a486e904f61e1a534c06700f1299e21889b4892f125c1334a658162030a468c08b01122342531c097011a21d2530c0bd0a2e147a52cc29514ae296252fc29504e1294622e8a5080a301441134291852229760e3827694b70bec18942578302095a3c7c793066e1e3a52cc29509bd295e2268276881f05b42074a5584fa172a254c4a90839173624185cc94a706fc2284a51856e1042527c1a7044d0eae21f83aa894b08ac20184a50bc917b623e85ec949b10cc2604a4b893617ba524c09713c7278c0a54a47846209a2522c1a30311290e21c84ce942f0a0c50b4a41934e267c2f54a3f886a13024f3c0fd13cd28f6181897087e70e4c26285f107e528ee3008a3989e2130251bc45b098128d61ad8a2894670c0c1d94a31893e0e4c51683f2945f11fc26e497188ce01dc18f443b92e20eac21a843b098226bc2674a298bc225c41d58601145128b62d785ad09e225ac515c4c10862133a514c43b099d289e21282bf083928964d784c29447120420e4a2184fa28824bfc9a7066e25fc2fc4a21898627d41344a1f856e0d8c1878a1d8aea163250dc45b138928662cf83aa8bff0adc2ff4a17838609d21bdc37b0b2616822f9c45d0be517fe2ff85ea942b267c26149ff88c6130a2f0c59f09e2178228ec2b709db0e4c1ac8362818f031c28e84ec93f7120c26e49ef85f616e24f4c40d13730d8c4d5c58f0b7d269e23084c08ba30cdc2e8497588c225d44d1c99f0981263e2be85a292ff13cc1f8497586ba25b617d83aa92cb0bf41d545ff86c6161c2d045f3856e10322bdc57b0b260dea2f6c1b30b51) (ReplayFast.packedGroup 6 0xf1c1e781590d490106020803d07760e3a07fc0ff143124de22e8a9882f705ec49f8327127105ee196832b126d030e0bd80c28aa70fe41ab450d8a1a01c2297c503158507ae297855301b206540f54bbb80ba01c25dcc1e505092ede0438b748a93077c110421f812a152410f4bb58cde103c3084bb380be151a2f1c1b70bc52e260448b1d80fa14ae285852b0295199e333880495af116c56b8a36953b201c508cb1d0f1127f622d8b8892a3103c2b885f512f51b5636a88068cd709dc142425984720962333c709042e1baa227c2f306ad0e2e06b814a85930bcc4fe425f88aa2712006c29313f200320e6c701042e1b8a0d1c8dd12b20fb44b0400d828e0a4c4d980cd019228440d1825f01f228640e58277089e073425684b10716283400f82c9001a055409e809f0cbe1d0437287f10fe61c0c2fd87ec8cbf23744af83ef12b1113e50c81cb0309051e07c802b00620a4c54e80cd143209dc224844f028e0c84333865f0cd6194c33c8add0cdd051e024800b07b6020c0a348a191360cb44a4486d92b6254419388a090d713c44d3486790ce21b4435824d0346060a5d8c785175f0eec4ed46618cbe198402d4151889e11240a8495587d20f0c19b834f12a92a8e1dc844b15452eb624985a89757275424c8964975308b42f1441b8946106a26bc49d09ad2cce2008b329393100422d89c9141115662ac826c962711845894ba1974217ba556c28b15592e9e22a84c2974b115455f41cb839609da20dc47508352e8e1ae83cb093e10ea081c401020526c623389b084d709fc13589f514112d0e25f8b428bab113c18c43898712269417485d4974325ac4e64b9f879a1eca5cec1db0122075a5cdc9af09a910c613f843083a311040e8449789aa134c21e849697330f8c58d4b97837614e256eca370bea161c2fb857506b60adc5208add07d60d8a5caca15140d040e15b845d02052e4e1ad82b706cd040e19b8102952f0adc54b8a509717114c15b8b8b134d172e24f85ca972311b426a4b8f86b6267a5c6c33f098217c44c24941884e2502055c0ab06a52e2e4df8b10971317cc39a84c2970f0d6c1df899e8027035c0094a95894210c24cec99d0a290ece1ea83b315292e161798aba970711e41e684ce96ff0bf45bf4b8185360c4e1ee84e083a3074418949a38bd62a6c528496d88c212544d1896c8453029c1144b7f88f20c1a4aec33707860c241f4839312ba255c101835096fb0f145bdc49f13b92de607d898096ef0cfc22a83f10be213024bac2a109c117861e489748a6f0f0451a452189aa178430040078a4214dc0034b7580ba01f25b9c283038d2dc607c8a1896df17cc15b8a9684e7002429480f0838f071c07c8272968f25ec140816d168e17d25b6c0f9142d2dae1ae83c912c92c7613e874a95570f0455543d387a62c72409c4551025103e22f840e96d311745b443b388960eca1a8c2f306a110ce2198556943b28741894b69856e2da2081c2f902052da619b8ad896cf16bc1f84b6593ea28125b1c46f067e122a5b0c6f9042e1b6a5afc19b0a8d28161188a0493b3115c4ec4b5d8382060a560c12915812d6e19f849096b311b42454b57811e278a5aac47914cd15262a4814a962f118458b4b5388960c825a8c4bf08f606ec2d44b4f897e06dc22c85a8969b02544f14b498f720f043db45fd879e1f52218c231051610c426185fd16912d2e240841e81c7155409f40cf81c6033a5a4c4311449159e1ad85668bfb17bc21e898d0bf9178e2ac82668acf178c21984390ace13025a3c54d0479108e00f8422875711141d5453188aa13021d5ca7f06420bb41ab4151806200ac190404581da03bc0048044829f17d42f785e513aa0eaa022c531029e01140a8420d934e26bc4e041c5838a08325a2c46d13512d0e0dd8b3c95eb12fc0db8a6695a70c0c5694a6785f22bd22f1c4b90bc6179430085f514cd2d062368992967f08b41204abd845a06dc0b6826d157a090259ec47d05f213d229cc2fd0a712cee22681e694cf299c2604b0b88062c2a4f6c27f036e118c4f64a3f8b3e13c451f8ae0967308b459bc1bb04d92cd613f89fe82af09f40ab4a4b845a292c2ab4b3388a616a200ac1a100290e2606683e107112cbe5978aa2966303ec1ef4b2f81f6112c1dc43df87c20ed21dcc3df07712cb62308abe94eb0f3450345cb879628d22b3c5670bdd055e0ab85ca80ab015453a499989062662595c3e509c129761f1829b020a2972112c3e504492ca61f18a32964f0a845914a61815a03445304af995f20c82592c47f08390af617782bc8207040c56c45ff890617fa2d8c58b0b612c8e1f284e28bff0f942ff4b21853627e258fc3bf140d2c6e24185ff8546138a1a5c35b0bfd0d0618f834b06410ad615a8340930f0a744b440b7816e1554120898716350d061a0830e8a0312e41ac853a89d313a42804b1d873a0e22106c17f041915962b2842c84e70a5c1394b1b82c6079258cc07704412c5e17c85a88a7311f42d44523889e07920bdc17b0a72148a58ac0eb16112bee1ad8afa96270bec188460d8506279a18ac02900460c520a6c60d0299298653080c2817b02bc05e4aff804a00a41b3458187a213fc2c04aaf852a295c557453b88062bfa277c53b09dd2c4619c8ad8935726ac2084b0f856e100417d84570b7a15d42d485f3090a))) (q (q (ReplayFast.packedGroup 6 0x263c2e8404f8a6226bc5be404d848a1bd201bc03709de05f2002c5110ada01fc00282c28097105c2e1832e80930be4237832e807b07e40fb88fc8063221443f81f5111900be1a183390f2100b60f181e702c205ca015ca1515c10086222844d03d100462728b80801719e400586530022184401e861f0c5a18ec33a4011807a01240268227005600bc233815103c9003e451893503fa242a005c6590ce2008400583390ce9002e024803d009a0044111804f06120d4c00580830c5a00ac0168217049a074c0078854805b11940d98049007a0134008822308fa0be4027830906a618b4016802f107e22b4471883d0476173c53385d90bee124426186ca8043004430981830c29003e01e802d0056003c017885910ca21a411c81f903ee219a008c02103e61b2c02583370d7607c4143826100220f641ea86ab0bc21ad2008c049009e0c241a98021001600f4041802b002200c454182cf028e0c3442b832510a509861438021007a003c008804d009e0cac19381fd07ba2a0c0c282cf120107c60f982ea809707cc36584610c5a12e423e8049009e0c241a98021001600f4041804b005a013412684fd10e220c411c89a7111217dc2f78b171686089c130864f11060a540f8888a89fb07cc365846109720124027830906a60bac0fc81fb09fa2cf42f789a689fb00f4024804d044e20f2175c6cb08c200843168abf1642193a126c6cb08c212e423e8049009e0c241a98021001600f4041802f107221ec4d385f70bde2c5c5a181fb0c9e0a6c47641f3830619e20f7c45703f207ec4ec8b3d0bad060e22b84b909820ce422b847d05f20124027830906a60084005803d010618b4007804d0bee17bc2be858b0922122c2128183066220c415f8b3d164a07bc0c2887c83070ce422b803d005a003c017804d03f207cc0fb8b3d1076211441988390306093411c8840843b085c4f94021804219f20bdcb6913422c7a0a3c17b112622541928890804319e433881470cea11b4010821708aa00ac018831b066a124434285d88043051c01086310c21008633a8455004219c410e84fd0c1d087633a84550ce20bac10e864485d7051c23386710cea1154015802f006218a4505827915f1087613e8a0a80430bac1218675007a00842b386090c42186c13f81b7166a17dc2fa85bd0a82153430b822d0c16086c10e862502da103c214823d14060902305c03d142618922b3c67513da18a42fd864c85d719d431f856705d627b410b863d0c6d0bae2b3863f007a186c17586188acf18fc0a3803d006218e4310861b0c32182c11884a10516159c56586228c7318e433a846d005600bc147863d12ee085413c81e30c2118fe0a386310c2219d433882170c7218f60a3867508aa11b40158031139a1a2c3024631807a0124015802f009a119c0e1822703c9051e33a86310ce2051c14389f90c5a184431dc5fb0cdd051e0a3863b0c7a18fc31886750a6217bc4b58baf172118f633a89c7168a18f231fc67508da26a431f463b828e19d423689a90c75051e329814710d618020a3c675136e127c33181470c6300f430f8631134e17bc4c686868c6319d422a864b051a2afc318468f86862562346c49f0d1913f627e8a0a8d1b0f142674689879a2e52343c6450c5a0a3452a4671807a187a286c9dd086326bc298435f856e1a1a175c4a1086100f631686890cde19e4308816d08020bac286804b009201340278281141217dc2fa85ef0b7a15344b58bb512e610941af8639007a29cc338435f89761284115849b06be0902344c50d0056003c01781bf0cea19bc344865308ce29b40f28279042a19e4229846d005600c450485f70d17162c57184908d1319d433c82eb17161962343c97b0e6a25ca342c4f112f618b2341c46d08aa2aa2063c035018d19c64f586708d030d0c54f4661880217921aac35513dd16761ae8455151d143633e85ff16360f745cc83bb05d6167432c850d0ce9167635986910d761af422a8b8e8a1b0cfc28686b70d5a2c7c1c9859c8a1b11545c7850d0d45178e22a850d87862e32175c04f00960134024866085a3118c2f142cd80ba021c2868b74807b0b3401e805b05a21a7c1dd803d00b6004414e8681019a26244d282eb059d1a0616882cd007a016c34383cf0d390b46166803d00b60eec14f86a0859b0a7401e805b00220eec14f82cd019a262434082eb059e269416886990d7e0efc35c42d185a21acc1e3868c8d030eec1ce898885d729cc0c084b504a90b461e083cd0d210b3601e805b05a21a0c1dd829f059a1a141e78680859b00f402d82d10d0600441dd829f05d60b34344842f0d161a3c34983cf0d2a109c34b46938d9a109c363468f8d1e1a6436382c112991a3e1dd83cf14661a32345c6c3079e1a4a341c3bb053e1a0c1dd868914661a8a344c68907961a3a344c6af079a1a22168c03d00b61a2c16886a7056e1aa43538689061200c41a9842f0d560ce44a042d187760a7c01e805b0d161a6c00882d100620f3c1ac86950d260adc34b842f084e24ec1b789e88d3700b401586af0d1e1ae434c83c30d7e056407d81168d1f0f2434c468b80220baa0a2c22d08c22882020c455139500f61dd829f00821a6c1dd829f008200fc01d803d053a05144e786b1078605643604041807600f41dd8041053a051455886a50d160f2c07d868e8d4b) (ReplayFast.packedGroup 6 0x9e41438975160609a216dc24b0956137453f8020810f186404342698c7203dc20885b7131a03741348a47045a1cc2164c44b088a0b24101832d0c790b261fc8a7e81bb1e0c3bb877b05921df2010c24b0956008406e84dd089a11144fd80ab014e089c110810714f102ae02a805101560ffc1d3411d922622c4488823708c9037606e811b049612ac26e844509c200841378285089a0794517811d05ea06ac21742bd91ba054e490852d1189047612584ab09c200840968a2f05d2037408e83ff07460d4c04f84dd089a111408d826f050a079402983ed010a13f41d283e90b56035415e818d0aa600040a981a7128a0b5c4a941a785ba0b6c49e411d8956173206ec4ab0496008408e84e081af035c06e88b28043045c12584ab09ba28bc17482bd1026138414389fb08a2049432780a70442089c0d3802105062564186832b101e1c2c3c58abf0e99193e22881590c2116ae26e844d088a25d400885ab177117361a780f2830f061c2e6818484970f74125864d8406113a125c4af0c9900064698879049622e400088ce871311541c4464d89562b6c2f08203044e03ca125c8d51172092c467464b8636191615d801b0595119647c88bd08ca24420f5c1eb11e101fe03f889e8c270cb457586128c33025430c41198232045c03b82848c3f11145a945858c3e1612310ca8903c9184625586210c2118fe37282810e8113e627c886e8a5b034c437852d113d188617a80f392b224842448962819f279407940318062087a01ec6210f460cfc3d54031807a00c4067891484d71de43e886df04d61f2a295c52b027d033e0fe88f4816702cc0674553806a154a1f6c15f07d9153e2a789e28c7b113c18e403d807a00c212cc4451675035612c80d485d30ba4169431f88ce0c7a175c1b704fe0baa291c2810db5094614a8250888f111c291463b8e720cfc3a0463988aa114c3fd46378f06109c3c046318df6085c36e40f78fee1f643dd82c90fc501ae1c580f700d5186e3d783430fe5154e01c861a848f066412340d58aa6229406a88a88c5b03e40a0462b813e113a311c2f3035d175622485d48137019403f40678136019c295461f812a188a2c2c5850c45096606b862a848f091c12c45858132187a296c05d12ce2c7429682170b0906560ca819d11cd06863a284270e85016e02d88e9032e248a02dc195033a23ba01fc03f0342016a312c0970c49154e06c80d701a222da1abc2ed06ad023e0548552810f023c43a808710c118ae06e80d3114d18a601d809b00b51896044889a8c4723445318882811f023c04488508007000c36d40b18fe602c43e0462186860ce43dc4607956a181c386461f811621da2a9c2f30aa5186e01988728c33022c048884e8a572c6c04141d583aa2eea03fc52b00fd185e054844e8c2b1b9410b870286af02a41ab432d81d22b3a0c7c3bf078e1faa0c6c18f065a066c0c688fa865b063c4798191121d063e0c7819d033223da000c1f7000100161968004861b2564437830d12850cae436832b064a2262309c4dd0252137a2afc1bb0abd131e2ed8b6283d30f1c23c846104fe06dc26384c3092607a42fb437b86ba0dec5b542eb85fa11bc175400b8076002a308c0e9074d183e25c8a4a8c170e4c5be83c512f9069601f81a500b518264be8b9088d711c4237846b0e29181e39483390e2100be017878f0f3d00be017878d067e1e2a2f8c1f90599178602c8057074d170e13e8a948b630fd42f884c28abf11c427a450f86b60bec15b8a511346135c2df83eb0aee0c3a26bc2b71372294226ac461142a27ba269c22d0cc112ce0df8b5c84b302bc12c4473810e2b0a185c4570b160c2c2d4417d812629c2061c27d02f902c6237833f0b61001e05880f280071eb410b86f880030634003850f00fa000400180c284ab0f0430384d30782181c26a84d708f2127c25083c10c0e2e4423987ff0ee6205c5398181019a0a7412a84b31265135e1e08607172211e423d871688e711cc26b4235880208ec11a8aef0821145e17e802b15f610dc2af447f877625d428b847f09ca1fba23fc3bb08fd145e1dd85170b8611fe23f89f08b870efc3de4517877e0f043e140799306145a034c06900f116c61f885b1091515b610b8ae68a9f19b42b6867689fb19dc27e865d0a9e161c2fa85310ce5159e272899489fb19dc332862b0ace190c4f3865704f213f42e1456784fa159c2a685f50989170e581865089fb118427e89bf098515ee011802905f6115c50e854e8adb009c0148ad68acf009c012827d167d156e01380290821153e1ad8afe8a7309042a781da89fb008c0148af689df1dd413e873688cb092c53042c989460b0423a83c905fa0d742bd832e8017002c164415580160552211c00b084504060058100803f002c00f405b8016016a21dc189148a2ae220bcb9b174d0fb6241847f03090eae184895487130ef4553437984fa2ea2175c4b91391074621b81d0859f0da44ae42c3897a2e5a024c3390091099e1f0838884c311745b7424d88ba2a5a122c27b157908e622e8aec84470f1451841f388960eaa0a7c4bd029d07c625c8b1683d312ec5aa41e7897a14e20e9c4bd161d060e1e0843a829b115c58840c594de0fb40a6400581a202b41bc8005018905f6278855b045a155c21b826682c32e844d341518bd62a6c2f9414793de)) (q (ReplayFast.packedGroup 6 0xb208ac3bf12ad044e1de834306a904464d68435098d043e4828aa11205043610b80a282170d741de814e821307343f34107878217744b689dc81ef1edc19c87a881cb039437c40f38dae0a3c36940e9842e1bf2073c0e7079a0f2c3da40e78bfa1eda072c7b1051e1d7206ec4630bd9036610b86fe81af116410b81b303b103562cc8398819f0a2c3b2402185820082062c4a704621792046c6150fe1012e025808d11d6064c48740b5807a1efc19b87ac811b066c04640b18fba1dec13e873c81570bc40d240a9845a1562052c303069d018e03180610b51028625f84d2813b0d0c305409b8112026a042c73f05021b8a041c3e712c101e63f9877f04fa1d02036c3370661016e02d81710319013614b8220807f2c7c3df4031898a17bc4ea896b0ba5005e58f87c28003000405284ab00cd00060528001006201b400b8209040a081c01f8ac1026601e4055403f814a00fc089811f009a0c6a01fc0a5007e043403cc0770cd500fe18d804d05de04ac3228116802f0274110808303c2005c1828ae9063100c60528001010a00c405380e9022607cc18d8a8505de00fc050821300f20882050c12102520132042c00109ce17fc1cf822112e2077c1808b06806302941b480a90db20214086810b01420e0c01840a1834602843dc40a9814a02d418d80b105de04d405440b5800201dc2a48297050902c6052831b015604b402640ab86360bbc054c64b022d00c644f894f12b20c9c01840a5970a0002051c45504222e9a04fc88f03ea07e44404099854e0b5c1624095877e2a92046c197033a06344cd88de810f11b420b407f88b215b2028c45516c5012e0cc81948077067c1f6402188ea012a000c4b10042045401081130956008401d8001073e0e8431488dd01e622d4492805101ae06ac0f5814a80d71fd43dc83cd0fc1000601d8585000212ac1c8827911ba03cc4ac889f116a248446680d7084a121c032806b018a01fc0438b95016100ce01c8033112d014604a8097123500ee31180218956008425780f280430d3c01085550c56000401083df02220214255813f07ca29f414382f3066a0e4416580190c8a05cc0518285052e027c4904021804200ec2558001073e02342e68117024a047c0aa81ab00a1023601080a506360264093811f0099008605284ab00ce029425580010612256451d88b5124a248443788cd0042023419e817d004a066406c8a00814b000430b8116813f199c04f86090c2902660008116810b04f41c1814280030434000862b0956019c31580f906360a1403cc971055a2ba2033c03d12b100c643788b5113e231403c85ba800312ac0008031025e0e14086806706120c3454880f280cf02840104031820e00c2026c2ab071d00c600084ab021a161415e4001895e12ac1a7844f015229f41cf81af021603e4000828508ce02641c7812d019a00c410581bf13360792018c1cf010a0794259818d009a019c06b8030810b02144cd8ac9031a013403380d71476087c2a781a7001d013647c8917110e24440fe804c8133119c155861f01460c844cd8098800303e422780a914fa0d3c08584ab07ee0e0409a89b3050a119c000820b144606fc4cb400180021074210844d0c410006042818901aa054c00040a388ce111c190408f831e023a04fc6150cce0f040e64099883e0aba047cb490f85021e45a88dd119a02bc03280cf0715001e032800680cf21e443185f111ad014645a89251242231449988cd048e23c2010c4f9113d006e170842c8017009412d4005849612ac002801b13f6088426e844d0016043c2a480a30b6a02aa005c0e7001602d4060400b93f61374222844d004225d4059800b14fe02aa010c2210222029c53d401b800a12ac12589750166006c033810f021204fa00dc24b095600144ba80b30036008400584e10262021c15e400b85e61374225844501ce04fc005809f14fa14ac1a980170681008600d824b0956137425783ff14fe173200dc08f000a039c06e82f502b20e9a002c051000a039401084ab0496138426e851b025a006c5748aeb01321934008811881430cac450886c800b0144255824b13f6008458c80a1049612ac4fd802105ce04fc0758a2f08d6138414d828700a203dc19a82f3035e02941d28005084a12d40d280771652043408e8253039a1154245826b147e1762002c0a1049612ac4fd802105ce014407b8317145e0ba445a896311ba248444f88c512c2253c0d38095000903de12584ab014227ec01082e7027e037425a805112ea28bc1ff8077021a03dc2f08189023903de1ff81a30c29037625580f2814312ac010805101320564309409985e60fe40d7408d811a026444340518956092c01080a101ba092c25589fb015603dc1d1805081ef092c2558a2f0bc20d4407982f5085d037606e82028143092c01084ab014227ec22881590bc2089c30840dd814a0ffa028c35307fd008608d824b0956137401082c913f6088457980210956092c26e861f05de046c4fd8051074e088410a82b10592112c517846b072209e41418971066a045c07583b301ba18e407b8163081a123a0b1c1a1084e08b43e687bd0fca145c400411b849612ac26e816300420b2408d41638956092c26e80210c3e092c25584dd089a111401082db09c20e4451782c905620cd408b826f050a07940b180eb0c9a) (ReplayFast.packedGroup 6 0x17d452d80f101262b0c36885050ac613ac154832508260b1a06ac0bd00120284204840b0f6227542f582fb01aa0c3c2ba85f701e2201a06ac00905c602f4050816b004e08b413180d50176036c07085910aa22a7411f40d587d60e642ca84ff07a20cec19c86cf0b3502863d880d50142110421b80bd045a010c0e787d3080212f41ad82b70a1e08e4528824d1346126c0ef85bf06e215dc2c7830f01b6024c0e2811a8143076405e822d080212f406a80a10935035605e85b701aa29443e940f184fa132a06ac81504fa1322050c7b10012100425e82fb08ba13d43e982b70a1e294412689a309ae16fc17183710aee0c3c0498485065204c202fc1b704f608b40b6845f06b613ec28280d500be076c29f853d0a9a02844c6823d151a01ce124800a80bf017c03940d5836e09ec116816d08be091429c80ef00e5017e13d805f05fe0782021c7b10fa602f4375835f100d00263d88009017a100425e82fb0fa60d6c2bd82b704c205442f9893713d2024c2db85bf06860b7c4ea858f15e22e4c06d805f0172010c06a836f06e2077424d822d045e1b4413940d58fa600241ad815113d20bec49b834305be17cc2df858f01b60ce41cc859509fe0f42021c2b708a60d7c4fe8ac3046a14141b880d480131f4c3d880bd0be616fc2c78b93017209842db89d515e2017c15b835b01b615c42fa815113d20bec49b83eb05be024c011845d080212f402180f112f61b4400485830a520572078c5f30b7e163c13085b713aa2bc41ad80db13d20bec49b82df0126008c56185050d9e13ea021c0bd0be616fc2c78b93017209842db89d515e2017c15b835b02a227a417d893707d60b7c049802308ba100425e8043001214a40b48ac30a0a14242b0834906520c9407884f503ba06f42754169897a10041ad82fb056e11741308151017a24dc2f985b70b7e27a416f83eb0b1e2754578805f172602e402180090a52208c0aec9d515e20bec25e81968013024c011856f0a0e0d240388329064a13d40ee81b5001102f620084bd0e9e18d4319875305f60adc22e835b02f60fa40e983bb02ba09842f989e9126e024c2db85bf07220b7c19a89d50b1e2bc45c980db00be02bc05e85150a3214942b7850713c201c40c581cf02d205dc0b78349032f0ca407881b709e905be0e7818b04360fec11488e7152223820aec74f02ba17dc4d3875882bb1d4c22e82b705f616f42ba8a51061e296c0cb809302de01840e8853502b905be0b7875281b70d6c15b8b9301b60d8a0e9c45d0ea60adc17d86330c6a17ac0a8834b1346168c2d0819705c615d42c3830f14b62e4c04980db09ee14cc0ae816f83a61d5a0aec15d03a205ba0bdc74f0ea61d540bd875083c30d6c0db822d04da15742d283ae81d303a436f41df93560d8a0ecc35b0fa5072658f8ac502410716297859683830f041e6880a835f0f8c1da41a581f6099a0bec0cd161905ce14989f882bf0b7c1718946827705f40b9413988ba0692094c22b021504862378b5a82030efc4b240d38442199c49040b196ca131203cc4a7021501be1108920805b03ec1ea83b4800f0714535827907d200b41f4834f000e0f8c03787d100de1f043d782cf166202c2003c06f153a29ac03c8a3d07d20ea43e083c7020203ec27388cb12b609941f0892f027204ec09488c11136236c06980070c4a0a9429481ed0a222b1a080c33700de1eba03cc78700df06ac13e8785035e28440908a6b04f201bc03c84ee80df06ac13e806f0eed01e601681c903820402037c455035e28440d5827d14d609e41eb8079134e17dc2ba858b13162c144ec806f042a078c12c815f156e18da0afc42502be2bf431b41c9933207220ebc46f05f20ce419941c980ee28f41a689d7149e2aca0d7c1ab04fa29ac0e78777035e13bc0e181c587ae01e20e1c46108f212e41e389a70bee17bc2ba857d12d6262c50785b3099e0b340fd8493167906be535827907ae00b20d5c1a70e7e1d1c3a481ab035e067c03c41af94d609e41f484e7005a060427741ab83561cf40d38b310e7d06ae535819f00f21d1c0d3873f04f21ce4016863b07860d3c1f18956834f1ce43a4819f00f20efc3a38455171e1cea0d2c35b05f6287a0c0c34f0d1d00b651e8acb05da01dc53e8abb0059047e08f88d6819725a40c08481038a072421180cb04ad034e12182a1034a034c53241a58a3e149c1f383a9000d04b609687ea8347039c3f583c90fbd06560d182830329068e1418077038629b20d0c19b13c5067e3a48747033e1d2c1eb873f04be1ce20cfc747033306342b3419581f209d20c9c48309bd063e1ec83fc831b0e7400240dd897203720c4c46313fe150c0eb417d86ea0dac461417392960db445f41638112025c1994155873a28320a9c4e50625025619f8094829f0a0437541278582049a067c0cf0ef9052e146870082870a345a88493136d04fe1e48b8e821b11c4086413d880611dc22140218946008209ac7d114ea1f02099c9af172104c62c08348825b1c04147876481b30364370412b93762c12054c27d015101b617c806c824f0f241bd412584fe0b42090c6490c5e09f433d411f925e0fbc49840018002001208ec47b0401027e04f891711f207f444340c78f661e943e987c7138e1f42047c0ad018d01ae047806a816b02d401e87f082370b7c1cc402d88ce)))) (q (q (ReplayFast.packedGroup 6 0x5622281f503f2240c44c82e7002904464a984271051003e5958153105a00140c989f713220b54540801d096e2b944148427001d042e0248b2b09be11a40c989f702a624cc088842502160b044a7899105aa0ba444f801d096e07f457289088223128c4b18a81129e0b0440f8111083207d44de41118b8213c451b881c8217207c213881c80932cac26f844509c20eec0c989f702a6048c08587270e220b0408885df0b8a15fc024870d02522a044a7412985ca254a088c4270e49042e09184e10776064c4fb810b02220084213872d0bc61c6a088c72f0bc61c72010c33f004204442ef410b832604a437b812309c227dc38a86f309461c641168ad502160f8c38741298246137c234819313ee04a419f87190e2a11540b281510bb21234590863082a3059c38c41298272048c26f8469032627dc094845502a21c540b2848b0bb2059e278853082cb109c38941518bc60e243e3413394721762094c7190e46054438f412383261c1201cc03905b20e6c4f183f481c7038c08b411d80621ce204ec7d10fba02743f9411b8d8a1e1a07fc7db05821efa06bc33905f217dc2f785750afa162c4b58ad90622075c02489d90b6627ac0fc8bb70a260262057c4e712b5019603280ae819304cc29840bd913a0fbc44d40ab88ae0ad2040c6ff05221d8a038c0bd06c901be2728069873a059202bc681134d014e061860104fa125c4fa89788097010c03780ef044224840468aab00e1006e25d81b308e2085c22c897b0bf617dc51281890a8215142c58493093a059c06b811d00fe124408d825d00ae006a019c97b094e04a200fc48101fe0a5c1078081003d002e566816902d60a544fc801102da13640b7817501f209dc0e58b23024603242248555022e002c1d383f704060bbc2ea8068801704dc0918555095a08840648243049e24340b883610556014c54380ab0b0a012c48e88af0066002a029c2ab00a612a40c241778c7e1fca0bac0f9052a004409887c70f921f443e786fd017e1eca0b7c29513f2004404680f914be04c4084806104f2094c26285ef13aa2c7c31887be82db03e4557416b84a212b40b44003811a01c4129810909aa000a0b4c0f914b105960ac818e82bf0f1c28640a7814e06b20aec4ef0f5d01be129806e82b71fcc0a8c3930129053e25c84a4827303ec098c9df04ed04ae11684b90c0618042f284f10865049e17e897b0bee17bc5d580dc817f14c42fb858b0afa11541df833f133e17a424c81e6815f02bc4ce80be806b00e401a837e824b033c3f5411b8366150418580d6823312ec4b58a43093503c60a5877c801300243fe40ef8442042449040ed892a27541d8401f9696288c0bf801e81c306dc1168a8d04da0a1c58a40db8946049a06cc455098217e427985f70b160cfc1e1812116c62ddc1fa819b05c60e545a6408f8f8a1ed45c787d4802b113401d801503c9018607487ce801701840054025804a023a06ac1e90385034e38480d30dea12844da84790df5034e06980d5078e1bea06ac70301a6035437f83cf0df5035606980cd0df60f341e9870081a716cc37d408b81160752062c49d030503062fa8603145502f62c4858712d617d451540bb90ba216c1f5885e8173019406f8b88816f0a145358926814310944a84093897e0312039c4bf0abd01c606c87da80c30b640af405f8eca1d7c1e6876e80b7039c3e140578a061722023c0e105c60674023840308020674171842c806f11b423787c2805306ec2a3402788ae04ac4d34019873a0fea00bc0bb072e0d92004c019002e00240ca878880331d2c37580270fa60d6c25e82210cce05b4472899b02ea06a40bb8a9311ea007400c815b00b6243402c8057123e0aec0608919115e00a415980b9046e08cc403840112f613242fb849b0a82105450981b3037200da013c0170f1200240ca880708b61d2c3e98a1901d6017c01386ec80bf03ac22d828100560bf43e1402785fa053c01540178e96201400b800904c61f4c36a86eb045a0d6c1848401097a017c4c6849b151a201c229822d098625445a380270bee109421382490c821b242a08a73043a189a02fc1b702da114c11685b70a7a152c264855b081e2e7412086d1085210ac05d805e8087139c0694017900e1d2c22d827d098617dc00b845b08021c2416187c2802f1f4c22d827d098617bc4ea85f50a9a08b4004807708ce098c0df80170fea05643e18517140e03ac1dd80b70231009e22984c30bea15342fb8541045a05b40db8951168e04945ce8241085210ac03940098fa6010c00480bd0f620d6c0388061056e168c0138575029a20ba038c825008600243d880bd06b6009c030caf101d6285a004c0090f11009e15b85a30b4216942de85870bf229441b3823b0995002600480bd0142102406a85ef004e155c40a402781aa17bc2c485730012028420580bd02d61024013822d0086073c17d80f10fa60d6c52d8b9301b60d8c187809304760b8c36884f70a062b0c0388061160103563e980bd0012010c05087b105f6275420581650812009c11681cf080212f41ad85eb15e2126c07680ef01aa0ddc1b882a902720d8c2c685870aea17d452d80f101262b0c36884e881ab02f4004804301421ec44ea8af101de03b41168401097a0d6c24d85eb05f6102c0b28409004e073c06a813906c60b842c685870aea) (q (ReplayFast.packedGroup 6 0x1ebc26680ad174e17bc4b589cd01ca1ccc00d86d6810f056407c8b73052e29a2029c22100a500c613c8030809b03e4098860d052e0134029cb611241013e3d780ad010d0086027802107ae1ea2027c7a305fa11e405e802102aa0c1c3d34041838220441e38808804305743d2877500820a3405e87af0e6e1eac37c822d00421e9c0be81a50061008624f8359078a0082018c7af0f5200c43d140418f5e1dd402080530e6d010602787a7017a1dd43d787ab078e0104406817d0e16055c3a640418f5e01043d6404f81821ebc009804f1015030600987ab093e057c3d740bd8eba1dd43d785c30e6d02d613e84bb12f606dc23185f7175a2aa2059c199002502b639b85230f5d029e2418a52801f136426d800e814b0234400409f965202d204bc7890e122afc3a5408f856e0c3a046c33f08de15f42c5832f144e2d8a044c077022d01fe22a8a39077e0cfc5b3407184fa06aa034c7dd10021f042e887ae80b7068c02d4065850e27e2030c77f009e1dea02cc75b0f121df43bb8779094228a201fc4550c6203a45c381cc8073127c1e5868280671fac3be85c30ec9004600285668017002c00881390e010046001870900261c1c37880f90016169c369897b0bde25ac5a086ff001a1bd42508b830df5002e0018013050e1c1c21880d28007000c02c80328007004401c800b00262974590834f00b2181c001891b12b20424318808d09b20452001ca5d0016004401c80590026181c14d803f04f20d3c5908b230006246a01cc03900b303e414c403994ba00e202ac455067e0efc2d8403980161c1c0ca800b0022004c22a861d0e061c0436986fb08de0cfc17e83bf14722e3c2bc85af0bb20cbc19983f107ea048404480df043600e201fc0f904e100ce590822080172c8401981490026002c10b803f09ca07b4046825308aa297437186dd067e01261df8a3913a500ce14d803313b6004c0058217007e13940f68b21011a094c37180bf0db900ce024800b0026085c01f84e503da29741f2812f006609e45908013011a094c37186e10b3a1b72019c01312de00ca024c62d0026002c10b803f09ca07b452e83e5164200ce04682530dc61b841c486dc8017012414d8a5d002600fc272800b164203e40198a57044900ce01987d70e821ee437287e10792049a019c04b0f6a1d7c36e87b700661ce2025c45502660482024c03f09ca004c52e8b210fe61f043f486e908b207243e8403f8536003a017c5310f81009606880248027004c3e7402d8502067a010c0c1097204642f285ef1499004e009802d04c6200c01087e70f7e2c7c2d285f9005e09f40d3402f898a200a009c02f100a004c1f0802d0042200c51987bf01aa1eb2017c013005a200c5cc870501f62ca455187ad0e8e0a1c5964013900600843ed8393002620143df83c312fe2ca43d64013804200b440187bf07260f141ac849f00e203042c9837d015a088c5168985012e27040958012805b00bc01f802d0fcd00fe401803f100a1e14010835b1556060c3ed84a1001a1daa01fc80300421e1452e87bf0fce0efc5c7846316421b9a017c049007e012c4018b9914ba1bdc26285f70afa15d452e879308fa0f8c5d883a9100600841f484b901ea2ca42948775069e00bc2838461141e0be4188884b0bda11ca01fc803098a17bc02a89d5004200fc3f34055809603ac5d88785100600841f484c50bde25ac2738927143200841f4805507c2270c4c080a5016a02ba025c02107d2012402584e70f0a041446640558042015402c847b0d1a1f6a02cc72113821c5a02ac02107d20a0c021404b80922ec4401802107d2297426285f909e6012c3cc8985165200ba025c02114ba0f8c5d883e901f62b4c1a7802f119101263f3835b1006008426285ef13aa04043df403b801a002c273804a805b09e44f3800680431fc4010880510061efc01687db16621f9c50d87f8805b2014401802d0b961f9a016c7bf100a200c581820d0f59008601684e5132a0e441ee8a2f0fce1efc3ff806901b61f6a00ec0fd076d0056233831f06ae0c82007c00f16561f6c0078b2b09c20eec1f187dd08aa023a007cb2b09c20eec0c98049001e042c0918015003a00ec16080211296109c1c987ca8077064c26f8b2b0092007409180150216128c201800f089a13840a9805504c6018402c803b00ca29dc0884065816e26c41a7868f0f4501863e0873908aa183c09b813a80ab01540b4877680b3048c00780490326054c04f8a77014e02f408f81fd00fd0156091810b001e0124595819309c227dc21d805500b205e448388ff072a0e4c1b98289117602cc09781371156231c032888080b3042c02a82c10ebd0156091819313ee10ec00a810b001e012459584e100aa0164481894b02f20e4c3b8405983260124595801c80ab0eec19f8021084e1da40bc810e802b04a40858b2b01fe064c5958049003a24a400783930246012459584df032627dc0a9801d002a24840538a7711b20fbc4a44015802a018200ec9f713220b54169801d00b201540c3809e8253257c091cad1165600141c8810b0f7e036c3f340bd817a21e2088c0a70cbd042e00789f710021ffc3de85e30f9901fe483890507de233a007c15313ee1fbc02484df08d2064c4fb8153021620b441082c1001e24a408884250bbe26b42ed807f0dde005424684531051) (ReplayFast.packedGroup 6 0x4403780058002031c00f8027000e003c002800d02e627445668279001604343758ba30dc100160028159003e006c0078455098217bc4ea802715e203ac17d8a4112d617dc000805b16120a1c14e80d30042271c0a187768043003c22a8096803f006c0078455098217bc4ea802715e203ac2fb8575000e2c4c520831512d6162c00283e9000200dc02f848b0922066c0ac801f00b22ab433f87c3004200a200fc00f08aa001c00d84c10bee162c01b8491042a122c21280271482000402f805b0aea0bec047835b0bea00140cf814f0ffa271c0b087bd003e1bea013c00f08aa13042f7896b00021fac01387d500b62dea013c00f08aa13042fb800700021fac2f7896b000a009c01787e5139605543f580cf00772dc4096402f8b16003c22a80010fd62d64236849103360854212857500361edc17c8311005e26dc01d80cf003e04b201dc28708da003c22a80cb001a03c2017c0010fd61edc236801b001e124c25081f10052017c0d88a8b0ef9009e1b480010036003c22a80d70f6d001e00080f700360ce43e1801b001e29041dd8339066a00145d1815900321ed2002c00f0036000400287e10fea29041e68b48800b006c2738180800300bc013800100061f0a000c027005e1f0c01387b3000e009c3bb83d7069e0f5c013801b001e115404f84cb0bee15d418a858b000a10fc21c884d10860c44051848b095a00040488841108e196c023400587ae009c00d800f0996001414387b9165e17d42c387b50a3a1eea002c3d7004e006c00784cb013e1ee4002803b01d6051439c40058bea1ed400283590726024c49582a10ebd00ee00784cb0bde26342fb858b0aea11541dc873905ee05141bc8abf151a0c4421e80a30916066c5d94027805e0f5c00d8031001e2e2c01380030ff9009e018800f17161fb4007802708aa13042fb858b13b2066c2ba814d06720be418880ab0afa2e2c2f1803b00521e0201dc09103360ce42378403085a171c2e4856b0a16140c04c806d00ba2eec045810d00f900c6237800f08aa1f243e9800300ae1de400789a70bee162c4ec819b06720be400784550aea053418882dd005210042018405057215942b4402985f211bc22a84b9169e07c40318028805f0f5c26684e7069e019a007c00f100e00bc018803b013a006a01dcb7900761fa2018c0310077003c403802f0fba2dfc3e0402f801e201c017803b0fe60f5c02087e8807700bc007880707820112017c00f100e010c01787e9007e00ec3f9403f805e1fa4021800f100e11b41ce815907b60fec5c883350c0a15f43e082fd007d010e0218045805e1fa2021c00f100e11b402184cf13d61284400876d02fa003408d40438c02167c0078135100d01061e687c0807f0cbc15f8386807709542d28134805f003c40383d715a60f843f987c1078e00ba007c03b031a1fcc1c887d1001e1fa404a87c0807700ec03787f300061e1c3e8800f0fd212fc3e0846f05fa2c7c2d185ff0e0e06ec59987fa8077159c3e087dd0fa2003c0ad87e8801f13340018b29001d00c61eb87e880470fa427383a900d6008c041402f869e00f4057402387520fa4035803708aa00ec01787b30f8617dc064853706b603142c5828709421ef43af80cb00621bec1468022807711544e28b8f0fa500965d385f70b1611542f789d516c600d42458345068e0cd4246898d0bea161c184803107521ddc37d87b3007e085c502821906b601dc233875f004a0ac4191831d164e0bdc2dc87b4804b1d7c32d84ed06c60d9c3da8391072e00941f280cd00ea02ea01ac4710df500c61f4800309ce0ea40188221008624841e080c9001600ec10b80f2806300c40ca801a8063041c00187d315ba1ff2011c6f7017e1dda010c407080a20d40228836801f201c02087f30036008402080230c360d3c01a83e30fd2006c01080410046186c1a780350f821f741f180310776115c0a389ef0b46003c05240358542138c14f84690f822a0c002804d009e1e6c3c18035028e1e72027c0050fba0eac1e18393109624b438f84bf05f2115c0dd81ef088615fc0eb404d85f2115c3d088270e5620ac25f81bb08060b0409e8b0b0b9e15fc2eb85c1066227640fb841a8047010401187f2806b0f8c3ca879707260eaa011c023004200141f180350fba006c1d587c0806b1f741c987d080471fa40208021004600d41e483bd104100d641383bf1031008e01087dd0036008c17d804100421fcc4f785a30afa006c22b87070f8201a4241808c8047006c020876d094e1fcc238835d05f6115c1a189ef0226168c2d089d50bce15d42c585930b5a008c187848b092200d41f882dd04320e545ab404180220086037802080630be417d881a804317fc00d87870f821fcc38384bf08de06ec3e881030ff5006e3d780210036194432a87ab00261e8c01885ff01b21e9a018c01b00261e8c22a80210f56000c0ae8737098617bc4c68775045a1be405f8b370f5203ac0d7401b80361ec2010c01b01661ec200dc0130042006c1eb84cd09ce013200dc7af08da006c0188287008100c60108031003603e43d7845508da13342d380ad009e2aa424f87a7001a0f6c04380e48063006c3d7846d00421334273803100a60194020c7a90a421e92018c0210062071a00dc04100420eec0ac808716da008407c801b052629a200dc0210016))) (q (q (ReplayFast.packedGroup 5 0x140048701001e199433480070002115403b80b30fc21edc29880d90bde1f544c683e500e21cfc59c80b1157e03ac3b28287164e03340a0844b002900265948000800f0014000877d1652001c002877d001e1e241eb8060800f00040028ad30ef90016007800500121de4003877f00161e243bb8455027e01bc3bd400b800a0024007825f0eed00260008195001e00242368011000e1154006800b0f921b7c3b0802d09422e7c554400b80220034007800900060ea4298825f0bde25ac00b805f139a2dc40054017946a12843af400980060022008c00307520004007845500b600443e181950dd61d2c1408b950fa500460008195002e00440cf800f000600dc4c9860109e2172c000819512f61b7a008c001032a003c00183a900b61ed4370873d05fa25ec14080110bee1a0c0758493094203740404017801e001c3eb81770071001e003800f0006008a003c007000a1dda003c00f000a115423782fd067e0efc03f80491472008c06f85790bb2000c197816300a20484321864705b20682002c00f08aa001c00c84c30bee17bc2be89d5000a11bc17e833f077e015403f8333075a02fc05c4005800e003c22a8019098600140008739045a007c0028019001e001c39c801b0cb6195c22a84c30bea161c00080250df600d43d981bb01520d6c00b80210f6a2b7c3de84270f75008622a84c30bf213cc2fa85870bee15141de84ed07e6261416e809b091229240c881fe803f17bc4ea85f5097217fc3da835d0b7201e429d82f70ebe1ef40538a730dba02843dd401b801e0a1c1518ba50df500660028019000a003c003845501661f242618b950bee17bc1dd898d16361c0c1618a05080611fc3b3401981661ee2003c00f04c601c2002c263001e01c4003800f000a008c3dc8a95174e1d7c2f7896b168205543da4011974e1a0c07685ee800f003c12f800584c62a743e182fd0002003c01187f5000a01dc01b83a908aa1f4c2608b95005617dc1dd81a301d605642be801901c6022419a807b0aaa0cc415f838c800b003c00287c30dd60bac3fe400584c6003c038800f0046115400284c10b961a2454a85ef0f721b743af87b5131a0564070811c800b003c01b87b30dbe0bf41e680b50e7500060008011001e001c3f085310bee162c2ba85ef00360d0c00280030efa115425c834f0f6e2124237804b1316014457a8b4300c62d7a008c007000a000c00d800f08aa0bec1a7803d1092004400f8531148217bc1dd83bf16361ddc03986fa803f00440078007007a0d3c424801b000a000c22a877f0f72130452085f707760b0c58d87028023001c00284cd003600c43d94007800a) (ReplayFast.packedGroup 3 0xe740354011801200143f58007001e1154092814b002200544f58b7b0fca05f43ea40158c0213c42ab873e8023016c0aa806a8017002400287eb08da001c0078455001604940a5873f016e08b42ab81bf0bee17d42f7858b12d61f1c4c387e513d614041dd89890fa9002e00280090fd6003c005800f000a001c00487eb002211b422a80710e7e282c51284d101861c0424e81b10bb225a43f24011800a001c00487eb001e1154008807114160a743804011801e0a1c00480050fd6002e5a287648013002400287c700161edc002800f016617fc3f085e30fa9002e00780050012002c0e680ef09ca1f8402587b68017)) (q (ReplayFast.packedGroup 2 0x1fac236800b0eca1284042803b1449002e0038003000a1fac2368009001e115400687d5010a127c0738aa88013001c0ca8000800f00045bc8009000e001400787eb0016139c00880330e7d0046002800f08aa1cfc2ab85ef12d61edc4e081550fa9002e004800f0016004421880050fd62e444db849f0faa) (ReplayFast.packedGroup 0 0x260004003800306060072001c0070012000c002800f08aa)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15060 : (runProg 6 (evenMask 217) (s15060,get4 s15060 0) p15060).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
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
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 38] [2] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h32 h46 h64 h78 h79 h96 h103 h110 h120 h122 h124
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u15 := (R u79 Z705 79)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u114 := (R u124 (R u122 (R u121 Z2974 121) 122) 124)
  have u106 := (R u124 (R u122 (R u121 Z2975 121) 122) 124)
  have u90 := (R u124 (R u122 (R u121 Z2976 121) 122) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s15060 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z5645 u32 32) u96 96) u126 126),(R u1 Z12 1),(R u1 Z12 1)⟩,Z1153,(R u57 (R u53 Z2512 53) 57),Z3882⟩,⟨⟨(R u79 Z321 79),(R Z6970 u64 64),(R u79 Z321 79),(R u79 Z321 79)⟩,Z1518,(R u117 Z2845 117),(R Z4470 u103 103)⟩,⟨⟨(R u79 Z638 79),Z7615,(R u79 Z638 79),(R u79 Z638 79)⟩,(R u117 Z1903 117),Z3372,(R (R Z5239 u32 32) u96 96)⟩,⟨Z961,Z2220,Z3689,(R (R (R Z5515 u32 32) u96 96) u114 114)⟩⟩,⟨⟨⟨Z35,(R (R Z5736 u103 103) u126 126),Z35,Z35⟩,(R (R Z1230 u96 96) u120 120),(R (R Z2663 u113 113) u123 123),(R Z4214 u106 106)⟩,⟨⟨(R u68 Z371 68),(R Z7035 u64 64),(R u68 Z371 68),(R u68 Z371 68)⟩,(R u79 Z1598 79),(R u57 Z3012 57),(R Z4586 u106 106)⟩,⟨⟨(R u79 Z737 79),(R (R (R Z7684 u46 46) u64 64) u110 110),(R u79 Z737 79),(R u79 Z737 79)⟩,(R Z1975 u110 110),Z3425,(R Z5281 u120 120)⟩,⟨(R u68 Z1002 68),(R u124 Z2278 124),Z3737,(R Z5570 u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z6509,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,(R Z1313 u58 58),(R u53 Z2735 53),Z4367⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z7282 u64 64),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,Z1782,(R (R (R Z3179 u46 46) u58 58) u64 64),Z4672⟩,⟨⟨(R u79 Z754 79),Z7806,(R u79 Z754 79),(R u79 Z754 79)⟩,Z2042,Z3531,(R (R (R Z5345 u32 32) u90 90) u96 96)⟩,⟨(R u117 Z1056 117),Z2404,Z3786,(R (R (R (R Z5606 u32 32) u96 96) u103 103) u126 126)⟩⟩,⟨⟨⟨(R u1 Z181 1),Z6781,(R u1 Z181 1),(R u1 Z181 1)⟩,(R (R Z1441 u90 90) u96 96),(R u53 Z2761 53),(R (R (R Z4432 u32 32) u96 96) u106 106)⟩,⟨⟨(R u4 Z566 4),Z7504,(R u4 Z566 4),(R u4 Z566 4)⟩,(R u4 Z1837 4),(R (R Z3260 u123 123) u125 125),(R (R Z5118 u32 32) u96 96)⟩,⟨⟨(R u65 Z843 65),(R (R (R Z7850 u46 46) u64 64) u110 110),(R u65 Z843 65),(R u65 Z843 65)⟩,Z2151,Z3613,(R (R (R Z5433 u32 32) u96 96) u106 106)⟩,⟨Z1117,(R u79 Z2440 79),Z3833,(R (R Z5625 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5655 u103 103),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1165,Z2573,Z3907⟩,⟨⟨(R u4 Z339 4),Z6986,(R u4 Z339 4),(R u4 Z339 4)⟩,Z1564,Z2878,(R Z4518 u103 103)⟩,⟨⟨(R u78 Z683 78),(R (R (R Z7629 u46 46) u64 64) u110 110),(R u78 Z683 78),(R u78 Z683 78)⟩,Z1924,Z3380,(R (R Z5246 u32 32) u96 96)⟩,⟨Z968,(R (R Z2238 u105 105) u123 123),Z3707,(R (R Z5520 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z5841 u114 114) u126 126),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,(R (R Z1234 u96 96) u120 120),Z2678,(R Z4258 u90 90)⟩,⟨⟨(R u68 Z378 68),Z7071,(R u68 Z378 68),(R u68 Z378 68)⟩,Z1680,(R u124 (R u122 Z3089 122) 124),Z4602⟩,⟨⟨(R u79 Z741 79),(R Z7781 u64 64),(R u79 Z741 79),(R u79 Z741 79)⟩,Z1985,Z3446,(R Z5294 u120 120)⟩,⟨(R u68 Z1010 68),Z2295,Z3750,(R (R Z5590 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z6657 u46 46) u110 110),(R u68 Z164 68),(R u68 Z164 68)⟩,Z1348,(R u117 Z2741 117),(R (R Z4372 u32 32) u96 96)⟩,⟨⟨(R u79 Z525 79),Z7385,(R u79 Z525 79),(R u79 Z525 79)⟩,Z1799,(R (R Z3183 u46 46) u58 58),Z4707⟩,⟨⟨Z758,(R Z7822 u64 64),Z758,Z758⟩,Z2055,Z3548,(R (R (R (R Z5350 u32 32) u90 90) u96 96) u126 126)⟩,⟨(R u117 Z1065 117),Z2412,Z3794,(R (R (R Z5610 u32 32) u96 96) u106 106)⟩⟩,⟨⟨⟨(R u65 Z207 65),Z6823,(R u65 Z207 65),(R u65 Z207 65)⟩,Z1470,Z2806,(R (R Z4439 u32 32) u96 96)⟩,⟨⟨(R u68 Z590 68),(R (R Z7518 u46 46) u110 110),(R u68 Z590 68),(R u68 Z590 68)⟩,(R u68 Z1853 68),Z3317,(R (R (R Z5125 u32 32) u96 96) u126 126)⟩,⟨Z877,Z2189,Z3639,(R (R (R Z5437 u32 32) u96 96) u114 114)⟩,⟨Z1127,Z2454,Z3861,(R (R (R Z5630 u32 32) u96 96) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5680,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1180,(R Z2585 u58 58),(R (R Z4138 u32 32) u96 96)⟩,⟨⟨(R u4 Z346 4),Z7009,(R u4 Z346 4),(R u4 Z346 4)⟩,Z1590,(R Z2883 u64 64),(R Z4526 u103 103)⟩,⟨⟨(R u78 Z690 78),(R Z7642 u64 64),(R u78 Z690 78),(R u78 Z690 78)⟩,(R Z1948 u46 46),Z3386,(R Z5261 u103 103)⟩,⟨(R u4 Z980 4),Z2242,Z3715,(R Z5535 u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z6077,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,(R u57 Z1248 57),(R u53 Z2721 53),(R Z4266 u90 90)⟩,⟨⟨(R u1 Z398 1),(R Z7117 u64 64),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1712,(R u124 (R u122 Z3094 122) 124),Z4620⟩,⟨⟨(R u79 Z745 79),(R Z7790 u64 64),(R u79 Z745 79),(R u79 Z745 79)⟩,Z2000,Z3472,(R (R (R Z5314 u32 32) u90 90) u96 96)⟩,⟨Z1023,Z2321,Z3761,(R (R Z5597 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z6719,(R u68 Z168 68),(R u68 Z168 68)⟩,(R (R Z1390 u89 89) u123 123),(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R Z4421 u32 32) u96 96)⟩,⟨⟨(R u4 Z548 4),Z7428,(R u4 Z548 4),(R u4 Z548 4)⟩,Z1815,(R Z3233 u64 64),(R Z4731 u126 126)⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),(R Z7831 u64 64),(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,(R Z2078 u103 103),Z3570,(R (R Z5372 u90 90) u103 103)⟩,⟨Z1082,(R Z2426 u15 15),Z3806,(R (R (R (R Z5615 u32 32) u96 96) u106 106) u126 126)⟩⟩,⟨⟨⟨(R Z249 u14 14),Z6895,(R Z249 u14 14),(R Z249 u14 14)⟩,(R (R Z1496 u89 89) u125 125),(R u53 Z2810 53),(R (R Z4450 u32 32) u96 96)⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R (R Z7563 u46 46) u64 64) u110 110),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,(R u68 Z1860 68),Z3331,(R (R (R Z5195 u32 32) u90 90) u96 96)⟩,⟨(R Z911 u90 90),Z2195,Z3651,(R (R Z5454 u103 103) u106 106)⟩,⟨Z1131,(R (R Z2475 u46 46) u64 64),Z3874,(R (R (R Z5634 u32 32) u96 96) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5723 u103 103) u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1189,Z2635,Z4194⟩,⟨⟨(R u4 Z353 4),(R Z7021 u64 64),(R u4 Z353 4),(R u4 Z353 4)⟩,Z1594,(R u57 Z2926 57),(R Z4550 u103 103)⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R (R Z7663 u46 46) u110 110),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,(R Z1971 u110 110),Z3417,(R (R Z5266 u103 103) u126 126)⟩,⟨(R u4 Z987 4),(R Z2267 u60 60),Z3727,(R Z5555 u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z6377,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,Z1302,(R u53 Z2726 53),(R (R Z4318 u32 32) u96 96)⟩,⟨⟨Z450,(R Z7201 u64 64),Z450,Z450⟩,Z1736,(R u57 (R u53 Z3110 53) 57),Z4646⟩,⟨⟨(R u79 Z750 79),Z7800,(R u79 Z750 79),(R u79 Z750 79)⟩,Z2033,Z3503,(R (R (R (R Z5341 u32 32) u90 90) u96 96) u103 103)⟩,⟨(R u53 Z1033 53),(R (R Z2347 u105 105) u125 125),Z3776,(R (R (R Z5601 u32 32) u96 96) u103 103)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z6742,(R u68 Z173 68),(R u68 Z173 68)⟩,(R Z1415 u32 32),(R u53 Z2757 53),(R (R (R Z4426 u32 32) u96 96) u103 103)⟩,⟨⟨(R u4 Z560 4),(R Z7473 u64 64),(R u4 Z560 4),(R u4 Z560 4)⟩,(R u4 Z1827 4),Z3245,(R (R Z5102 u32 32) u96 96)⟩,⟨⟨(R u79 (R u78 Z788 78) 79),(R (R (R Z7839 u46 46) u64 64) u110 110),(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,(R u57 Z2086 57),Z3589,(R (R Z5417 u90 90) u126 126)⟩,⟨Z1100,Z2433,Z3827,(R (R (R Z5619 u32 32) u96 96) u114 114)⟩⟩,⟨⟨⟨Z277,(R Z6945 u64 64),Z277,Z277⟩,Z1500,(R u53 Z2820 53),(R (R (R Z4462 u32 32) u96 96) u126 126)⟩,⟨⟨(R u79 (R u78 Z628 78) 79),(R Z7577 u64 64),(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,(R u53 Z1874 53),Z3352,(R (R Z5235 u32 32) u96 96)⟩,⟨Z935,Z2207,Z3682,(R (R (R Z5511 u32 32) u96 96) u106 106)⟩,⟨Z1137,Z2498,Z3878,(R (R (R (R Z5639 u32 32) u96 96) u114 114) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R (R (R Z5648 u32 32) u96 96) u120 120) u126 126),(R u1 Z13 1),(R u1 Z13 1)⟩,Z1158,(R u57 (R u53 Z2518 53) 57),Z3883⟩,⟨⟨(R Z330 u103 103),Z6976,(R Z330 u103 103),(R Z330 u103 103)⟩,(R u78 Z1534 78),(R u117 Z2847 117),Z4478⟩,⟨⟨(R u79 Z640 79),(R Z7617 u64 64),(R u79 Z640 79),(R u79 Z640 79)⟩,(R u117 Z1905 117),Z3373,(R (R Z5240 u32 32) u96 96)⟩,⟨Z964,Z2222,Z3691,(R (R Z5516 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z5749 u103 103) u120 120),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,(R Z1231 u120 120),(R (R Z2665 u113 113) u123 123),Z4222⟩,⟨⟨(R u68 Z372 68),(R Z7036 u64 64),(R u68 Z372 68),(R u68 Z372 68)⟩,(R u79 Z1599 79),(R u57 Z3013 57),Z4590⟩,⟨⟨(R u79 Z738 79),(R (R Z7728 u46 46) u110 110),(R u79 Z738 79),(R u79 Z738 79)⟩,(R Z1976 u110 110),Z3427,(R Z5290 u126 126)⟩,⟨(R u68 Z1004 68),(R u124 Z2285 124),Z3738,(R (R (R Z5587 u32 32) u96 96) u103 103)⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R Z6553 u46 46) u110 110),(R u4 Z146 4),(R u4 Z146 4)⟩,Z1341,(R u53 Z2736 53),(R (R Z4369 u32 32) u96 96)⟩,⟨⟨(R Z514 u15 15),(R Z7286 u64 64),(R Z514 u15 15),(R Z514 u15 15)⟩,Z1787,(R (R Z3180 u58 58) u64 64),(R Z4690 u114 114)⟩,⟨⟨(R u79 Z755 79),(R (R (R Z7814 u46 46) u64 64) u110 110),(R u79 Z755 79),(R u79 Z755 79)⟩,Z2044,Z3534,(R (R (R (R Z5346 u32 32) u90 90) u96 96) u114 114)⟩,⟨(R u117 Z1058 117),Z2406,Z3787,(R (R (R Z5607 u32 32) u96 96) u103 103)⟩⟩,⟨⟨⟨(R u1 Z182 1),(R Z6792 u64 64),(R u1 Z182 1),(R u1 Z182 1)⟩,Z1447,(R u53 Z2762 53),(R (R Z4434 u32 32) u96 96)⟩,⟨⟨(R u68 Z574 68),Z7506,(R u68 Z574 68),(R u68 Z574 68)⟩,(R u4 Z1838 4),(R (R Z3263 u123 123) u125 125),(R (R Z5119 u32 32) u96 96)⟩,⟨⟨Z864,(R (R (R Z7851 u46 46) u64 64) u110 110),Z864,Z864⟩,(R (R Z2157 u46 46) u58 58),Z3620,(R (R Z5434 u32 32) u96 96)⟩,⟨Z1123,(R u79 Z2443 79),Z3835,(R (R (R Z5626 u32 32) u96 96) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5656 u103 103),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1176,Z2576,Z4122⟩,⟨⟨(R u4 Z340 4),Z7003,(R u4 Z340 4),(R u4 Z340 4)⟩,Z1566,(R Z2880 u64 64),(R Z4520 u103 103)⟩,⟨⟨(R u78 Z684 78),(R Z7632 u64 64),(R u78 Z684 78),(R u78 Z684 78)⟩,Z1928,Z3382,(R Z5247 u103 103)⟩,⟨Z970,(R (R Z2239 u105 105) u123 123),Z3710,(R Z5521 u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z5845 u126 126),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,(R u57 Z1239 57),Z2679,(R (R (R Z4261 u32 32) u90 90) u96 96)⟩,⟨⟨(R u68 Z379 68),(R Z7106 u64 64),(R u68 Z379 68),(R u68 Z379 68)⟩,(R u65 Z1689 65),(R u124 (R u122 Z3090 122) 124),(R Z4606 u120 120)⟩,⟨⟨(R u79 Z742 79),Z7782,(R u79 Z742 79),(R u79 Z742 79)⟩,Z1986,Z3469,(R Z5296 u126 126)⟩,⟨(R u68 Z1012 68),(R Z2316 u46 46),Z3756,(R (R Z5591 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z6661,(R u68 Z165 68),(R u68 Z165 68)⟩,Z1349,(R u117 Z2744 117),Z4374⟩,⟨⟨Z535,(R Z7387 u64 64),Z535,Z535⟩,Z1805,(R (R (R Z3184 u46 46) u58 58) u64 64),(R (R Z4714 u120 120) u126 126)⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R Z7826 u64 64),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,Z2067,Z3563,(R (R (R Z5351 u32 32) u90 90) u96 96)⟩,⟨(R u117 Z1067 117),Z2413,Z3799,(R (R (R (R Z5611 u32 32) u96 96) u106 106) u114 114)⟩⟩,⟨⟨⟨(R u65 Z208 65),Z6833,(R u65 Z208 65),(R u65 Z208 65)⟩,Z1471,(R u53 Z2807 53),(R (R Z4442 u32 32) u96 96)⟩,⟨⟨Z599,Z7520,Z599,Z599⟩,(R u68 Z1854 68),Z3321,(R (R Z5126 u32 32) u96 96)⟩,⟨Z879,Z2191,Z3642,(R (R (R Z5439 u32 32) u96 96) u120 120)⟩,⟨Z1128,Z2459,Z3866,(R (R Z5631 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5696 u114 114) u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1181,Z2621,(R Z4174 u120 120)⟩,⟨⟨(R u4 Z347 4),Z7010,(R u4 Z347 4),(R u4 Z347 4)⟩,(R u79 Z1591 79),(R u57 Z2920 57),(R (R Z4530 u103 103) u114 114)⟩,⟨⟨(R u78 Z692 78),(R Z7651 u64 64),(R u78 Z692 78),(R u78 Z692 78)⟩,(R Z1949 u46 46),Z3390,(R (R Z5262 u103 103) u114 114)⟩,⟨(R u4 Z982 4),Z2243,Z3719,(R (R Z5538 u103 103) u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z6145,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,Z1291,(R u53 Z2722 53),(R Z4309 u90 90)⟩,⟨⟨(R u65 Z415 65),(R Z7127 u64 64),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1720,(R u124 Z3096 124),Z4622⟩,⟨⟨(R u79 Z746 79),(R (R (R Z7793 u46 46) u64 64) u110 110),(R u79 Z746 79),(R u79 Z746 79)⟩,Z2001,Z3489,(R Z5315 u90 90)⟩,⟨(R u53 Z1027 53),(R (R (R Z2342 u105 105) u110 110) u125 125),Z3762,(R (R (R (R Z5598 u32 32) u96 96) u103 103) u106 106)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z6724,(R u68 Z169 68),(R u68 Z169 68)⟩,(R (R Z1391 u89 89) u123 123),(R u53 Z2754 53),(R (R Z4422 u32 32) u96 96)⟩,⟨⟨(R u4 Z551 4),(R Z7433 u64 64),(R u4 Z551 4),(R u4 Z551 4)⟩,(R Z1816 u103 103),(R Z3234 u64 64),(R (R Z5060 u32 32) u96 96)⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z7832 u64 64),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,(R (R Z2079 u103 103) u120 120),Z3583,(R (R Z5381 u90 90) u106 106)⟩,⟨Z1088,Z2428,Z3808,(R (R (R Z5616 u32 32) u96 96) u106 106)⟩⟩,⟨⟨⟨(R Z250 u14 14),Z6910,(R Z250 u14 14),(R Z250 u14 14)⟩,(R Z1497 u125 125),(R u53 Z2817 53),(R (R (R Z4453 u32 32) u96 96) u120 120)⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z7567,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,(R u68 Z1862 68),Z3337,(R (R Z5197 u90 90) u103 103)⟩,⟨(R (R Z914 u90 90) u114 114),Z2198,Z3671,(R (R Z5460 u103 103) u120 120)⟩,⟨Z1132,(R (R Z2477 u46 46) u64 64),Z3875,(R (R (R Z5636 u32 32) u96 96) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5730 u103 103) u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1195,Z2639,Z4198⟩,⟨⟨(R u68 Z361 68),(R Z7026 u64 64),(R u68 Z361 68),(R u68 Z361 68)⟩,(R u79 Z1595 79),(R (R u57 Z2929 57) u58 58),(R Z4552 u103 103)⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R (R Z7674 u46 46) u110 110),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,(R Z1972 u110 110),Z3418,(R (R Z5271 u106 106) u114 114)⟩,⟨(R u4 Z989 4),(R Z2268 u60 60),Z3729,(R Z5557 u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z6425,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,Z1305,(R u53 Z2728 53),Z4322⟩,⟨⟨Z456,(R Z7226 u64 64),Z456,Z456⟩,(R (R Z1762 u106 106) u114 114),(R u57 (R u53 Z3116 53) 57),(R Z4658 u120 120)⟩,⟨⟨(R u79 Z751 79),Z7801,(R u79 Z751 79),(R u79 Z751 79)⟩,Z2034,Z3505,(R (R (R (R Z5342 u32 32) u90 90) u96 96) u106 106)⟩,⟨(R u53 Z1038 53),Z2401,Z3778,(R (R (R (R Z5602 u32 32) u96 96) u103 103) u114 114)⟩⟩,⟨⟨⟨(R u68 Z174 68),Z6758,(R u68 Z174 68),(R u68 Z174 68)⟩,(R (R Z1419 u32 32) u60 60),(R u53 Z2758 53),(R (R (R Z4427 u32 32) u96 96) u103 103)⟩,⟨⟨(R u4 Z561 4),(R Z7478 u64 64),(R u4 Z561 4),(R u4 Z561 4)⟩,(R u4 Z1828 4),Z3257,(R (R Z5115 u32 32) u96 96)⟩,⟨⟨Z811,(R Z7841 u64 64),Z811,Z811⟩,(R u57 Z2089 57),Z3591,(R (R Z5418 u32 32) u96 96)⟩,⟨Z1101,(R u79 Z2434 79),Z3828,(R (R (R Z5621 u32 32) u96 96) u120 120)⟩⟩,⟨⟨⟨Z281,Z6953,Z281,Z281⟩,Z1505,(R u53 Z2821 53),(R (R (R Z4464 u32 32) u96 96) u126 126)⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z7586,(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,(R u53 Z1879 53),Z3353,(R (R (R Z5236 u32 32) u96 96) u103 103)⟩,⟨Z938,Z2210,Z3683,(R (R Z5512 u32 32) u96 96)⟩,⟨Z1143,(R Z2502 u110 110),Z3879,(R (R (R (R Z5641 u32 32) u96 96) u114 114) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z5649 u32 32) u96 96) u120 120),(R u1 Z14 1),(R u1 Z14 1)⟩,Z1161,(R u57 (R u53 Z2524 53) 57),Z3884⟩,⟨⟨Z334,(R (R Z6978 u46 46) u110 110),Z334,Z334⟩,(R (R (R Z1548 u90 90) u96 96) u126 126),Z2865,Z4510⟩,⟨⟨(R u79 Z641 79),(R Z7622 u64 64),(R u79 Z641 79),(R u79 Z641 79)⟩,(R u117 Z1907 117),Z3375,(R (R (R Z5243 u32 32) u96 96) u120 120)⟩,⟨Z966,Z2224,Z3692,(R (R (R Z5517 u32 32) u96 96) u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z5752 u103 103) u126 126),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,(R (R Z1232 u96 96) u120 120),Z2666,(R Z4230 u114 114)⟩,⟨⟨(R u68 Z373 68),Z7038,(R u68 Z373 68),(R u68 Z373 68)⟩,(R Z1601 u96 96),(R u57 Z3014 57),Z4596⟩,⟨⟨(R u79 Z739 79),(R (R (R Z7729 u46 46) u64 64) u110 110),(R u79 Z739 79),(R u79 Z739 79)⟩,Z1982,Z3441,(R Z5292 u114 114)⟩,⟨(R u68 Z1006 68),(R u124 Z2287 124),Z3739,(R (R (R Z5588 u32 32) u96 96) u106 106)⟩⟩,⟨⟨⟨(R u4 Z152 4),Z6577,(R u4 Z152 4),(R u4 Z152 4)⟩,Z1346,(R u117 Z2737 117),(R (R Z4370 u32 32) u96 96)⟩,⟨⟨(R Z515 u15 15),(R (R (R Z7289 u46 46) u64 64) u110 110),(R Z515 u15 15),(R Z515 u15 15)⟩,Z1789,(R (R (R Z3181 u46 46) u58 58) u64 64),(R Z4692 u114 114)⟩,⟨⟨(R u79 Z756 79),(R Z7817 u64 64),(R u79 Z756 79),(R u79 Z756 79)⟩,Z2047,Z3540,(R (R (R Z5347 u32 32) u90 90) u96 96)⟩,⟨(R u117 Z1062 117),Z2407,Z3791,(R (R (R Z5608 u32 32) u96 96) u106 106)⟩⟩,⟨⟨⟨(R u1 Z186 1),Z6800,(R u1 Z186 1),(R u1 Z186 1)⟩,Z1450,(R u53 Z2763 53),(R (R Z4437 u32 32) u96 96)⟩,⟨⟨(R u68 Z581 68),(R (R Z7508 u46 46) u110 110),(R u68 Z581 68),(R u68 Z581 68)⟩,(R u68 Z1848 68),(R u124 Z3296 124),(R (R Z5120 u32 32) u96 96)⟩,⟨Z873,(R (R Z2159 u46 46) u58 58),Z3621,(R (R Z5435 u32 32) u96 96)⟩,⟨Z1125,(R u79 Z2446 79),Z3837,(R (R Z5627 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5658 u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1177,(R Z2581 u58 58),(R Z4126 u90 90)⟩,⟨⟨(R u4 Z341 4),(R (R Z7005 u46 46) u110 110),(R u4 Z341 4),(R u4 Z341 4)⟩,Z1568,(R Z2881 u64 64),(R Z4522 u103 103)⟩,⟨⟨(R u78 Z686 78),(R (R Z7639 u46 46) u110 110),(R u78 Z686 78),(R u78 Z686 78)⟩,Z1937,Z3384,Z5251⟩,⟨(R u4 Z976 4),(R Z2240 u123 123),Z3712,Z5525⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z5848 u120 120) u126 126),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,(R u57 Z1242 57),(R Z2690 u60 60),(R (R (R Z4262 u32 32) u90 90) u96 96)⟩,⟨⟨(R u1 Z389 1),Z7112,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u65 Z1692 65),(R u124 (R u122 Z3091 122) 124),(R Z4614 u126 126)⟩,⟨⟨(R u79 Z743 79),Z7784,(R u79 Z743 79),(R u79 Z743 79)⟩,Z1995,Z3470,(R (R Z5301 u114 114) u126 126)⟩,⟨(R u68 Z1013 68),(R Z2319 u46 46),Z3758,(R (R (R Z5594 u32 32) u96 96) u120 120)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z6669 u64 64),(R u68 Z166 68),(R u68 Z166 68)⟩,Z1372,(R u117 Z2745 117),(R Z4398 u114 114)⟩,⟨⟨(R u79 Z538 79),(R (R (R Z7394 u46 46) u64 64) u110 110),(R u79 Z538 79),(R u79 Z538 79)⟩,(R Z1813 u103 103),Z3211,(R Z4718 u120 120)⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R (R Z7828 u46 46) u110 110),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,Z2071,Z3566,(R (R Z5352 u90 90) u103 103)⟩,⟨(R u117 Z1069 117),Z2415,Z3801,(R (R (R Z5612 u32 32) u96 96) u106 106)⟩⟩,⟨⟨⟨(R u65 Z213 65),Z6850,(R u65 Z213 65),(R u65 Z213 65)⟩,Z1472,(R u53 Z2808 53),(R (R (R Z4445 u32 32) u96 96) u114 114)⟩,⟨⟨Z618,Z7533,Z618,Z618⟩,(R u68 Z1857 68),Z3323,(R Z5147 u103 103)⟩,⟨Z882,Z2193,Z3645,(R (R (R Z5441 u32 32) u96 96) u126 126)⟩,⟨Z1129,Z2463,Z3868,(R (R (R Z5632 u32 32) u96 96) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5707 u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1182,Z2622,(R Z4182 u126 126)⟩,⟨⟨(R u4 Z351 4),Z7013,(R u4 Z351 4),(R u4 Z351 4)⟩,Z1592,(R u57 Z2921 57),(R Z4534 u103 103)⟩,⟨⟨(R u78 Z695 78),(R (R Z7656 u46 46) u110 110),(R u78 Z695 78),(R u78 Z695 78)⟩,(R Z1950 u46 46),Z3412,(R Z5263 u103 103)⟩,⟨(R u4 Z984 4),Z2249,Z3725,(R (R Z5540 u103 103) u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z6277 u46 46) u110 110),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,Z1294,(R u53 Z2724 53),(R Z4311 u90 90)⟩,⟨⟨(R u65 Z418 65),(R (R (R Z7169 u46 46) u64 64) u110 110),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1723,(R u124 Z3098 124),(R Z4634 u120 120)⟩,⟨⟨(R u79 Z747 79),(R Z7796 u64 64),(R u79 Z747 79),(R u79 Z747 79)⟩,Z2030,Z3491,(R (R (R Z5327 u32 32) u90 90) u96 96)⟩,⟨(R u53 Z1030 53),(R (R (R Z2344 u105 105) u110 110) u125 125),Z3763,(R (R (R Z5599 u32 32) u96 96) u103 103)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z6725,(R u68 Z170 68),(R u68 Z170 68)⟩,(R Z1392 u123 123),(R u53 Z2755 53),(R (R Z4423 u32 32) u96 96)⟩,⟨⟨(R u4 Z554 4),(R Z7443 u64 64),(R u4 Z554 4),(R u4 Z554 4)⟩,(R Z1817 u103 103),(R Z3235 u64 64),(R (R (R Z5075 u32 32) u90 90) u96 96)⟩,⟨⟨(R u79 (R u78 Z785 78) 79),Z7834,(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,(R (R Z2080 u103 103) u120 120),Z3585,(R Z5402 u90 90)⟩,⟨Z1090,Z2430,Z3823,(R (R Z5617 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z254 u14 14),Z6934,(R Z254 u14 14),(R Z254 u14 14)⟩,(R (R Z1498 u89 89) u125 125),(R u53 Z2818 53),(R (R (R Z4454 u32 32) u96 96) u120 120)⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R (R Z7574 u46 46) u110 110),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,(R u68 Z1864 68),Z3341,(R (R Z5209 u32 32) u96 96)⟩,⟨(R (R Z915 u90 90) u114 114),Z2204,Z3675,(R (R Z5509 u32 32) u96 96)⟩,⟨Z1134,(R (R Z2478 u46 46) u64 64),Z3876,(R (R Z5637 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5732 u103 103) u114 114),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1198,(R (R Z2660 u113 113) u123 123),(R (R Z4201 u32 32) u96 96)⟩,⟨⟨(R u68 Z366 68),(R Z7030 u64 64),(R u68 Z366 68),(R u68 Z366 68)⟩,(R u79 Z1596 79),(R u57 Z3010 57),(R Z4554 u106 106)⟩,⟨⟨(R u79 Z734 79),(R (R Z7678 u46 46) u110 110),(R u79 Z734 79),(R u79 Z734 79)⟩,Z1973,Z3422,(R Z5272 u106 106)⟩,⟨(R u4 Z990 4),(R u124 Z2274 124),Z3733,(R Z5564 u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z6469,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,(R Z1310 u58 58),(R u53 Z2729 53),(R Z4326 u103 103)⟩,⟨⟨(R Z461 u14 14),(R Z7237 u64 64),(R Z461 u14 14),(R Z461 u14 14)⟩,(R (R Z1764 u106 106) u114 114),(R u57 (R u53 Z3122 53) 57),(R Z4666 u126 126)⟩,⟨⟨(R u79 Z752 79),(R Z7802 u64 64),(R u79 Z752 79),(R u79 Z752 79)⟩,Z2036,Z3527,(R (R (R Z5343 u32 32) u90 90) u96 96)⟩,⟨(R u53 Z1041 53),Z2402,Z3780,(R (R (R Z5603 u32 32) u96 96) u103 103)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z6759,(R u1 Z176 1),(R u1 Z176 1)⟩,(R (R Z1420 u32 32) u60 60),(R u53 Z2759 53),(R (R (R Z4429 u32 32) u96 96) u106 106)⟩,⟨⟨(R u4 Z563 4),(R (R (R Z7485 u46 46) u64 64) u110 110),(R u4 Z563 4),(R u4 Z563 4)⟩,(R u4 Z1834 4),(R (R Z3258 u123 123) u125 125),(R (R (R Z5116 u32 32) u96 96) u103 103)⟩,⟨⟨(R u1 Z817 1),(R (R Z7843 u46 46) u110 110),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u57 Z2095 57),Z3595,(R (R Z5431 u32 32) u96 96)⟩,⟨Z1114,(R u79 Z2437 79),Z3829,(R (R (R Z5623 u32 32) u96 96) u126 126)⟩⟩,⟨⟨⟨(R Z302 u15 15),Z6965,(R Z302 u15 15),(R Z302 u15 15)⟩,Z1507,(R u53 Z2822 53),(R (R Z4466 u32 32) u96 96)⟩,⟨⟨(R u78 Z635 78),(R (R Z7601 u46 46) u110 110),(R u78 Z635 78),(R u78 Z635 78)⟩,(R u53 Z1885 53),Z3355,(R (R (R Z5237 u32 32) u96 96) u106 106)⟩,⟨Z940,Z2212,Z3684,(R (R Z5513 u32 32) u96 96)⟩,⟨Z1146,(R Z2503 u110 110),Z3880,(R (R (R Z5642 u32 32) u96 96) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z5652 u32 32) u96 96) u126 126),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1163,(R u57 (R u53 Z2525 53) 57),Z3885⟩,⟨⟨(R u4 Z335 4),(R Z6981 u64 64),(R u4 Z335 4),(R u4 Z335 4)⟩,Z1553,Z2875,(R (R Z4514 u103 103) u106 106)⟩,⟨⟨(R u78 Z681 78),(R Z7626 u64 64),(R u78 Z681 78),(R u78 Z681 78)⟩,(R u117 Z1914 117),Z3376,(R (R (R Z5245 u32 32) u96 96) u126 126)⟩,⟨Z967,(R (R Z2236 u105 105) u123 123),Z3696,(R (R (R Z5519 u32 32) u96 96) u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z5800 u126 126),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,(R (R Z1233 u96 96) u120 120),Z2667,Z4251⟩,⟨⟨(R u68 Z377 68),Z7042,(R u68 Z377 68),(R u68 Z377 68)⟩,(R u1 Z1663 1),(R u57 Z3015 57),(R Z4598 u114 114)⟩,⟨⟨(R u79 Z740 79),(R (R (R Z7765 u46 46) u64 64) u110 110),(R u79 Z740 79),(R u79 Z740 79)⟩,Z1984,Z3443,Z5293⟩,⟨(R u68 Z1008 68),(R Z2290 u106 106),Z3741,(R (R Z5589 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z6653,(R u4 Z158 4),(R u4 Z158 4)⟩,Z1347,(R u117 Z2740 117),(R (R Z4371 u32 32) u96 96)⟩,⟨⟨Z517,(R Z7331 u64 64),Z517,Z517⟩,Z1790,(R (R Z3182 u46 46) u64 64),Z4706⟩,⟨⟨(R u79 Z757 79),Z7821,(R u79 Z757 79),(R u79 Z757 79)⟩,Z2050,Z3546,(R (R (R (R Z5348 u32 32) u90 90) u96 96) u120 120)⟩,⟨(R u117 Z1064 117),Z2409,Z3793,(R (R (R Z5609 u32 32) u96 96) u106 106)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z6812,(R u65 Z202 65),(R u65 Z202 65)⟩,Z1469,(R u117 Z2789 117),(R (R Z4438 u32 32) u96 96)⟩,⟨⟨(R u68 Z587 68),Z7510,(R u68 Z587 68),(R u68 Z587 68)⟩,(R u68 Z1851 68),(R (R (R Z3314 u96 96) u120 120) u126 126),(R (R (R Z5123 u32 32) u96 96) u120 120)⟩,⟨Z875,(R (R Z2161 u46 46) u58 58),Z3629,(R (R Z5436 u32 32) u96 96)⟩,⟨Z1126,(R Z2448 u103 103),Z3854,(R (R (R Z5628 u32 32) u96 96) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5661 u103 103) u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1179,(R Z2582 u58 58),Z4134⟩,⟨⟨(R u4 Z345 4),(R Z7008 u64 64),(R u4 Z345 4),(R u4 Z345 4)⟩,Z1571,Z2882,(R Z4524 u103 103)⟩,⟨⟨(R u78 Z689 78),Z7641,(R u78 Z689 78),(R u78 Z689 78)⟩,(R Z1945 u46 46),Z3385,(R Z5260 u103 103)⟩,⟨(R u4 Z978 4),(R (R Z2241 u105 105) u123 123),Z3713,(R Z5528 u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z5871 u120 120) u126 126),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,(R u57 Z1244 57),(R (R Z2715 u114 114) u120 120),(R (R (R Z4264 u32 32) u90 90) u96 96)⟩,⟨⟨(R u1 Z392 1),(R (R Z7114 u46 46) u110 110),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u65 Z1698 65),(R u124 (R u122 Z3092 122) 124),Z4618⟩,⟨⟨(R u79 Z744 79),(R Z7786 u64 64),(R u79 Z744 79),(R u79 Z744 79)⟩,Z1998,Z3471,(R Z5305 u126 126)⟩,⟨(R u68 Z1015 68),(R Z2320 u46 46),Z3759,(R (R (R Z5596 u32 32) u96 96) u126 126)⟩⟩,⟨⟨⟨(R u68 Z167 68),Z6716,(R u68 Z167 68),(R u68 Z167 68)⟩,(R (R Z1389 u89 89) u123 123),(R u117 Z2751 117),(R Z4406 u120 120)⟩,⟨⟨Z543,(R Z7422 u64 64),Z543,Z543⟩,(R Z1814 u103 103),(R Z3232 u64 64),(R Z4719 u120 120)⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z7829 u46 46) u64 64) u110 110),(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,(R (R Z2077 u103 103) u120 120),Z3568,(R Z5362 u90 90)⟩,⟨Z1076,Z2418,Z3803,(R (R (R (R Z5613 u32 32) u96 96) u106 106) u120 120)⟩⟩,⟨⟨⟨Z228,(R (R (R Z6880 u46 46) u64 64) u110 110),Z228,Z228⟩,Z1476,(R u53 Z2809 53),(R (R (R Z4446 u32 32) u96 96) u114 114)⟩,⟨⟨Z619,(R (R Z7562 u46 46) u110 110),Z619,Z619⟩,(R u68 Z1859 68),Z3325,(R Z5176 u126 126)⟩,⟨Z885,Z2194,Z3647,(R (R Z5442 u32 32) u96 96)⟩,⟨Z1130,Z2472,Z3873,(R (R Z5633 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5721 u103 103) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1186,Z2634,(R Z4190 u90 90)⟩,⟨⟨(R u4 Z352 4),(R (R Z7018 u46 46) u110 110),(R u4 Z352 4),(R u4 Z352 4)⟩,(R u79 Z1593 79),(R u57 Z2922 57),(R (R Z4538 u103 103) u120 120)⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z7659 u64 64),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,Z1963,Z3413,(R (R Z5264 u103 103) u120 120)⟩,⟨(R u4 Z986 4),Z2255,Z3726,(R (R Z5549 u106 106) u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z6333 u46 46) u110 110),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,Z1300,(R u53 Z2725 53),Z4314⟩,⟨⟨Z440,Z7191,Z440,Z440⟩,Z1729,(R u124 (R Z3103 u123 123) 124),(R Z4642 u126 126)⟩,⟨⟨(R u79 Z749 79),Z7797,(R u79 Z749 79),(R u79 Z749 79)⟩,Z2032,Z3501,(R (R (R Z5340 u32 32) u90 90) u96 96)⟩,⟨(R u53 Z1032 53),(R (R (R Z2346 u105 105) u110 110) u125 125),Z3775,(R (R (R Z5600 u32 32) u96 96) u103 103)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z6728,(R u68 Z171 68),(R u68 Z171 68)⟩,(R (R Z1393 u89 89) u123 123),(R u53 Z2756 53),(R (R (R Z4425 u32 32) u96 96) u103 103)⟩,⟨⟨(R u4 Z557 4),(R Z7460 u64 64),(R u4 Z557 4),(R u4 Z557 4)⟩,(R u4 Z1822 4),Z3237,(R (R Z5089 u32 32) u96 96)⟩,⟨⟨(R u79 (R u78 Z786 78) 79),(R (R Z7837 u46 46) u110 110),(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,(R (R Z2081 u103 103) u120 120),Z3586,(R (R Z5414 u90 90) u120 120)⟩,⟨Z1098,(R u79 Z2431 79),Z3826,(R (R Z5618 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u78 Z274 78),Z6940,(R u78 Z274 78),(R u78 Z274 78)⟩,(R (R Z1499 u89 89) u125 125),(R u53 Z2819 53),(R (R (R Z4461 u32 32) u96 96) u126 126)⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z7576,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,Z1871,Z3351,(R (R Z5222 u32 32) u96 96)⟩,⟨(R (R Z916 u90 90) u114 114),Z2206,Z3677,(R (R (R Z5510 u32 32) u96 96) u103 103)⟩,⟨Z1135,Z2485,Z3877,(R (R (R Z5638 u32 32) u96 96) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z5734 u103 103) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,(R Z1203 u32 32),(R (R Z2661 u113 113) u123 123),(R (R Z4202 u32 32) u96 96)⟩,⟨⟨(R u68 Z367 68),(R (R (R Z7033 u46 46) u64 64) u110 110),(R u68 Z367 68),(R u68 Z367 68)⟩,Z1597,(R u57 Z3011 57),(R Z4558 u106 106)⟩,⟨⟨(R u79 Z736 79),(R (R Z7683 u46 46) u110 110),(R u79 Z736 79),(R u79 Z736 79)⟩,(R Z1974 u110 110),Z3424,(R (R Z5275 u106 106) u126 126)⟩,⟨(R u68 Z999 68),(R u124 Z2276 124),Z3735,(R Z5568 u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z6471,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,(R Z1311 u58 58),(R u53 Z2731 53),Z4338⟩,⟨⟨(R Z462 u14 14),(R Z7277 u64 64),(R Z462 u14 14),(R Z462 u14 14)⟩,Z1765,(R u57 (R u53 Z3123 53) 57),Z4670⟩,⟨⟨(R u79 Z753 79),Z7805,(R u79 Z753 79),(R u79 Z753 79)⟩,Z2038,Z3530,(R (R (R Z5344 u32 32) u90 90) u96 96)⟩,⟨(R u117 Z1053 117),Z2403,Z3782,(R (R (R (R Z5604 u32 32) u96 96) u103 103) u120 120)⟩⟩,⟨⟨⟨(R u1 Z180 1),Z6761,(R u1 Z180 1),(R u1 Z180 1)⟩,(R u124 Z1430 124),(R u53 Z2760 53),(R (R (R Z4430 u32 32) u96 96) u106 106)⟩,⟨⟨(R u4 Z564 4),Z7501,(R u4 Z564 4),(R u4 Z564 4)⟩,(R u4 Z1836 4),(R (R Z3259 u123 123) u125 125),(R (R (R Z5117 u32 32) u96 96) u106 106)⟩,⟨⟨(R u65 Z840 65),(R (R (R Z7845 u46 46) u64 64) u110 110),(R u65 Z840 65),(R u65 Z840 65)⟩,Z2145,Z3596,(R (R (R Z5432 u32 32) u96 96) u103 103)⟩,⟨Z1116,Z2439,Z3830,(R (R Z5624 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z303 u15 15),(R (R Z6967 u46 46) u110 110),(R Z303 u15 15),(R Z303 u15 15)⟩,Z1509,(R u117 Z2843 117),(R (R Z4467 u32 32) u96 96)⟩,⟨⟨(R u79 Z637 79),(R Z7604 u64 64),(R u79 Z637 79),(R u79 Z637 79)⟩,(R u53 Z1891 53),Z3357,(R (R Z5238 u32 32) u96 96)⟩,⟨Z956,Z2215,Z3686,(R (R Z5514 u32 32) u96 96)⟩,⟨Z1152,(R Z2504 u110 110),Z3881,(R (R (R Z5643 u32 32) u96 96) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15060 ok15060)
