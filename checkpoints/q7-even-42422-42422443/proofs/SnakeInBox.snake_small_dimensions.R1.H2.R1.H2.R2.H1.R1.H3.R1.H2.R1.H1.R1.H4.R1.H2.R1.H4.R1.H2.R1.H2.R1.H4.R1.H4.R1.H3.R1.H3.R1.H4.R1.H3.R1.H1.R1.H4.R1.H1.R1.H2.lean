import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s35640 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3522863) (lf 7674638246268285353998) (lf 90117)) (node (lf 11611185315) (lf 102263507337270) (lf 8560172052492199690288) (lf 11611185315)) (node (lf 4362575929) (lf 7600923344060025405484) (lf 4362575929) (lf 4362575929)) (node (lf 14967070879) (lf 8855473099850629562452) (lf 14967070879) (lf 14967070879))) (node (node (lf 1253521) (lf 3293529) (lf 8117459186528457113620) (lf 1253521)) (node (lf 103915728511147) (lf 1035933476337795136) (lf 8560226107782356140102) (lf 103915728511147)) (node (lf 14564270279) (lf 981901273039798318) (lf 14564270279) (lf 14564270279)) (node (lf 892971) (lf 990873288526495764) (lf 892971) (lf 892971))) (node (node (lf 1543675923) (lf 105562176487429) (lf 7674674281662374150170) (lf 1543675923)) (node (lf 12550824099) (lf 1144034161046044762) (lf 12550824099) (lf 12550824099)) (node (lf 131406606508239) (lf 927847081589604406) (lf 131406606508239) (lf 131406606508239)) (node (lf 1085498367919390896) (lf 1130517867491098672) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14698373275) (lf 94566926172204) (lf 999913472794427424) (lf 14698373275)) (node (lf 11584834533905444192282) (lf 1144016570537721914) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 990909030104334484) (lf 7600977398250670227520) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3195139) (lf 972854491231813644) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1204359) (lf 3227961) (lf 8560226076996030562318) (lf 1204359)) (node (lf 1035920284480454790) (lf 126452763508790) (lf 8560136028093227171896) (lf 1035920284480454790)) (node (lf 106115490054320) (lf 8486457131592242069548) (lf 106115490054320) (lf 106115490054320)) (node (lf 14899970256) (lf 137999715950628) (lf 14899970256) (lf 14899970256))) (node (node (lf 10403045515) (lf 3506535) (lf 891795194289324054) (lf 10403045515)) (node (lf 8707709976289488486564) (lf 981896878013235276) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14698537163) (lf 954862082686631988) (lf 14698537163) (lf 14698537163)) (node (lf 1663147) (lf 84669039378458) (lf 1663147) (lf 1663147))) (node (node (lf 10182981044251920580612) (lf 98966650806324) (lf 990882084149297184) (lf 10182981044251920580612)) (node (lf 101716973740197) (lf 864785697058848812) (lf 101716973740197) (lf 101716973740197)) (node (lf 12396716465226405969936) (lf 1144027563506122806) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 2056403) (lf 972880880249536572) (lf 2056403) (lf 2056403))) (node (node (lf 14832279693) (lf 8925921326) (lf 7674737337554715590692) (lf 14832279693)) (node (lf 33539064504365) (lf 954876381304094798) (lf 33539064504365) (lf 33539064504365)) (node (lf 12691760790363645214744) (lf 8855392024062220468288) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3195149) (lf 7674674273965792755724) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1351813) (lf 3162439) (lf 990873288056242196) (lf 1351813)) (node (lf 12416524455) (lf 954865384510095418) (lf 7969849227131725791292) (lf 12416524455)) (node (lf 14295802051) (lf 112155286749230) (lf 14295802051) (lf 14295802051)) (node (lf 57731273252903) (lf 828739303894351884) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 13758734477) (lf 3457393) (lf 8191147084731138834454) (lf 13758734477)) (node (lf 91277957943849737030778894) (lf 1035941173053407310) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 100344827939109294114897932) (lf 8486367063997741006900) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7584211047) (lf 104460248924192) (lf 7584211047) (lf 7584211047))) (node (node (lf 86871553228934) (lf 119857371734106) (lf 990888681219162144) (lf 86871553228934)) (node (lf 34638441930775) (lf 119857371365422) (lf 34638441930775) (lf 34638441930775)) (node (lf 6107603027) (lf 864793388808405050) (lf 6107603027) (lf 6107603027)) (node (lf 16577798361) (lf 990910671921840216) (lf 16577798361) (lf 16577798361))) (node (node (lf 122608365592727) (lf 119855827861550) (lf 8560136018197622521894) (lf 122608365592727)) (node (lf 864795044787683500) (lf 1080983767940464730) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 12765570287405265141786) (lf 8855365009061525962828) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3227927) (lf 8191345237617185357836) (lf 3227927) (lf 3227927)))) (node (node (node (lf 335877) (lf 3260753) (lf 8560081965106489327636) (lf 335877)) (node (lf 12550758539) (lf 1144016568994218042) (lf 8117540274411494113342) (lf 12550758539)) (node (lf 1035937878814244998) (lf 954868679756480558) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1621353597059530792) (lf 846754801915494414) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 3288473615) (lf 3441021) (lf 8117459187627968741398) (lf 3288473615)) (node (lf 132503030833297) (lf 119852807929861) (lf 132503030833297) (lf 132503030833297)) (node (lf 8707854109071898083468) (lf 9371900851529957670964) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1974385) (lf 1044925280483565604) (lf 1974385) (lf 1974385))) (node (node (lf 14563877013) (lf 94566925910060) (lf 1044938474622779424) (lf 14563877013)) (node (lf 11511056563710483300376) (lf 112160789856310) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 102762974726248130400632900) (lf 9371873833230728282170) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1711431637323710524) (lf 8191020978444014092300) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 11208532131) (lf 864790093427638324) (lf 7305739412282139934768) (lf 11208532131)) (node (lf 105565935583390) (lf 7822230229749414133804) (lf 105565935583390) (lf 105565935583390)) (node (lf 14832853197) (lf 8043735292514105196622) (lf 14832853197) (lf 14832853197)) (node (lf 3309861) (lf 792711602964267022) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 90119) (lf 3260721) (lf 7674692289463813898254) (lf 90119)) (node (lf 12148088997) (lf 105562042269750) (lf 8117504237917893689392) (lf 12148088997)) (node (lf 35737953509409) (lf 8486367059599694495788) (lf 35737953509409) (lf 35737953509409)) (node (lf 140202699612367) (lf 1080983764853276758) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 1646745) (lf 3440987) (lf 8117540251321749930004) (lf 1646745)) (node (lf 103915460059277) (lf 1080969472745799744) (lf 8560289158177139441734) (lf 103915460059277)) (node (lf 15638012101) (lf 131948912230446) (lf 15638012101) (lf 15638012101)) (node (lf 811083) (lf 82470016122902) (lf 811083) (lf 811083))) (node (node (lf 5570224147) (lf 9060401157) (lf 8191210137324945391642) (lf 5570224147)) (node (lf 31339638579221) (lf 1080990363466727526) (lf 31339638579221) (lf 31339638579221)) (node (lf 131406606491847) (lf 1035933474257109046) (lf 131406606491847) (lf 131406606491847)) (node (lf 958547) (lf 1044931877553332272) (lf 958547) (lf 958547))) (node (node (lf 120407194820747) (lf 1035922479140667397) (lf 999920069864292384) (lf 120407194820747)) (node (lf 105015911276699) (lf 105563720171584) (lf 105015911276699) (lf 105015911276699)) (node (lf 48934106488855) (lf 8486421113790339317824) (lf 48934106488855) (lf 48934106488855)) (node (lf 3416479) (lf 7674584201973245181964) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1335435) (lf 3391803) (lf 6789077440436839301140) (lf 1335435)) (node (lf 2751782949) (lf 131950455947318) (lf 7305793459875714990136) (lf 2751782949)) (node (lf 13624713411) (lf 1144008871808516140) (lf 13624713411) (lf 13624713411)) (node (lf 811075) (lf 138001460781118) (lf 811075) (lf 811075))) (node (node (lf 13624369291) (lf 3260777) (lf 999881586956828694) (lf 13624369291)) (node (lf 8707709976289488437388) (lf 1080976068271767557) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8043708269824413548682) (lf 7084387492795500675124) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7584194637) (lf 828747000475746330) (lf 7584194637) (lf 7584194637))) (node (node (lf 12147957909) (lf 105563719991301) (lf 855775192826560544) (lf 12147957909)) (node (lf 99517816152213) (lf 94568603893804) (lf 99517816152213) (lf 99517816152213)) (node (lf 132505178595529) (lf 119852807929910) (lf 132505178595529) (lf 132505178595529)) (node (lf 958517) (lf 1130531062436134972) (lf 958517) (lf 958517))) (node (node (lf 120956615032972) (lf 102258474074119) (lf 6936768496512700645414) (lf 120956615032972)) (node (lf 4362575917) (lf 1080977170870698062) (lf 4362575917) (lf 4362575917)) (node (lf 1777877) (lf 1080969471202082880) (lf 1777877) (lf 1777877)) (node (lf 3162383) (lf 8117414146134136815628) (lf 3162383) (lf 3162383)))) (node (node (node (lf 188423) (lf 3342663) (lf 8560027921910960783380) (lf 188423)) (node (lf 15637749925) (lf 102263641784378) (lf 7674737350748855124028) (lf 15637749925)) (node (lf 14295867589) (lf 139646432886830) (lf 14295867589) (lf 14295867589)) (node (lf 108203214782563297027211302) (lf 891789698677653516) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 9961593089371192508422) (lf 3391859) (lf 8117396137233185439766) (lf 9961593089371192508422)) (node (lf 62126769446959) (lf 1144027563506122757) (lf 62126769446959) (lf 62126769446959)) (node (lf 121510062301381) (lf 7822338320538517733428) (lf 121510062301381) (lf 121510062301381)) (node (lf 8523735143) (lf 120952923586592) (lf 8523735143) (lf 8523735143))) (node (node (lf 3825410071) (lf 131951999623280) (lf 855785088431357984) (lf 3825410071)) (node (lf 30239992635415) (lf 98966650142772) (lf 30239992635415) (lf 30239992635415)) (node (lf 14698586323) (lf 9371810782835944980538) (lf 14698586323) (lf 14698586323)) (node (lf 16510681304) (lf 639588115048153100) (lf 16510681304) (lf 16510681304))) (node (node (lf 999903581552459926) (lf 131948911902725) (lf 8191210143922015158310) (lf 999903581552459926)) (node (lf 69823350956091) (lf 1144046257351671920) (lf 69823350956091) (lf 69823350956091)) (node (lf 9224371956933029675210) (lf 8486457149184428113996) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3162395) (lf 7010429358823966933006) (lf 3162395) (lf 3162395)))) (node (node (node (lf 598033) (lf 3424597) (lf 8191183112428646236180) (lf 598033)) (node (lf 33538124898317) (lf 927847081589604357) (lf 8560289153779092930622) (lf 33538124898317)) (node (lf 4899528773) (lf 1144019866924613678) (lf 4899528773) (lf 4899528773)) (node (lf 1908967) (lf 990869989991612430) (lf 1908967) (lf 1908967))) (node (node (lf 5435957261) (lf 3383707) (lf 8560226081394077073430) (lf 5435957261)) (node (lf 1080969475564863656) (lf 131948912230405) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 52232238784527) (lf 8855419039062914973748) (lf 52232238784527) (lf 52232238784527)) (node (lf 7584161841) (lf 1130506871703568422) (lf 7584161841) (lf 7584161841))) (node (node (lf 50031738707987) (lf 864785690750451717) (lf 999903577189629984) (lf 50031738707987)) (node (lf 12416622745) (lf 119857371365430) (lf 12416622745) (lf 12416622745)) (node (lf 102762974726246480931749908) (lf 8855392020763685584954) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 140203773386943) (lf 7231799293808627335180) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12013854883) (lf 927840484519739397) (lf 8560118009296671146032) (lf 12013854883)) (node (lf 139650863194270) (lf 864785690750533676) (lf 139650863194270) (lf 139650863194270)) (node (lf 14832804045) (lf 1080977167783477326) (lf 14832804045) (lf 14832804045)) (node (lf 3227943) (lf 936826793187606542) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 548875) (lf 3473717) (lf 8191210130727875624974) (lf 548875)) (node (lf 56628540153895) (lf 113254932594693) (lf 8191345257408394657840) (lf 56628540153895)) (node (lf 106115691421881) (lf 918828887755554860) (lf 106115691421881) (lf 106115691421881)) (node (lf 1144036915530023070) (lf 1144046255204073558) (lf 1144036915530023070) (lf 1144036915530023070))) (node (node (lf 1006739467) (lf 3342685) (lf 8560289130689348747284) (lf 1006739467)) (node (lf 103915728511117) (lf 1144019867529101376) (lf 8560289170271767347292) (lf 103915728511117)) (node (lf 1663051) (lf 1144034160575987758) (lf 1663051) (lf 1663051)) (node (lf 1958125) (lf 828744801452490774) (lf 1958125) (lf 1958125))) (node (node (lf 14161191059) (lf 139647037456389) (lf 7674737332057157451802) (lf 14161191059)) (node (lf 33538661720085) (lf 1144046255204073477) (lf 33538661720085) (lf 33538661720085)) (node (lf 8191291231262545068174) (lf 954875276826345526) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 974899) (lf 972878681226281016) (lf 974899) (lf 974899))) (node (node (lf 8043618172539877081226) (lf 1080958477495304236) (lf 6789194542823244169252) (lf 8043618172539877081226)) (node (lf 9224227824150620029082) (lf 1144019869072605248) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 103367511432038939215151174) (lf 927847082126590016) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3383707) (lf 6936768482219049484300) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597603) (lf 3522875) (lf 6493947549655459119124) (lf 1597603)) (node (lf 3288670245) (lf 139647037456438) (lf 8117459206319666413624) (lf 3288670245)) (node (lf 14161633475) (lf 9371981911925203976236) (lf 14161633475) (lf 14161633475)) (node (lf 15637979301) (lf 639588119544446988) (lf 15637979301) (lf 15637979301))) (node (node (lf 9887797105876965343236) (lf 3391851) (lf 8560027923010472411158) (lf 9887797105876965343236)) (node (lf 34637904994319) (lf 1144026464464650316) (lf 34637904994319) (lf 34637904994319)) (node (lf 44535388872717) (lf 8043618184630142189620) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315497005) (lf 972862188551864346) (lf 7315497005) (lf 7315497005))) (node (node (lf 1237015) (lf 113260301500421) (lf 999890383049900064) (lf 1237015)) (node (lf 103915996881045) (lf 1144008873956327468) (lf 103915996881045) (lf 103915996881045)) (node (lf 14027432137) (lf 1080983764853276726) (lf 14027432137) (lf 14027432137)) (node (lf 8523800663) (lf 891820485003231300) (lf 8523800663) (lf 8523800663))) (node (node (lf 87421577519247) (lf 112159246352430) (lf 8117360117232259432486) (lf 87421577519247)) (node (lf 12953559227) (lf 1035944473131794516) (lf 12953559227) (lf 12953559227)) (node (lf 1777865) (lf 9371927879724791709760) (lf 1777865) (lf 1777865)) (node (lf 3293455) (lf 7674728317161321299980) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1237127) (lf 3457357) (lf 6789194534027151147028) (lf 1237127)) (node (lf 1400875) (lf 1035930177937129530) (lf 8191345264005464424508) (lf 1400875)) (node (lf 47834057990211) (lf 954865381221548078) (lf 47834057990211) (lf 47834057990211)) (node (lf 135805189808295) (lf 666610816820346894) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 711647915559436422) (lf 3539315) (lf 7674701301061115166742) (lf 711647915559436422)) (node (lf 62126769446929) (lf 981901273039798277) (lf 62126769446929) (lf 62126769446929)) (node (lf 130306155323533) (lf 9371864822732938641460) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523735087) (lf 792723701014855716) (lf 8523735087) (lf 8523735087))) (node (node (lf 5972893717) (lf 139648581017726) (lf 990893079265738784) (lf 5972893717)) (node (lf 93696104730988573316399126) (lf 927840489888661556) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14698569875) (lf 8043699252721969889338) (lf 14698569875) (lf 14698569875)) (node (lf 15571026104) (lf 5534689831825006821388) (lf 15571026104) (lf 15571026104))) (node (node (lf 158331889188880) (lf 139646432821253) (lf 8560181054193896308774) (lf 158331889188880)) (node (lf 34638576148527) (lf 954857684640055340) (lf 34638576148527) (lf 34638576148527)) (node (lf 9224371956382669815962) (lf 1080976068271849548) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3244321) (lf 8559955861018387841038) (lf 3244321) (lf 3244321)))) (node (node (node (lf 79791760605869320014184452) (lf 3408215) (lf 7674701299961603538964) (lf 79791760605869320014184452)) (node (lf 33538124849165) (lf 954868683044978752) (lf 8560181070686570725444) (lf 33538124849165)) (node (lf 5436416069) (lf 981896874993221678) (lf 5436416069) (lf 5436416069)) (node (lf 1974505) (lf 738671709393289236) (lf 1974505) (lf 1974505))) (node (node (lf 9731956877) (lf 3506559) (lf 8560289131788860375062) (lf 9731956877)) (node (lf 8855301943827363070096) (lf 139646433148933) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 100949364644900102929465358) (lf 864793387331960886) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507192074449) (lf 999890383385903142) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1270064576834265098) (lf 918828887084204039) (lf 990899676335603744) (lf 1270064576834265098)) (node (lf 1531963) (lf 864793393640243258) (lf 1531963) (lf 1531963)) (node (lf 117112149942421) (lf 1080966172667199546) (lf 117112149942421) (lf 117112149942421)) (node (lf 1148555359906676926) (lf 8559964867118130970636) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 88253503491431971867082756) (lf 981883680853491717) (lf 7969840213335401267248) (lf 88253503491431971867082756)) (node (lf 35738356228145) (lf 981879282806997036) (lf 35738356228145) (lf 35738356228145)) (node (lf 1826911) (lf 9371981930616901648462) (lf 1826911) (lf 1826911)) (node (lf 3375405) (lf 1044913185855111182) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1204357) (lf 3424567) (lf 8191237152325639897102) (lf 1204357)) (node (lf 88859811120682653817520134) (lf 8926183478) (lf 7305757431078695960632) (lf 88859811120682653817520134)) (node (lf 869299194305118384) (lf 7822347323339725979692) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 14832836817) (lf 9372026979807314968678) (lf 14832836817) (lf 14832836817))) (node (node (lf 9597722763) (lf 3359079) (lf 8117261029244364079126) (lf 9597722763)) (node (lf 130304812884133) (lf 954875280248963148) (lf 130304812884133) (lf 130304812884133)) (node (lf 13893214411) (lf 837768490630168628) (lf 13893214411) (lf 13893214411)) (node (lf 2056431) (lf 891795196235792406) (lf 2056431) (lf 2056431))) (node (node (lf 12013756563) (lf 10604290094) (lf 8191345245313766752282) (lf 12013756563)) (node (lf 93091568007182266614972436) (lf 94568603566124) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1712209) (lf 1144026463994478646) (lf 1712209) (lf 1712209)) (node (lf 13651122103079349665842) (lf 882808887701962812) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 12684845197) (lf 1144008872278605868) (lf 8117396144929766834212) (lf 12684845197)) (node (lf 1548349) (lf 981896879556739148) (lf 1548349) (lf 1548349)) (node (lf 48934106603545) (lf 9371873836529263165504) (lf 48934106603545) (lf 48934106603545)) (node (lf 3260681) (lf 8117360102938608271372) (lf 3260681) (lf 3260681)))) (node (node (node (lf 303109) (lf 3195205) (lf 792714901499150356) (lf 303109)) (node (lf 7046832169) (lf 918836587625283642) (lf 8191345261806441168952) (lf 7046832169)) (node (lf 11953832472922519257092) (lf 1080962874132037678) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 129757942939812) (lf 76972457984012) (lf 129757942939812) (lf 129757942939812))) (node (node (lf 13758472331) (lf 3285391) (lf 6789194535126662774806) (lf 13758472331)) (node (lf 91277957943850287122169894) (lf 113258758062158) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100344827939109294114947140) (lf 7600923348458071916596) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1941709) (lf 91266109194272) (lf 1941709) (lf 1941709))) (node (node (lf 10256777044238889312262) (lf 116558836850772) (lf 855780690384781344) (lf 10256777044238889312262)) (node (lf 846776247694688404) (lf 112160789856302) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 16174948497) (lf 1144046255204073526) (lf 16174948497) (lf 16174948497)) (node (lf 7986667575) (lf 1044942872669610052) (lf 7986667575) (lf 7986667575))) (node (node (lf 122606218076303) (lf 5771739141) (lf 7674674288259443916838) (lf 122606218076303)) (node (lf 106115557138605) (lf 126454441230422) (lf 106115557138605) (lf 106115557138605)) (node (lf 12765570287955625001034) (lf 7822347340931912024140) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3293461) (lf 8560181039900245147660) (lf 3293461) (lf 3293461)))) (node (node (node (lf 204807) (lf 3457359) (lf 7305703368091958116372) (lf 204807)) (node (lf 11611234467) (lf 1080966174210916410) (lf 8560181067388035842110) (lf 11611234467)) (node (lf 98531217821732469624815622) (lf 1080966172666970158) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1108016365720617126) (lf 738668410858405902) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 927828394254614662) (lf 3219847) (lf 7674728322658879438870) (lf 927828394254614662)) (node (lf 106114751766697) (lf 1080980467862077524) (lf 106114751766697) (lf 106114751766697)) (node (lf 8117504253868195217548) (lf 9371873829932193398836) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16175194319) (lf 882795693562429476) (lf 16175194319) (lf 16175194319))) (node (node (lf 10268893333) (lf 94566925844524) (lf 882808885621522464) (lf 10268893333)) (node (lf 94298575369917379513745432) (lf 1080962877219536948) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 51133264076821) (lf 7822347331036307374138) (lf 51133264076821) (lf 51133264076821)) (node (lf 958557) (lf 7305577262904345001996) (lf 958557) (lf 958557))) (node (node (lf 1297071879269580816) (lf 98965106638900) (lf 8560280133385698639910) (lf 1297071879269580816)) (node (lf 106115691405471) (lf 6862999537914772619308) (lf 106115691405471) (lf 106115691405471)) (node (lf 6241869901) (lf 9371927886321861476428) (lf 6241869901) (lf 6241869901)) (node (lf 3178789) (lf 8117243010447808053262) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1646727) (lf 3178841) (lf 7305793440084505690132) (lf 1646727)) (node (lf 90673421238059478307651596) (lf 981890277923356677) (lf 8117540277710028996676) (lf 90673421238059478307651596)) (node (lf 7047094345) (lf 981897974504865838) (lf 7047094345) (lf 7047094345)) (node (lf 16175145161) (lf 846758100450377748) (lf 16175145161) (lf 16175145161))) (node (node (lf 14026940557) (lf 94567060045829) (lf 6789194537325686030362) (lf 14026940557)) (node (lf 3959873587) (lf 1080983764853276677) (lf 3959873587) (lf 3959873587)) (node (lf 114912858300559) (lf 1035930175722176566) (lf 114912858300559) (lf 114912858300559)) (node (lf 132506789224625) (lf 855780692867924016) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12550627475) (lf 927836090298646572) (lf 990900775847247904) (lf 12550627475)) (node (lf 11584834534455804051498) (lf 102265185288250) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 121510330671253) (lf 9371927876426256826426) (lf 121510330671253) (lf 121510330671253)) (node (lf 8523751489) (lf 846753699786391564) (lf 8523751489) (lf 8523751489))) (node (node (lf 10773132750418941878276) (lf 1080962875676033076) (lf 8191210149419573297200) (lf 10773132750418941878276)) (node (lf 4362592305) (lf 8043618180232095678508) (lf 4362592305) (lf 4362592305)) (node (lf 69825364418639) (lf 1144030862041071700) (lf 69825364418639) (lf 69825364418639)) (node (lf 3522861) (lf 7010510423617259749390) (lf 3522861) (lf 3522861)))))) (node (node (node (node (node (lf 155653) (lf 3178801) (lf 8117360104038119899150) (lf 155653)) (node (lf 12148056227) (lf 102258474139655) (lf 7674737344151785357360) (lf 12148056227)) (node (lf 35738221944865) (lf 7822284272944942678060) (lf 35738221944865) (lf 35738221944865)) (node (lf 17114587343) (lf 9371981933915436531796) (lf 17114587343) (lf 17114587343))) (node (node (lf 1384593) (lf 3342681) (lf 8560181044298291658772) (lf 1384593)) (node (lf 97318390292621) (lf 1035933476472012864) (lf 8117540278809540624454) (lf 97318390292621)) (node (lf 15638012103) (lf 1080980466318344238) (lf 15638012103) (lf 15638012103)) (node (lf 909411) (lf 999880487781253140) (lf 909411) (lf 909411))) (node (node (lf 1812111379) (lf 112159246352389) (lf 7010609509406131847194) (lf 1812111379)) (node (lf 12550824083) (lf 1144034161180262490) (lf 12550824083) (lf 12550824083)) (node (lf 122609573945487) (lf 954868679756480566) (lf 122609573945487) (lf 122609573945487)) (node (lf 1085498367650955440) (lf 972874283179769904) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 102815008776339) (lf 94567060389932) (lf 1044949469739221024) (lf 102815008776339)) (node (lf 105016045559987) (lf 918839887703670848) (lf 105016045559987) (lf 105016045559987)) (node (lf 990910679573102740) (lf 7822338327135587500096) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3227907) (lf 990868890009731084) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1335431) (lf 3277113) (lf 8191345238716696985614) (lf 1335431)) (node (lf 126455112851590) (lf 131948911968261) (lf 7674701319752812838968) (lf 126455112851590)) (node (lf 1597507) (lf 8855392013067104190508) (lf 1597507) (lf 1597507)) (node (lf 14899937488) (lf 138000521257008) (lf 14899937488) (lf 14899937488))) (node (node (lf 11476787339) (lf 3539303) (lf 936831191234117654) (lf 11476787339)) (node (lf 8707655931444491223180) (lf 1035940071326973957) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13893197963) (lf 981883680853508148) (lf 13893197963) (lf 13893197963)) (node (lf 1126030764565676202) (lf 738675007928172570) (lf 1126030764565676202) (lf 1126030764565676202))) (node (node (lf 10182981059645284720644) (lf 10603642885) (lf 1044925280483049504) (lf 10182981059645284720644)) (node (lf 101716973740181) (lf 918828892587393068) (lf 101716973740181) (lf 101716973740181)) (node (lf 14027448525) (lf 981901273039798326) (lf 14027448525) (lf 14027448525)) (node (lf 1728691) (lf 990895278759051324) (lf 1728691) (lf 1728691))) (node (node (lf 14832607381) (lf 3624255495) (lf 8117504231320823922724) (lf 14832607381)) (node (lf 4094124085) (lf 113260301566030) (lf 4094124085) (lf 4094124085)) (node (lf 1549287205854838808) (lf 9371900858127027437632) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 3244301) (lf 8117396131735627300876) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1613957) (lf 3227975) (lf 1044916484389994516) (lf 1613957)) (node (lf 15637749927) (lf 954865384644313146) (lf 8191210156016643063868) (lf 15637749927)) (node (lf 117111747322053) (lf 116553870131246) (lf 117111747322053) (lf 117111747322053)) (node (lf 108203214782563847118798918) (lf 846753702403866636) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 7527046280383705464964) (lf 3482023) (lf 8560081966206000955414) (lf 7527046280383705464964)) (node (lf 1450033) (lf 1080977167783411717) (lf 1450033) (lf 1450033)) (node (lf 114912724082885) (lf 8855301945472603127860) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523751535) (lf 107758783856672) (lf 8523751535) (lf 8523751535))) (node (node (lf 1253401) (lf 126454441230341) (lf 999895880608120864) (lf 1253401)) (node (lf 31339772698647) (lf 126454441230382) (lf 31339772698647) (lf 31339772698647)) (node (lf 6107619411) (lf 8043645209526441345082) (lf 6107619411) (lf 6107619411)) (node (lf 16577798329) (lf 1044953867785887832) (lf 16577798329) (lf 16577798329))) (node (node (lf 122608365592719) (lf 126450682675205) (lf 7305766428382346068006) (lf 122608365592719)) (node (lf 1564735) (lf 1144034162723766362) (lf 1564735) (lf 1564735)) (node (lf 122610245066955) (lf 9371873843126332932172) (lf 122610245066955) (lf 122610245066955)) (node (lf 3277079) (lf 8560280119092047478796) (lf 3277079) (lf 3277079)))) (node (node (node (lf 598021) (lf 3342673) (lf 7305739396888977145876) (lf 598021)) (node (lf 837764100167843978) (lf 918839882200645637) (lf 8191327250706466537534) (lf 837764100167843978)) (node (lf 1035941177416278150) (lf 105558888153134) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 13282160193960348811304) (lf 882783598934523918) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 5435957263) (lf 3473789) (lf 8191246163922941165590) (lf 5435957263)) (node (lf 132504104607913) (lf 119855827861590) (lf 132504104607913) (lf 132504104607913)) (node (lf 1695823) (lf 981883680853770292) (lf 1695823) (lf 1695823)) (node (lf 7584194641) (lf 792724800526483494) (lf 7584194641) (lf 7584194641))) (node (node (lf 14564139161) (lf 94567060127788) (lf 891817184522125344) (lf 14564139161)) (node (lf 106115288703145) (lf 113260301500470) (lf 106115288703145) (lf 106115288703145)) (node (lf 102762089264516544363790356) (lf 954865381355978810) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2089087) (lf 8559955859918876213260) (lf 2089087) (lf 2089087))) (node (node (lf 11476967587) (lf 864790093561856052) (lf 7674674293757002055728) (lf 11476967587)) (node (lf 139650863194298) (lf 8855247897879028072492) (lf 139650863194298) (lf 139650863194298)) (node (lf 1810651) (lf 8486457150283939741774) (lf 1810651) (lf 1810651)) (node (lf 3326245) (lf 828740400520101902) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 155655) (lf 3309873) (lf 8117414147233648443406) (lf 155655)) (node (lf 12148121765) (lf 105562176487478) (lf 8191291214212866113584) (lf 12148121765)) (node (lf 4362543153) (lf 8855301941074556616748) (lf 4362543153) (lf 4362543153)) (node (lf 122610245034143) (lf 1144034160575987798) (lf 122610245034143) (lf 122610245034143))) (node (node (lf 1646761) (lf 3473755) (lf 8560262109091584475156) (lf 1646761)) (node (lf 103915728511141) (lf 1144019866924613637) (lf 8560280156475442823248) (lf 103915728511141)) (node (lf 14564335817) (lf 139646433148974) (lf 14564335817) (lf 14564335817)) (node (lf 811051) (lf 738672808904917014) (lf 811051) (lf 811051))) (node (node (lf 10134659219) (lf 119855827861509) (lf 7305793443383040573466) (lf 10134659219)) (node (lf 33538930286629) (lf 1144040757645852677) (lf 33538930286629) (lf 33538930286629)) (node (lf 122609439662223) (lf 1080969471201902646) (lf 122609439662223) (lf 122609439662223)) (node (lf 958515) (lf 846777891659677752) (lf 958515) (lf 958515))) (node (node (lf 120409073901723) (lf 1035922481221517356) (lf 1044956066809085984) (lf 120409073901723)) (node (lf 105015911211163) (lf 981890282486972480) (lf 105015911211163) (lf 105015911211163)) (node (lf 47834326425623) (lf 8855355995265201438784) (lf 47834326425623) (lf 47834326425623)) (node (lf 3482023) (lf 8117306059743079727116) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597579) (lf 3440955) (lf 7969669061156398088212) (lf 1597579)) (node (lf 3288670247) (lf 139646432886789) (lf 7674728341350577111096) (lf 3288670247)) (node (lf 14161584323) (lf 8486484153190006341676) (lf 14161584323) (lf 14161584323)) (node (lf 811043) (lf 138001863434308) (lf 811043) (lf 811043))) (node (node (lf 7453250302387237781643) (lf 3309929) (lf 1044917583901622294) (lf 7453250302387237781643)) (node (lf 26941189349391) (lf 1080976069681348684) (lf 26941189349391) (lf 26941189349391)) (node (lf 1679437) (lf 7527109350565335220276) (lf 1679437) (lf 1679437)) (node (lf 7584194605) (lf 846761398985261082) (lf 7584194605) (lf 7584194605))) (node (node (lf 14295441557) (lf 105563720572992) (lf 891803990382395424) (lf 14295441557)) (node (lf 103916265447589) (lf 981879287370694700) (lf 103916265447589) (lf 103916265447589)) (node (lf 16174948559) (lf 126450683002934) (lf 16174948559) (lf 16174948559)) (node (lf 7852433461) (lf 891817186468347966) (lf 7852433461) (lf 7852433461))) (node (node (lf 120958896783508) (lf 102263641554990) (lf 7010555472807673069606) (lf 120958896783508)) (node (lf 4094074925) (lf 1144027565653999694) (lf 4094074925) (lf 4094074925)) (node (lf 14564368537) (lf 1144019866924793920) (lf 14564368537) (lf 14564368537)) (node (lf 3211535) (lf 8191210129628363997196) (lf 3211535) (lf 3211535)))) (node (node (node (lf 319495) (lf 3375437) (lf 6494001592850987663380) (lf 319495)) (node (lf 12416589993) (lf 981886979388424197) (lf 8560181066288524214332) (lf 12416589993)) (node (lf 7822338331541218279556) (lf 864793387331960878) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 131407277777095) (lf 972854491970469900) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 9961593105863934074886) (lf 3424627) (lf 8191183113528157863958) (lf 9961593105863934074886)) (node (lf 62126769446957) (lf 1144027563976278094) (lf 62126769446957) (lf 62126769446957)) (node (lf 130306155323589) (lf 918833285802065972) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449927759) (lf 122052435230752) (lf 7449927759) (lf 7449927759))) (node (node (lf 5972893719) (lf 131951999451143) (lf 891813885987192864) (lf 5972893719)) (node (lf 34638307581975) (lf 837768497341087796) (lf 34638307581975) (lf 34638307581975)) (node (lf 14295916739) (lf 7600977394952135344186) (lf 14295916739) (lf 14295916739)) (node (lf 16510681272) (lf 6493893502061884063756) (lf 16510681272) (lf 16510681272))) (node (node (lf 999903581552459918) (lf 131950321729582) (lf 8117450189224807006246) (lf 999903581552459918)) (node (lf 35738356211759) (lf 94561624244268) (lf 35738356211759) (lf 35738356211759)) (node (lf 9224371956933029675162) (lf 8855392030659290234956) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3195163) (lf 7674512145478718750734) (lf 3195163) (lf 3195163)))) (node (node (node (lf 335897) (lf 3473749) (lf 8560117993903508357140) (lf 335897)) (node (lf 33538393350181) (lf 927847085280706624) (lf 7674737355146901635140) (lf 33538393350181)) (node (lf 5436416071) (lf 927853678659469358) (lf 5436416071) (lf 5436416071)) (node (lf 16175145191) (lf 675621314609987604) (lf 16175145191) (lf 16175145191))) (node (node (lf 3288604689) (lf 3408255) (lf 8117540252421261557782) (lf 3288604689)) (node (lf 1080961228892078224) (lf 131950321729622) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 43435743043599) (lf 9371927873127721943092) (lf 43435743043599) (lf 43435743043599)) (node (lf 62129454063665) (lf 882796793074057254) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 50031738707979) (lf 864785695381127212) (lf 1044939574134423584) (lf 50031738707979)) (node (lf 12953526441) (lf 126454441230390) (lf 12953526441) (lf 12953526441)) (node (lf 102762974726248130400518164) (lf 9371900854828492554298) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1148555360443678942) (lf 7674521151578461880332) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 12013887651) (lf 954862082686615557) (lf 7231970450385677025328) (lf 12013887651)) (node (lf 139650796044446) (lf 927836086473244716) (lf 139650796044446) (lf 139650796044446)) (node (lf 1810645) (lf 8855419053356566134862) (lf 1810645) (lf 1810645)) (node (lf 3260711) (lf 972855590743441422) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 286739) (lf 3506485) (lf 7305793436785970806798) (lf 286739)) (node (lf 56628540203047) (lf 116553870131205) (lf 8560280138883256778800) (lf 56628540203047)) (node (lf 106115691421873) (lf 8043699245025388494892) (lf 106115691421873) (lf 106115691421873)) (node (lf 14967087321) (lf 8855473103149164445786) (lf 14967087321) (lf 14967087321))) (node (node (lf 1812045835) (lf 3162463) (lf 6493947550754970746902) (lf 1812045835)) (node (lf 130304812916909) (lf 927853678659469317) (lf 130304812916909) (lf 130304812916909)) (node (lf 5302231115) (lf 1080990361923141678) (lf 5302231115) (lf 5302231115)) (node (lf 2056429) (lf 846759199962005526) (lf 2056429) (lf 2056429))) (node (node (lf 10403111059) (lf 94568603549701) (lf 8117504225823265783834) (lf 10403111059)) (node (lf 64324987297813) (lf 1144046255673950320) (lf 64324987297813) (lf 64324987297813)) (node (lf 8781587041621250719886) (lf 112155958018102) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 811091) (lf 999900278990553144) (lf 811091) (lf 811091))) (node (node (lf 10403094669) (lf 1080958476085460999) (lf 6936768495413189017636) (lf 10403094669)) (node (lf 9224227824150619963546) (lf 927853684028194892) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 103367511432038389123694614) (lf 8043708263219759530048) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3178761) (lf 7231916387398939181068) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7158066364012550996100) (lf 3350935) (lf 6789095454835348815892) (lf 7158066364012550996100)) (node (lf 3825541157) (lf 864793387331960837) (lf 8191246182614638837816) (lf 3825541157)) (node (lf 945866985711370435) (lf 9372026947921477763116) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 15906414757) (lf 666609717308719116) (lf 15906414757) (lf 15906414757))) (node (node (lf 81000834017446539126980612) (lf 3441003) (lf 7305658333195195957270) (lf 81000834017446539126980612)) (node (lf 61026184060943) (lf 1144026464598868044) (lf 61026184060943) (lf 61026184060943)) (node (lf 51132727140365) (lf 8855274923874838855732) (lf 51132727140365) (lf 51132727140365)) (node (lf 1974509) (lf 990876587061379098) (lf 1974509) (lf 1974509))) (node (node (lf 10256632912558071889926) (lf 113260301951054) (lf 1044926379994693664) (lf 10256632912558071889926)) (node (lf 846777897163571364) (lf 10603642926) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 16174948557) (lf 1144034160575987766) (lf 16174948557) (lf 16174948557)) (node (lf 8523800631) (lf 972885278296047684) (lf 8523800631) (lf 8523800631))) (node (node (lf 105014032031895) (lf 113254932529157) (lf 8560081975002093977638) (lf 105014032031895)) (node (lf 103916399665325) (lf 1080980469405581396) (lf 103916399665325) (lf 103916399665325)) (node (lf 1777817) (lf 8855473088855513284672) (lf 1777817) (lf 1777817)) (node (lf 3178773) (lf 8117450174931155845132) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1368199) (lf 3490125) (lf 6936768486617095995412) (lf 1368199)) (node (lf 3154485291) (lf 1080966172666970117) (lf 8191237178713918963774) (lf 3154485291)) (node (lf 56630687948871) (lf 102260353220654) (lf 56630687948871) (lf 56630687948871)) (node (lf 1108016365787996358) (lf 675618016075104270) (lf 1108016365787996358) (lf 1108016365787996358))) (node (node (lf 7600770206283894702214) (lf 3252619) (lf 8117423158830949711894) (lf 7600770206283894702214)) (node (lf 91880723694654925561987088) (lf 1035944469373550597) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 121509793800333) (lf 7822347327737772490804) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449731119) (lf 828752498033885220) (lf 7449731119) (lf 7449731119))) (node (node (lf 3825475609) (lf 139648580960263) (lf 999900278654697504) (lf 3825475609)) (node (lf 1515577) (lf 954862087652933684) (lf 1515577) (lf 1515577)) (node (lf 981901281160872082) (lf 8486421110491804434490) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 2089211) (lf 666609712812425228) (lf 2089211) (lf 2089211))) (node (node (lf 158333969637400) (lf 139646903238702) (lf 8117504232420335550502) (lf 158333969637400)) (node (lf 69823216705591) (lf 981879282806931500) (lf 69823216705591) (lf 69823216705591)) (node (lf 1810525) (lf 1144026463994560588) (lf 1810525) (lf 1810525)) (node (lf 3277089) (lf 675618011578810382) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1187975) (lf 3424599) (lf 8117423157731438084116) (lf 1187975)) (node (lf 90671650296583557193433100) (lf 954868683179196480) (lf 8117504248913009967172) (lf 90671650296583557193433100)) (node (lf 5973286981) (lf 1080976068271767598) (lf 5973286981) (lf 5973286981)) (node (lf 16175145161) (lf 747678908648046612) (lf 16175145161) (lf 16175145161))) (node (node (lf 11879456911) (lf 3539327) (lf 792718200034033690) (lf 11879456911)) (node (lf 1466419) (lf 139647037456470) (lf 1466419) (lf 1466419)) (node (lf 100949364644899552838074382) (lf 918836583665713206) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507191877809) (lf 1044926379995193382) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10671579275) (lf 918828891043889196) (lf 1044942872669356064) (lf 10671579275)) (node (lf 33539064422427) (lf 918836589168787514) (lf 33539064422427) (lf 33539064422427)) (node (lf 121510599237829) (lf 1144016568389910586) (lf 121510599237829) (lf 121510599237829)) (node (lf 9408965512754617893054) (lf 6493947545257412608012) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10773096719422698307588) (lf 1035926877187244037) (lf 8117414165925346115632) (lf 10773096719422698307588)) (node (lf 35738356228129) (lf 1080958476085542956) (lf 35738356228129) (lf 35738356228129)) (node (lf 52232909938767) (lf 9372026966613175435342) (lf 52232909938767) (lf 52232909938767)) (node (lf 3391789) (lf 7674584203072756809742) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1335429) (lf 3473719) (lf 7674737325460087685134) (lf 1335429)) (node (lf 127004935774371) (lf 9060401206) (lf 7674692312553558081592) (lf 127004935774371)) (node (lf 106115624304824) (lf 8486430109994477797420) (lf 106115624304824) (lf 106115624304824)) (node (lf 122060556402896) (lf 137998105337868) (lf 122060556402896) (lf 122060556402896))) (node (node (lf 10403029131) (lf 3408231) (lf 738672804677025814) (lf 10403029131)) (node (lf 130303739076749) (lf 112155958018053) (lf 130303739076749) (lf 130303739076749)) (node (lf 13758980291) (lf 864790088797044788) (lf 13758980291) (lf 13758980291)) (node (lf 1958091) (lf 972859989528608790) (lf 1958091) (lf 1958091))) (node (node (lf 14161240211) (lf 10604306478) (lf 8560280126788628873242) (lf 14161240211)) (node (lf 93091568025196665124454420) (lf 810742501530304556) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 62127843434573) (lf 954876376337989686) (lf 62127843434573) (lf 62127843434573)) (node (lf 2056439) (lf 891816086956720188) (lf 2056439) (lf 2056439))) (node (node (lf 14832328845) (lf 1144008872412823596) (lf 7674692301558441803812) (lf 14832328845)) (node (lf 35738222026805) (lf 1035940075085283404) (lf 35738222026805) (lf 35738222026805)) (node (lf 1549287205854937160) (lf 954868679890862144) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 3293449) (lf 8191147079233580695564) (lf 3293449) (lf 3293449)))) (node (node (node (lf 565253) (lf 3227973) (lf 828743699054985236) (lf 565253)) (node (lf 7046897705) (lf 927843783054671877) (lf 8560280143281303289912) (lf 7046897705)) (node (lf 11953868501719538221060) (lf 1144013269854748718) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15570862244) (lf 738667311346778124) (lf 15570862244) (lf 15570862244))) (node (node (lf 112711552835723) (lf 3375473) (lf 6936768487716607623190) (lf 112711552835723)) (node (lf 91277957880799342247591950) (lf 981897974504865797) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 100344827885064449117683724) (lf 7822284277342989189172) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1941677) (lf 96763667415072) (lf 1941677) (lf 1941677))) (node (node (lf 711652314142883974) (lf 10603905029) (lf 882802288551657504) (lf 711652314142883974)) (node (lf 846777897163456660) (lf 113260301500462) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 8855378520966094717072) (lf 7527136375461634375738) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2089207) (lf 972886377807675462) (lf 2089207) (lf 2089207))) (node (node (lf 122608365592731) (lf 8926183470) (lf 8560118003799113007142) (lf 122608365592731)) (node (lf 12953559221) (lf 131951999451222) (lf 12953559221) (lf 12953559221)) (node (lf 12765570287955625000986) (lf 927853679196356684) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3326229) (lf 8117504218126684389388) (lf 3326229) (lf 3326229)))) (node (node (node (lf 598023) (lf 3490127) (lf 7674638249566820237332) (lf 598023)) (node (lf 12550774955) (lf 1144016568389681157) (lf 8117504245614475083838) (lf 12550774955)) (node (lf 127007486173379) (lf 1144016568389681198) (lf 127007486173379) (lf 127007486173379)) (node (lf 1908841) (lf 747675610113163278) (lf 1908841) (lf 1908841))) (node (node (lf 1187857) (lf 3375485) (lf 8117450180428713984022) (lf 1187857)) (node (lf 132503030833321) (lf 1144030862041055237) (lf 132503030833321) (lf 132503030833321)) (node (lf 8707800064226900869260) (lf 954862082821095476) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17114718439) (lf 891802892817186852) (lf 17114718439) (lf 17114718439))) (node (node (lf 12416393367) (lf 94567060062252) (lf 891816085010481184) (lf 12416393367)) (node (lf 11511056563710617616408) (lf 1144013272002838580) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 48933972254741) (lf 8043708259921224646714) (lf 48933972254741) (lf 48933972254741)) (node (lf 958525) (lf 7674512144379207122956) (lf 958525) (lf 958525))) (node (node (lf 1335331) (lf 837768490630152197) (lf 6936804530807277813808) (lf 1335331)) (node (lf 140200686117051) (lf 7084360466799689891884) (lf 140200686117051) (lf 140200686117051)) (node (lf 6241820749) (lf 8855473095452583051340) (lf 6241820749) (lf 6241820749)) (node (lf 3195173) (lf 8191029986742780477454) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1187973) (lf 3211609) (lf 7674728321559367811092) (lf 1187973)) (node (lf 90673421238057828838834188) (lf 981890280809250880) (lf 8191345268403510935620) (lf 90673421238057828838834188)) (node (lf 7047159881) (lf 1035941170838618158) (lf 7047159881) (lf 7047159881)) (node (lf 16175145129) (lf 882786897469407252) (lf 16175145129) (lf 16175145129))) (node (node (lf 14027202705) (lf 9060073477) (lf 7674638252865355120666) (lf 14027202705)) (node (lf 12550840499) (lf 1080983766262743130) (lf 12550840499) (lf 12550840499)) (node (lf 122609573945543) (lf 1080966172666970166) (lf 122609573945543) (lf 122609573945543)) (node (lf 1085498367919587536) (lf 882802290632196144) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14698111123) (lf 954857684640038917) (lf 999907975236206624) (lf 14698111123)) (node (lf 11584834534455804051482) (lf 981886983952089146) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 990910679573217476) (lf 8855473085556978401338) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 925761) (lf 882782497342226444) (lf 925761) (lf 925761))) (node (node (lf 99517145063587) (lf 1144013269854748677) (lf 7305793455477668479024) (lf 99517145063587)) (node (lf 4362592289) (lf 8855274919476792344620) (lf 4362592289) (lf 4362592289)) (node (lf 1576329145188302934) (lf 8486484175180238897236) (lf 1576329145188302934) (lf 1576329145188302934)) (node (lf 3408175) (lf 7305658328797149446158) (lf 3408175) (lf 3408175)))))) (node (node (node (node (node (lf 286725) (lf 3211569) (lf 8560081961807954444302) (lf 286725)) (node (lf 99517413531813) (lf 102263641554998) (lf 8117459201921619902512) (lf 99517413531813)) (node (lf 4362575921) (lf 864785692227010604) (lf 4362575921) (lf 4362575921)) (node (lf 14966972575) (lf 9372026969911710318676) (lf 14966972575) (lf 14966972575))) (node (node (lf 1646737) (lf 3359067) (lf 8117504222524730900500) (lf 1646737)) (node (lf 103915460059301) (lf 1080969472611582016) (lf 8191345269503022563398) (lf 103915460059301)) (node (lf 14027399365) (lf 1144030862041055278) (lf 14027399365) (lf 14027399365)) (node (lf 909387) (lf 1044916484390543380) (lf 909387) (lf 909387))) (node (node (lf 1812127763) (lf 113258757996549) (lf 7674692296060883664922) (lf 1812127763)) (node (lf 837768498751226002) (lf 1080990361923141637) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 131405666967695) (lf 105558888153142) (lf 131405666967695) (lf 131405666967695)) (node (lf 1085497268139327664) (lf 990888681689284656) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 120407194820755) (lf 981879282806915077) (lf 990910671452045344) (lf 120407194820755)) (node (lf 105016045559963) (lf 927847086958428224) (lf 105016045559963) (lf 105016045559963)) (node (lf 52232775721031) (lf 918839882871832640) (lf 52232775721031) (lf 52232775721031)) (node (lf 3260675) (lf 1044912086343483404) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1597575) (lf 3309881) (lf 8560280120191559106574) (lf 1597575)) (node (lf 126455045701766) (lf 131950321729590) (lf 8117423177522647384120) (lf 126455045701766)) (node (lf 4765294659) (lf 9371900847131911159852) (lf 4765294659) (lf 4765294659)) (node (lf 14765719760) (lf 138001058127928) (lf 14765719760) (lf 14765719760))) (node (node (lf 13624270987) (lf 3178857) (lf 972859988789952534) (lf 13624270987)) (node (lf 8707709976289488486540) (lf 1035940073407561804) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14698504387) (lf 1080962874132054068) (lf 14698504387) (lf 14698504387)) (node (lf 1941613) (lf 747682207182929946) (lf 1941613) (lf 1941613))) (node (node (lf 12147925139) (lf 10604306486) (lf 792724797103849504) (lf 12147925139)) (node (lf 103915996995749) (lf 927836091842150444) (lf 103915996995749) (lf 103915996995749)) (node (lf 132505178595533) (lf 1080980466318344246) (lf 132505178595533) (lf 132505178595533)) (node (lf 137455463973042) (lf 999902478013808700) (lf 137455463973042) (lf 137455463973042))) (node (node (lf 14832607373) (lf 9060139054) (lf 8560280132286187012132) (lf 14832607373)) (node (lf 4094124077) (lf 981897979068366926) (lf 4094124077) (lf 4094124077)) (node (lf 1549287205720621080) (lf 981890277923536960) (lf 1549287205720621080) (lf 1549287205720621080)) (node (lf 3260685) (lf 8191183108030599725068) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1105927) (lf 3260743) (lf 6493992585651732906004) (lf 1105927)) (node (lf 11879653541) (lf 102260353220613) (lf 7674728343549600366652) (lf 11879653541)) (node (lf 13758963909) (lf 119852807667758) (lf 13758963909) (lf 13758963909)) (node (lf 108203214782563847118798886) (lf 855760901658624012) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1171471) (lf 3539313) (lf 6936804516513626652694) (lf 1171471)) (node (lf 35737416622125) (lf 1080977169192976462) (lf 35737416622125) (lf 35737416622125)) (node (lf 114912724082829) (lf 9371810779537410097204) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584211023) (lf 108858295500832) (lf 7584211023) (lf 7584211023))) (node (node (lf 1677910037) (lf 126454441500774) (lf 1044931877552914464) (lf 1677910037)) (node (lf 65424767508503) (lf 131951999451182) (lf 65424767508503) (lf 65424767508503)) (node (lf 5839151171) (lf 8486367067296275890234) (lf 5839151171) (lf 5839151171)) (node (lf 16577667257) (lf 999920070199853148) (lf 16577667257) (lf 16577667257))) (node (node (lf 855771350710796430) (lf 126452763508782) (lf 7674701309857208188966) (lf 855771350710796430)) (node (lf 35738356244535) (lf 1080990365010231398) (lf 35738356244535) (lf 35738356244535)) (node (lf 122610245066907) (lf 954875276960628812) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293463) (lf 5534689832924518449166) (lf 3293463) (lf 3293463)))) (node (node (node (lf 204817) (lf 3375445) (lf 7674674278363839266836) (lf 204817)) (node (lf 1417261) (lf 918839886025949248) (lf 8560262132181328658494) (lf 1417261)) (node (lf 1035941177349128326) (lf 981890277923356718) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1621357445551554600) (lf 891790798189281294) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 2214731789) (lf 3506557) (lf 8117504223624242528278) (lf 2214731789)) (node (lf 132504104607889) (lf 126450683002885) (lf 132504104607889) (lf 132504104607889)) (node (lf 52232238784583) (lf 1080962874132316212) (lf 52232238784583) (lf 52232238784583)) (node (lf 7584194609) (lf 828753597545512998) (lf 7584194609) (lf 7584194609))) (node (node (lf 972878684850667668) (lf 837764097616855084) (lf 936853181466918944) (lf 972878684850667668)) (node (lf 12953526453) (lf 116558836432950) (lf 12953526453) (lf 12953526453)) (node (lf 102762974726248130400632852) (lf 8043735281518988918842) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 14093884494345342271550) (lf 675616912067182604) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 12013838499) (lf 918833285130780677) (lf 8117396151526836600880) (lf 12013838499)) (node (lf 1144019871287689374) (lf 9371756731943835041836) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 121510733455565) (lf 8855392031758801862734) (lf 121510733455565) (lf 121510733455565)) (node (lf 3162407) (lf 846754799298019342) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 155659) (lf 3375413) (lf 8560136005003482988558) (lf 155659)) (node (lf 6641602578041397330052) (lf 112155286749189) (lf 8560226095687728234544) (lf 6641602578041397330052)) (node (lf 4362543137) (lf 9371810775139363586092) (lf 4362543137) (lf 4362543137)) (node (lf 140202699612319) (lf 1080990361923141718) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 7379454317793767374980) (lf 3490139) (lf 8191345242015231868948) (lf 7379454317793767374980)) (node (lf 97318390243469) (lf 1144019867394883648) (lf 8560289163674697580624) (lf 97318390243469)) (node (lf 15638077641) (lf 1035947767908483118) (lf 15638077641) (lf 15638077641)) (node (lf 614443) (lf 747680008159674390) (lf 614443) (lf 614443))) (node (node (lf 10403094675) (lf 126452897726469) (lf 7674728324857902694426) (lf 10403094675)) (node (lf 33538930286613) (lf 1144040758115811430) (lf 33538930286613) (lf 33538930286613)) (node (lf 131405532684431) (lf 1144019866924613686) (lf 131405532684431) (lf 131405532684431)) (node (lf 974947) (lf 882806688678707256) (lf 974947) (lf 974947))) (node (node (lf 120409073868947) (lf 1035922481355735084) (lf 7305658340891777351716) (lf 120409073868947)) (node (lf 102816351084699) (lf 1035933478015516736) (lf 102816351084699) (lf 102816351084699)) (node (lf 52232641372183) (lf 9371864829330008408128) (lf 52232641372183) (lf 52232641372183)) (node (lf 3514795) (lf 7674593209172499939340) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335443) (lf 3473723) (lf 8117243013746342936596) (lf 1335443)) (node (lf 3825541159) (lf 139646903238710) (lf 8117450199120411656248) (lf 3825541159)) (node (lf 13624729795) (lf 8855419034664868462636) (lf 13624729795) (lf 13624729795)) (node (lf 15906709701) (lf 138003205611608) (lf 15906709701) (lf 15906709701))) (node (node (lf 1155085) (lf 3342697) (lf 6125057705276382412822) (lf 1155085)) (node (lf 34637904994343) (lf 1080976068271767559) (lf 34637904994343) (lf 34637904994343)) (node (lf 42336231399437) (lf 7600896326860307644468) (lf 42336231399437) (lf 42336231399437)) (node (lf 893005) (lf 882790196004290586) (lf 893005) (lf 893005))) (node (node (lf 14295670933) (lf 112160790323276) (lf 936839987327189024) (lf 14295670933)) (node (lf 103916265447573) (lf 1035922482899238956) (lf 103916265447573) (lf 103916265447573)) (node (lf 14027448465) (lf 131948912230454) (lf 14027448465) (lf 14027448465)) (node (lf 2023543) (lf 972881979761164350) (lf 2023543) (lf 2023543))) (node (node (lf 120958896783500) (lf 105562042269742) (lf 7305703377987562766374) (lf 120958896783500)) (node (lf 106115557187765) (lf 116558836449364) (lf 106115557187765) (lf 106115557187765)) (node (lf 14564368585) (lf 8486484164185122619456) (lf 14564368585) (lf 14564368585)) (node (lf 3244303) (lf 8560145011103226118156) (lf 3244303) (lf 3244303)))) (node (node (node (lf 581639) (lf 3391821) (lf 7305658332095684329492) (lf 581639)) (node (lf 15637815465) (lf 981886982408585274) (lf 8117504244514963456060) (lf 15637815465)) (node (lf 1630279) (lf 918836583665713198) (lf 1630279) (lf 1630279)) (node (lf 128108608413863) (lf 990868890479984652) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 113810124972175) (lf 3473779) (lf 8560117995003019984918) (lf 113810124972175)) (node (lf 62125695672337) (lf 1144027563506122759) (lf 62125695672337) (lf 62125695672337)) (node (lf 114912724033677) (lf 8043699249423435006004) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449927727) (lf 127550328954912) (lf 7449927727) (lf 7449927727))) (node (node (lf 2214797333) (lf 131951999639664) (lf 936849882931986464) (lf 2214797333)) (node (lf 93696104730989123407855654) (lf 864790095105359924) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14295916691) (lf 7822338323837052616762) (lf 14295916691) (lf 14295916691)) (node (lf 16510550200) (lf 7674485122781442850828) (lf 16510550200) (lf 16510550200))) (node (node (lf 999903581552427150) (lf 131948911902727) (lf 7674737338654227218470) (lf 999903581552427150)) (node (lf 69823350956087) (lf 837764092583591980) (lf 69823350956087) (lf 69823350956087)) (node (lf 9224371956933029609626) (lf 9371900864724097204300) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3178785) (lf 7969660050658608447502) (lf 3178785) (lf 3178785)))) (node (node (node (lf 598041) (lf 3490133) (lf 7674692292762348781588) (lf 598041)) (node (lf 26941055082509) (lf 927847085414924352) (lf 8117459212916736180292) (lf 26941055082509)) (node (lf 5973286983) (lf 954875276826345518) (lf 5973286983) (lf 5973286983)) (node (lf 15638257865) (lf 693635713119502356) (lf 15638257865) (lf 15638257865))) (node (node (lf 5436088337) (lf 3441023) (lf 8191345243114743496726) (lf 5436088337)) (node (lf 1080969475564863632) (lf 131948912230407) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 52232104501263) (lf 9371981916323250487348) (lf 52232104501263) (lf 52232104501263)) (node (lf 7583965233) (lf 891803992328814630) (lf 7583965233) (lf 7583965233))) (node (node (lf 1270046982567772170) (lf 864785695515344940) (lf 891820483057057824) (lf 1270046982567772170)) (node (lf 12953526425) (lf 131951999451190) (lf 12953526425) (lf 12953526425)) (node (lf 119311307530437) (lf 981886979388653626) (lf 119311307530437) (lf 119311307530437)) (node (lf 1148555360443678910) (lf 8117243009348296425484) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 801734203301724323) (lf 98961818288133) (lf 7305757426680649449520) (lf 801734203301724323)) (node (lf 1581121) (lf 954857684640120876) (lf 1581121) (lf 1581121)) (node (lf 1810637) (lf 9371927887421373104206) (lf 1810637) (lf 1810637)) (node (lf 3309863) (lf 990869989521358862) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522869) (lf 7674728318260832927758) (lf 77978150488493595035746308)) (node (lf 88858040197222780681601030) (lf 116557158711350) (lf 8560289146082511536176) (lf 88858040197222780681601030)) (node (lf 106115691389105) (lf 8855355984270085161004) (lf 106115691389105) (lf 106115691389105)) (node (lf 14967087313) (lf 9371981937213971415130) (lf 14967087313) (lf 14967087313))) (node (node (lf 1812062219) (lf 3318163) (lf 7231817313704694988822) (lf 1812062219)) (node (lf 130304007577741) (lf 927853682484691020) (lf 130304007577741) (lf 130304007577741)) (node (lf 6107537483) (lf 1144040757645852718) (lf 6107537483) (lf 6107537483)) (node (lf 1941707) (lf 855766399216762902) (lf 1941707) (lf 1941707))) (node (node (lf 12013723795) (lf 94568604278828) (lf 8191291202118238208026) (lf 12013723795)) (node (lf 93091568025198314593337380) (lf 1144046255204073479) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8781650092566125297806) (lf 981896874993221686) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 811059) (lf 1044936275599843384) (lf 811059) (lf 811059))) (node (node (lf 12684845205) (lf 1080958477629521964) (lf 7674638258362913259556) (lf 12684845205)) (node (lf 9224218816401005428890) (lf 954875281792467020) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1777753) (lf 8486430120989594075200) (lf 1777753) (lf 1777753)) (node (lf 3211529) (lf 7305703363693911605260) (lf 3211529) (lf 3211529)))) (node (node (node (lf 106501) (lf 3547567) (lf 8559982885914686996500) (lf 106501)) (node (lf 7046766629) (lf 864793391962521658) (lf 8117504242315940200504) (lf 7046766629)) (node (lf 1613893) (lf 837768490630152238) (lf 1613893) (lf 1613893)) (node (lf 15839592644) (lf 675616916563476492) (lf 15839592644) (lf 15839592644))) (node (node (lf 9887797121270329483268) (lf 3457387) (lf 7674593214670058078230) (lf 9887797121270329483268)) (node (lf 25841409253391) (lf 954876376337989637) (lf 25841409253391) (lf 25841409253391)) (node (lf 51132458639373) (lf 9371783757939645825076) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175177933) (lf 1044919782925426714) (lf 16175177933) (lf 16175177933))) (node (node (lf 10256777027746147745798) (lf 113260301967438) (lf 828759092217905184) (lf 10256777027746147745798)) (node (lf 846777897163571348) (lf 102265185058862) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 14027432081) (lf 1080990361923141686) (lf 14027432081) (lf 14027432081)) (node (lf 7986798679) (lf 990899676805562436) (lf 7986798679) (lf 7986798679))) (node (node (lf 122606218076311) (lf 113258757996590) (lf 6936804525309719674918) (lf 122606218076311)) (node (lf 12685107381) (lf 1144030864188883028) (lf 12685107381) (lf 12685107381)) (node (lf 1794139) (lf 9371981922920320254016) (lf 1794139) (lf 1794139)) (node (lf 3195157) (lf 7674737324360576057356) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1630343) (lf 3408207) (lf 7010555462912068419604) (lf 1630343)) (node (lf 3959791659) (lf 1080966174076698682) (lf 8117459209618201296958) (lf 3959791659)) (node (lf 98530627489893313900199942) (lf 981886979388424238) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1108016365787996326) (lf 693632414584619022) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 927820697673220230) (lf 3449251) (lf 8191210135125922136086) (lf 927820697673220230)) (node (lf 91882494649641645491159056) (lf 1080980466318344197) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 130305886822541) (lf 8486430114392524308532) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175194343) (lf 846766896543399972) (lf 16175194343) (lf 16175194343))) (node (node (lf 5972959257) (lf 139648581034110) (lf 1044936275599491104) (lf 5972959257)) (node (lf 35737953558581) (lf 981883685417205812) (lf 35737953558581) (lf 35737953558581)) (node (lf 1744981) (lf 8855355991966666555450) (lf 1744981) (lf 1744981)) (node (lf 2056411) (lf 6493920523659648335884) (lf 2056411) (lf 2056411))) (node (node (lf 158333969637392) (lf 139646432821255) (lf 8191291208715307974694) (lf 158333969637392)) (node (lf 69823216705583) (lf 1080958476085477420) (lf 69823216705583) (lf 69823216705583)) (node (lf 51133398294605) (lf 8486484170782192386124) (lf 51133398294605) (lf 51133398294605)) (node (lf 3293473) (lf 6124994650483552600078) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1253511) (lf 3473751) (lf 8191210134026410508308) (lf 1253511)) (node (lf 90673421238059478307651620) (lf 105558888153093) (lf 8191291225207982391364) (lf 90673421238059478307651620)) (node (lf 7047028805) (lf 1144026463994478638) (lf 7047028805) (lf 7047028805)) (node (lf 1908937) (lf 792714904921833492) (lf 1908937) (lf 1908937))) (node (node (lf 14026940559) (lf 3309953) (lf 936833390257373210) (lf 14026940559)) (node (lf 3691421747) (lf 1035947767908483077) (lf 3691421747) (lf 3691421747)) (node (lf 114912858300615) (lf 954865381221548086) (lf 114912858300615) (lf 114912858300615)) (node (lf 132507057856721) (lf 828759095103651888) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12550660251) (lf 927836086473162757) (lf 936857579513495584) (lf 12550660251)) (node (lf 34638576115739) (lf 927843788423544890) (lf 34638576115739) (lf 34638576115739)) (node (lf 121510599237781) (lf 8486484160886587736122) (lf 121510599237781) (lf 121510599237781)) (node (lf 1040497) (lf 792710503452639244) (lf 1040497) (lf 1040497))) (node (node (lf 10773132748219717271556) (lf 1080962874132037637) (lf 7674701315354766327856) (lf 10773132748219717271556)) (node (lf 4362592313) (lf 1144008871808253996) (lf 4362592313) (lf 4362592313)) (node (lf 69825364451415) (lf 981901273039814740) (lf 69825364451415) (lf 69825364451415)) (node (lf 3440941) (lf 8117306060842591354894) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1597573) (lf 3522871) (lf 8117459183229922230286) (lf 1597573)) (node (lf 92370185240710) (lf 119852807667717) (lf 8117414170323392626744) (lf 92370185240710)) (node (lf 106115624304816) (lf 8855364991469339918380) (lf 106115624304816) (lf 106115624304816)) (node (lf 122060556402896) (lf 137998642208788) (lf 122060556402896) (lf 122060556402896))) (node (node (lf 11476770955) (lf 3424615) (lf 792716001010778134) (lf 11476770955)) (node (lf 130304812884109) (lf 112159246434380) (lf 130304812884109) (lf 130304812884109)) (node (lf 14698520779) (lf 918833285130797108) (lf 14698520779) (lf 14698520779)) (node (lf 1958059) (lf 1130525562327777302) (lf 1958059) (lf 1958059))) (node (node (lf 1220629) (lf 98966650126341) (lf 792723697592205344) (lf 1220629)) (node (lf 93091568025198314593222676) (lf 94568603631660) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12396576851988690042896) (lf 113255469662262) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2023635) (lf 1130512370738184252) (lf 2023635) (lf 2023635))) (node (node (lf 14832607387) (lf 98959536537605) (lf 7674701308757696561188) (lf 14832607387)) (node (lf 35738222026797) (lf 1080976071359070284) (lf 35738222026797) (lf 35738222026797)) (node (lf 12691760790363645214744) (lf 8043735284817523802176) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3326217) (lf 8560081960708442816524) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1155205) (lf 3293509) (lf 936830091722489876) (lf 1155205)) (node (lf 11342766245) (lf 927843786745823290) (lf 8560289150480558047288) (lf 11342766245)) (node (lf 117111747289283) (lf 102258474139694) (lf 117111747289283) (lf 117111747289283)) (node (lf 15839297700) (lf 747674510601535500) (lf 15839297700) (lf 15839297700))) (node (node (lf 11611021453) (lf 3408241) (lf 7674638250666331865110) (lf 11611021453)) (node (lf 91277957943850287122169870) (lf 981897977524863054) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100344827939109294114947084) (lf 864790090273521716) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906480301) (lf 101161713991712) (lf 15906480301) (lf 15906480301))) (node (node (lf 83573018345606) (lf 10604306518) (lf 891809487940616224) (lf 83573018345606)) (node (lf 31339772796951) (lf 116558836432942) (lf 31339772796951) (lf 31339772796951)) (node (lf 1728595) (lf 7600923351756606799930) (lf 1728595) (lf 1728595)) (node (lf 2023655) (lf 990900776317190214) (lf 2023655) (lf 2023655))) (node (node (lf 105014031999119) (lf 9060401198) (lf 7010609516003201613862) (lf 105014031999119)) (node (lf 12953559213) (lf 139648580960342) (lf 12953559213) (lf 12953559213)) (node (lf 12765570287955624935450) (lf 8043708269816829296716) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3162391) (lf 8560226075896518934540) (lf 3162391) (lf 3162391)))) (node (node (node (lf 139269) (lf 3211601) (lf 8117360107336654782484) (lf 139269)) (node (lf 11611234443) (lf 1144016568860000314) (lf 8191291221909447508030) (lf 11611234443)) (node (lf 927851487757353094) (lf 918839882200645678) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1621357445551800360) (lf 792711606386950158) (lf 1621357445551800360) (lf 1621357445551800360))) (node (node (lf 1140973581) (lf 3391869) (lf 8191237156723686408214) (lf 1140973581)) (node (lf 106114751766673) (lf 1144030862511161428) (lf 106114751766673) (lf 106114751766673)) (node (lf 8707854109071898132620) (lf 8043735278220454035508) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040911055) (lf 972867686110003236) (lf 16040911055) (lf 16040911055))) (node (node (lf 14563877015) (lf 810742499852582956) (lf 936852081955274784) (lf 14563877015)) (node (lf 11511025036863824265240) (lf 102265185058870) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 51132995510293) (lf 8486430117691059191866) (lf 51132995510293) (lf 51132995510293)) (node (lf 892989) (lf 7969660049559096819724) (lf 892989) (lf 892989))) (node (node (lf 2617548835) (lf 837768495797583924) (lf 7010591507102250238000) (lf 2617548835)) (node (lf 140200686117023) (lf 7527082324569524437036) (lf 140200686117023) (lf 140200686117023)) (node (lf 1567303803656110156) (lf 9371981929517390020684) (lf 1567303803656110156) (lf 1567303803656110156)) (node (lf 3227941) (lf 738668406630514702) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1384581) (lf 3227993) (lf 8117450179329202356244) (lf 1384581)) (node (lf 90673421238059478307602444) (lf 981890280943468608) (lf 8560280149878373056580) (lf 90673421238059478307602444)) (node (lf 13490512069) (lf 1080977167783411758) (lf 13490512069) (lf 13490512069)) (node (lf 893027) (lf 891794096724164628) (lf 893027) (lf 893027))) (node (node (lf 936845489248256140) (lf 98965106622469) (lf 8117360110635189665818) (lf 936845489248256140)) (node (lf 12148170915) (lf 1080983766396960858) (lf 12148170915) (lf 12148170915)) (node (lf 131405666967751) (lf 1144016568389681206) (lf 131405666967751) (lf 131405666967751)) (node (lf 1085498367919587504) (lf 891809489886953520) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 12550627467) (lf 954857688062918700) (lf 1044943972181000224) (lf 12550627467)) (node (lf 11584834534455803985946) (lf 1035930179480633402) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 990910679573217428) (lf 9371981919621785370682) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 211114689167424) (lf 891789696731185164) (lf 211114689167424) (lf 211114689167424))) (node (node (lf 11342749859) (lf 1144013270325116980) (lf 7674728336952530599984) (lf 11342749859)) (node (lf 35738222010417) (lf 9371783753541599313964) (lf 35738222010417) (lf 35738222010417)) (node (lf 14967070927) (lf 8855419056655101018196) (lf 14967070927) (lf 14967070927)) (node (lf 3440943) (lf 8117315068041846112270) (lf 3440943) (lf 3440943)))))) (node (node (node (node (node (lf 548869) (lf 3244337) (lf 8117396132835138928654) (lf 548869)) (node (lf 11611218085) (lf 105557411676165) (lf 8560181059691454447664) (lf 11611218085)) (node (lf 4362575905) (lf 8043645201829859950636) (lf 4362575905) (lf 4362575905)) (node (lf 17114587295) (lf 1035947767908483158) (lf 17114587295) (lf 17114587295))) (node (node (lf 1384601) (lf 3391835) (lf 8560226080294565445652) (lf 1384601)) (node (lf 95119232770189) (lf 1080969471201902599) (lf 8560280150977884684358) (lf 95119232770189)) (node (lf 14564270277) (lf 119852807929902) (lf 14564270277) (lf 14564270277)) (node (lf 909355) (lf 693636812631130134) (lf 909355) (lf 909355))) (node (node (lf 3422740499) (lf 116557292929029) (lf 8117423161029972967450) (lf 3422740499)) (node (lf 1482805) (lf 1080990363332509798) (lf 1482805) (lf 1482805)) (node (lf 113813078204559) (lf 981890277923356726) (lf 113813078204559) (lf 113813078204559)) (node (lf 958563) (lf 999895880944042032) (lf 958563) (lf 958563))) (node (node (lf 102815008776331) (lf 981879285827190828) (lf 1044953867785797664) (lf 102815008776331)) (node (lf 103916399648923) (lf 954868684722700352) (lf 103916399648923) (lf 103916399648923)) (node (lf 52232775720983) (lf 8043699256020504772672) (lf 52232775720983) (lf 52232775720983)) (node (lf 3293443) (lf 7305649320498383061004) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1204363) (lf 3359035) (lf 675621310113693716) (lf 1204363)) (node (lf 1384489) (lf 131948911968263) (lf 8191210153817619808312) (lf 1384489)) (node (lf 13356277955) (lf 1080958476085805100) (lf 13356277955) (lf 13356277955)) (node (lf 843875) (lf 138001326563388) (lf 843875) (lf 843875))) (node (node (lf 11476885643) (lf 3228009) (lf 990874387567869974) (lf 11476885643)) (node (lf 8707709974640019669132) (lf 1035940073541779532) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14698504331) (lf 1144013269854765108) (lf 14698504331) (lf 14698504331)) (node (lf 925805) (lf 792718203456716826) (lf 925805) (lf 925805))) (node (node (lf 14295408787) (lf 102265185689658) (lf 828753594659684384) (lf 14295408787)) (node (lf 103915996995733) (lf 954857689606422572) (lf 103915996995733) (lf 103915996995733)) (node (lf 14027448521) (lf 1144030862041055286) (lf 14027448521) (lf 14027448521)) (node (lf 958549) (lf 1044938474623098940) (lf 958549) (lf 958549))) (node (node (lf 103364428988556) (lf 102258474074117) (lf 6789194543922755797030) (lf 103364428988556)) (node (lf 4362575925) (lf 1035941174596911182) (lf 4362575925) (lf 4362575925)) (node (lf 14564368585) (lf 1035933474257289280) (lf 14564368585) (lf 14564368585)) (node (lf 3293453) (lf 7674692288364302270476) (lf 3293453) (lf 3293453)))) (node (node (node (lf 122887) (lf 3293511) (lf 7305649324896429572116) (lf 122887)) (node (lf 12416524453) (lf 102263507566650) (lf 8117450201319434911804) (lf 12416524453)) (node (lf 14295834821) (lf 131948911968302) (lf 14295834821) (lf 14295834821)) (node (lf 108203214755541699262988326) (lf 882782499422896140) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 9961448974183116652550) (lf 3359091) (lf 7674674279463350894614) (lf 9961448974183116652550)) (node (lf 62125695688749) (lf 1080977169327194190) (lf 62125695688749) (lf 62125695688749)) (node (lf 112713566560397) (lf 7600977391653600460852) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584210991) (lf 118753900298272) (lf 7584210991) (lf 7584210991))) (node (node (lf 2214797335) (lf 131951999451141) (lf 846777889042399264) (lf 2214797335)) (node (lf 34638307680295) (lf 139648580960302) (lf 34638307680295) (lf 34638307680295)) (node (lf 6107586579) (lf 8855301948771138011194) (lf 6107586579) (lf 6107586579)) (node (lf 15638143161) (lf 5460875833932270125068) (lf 15638143161) (lf 15638143161))) (node (node (lf 999886538786652302) (lf 126452897726510) (lf 8117423167627042734118) (lf 999886538786652302)) (node (lf 35738356244527) (lf 1144040759793533030) (lf 35738356244527) (lf 35738356244527)) (node (lf 122610245001371) (lf 8043735291414593568844) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326231) (lf 6493920524759159963662) (lf 3326231) (lf 3326231)))) (node (node (node (lf 335889) (lf 3391829) (lf 8117396136133673811988) (lf 335889)) (node (lf 26941055131661) (lf 918839886160166976) (lf 8191345265104976052286) (lf 26941055131661)) (node (lf 1646665) (lf 1080969471201902638) (lf 1646665) (lf 1646665)) (node (lf 16175145191) (lf 972855591482097678) (lf 16175145191) (lf 16175145191))) (node (node (lf 3288473613) (lf 3359103) (lf 8191291199919214952470) (lf 3288473613)) (node (lf 864788446778294416) (lf 126452897726550) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 44535523106831) (lf 1144013269855027252) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584161873) (lf 846767996055027750) (lf 7584161873) (lf 7584161873))) (node (node (lf 1269787) (lf 837764097751072812) (lf 990896377800671264) (lf 1269787)) (node (lf 12416622761) (lf 10603905078) (lf 12416622761) (lf 12416622761)) (node (lf 102762974708232082422267924) (lf 8486457139288823463994) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 140204310257855) (lf 6493929530858903093260) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 11476983971) (lf 918833289090400308) (lf 8191183127821809025072) (lf 11476983971)) (node (lf 1144019871287689374) (lf 837764092583657516) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 14832853205) (lf 9371900865823608832078) (lf 14832853205) (lf 14832853205)) (node (lf 3211559) (lf 855761998686978062) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 286731) (lf 3424565) (lf 8117423154432903200782) (lf 286731)) (node (lf 30239724216359) (lf 112159246352438) (lf 8117540266714912718896) (lf 30239724216359)) (node (lf 4362477601) (lf 7822338316140471222316) (lf 4362477601) (lf 4362477601)) (node (lf 140202699514015) (lf 1144040757645852758) (lf 140202699514015) (lf 140202699514015))) (node (node (lf 1138699) (lf 3539291) (lf 8560280123490093989908) (lf 1138699)) (node (lf 130304007577765) (lf 1144019866924613639) (lf 8560280160873489334360) (lf 130304007577765)) (node (lf 15638143177) (lf 1080983764853276718) (lf 15638143177) (lf 15638143177)) (node (lf 13355938164704931299370) (lf 792716004433461270) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 12013707411) (lf 131950455947269) (lf 8191237158922709663770) (lf 12013707411)) (node (lf 31339638464533) (lf 1144040758250029158) (lf 31339638464533) (lf 31339638464533)) (node (lf 8781650092566125297862) (lf 927853678659469366) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 974931) (lf 891813887933464632) (lf 974931) (lf 974931))) (node (node (lf 120409073868939) (lf 1080958476085460997) (lf 8191102056431446442020) (lf 120409073868939)) (node (lf 9224227824150620029098) (lf 1080969474289303616) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 65426780905495) (lf 7822347334334842257472) (lf 65426780905495) (lf 65426780905495)) (node (lf 3547567) (lf 8117315066942334484492) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597587) (lf 3506491) (lf 8559964871516177481748) (lf 1597587)) (node (lf 7046766631) (lf 139646432886791) (lf 7674737348549831868472) (lf 7046766631)) (node (lf 14161600707) (lf 9371927868729675431980) (lf 14161600707) (lf 14161600707)) (node (lf 15906709669) (lf 138003474047068) (lf 15906709669) (lf 15906709669))) (node (node (lf 9887652990688889487364) (lf 3359083) (lf 8191093041535610290198) (lf 9887652990688889487364)) (node (lf 26941189316623) (lf 1144026463994478597) (lf 26941189316623) (lf 26941189316623)) (node (lf 51132727140421) (lf 7822257255745224917044) (lf 51132727140421) (lf 51132727140421)) (node (lf 892973) (lf 891797395259047962) (lf 892973) (lf 892973))) (node (node (lf 7822230218758660702340) (lf 112160790339660) (lf 990883183660941344) (lf 7822230218758660702340)) (node (lf 101716973625493) (lf 1080958479173025836) (lf 101716973625493) (lf 101716973625493)) (node (lf 132505178595473) (lf 139646433148982) (lf 132505178595473) (lf 132505178595473)) (node (lf 8523800679) (lf 1130525565012131902) (lf 8523800679) (lf 8523800679))) (node (node (lf 120958896734348) (lf 105562176487470) (lf 7674638259462424887334) (lf 120958896734348)) (node (lf 106115557187757) (lf 981901277603250260) (lf 106115557187757) (lf 106115557187757)) (node (lf 14564368537) (lf 8855419045659984740416) (lf 14564368537) (lf 14564368537)) (node (lf 3260687) (lf 7305793435686459179020) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1171591) (lf 3440973) (lf 8560036929110215540756) (lf 1171591)) (node (lf 15637881001) (lf 1035930177802911802) (lf 8191291220809935880252) (lf 15637881001)) (node (lf 47834058006599) (lf 927843783054671918) (lf 47834058006599) (lf 47834058006599)) (node (lf 131407143297191) (lf 1044912086344032268) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 113810124955787) (lf 3506547) (lf 7674692293861860409366) (lf 113810124955787)) (node (lf 62126769446953) (lf 1144027564110495822) (lf 62126769446953) (lf 62126769446953)) (node (lf 121510062301325) (lf 8855355988668131672116) (lf 121510062301325) (lf 121510062301325)) (node (lf 8523735119) (lf 747687704741068836) (lf 8523735119) (lf 8523735119))) (node (node (lf 3825410069) (lf 139648580960261) (lf 972878680487821344) (lf 3825410069)) (node (lf 93696104730989123407855638) (lf 918833290633904180) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14698569923) (lf 918836584336949306) (lf 14698569923) (lf 14698569923)) (node (lf 135255501242552) (lf 8117206980551277395980) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 1297071879269580816) (lf 131950455947310) (lf 8117459196424061763622) (lf 1297071879269580816)) (node (lf 69823350956079) (lf 864785690750468140) (lf 69823350956079) (lf 69823350956079)) (node (lf 9224362949183415074970) (lf 981896874993303628) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3211553) (lf 8191020979543525720078) (lf 3211553) (lf 3211553)))) (node (node (node (lf 598057) (lf 3539285) (lf 7305766418486741418004) (lf 598057)) (node (lf 33538393350157) (lf 954868679756480517) (lf 8191246189211708604484) (lf 33538393350157)) (node (lf 7047028807) (lf 112155958018094) (lf 7047028807) (lf 7047028807)) (node (lf 15638257833) (lf 81370504495124) (lf 15638257833) (lf 15638257833))) (node (node (lf 5436219409) (lf 3473791) (lf 8560280124589605617686) (lf 5436219409)) (node (lf 1080969475564830864) (lf 131950455947350) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 100949364644900102929465414) (lf 9372026952319524274228) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 111225344864161882050265136) (lf 972868785621631014) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 1270064576834265106) (lf 918828887084204037) (lf 936856480001851424) (lf 1270064576834265106)) (node (lf 864792845361676440) (lf 139648580960310) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 121510330785989) (lf 1035930175722405946) (lf 121510330785989) (lf 121510330785989)) (node (lf 1148555360443547838) (lf 8191029985643268849676) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1351717) (lf 98965106901044) (lf 7674692308155511570480) (lf 1351717)) (node (lf 4362592317) (lf 94563771793452) (lf 4362592317) (lf 4362592317)) (node (lf 14832804045) (lf 8855473096552094679118) (lf 14832804045) (lf 14832804045)) (node (lf 3326247) (lf 999877188910317582) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1138821) (lf 3408183) (lf 8117450176030667472910) (lf 1138821)) (node (lf 88859811084653856798556166) (lf 5771804677) (lf 7231970454783723536440) (lf 88859811084653856798556166)) (node (lf 106115557171377) (lf 9371864818334892130348) (lf 106115557171377) (lf 106115557171377)) (node (lf 14967054545) (lf 9372026973210245202010) (lf 14967054545) (lf 14967054545))) (node (node (lf 2885804043) (lf 3514795) (lf 7674539171474529533974) (lf 2885804043)) (node (lf 103915460010125) (lf 954875276826345477) (lf 103915460010125) (lf 103915460010125)) (node (lf 6107553867) (lf 1144046255204073518) (lf 6107553867) (lf 6107553867)) (node (lf 1941675) (lf 882787996981035030) (lf 1941675) (lf 1941675))) (node (node (lf 14161207443) (lf 10603577349) (lf 8560226083593100328986) (lf 14161207443)) (node (lf 93091568025198314593337364) (lf 1144046255808168048) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8781650092566125265038) (lf 1080976068271767606) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 679987) (lf 855787289937690684) (lf 679987) (lf 679987))) (node (node (lf 14832328853) (lf 1144008871808172037) (lf 8117360116132747804708) (lf 14832328853)) (node (lf 9224227823600260169882) (lf 112160789938252) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 48934106603593) (lf 8855365002464456196160) (lf 48934106603593) (lf 48934106603593)) (node (lf 3227913) (lf 7674638245168773726220) (lf 3227913) (lf 3227913)))) (node (node (node (lf 172037) (lf 3178821) (lf 738671705165398036) (lf 172037)) (node (lf 3825606697) (lf 864793392096739386) (lf 8191291218610912624696) (lf 3825606697)) (node (lf 46734412161093) (lf 864790088797028398) (lf 46734412161093) (lf 46734412161093)) (node (lf 15839592612) (lf 693631315072991244) (lf 15839592612) (lf 15839592612))) (node (node (lf 11610988683) (lf 3506539) (lf 8191102048734865047574) (lf 11610988683)) (node (lf 34637770711055) (lf 113255469662213) (lf 34637770711055) (lf 34637770711055)) (node (lf 59928551661581) (lf 7527136372163099492404) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175177901) (lf 90166597550112) (lf 16175177901) (lf 16175177901))) (node (node (lf 84023517546404981246148614) (lf 116558836432901) (lf 846773490995822624) (lf 84023517546404981246148614)) (node (lf 828761849185206420) (lf 105563719991342) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 16174948553) (lf 1144040757645852726) (lf 16174948553) (lf 16174948553)) (node (lf 7986798647) (lf 999906876060319812) (lf 7986798647) (lf 7986798647))) (node (node (lf 105014032031887) (lf 116553870065669) (lf 7010591501604692099110) (lf 105014032031887)) (node (lf 12685107373) (lf 119857371365462) (lf 12685107373) (lf 12685107373)) (node (lf 52233044189211) (lf 9372026958916594040896) (lf 52233044189211) (lf 52233044189211)) (node (lf 3277077) (lf 8117459182130410602508) (lf 3277077) (lf 3277077)))) (node (node (node (lf 139271) (lf 3440975) (lf 7231916391796985692180) (lf 139271)) (node (lf 3959808043) (lf 1080966172666970119) (lf 8191246185913173721150) (lf 3959808043)) (node (lf 98531217785703672605851654) (lf 1035930175722176558) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1108013067185733798) (lf 78071969611790) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 927828394321764486) (lf 3187075) (lf 8560145016600784257046) (lf 927828394321764486)) (node (lf 91882494649641645356941328) (lf 1080980467727859796) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 8707854109071898132676) (lf 8855364995867386429492) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17114734831) (lf 855774095798157348) (lf 17114734831) (lf 17114734831))) (node (node (lf 5973155865) (lf 94561087356933) (lf 855787287454646304) (lf 5973155865)) (node (lf 31339772813353) (lf 1035926880945750068) (lf 31339772813353) (lf 31339772813353)) (node (lf 51133264076869) (lf 9371864826031473524794) (lf 51133264076869) (lf 51133264076869)) (node (lf 2056379) (lf 7231790286609372577804) (lf 2056379) (lf 2056379))) (node (node (lf 1297071879269580816) (lf 139647037456430) (lf 8191345251910836518950) (lf 1297071879269580816)) (node (lf 69823216672815) (lf 1144008871808188460) (lf 69823216672815) (lf 69823216672815)) (node (lf 6241869909) (lf 8855419052257054507084) (lf 6241869909) (lf 6241869909)) (node (lf 3326241) (lf 7305586271203111387150) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1384583) (lf 3490135) (lf 8560145015501272629268) (lf 1384583)) (node (lf 90673421184014633310388236) (lf 105562176667712) (lf 8560226106682844512324) (lf 90673421184014633310388236)) (node (lf 5973352521) (lf 954876376337989678) (lf 5973352521) (lf 5973352521)) (node (lf 1908905) (lf 828743701940862996) (lf 1908905) (lf 1908905))) (node (node (lf 11879456909) (lf 10604306437) (lf 1044919782924877850) (lf 11879456909)) (node (lf 3959857203) (lf 1035947770123173978) (lf 3959857203) (lf 3959857203)) (node (lf 122609573945547) (lf 981886979388424246) (lf 122609573945547) (lf 122609573945547)) (node (lf 132507057660081) (lf 846773493613166640) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14698143899) (lf 927836090164428844) (lf 972886377069330464) (lf 14698143899)) (node (lf 32439015923739) (lf 954865386187817018) (lf 32439015923739) (lf 32439015923739)) (node (lf 119311307415701) (lf 8855419042361449857082) (lf 119311307415701) (lf 119311307415701)) (node (lf 1040449) (lf 828739301008474124) (lf 1040449) (lf 1040449))) (node (node (lf 10773132750418740527108) (lf 1080962875541815348) (lf 8117423173124600873008) (lf 10773132750418740527108)) (node (lf 35738356162593) (lf 7084387488397454164012) (lf 35738356162593) (lf 35738356162593)) (node (lf 69825364451407) (lf 1080980466318360660) (lf 69825364451407) (lf 69825364451407)) (node (lf 3457325) (lf 6494001589552452780046) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1138823) (lf 3178809) (lf 8117504219226196017166) (lf 1138823)) (node (lf 1035920284480454790) (lf 126450682740741) (lf 8191201146618365050936) (lf 1035920284480454790)) (node (lf 106115624272048) (lf 8043735273822407524396) (lf 106115624272048) (lf 106115624272048)) (node (lf 14899970264) (lf 16845135904) (lf 14899970264) (lf 14899970264))) (node (node (lf 13624254603) (lf 3457383) (lf 828744798566613014) (lf 13624254603)) (node (lf 6936768500368374268044) (lf 981896874993221637) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13758980235) (lf 927840484519755828) (lf 13758980235) (lf 13758980235)) (node (lf 2056395) (lf 1044917583902171158) (lf 2056395) (lf 2056395))) (node (node (lf 10182836929063844724740) (lf 98966650789940) (lf 972867685371379744) (lf 10182836929063844724740)) (node (lf 103916265447603) (lf 837764099294576684) (lf 103916265447603) (lf 103916265447603)) (node (lf 12396716465226540187664) (lf 1080977167783411766) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2023603) (lf 936852083230507068) (lf 2023603) (lf 2023603))) (node (node (lf 12684796045) (lf 3624255493) (lf 8191210142822503530532) (lf 12684796045)) (node (lf 4362575931) (lf 1144026466142371916) (lf 4362575931) (lf 4362575931)) (node (lf 1549287205854937112) (lf 8486457142587358347328) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 3178765) (lf 7231952416195958210572) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1220741) (lf 3342661) (lf 972858889278324756) (lf 1220741)) (node (lf 11879653543) (lf 927843786880041018) (lf 7674701321951836094524) (lf 11879653543)) (node (lf 13758931139) (lf 105557411676206) (lf 13758931139) (lf 13758931139)) (node (lf 1892455) (lf 792710506875322380) (lf 1892455) (lf 1892455))) (node (node (lf 13758505101) (lf 3441009) (lf 8117360108436166410262) (lf 13758505101)) (node (lf 91277957943850287122137102) (lf 1035941170838618117) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100344827939107644646129676) (lf 8043645206227906461748) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1957999) (lf 103360737280032) (lf 1957999) (lf 1957999))) (node (node (lf 86871620378758) (lf 119857371365381) (lf 936845484885409824) (lf 86871620378758)) (node (lf 34638441930791) (lf 10603905070) (lf 34638441930791) (lf 34638441930791)) (node (lf 5839167571) (lf 7822284280641524072506) (lf 5839167571) (lf 5839167571)) (node (lf 17114783975) (lf 1130531063778312272) (lf 17114783975) (lf 17114783975))) (node (node (lf 122606218043535) (lf 119852807602181) (lf 8117414160427787976742) (lf 122606218043535)) (node (lf 12685058221) (lf 1035947771666677850) (lf 12685058221) (lf 12685058221)) (node (lf 12765561280206010400794) (lf 8486430127586663841868) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3211543) (lf 8560262104693537964044) (lf 3211543) (lf 3211543)))) (node (node (node (lf 204805) (lf 3244369) (lf 8191147083631627206676) (lf 204805)) (node (lf 12550758563) (lf 1144016568389681159) (lf 8560226103384309628990) (lf 12550758563)) (node (lf 8486430125394151096454) (lf 927847081589604398) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13282160193960348811304) (lf 828740403405979662) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 2214731791) (lf 3416479) (lf 7674737329858134196246) (lf 2214731791)) (node (lf 132504104607917) (lf 1144030862645379156) (lf 132504104607917) (lf 132504104607917)) (node (lf 8707854107422429315212) (lf 8855392017465150701620) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114718415) (lf 990882084619517988) (lf 17114718415) (lf 17114718415))) (node (node (lf 12416393365) (lf 94561624227845) (lf 990895278289027104) (lf 12416393365)) (node (lf 11511056563710617518104) (lf 105563719991350) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 64327672045589) (lf 8855364999165921312826) (lf 64327672045589) (lf 64327672045589)) (node (lf 761917) (lf 8117234002149041668108) (lf 761917) (lf 761917))) (node (node (lf 2886000675) (lf 864790088797028357) (lf 7231952435987167510576) (lf 2886000675)) (node (lf 140200551866527) (lf 7600869300864496861228) (lf 140200551866527) (lf 140200551866527)) (node (lf 14832853205) (lf 9372026965513663807564) (lf 14832853205) (lf 14832853205)) (node (lf 3260709) (lf 747675606019473422) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1646725) (lf 3277145) (lf 7674737328758622568468) (lf 1646725)) (node (lf 97318390292645) (lf 1035933474257108997) (lf 8117504250012521594950) (lf 97318390292645)) (node (lf 14027399367) (lf 1144027563506122798) (lf 14027399367) (lf 14027399367)) (node (lf 893003) (lf 972858890016981012) (lf 893003) (lf 893003))) (node (node (lf 1204243) (lf 9060139013) (lf 8560081968405024210970) (lf 1204243)) (node (lf 12148170899) (lf 1144034160575987717) (lf 12148170899) (lf 12148170899)) (node (lf 114912858267791) (lf 918839882200645686) (lf 114912858267791) (lf 114912858267791)) (node (lf 8892402629997261095088) (lf 936845486160740400) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14698111115) (lf 94563771711493) (lf 990906273405468704) (lf 14698111115)) (node (lf 11584825526706189451290) (lf 1080966175754420282) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 972894631594852500) (lf 9372026955618059157562) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3162371) (lf 936825693675978764) (lf 3162371) (lf 3162371))) (node (node (lf 99517413499043) (lf 1144013270459334708) (lf 8117450194722365145136) (lf 99517413499043)) (node (lf 35738222010401) (lf 7527136367765052981292) (lf 35738222010401) (lf 35738222010401)) (node (lf 17114587355) (lf 9371927890719907987540) (lf 17114587355) (lf 17114587355)) (node (lf 3457327) (lf 6936768483318561112078) (lf 3457327) (lf 3457327)))))))
set_option maxRecDepth 524288 in
private def p35640 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4f629edc03f00824f6a1cec255073a4d929edc36507760cea794c6451e520de29e6c2c527994f6617a835506994f5e3ff882ca65717ac2c142bf8d9a1cdc109932b057d4e8e9d18070a7ab14cc37d53d38dae1db29e8c6d50ca94f3e36c852b0df54f3612982b8a797010c9e4489d913a235442b53c98ce218d29e3c6050c45032602380c8a78b147c0eb886111721f4a3cbc8d30f2e01c2431c86303a220cc3eb53c382b602329e0c1d72732168a9dfc8790f7b235c3de53bd8b6602329ddc89f1115232646f88c90e314ee657993b78eee29da5fbc77714d92f6e9da8bf707462f6a9dac3a5075632a29d9c1d1270b4e143e053b181d607629d7c03b0ab64e9409093ad90f61ed646c87b4a7572c3c3bb8a82a753124c25d53a797ca0e8c5fe53a588e616929d1c71b0f294e8608081348f43057409d417182e21e829cfc5b32715206646a881891972354465871890fb234c43e539d8f9a1ea646b87a8a73321f49c2c8d30fa14c8639786c90a2a144c2f8844d0eca4cc43214f29913e20b278ec0471dd301c43cb88d313bb1f440e849678e6a1644990864292bb217438dc8d90f411a661d283a312b919069ce871b0d321d5c9c293990ce21bf437d86350e9618dc12580fb0086023496e802300aa19547748967146e2a0c32083a5074625b410589e292cf1a6438d865500aa1d4c3ab89670c821ddc587496787520e9c1cf896704162772774c24b06ca0b7c10646419e523ba43208f1ca73b1c6c34c86790df6122c3a4539b817a0a929ccc6710e361d240b1874aa72f0b5c405c80b03b222543ea539580e207cc3ed8794a7274ab440b53918b4a1e66038879910fd4e3e23b81550b4a148443e88d310bd1f7646987dca70b1c6c34c87570ce24e1437e874b0c6e105c14583c0a71b03d4046538b8a7202329c4c16301194e1e3438764a70b1c6c338874b27070cac31b538185ca0b8c046537f84aa0e941be537d86fa20c42e053678eaa17342e5869b26cd4dee21784270af54de60ba92a9876e4aa29bbc3030602126a418c831106a223a9bac7530e7e1b6c3b6487391aa21ca9b9c89710b54dc60b1824b26df03ec046536d906a20c29b5c81b113f230c44f52a38c0e4a8a98cc68f263220b298bc3d3262d4da696088daa6cf1c743b95365878a4c5a991c62726454d8e2298642a6c31494289535f8932135a9aec48901194a5e3ab9297072a4a64180830326691f2646b87c8a6b7074423693598fa64d5e3cc8070a52f1d5c350825f04c24a5a9aac7d11043234c4104825912a20923c8c7910fe14d4e35a86faa6a30b7c20e48b5916a1a3a9a7c6d70ed54cce3ab872306020c0c99985d091bb1d5c2f181810b9a172c3508723072d1e263c488dca69b112426b534b8e4615f29a3c6bd268d4d2612d83b7268f0304152488591d222129a2c6d70ee14d0e0898140a683152c2a6803285db1d5c1ef877285d30bb404182e88c93189c324533f848608f431b48b1897a4c3c4258713115f1e44457868e8ff71a3c15c88b111be1fea99ec68f11b623a4457488d847e0b9a3c6c78d11194cee2d5808ca6730304153533791be221a99ac4a726671294019449b893e126c01952bfa57e221a998d32711d94cbe471885191862142414c5410baa16e2400c6bb25c11e2e313868f11621e243fd889b11d60b0432484ed0ec913ae3138829105a1e243c587fb113622d4160864909d61a3a3c7c78f10014cb61fe834ca6571914994c7fd264f235444e532584ae0ae2952d2a50d1d4c8e2298648a643227c4618874a63f0a9c98ec0f705dd4c6e347888b2633230c45a531785f20de298ac25726270be41c053118a7e1642987c5b9097a4c3644288e91095485637686e724294c2e42088a4a613221447488da8fff230c3ff53078ffe230c4775305821604ba10ec05304394c0e5f1877517c91e6645c8798a603109c22f52ff8086027c26380c2a5fb014c11f821ca5f70534081811f03a64be63da817191b21f3a0b7c171001a05ba97bc0e5039d4bd6088810f0e494bce17d838ea5e311fc27e853aa5df1bb428f52eda5da44d411d9144a5db08dc11c9154a5d7046c2b685c50aa54ba601f815f01194b9e326848325b54b8e32786a2a3070154216849908b9087e0298259043d45ce971917308e2460a972d2e508d611a48b752e5a2ea11c48b652e388f211d48b752e18eae096c35152df82c6123c96e52db80a64b6a96ec0530482023296dc2210062118296cc6e90dda460a388c7150e221a3c32288b111be226a3edc8d90fb54b5e11e805303c20882420c8d710814b56298808ca5a7181c30f52d191b61d82967c36b06da0232966c48d01194b2e39387310a7e4b26963876111b61e4441388c706f21a2c38c52c78cfa1a0438c83791196235441552bd87b24af2962c5df258716a430f52b38a92177c429c7550bfa4aca0c4c8530d1e1e3445b4185830a062401952c191d2209a95fc78911d54a5694a85d0a57b1d5c12d83af07254aee17d8338a57304b40d552b786ca0cd295ac4870e914ace25085c8a563112431e52af91d64ab646f8828a5570bdc1bc52a984b60e4a953c68f11d64a9646f88b0a5471d4c1ee8770a54315042eb85b891cf23a4473529f86ca4a760968334a5371e3447852998b9e1c8c1ca52978b9e4a562a7855100654a4e040808705e1) (ReplayFast.packedGroup 6 0x4bcaa49c66928715246392948f8856112aa46c73f0db61daaa45c6bd01821372a44c72b1195521e41a885ea90b19a4a4054838bd618922f2c49d0d7211242f2861709ad520632986570d2251ce99f9472a8ff15242bd529783024a5aa3ec1e5041951ee0c083b1252d51e643688e4a8ef12742f081810b9d51d639e86690e921d2c2ca836b0b22113432986570d2251ce10e81e10c6d51c6213845ca8df2144435546d8b6219b43a4546b84860872a34c15f06dd07a60f4821ca56b19d495a44458d72111431a546791d64cdca1954658f1a22daa31c0a101a151862968622a8bf096c1ca545d876a0e52a2dc24b06dd516638e85eb0af9515e2c888731111515698485bca8a7028406c54518d2218d2a27c4490bde15ea9c7c5d5271e20a2a26c8eb266e20a2984d3090ec1512e3578760a89317b431248c3847608b446145e58a921794224857aa88f1e043d554458f7a1e129a6c52309321ae42f4934ca887028406954418e761daaa1fc5a90ea150f62ca8750a87717942a485c8a8731ae42248634a86f03d406b5425892e5094950543590b2222aa19c5430bb250c624a85b8a85f17842e454278dbe509aa14c69b0ed55096445885909e14ed62a093a1892e16e29cfc2dd05b202329c7c56110d222229b1c11302754ce612b8380a62b1cec977c6df0ed54a6e3bb8d0aa5331b7ca14485790ae21cc2c8529581e6035a794c2531159144634d851092cf109c2304965a54a226a414c495105123d64b28f288f171b4c3c544eb8da613aa474c5ed0c3d237e027942491b3189c4b348d78a6e4e7a46ac75525290afe31382be91a703b49c748d18e6a4d8a467c47725dd23363ab92989187189c94d48c187524ed245cc049274122d60ad836e91531af499c48a787a24c52323c6270c8d047e01b811e8c87189c32141f7807207da0f9c03903e507d601c81f483e300e40f84439807610e221dc03b087502ce01a80b2815f00d405740b1806a02c205ac035016904de0248136826b012409a4139809204e2099c0490265031e02380c68197011c06542178096085a10cc04b043108560258214824700dc09141f9807207e2090c0370241115e026845688b3013422c4455809a1152322c6270c891fce46f87f2909b237c426486791be219a3cec8e90f3922664748898802b22e400a47eb91721faa3efc8b90fbd1e9645c87a4912f22e44544809917220223d7c8b90f5d218645c8860908b22e4422478391a61e0a421c8d3114d20ee469883a8fd3234c3f447c191a61f0241ac8d31085207641a881c902b20d440a47f9906a1fe243bc89710ed21b644b886c915b230c45a489191862302407c8d5101d21a646a8868906720cc448483f906620fa455c8331159220e4198882909320cc4244895912a22aa3f6c8950fd91f8644a87e0918f225447a478191b21e0241cc8d910711f2e46c87ca8eff235c3bf489391ae224a3f2c8d70fc91c664688718916f233c38c48b3919a1c623cec8c70e311a3e45b868e8f3722cc34740718f3a01c23cac79b00e11e4e3ca80708f0b1e4c03840158f0a00523c3c78700291e0e3c180148f031e0400a488791d6237c44385c0a8330154a0c452f8d6e14ba3d0c0510f4150063a99400a7a71d4c9e953498d7a4d22954c75725514de63ab9378a68b1d4c9a2534f8ea64d3aa16c23d04394c1601f9304a6030154980534380a24d0a979c75725e54b9e12192e68443014c110422580a60892230c05508c1119602a846488bf015422f445d80aa1172231c05508c51dbe3a9876e8edb1d4c3b647718ea61dc23b5c7530ed51dce3a987728447014c11145cd8eaa17322e5c7550b950e5e3ab83968ba31d542e845c98eaa17222e7c7550b9d035602780d481b3013c06c413d80a204f20a0c051028104fe028813e81af013c06b40d1809e0342069c04f01a5030e01e80c2825f00fc097413b80a204ea106c0410419112e021844a871f1d5c1c743918eae0e421c9c75707250e563ab8394a7931acc9e454278ea6509aa15c42107620faa3bfc77f002950a63a9873b284f180c3b5542581a2028ca11c0a50d4550861de8420a83f11842178724a75f05449d7541da352476c1a190baa28f50748a3840b226d5076206840f23b5506e0d781ab0136030a94dc6c90c89216e36784f10eca4a6c42d541989ea10b422f54178c6e1d2c1239070a82b19c43a4541387161a8a8dbd129081a46daa08c40d228116be2d7874c8a5f0b84297540f8816103c8a941c38386188a95ad2b50c69503631293bd8b624ef2a05c71f20e31d243a5816306dd41be2d986228adf15bc3924fc99f9241c4273906ea2c7404492e84e724ad3f9e8b18fe709ce4592297c6d90a5e1c02a04c6d90cf214a437d540786ca0ceaa02c3d507a228b24b2c96112b20f444b254038c4e1b3439b94029e53262c4b0895912ca189c36687370426095c794540384261912413c03f00864fea3c8c791104d500639d93d2a7ff0c5413a93fd90221fde46187f6a7f716a42c153f9903223829fbc49725414fd630981a8a7e70ed401f804125754fc63e4816ca7df181c1f053ed8d9a1cdc10984eaa557095c95553d18cd61cf49e853eb85021a8a9f4c2c305714f9e36c852b0e014f9633586d50df94f8e2a185f50b7521664618858a7c30c1439253df84ae0f441bc53dda6d6)) (q (ReplayFast.packedGroup 6 0xdcaa75463836e518a268c4d12a7558be27c85050d4558b636f877287370e6c1e392aa8a0f141c28686a2ac5706d49b156298b1204d2b13c103061e047a13ec26d016509ce139868104f94e662ac859d83a24e642ce551d8072052c024847b2a3958960a38105276604cab11c10302a215649d6c121275a1672b10c1170275587e08987a0ac3b08a40ee81f4ac37093c1238636aaa305140809550ac3303aca604107820a041ca3285beac2f028c06a561583a24be4090450b88fa142ca3852cd81f64b32b09c221005203522bcc485099215e42255611812a031a1adc15306b5583e4208456ac1b12c407480b4ac170c340a7811eac130514b03c101026558163db8120ac0703c404c80d0ac03010401e82a6abff0394afec093015d57ee04c80d4abf31f0c09a55f782064eba9dfc135277e1672afac7a9018d57ce0728093015e57c60b881d0ab0356043e655efa5822032af6c147026957ae28180d2abd322543ca53dd8e6e0f2ca01821327b9579e38d80aeabcb0b6c12786fc82ff093c1b7417b82fe05ec01947998f3216722d0c5a1108a21faaf1c6bb0c6957860ae813cabbf1f3c3da811ea60b056498255dd83c20832aedc30104be0e3aa35c65928d6194aaecc63d049218d2aebc6b9087e18f2aeac6bd054d574e39d95c0aba303ec20e55cf8dee1bcc35155cd83164cccae6449d893a17842e655cd8316572c1cb53338e464ccaae5c6a104be098446a55c982ce571e2a185c0ab674b3c046867b0ea14f969e893e52b6208fcad954d9a8661764a6c55c5ab8a1d442d885b30e0b4e04381c7050d221c0aae2c5390c2e14dc9678750a7ab1ad49ea48d18c4e2342ae1c6e709dd57061ed876ca2cb0bd439c879c87e344fc8b283f1229956fe0ad813eab7b17fca7555bb87b653aa999c5d1094e4ccaaa0c25904ba5502adcc4a10a1d56de12282e6900b039c16980af0e362012adac2ff25ea0ce2ad9c0fb05cd56c633386d50df556be45688b28e3354f417a8718ab5b17fc3b5474f8cd21d3aad5c8ef2b53216427755a784aa0de2ad2c4492791568e0f0821ca6bf148c9af55a18e3e0cca462c20b0d760a823fcc7f91189567e17f81250669567635c84d709be18d407c86770cea0232acdc5490bce52caaccc25b295d565e2248580a9a71aeca6941e98cde07a432c5595822a045cac95561aac2112aac9c7410e4907c618781f0ab23056c3a2958f827a563608b958b822a1c92270c6910d36136a26cc4e10d2a1362431c0ed10c61472ac4c30104be0e52ac3c359104a1ee2ac2c02901860804ac1c6bb0c6d56063de8132aaff00d40748784aa9f553c3c9557d8dea1bc4351557b865e04ba28bc8490f8d14462888516a1c7013402490e293ab1b6c3b949a9879e0f1c1e58cfc934727544d483d3134554560439514802704cc0098214aaf30bbc125824d0ea155de2418462a8771274a1d55758e3a15f2ab9c6910d361372ab8c83f0f7555be3ed81f2aadb11bc3cb556b81160bba262c4c509a21a8aab4c0250119559e22580250cee4ef2ab2c89f1165558e078953aaac3148c22e411982321c92aafc0f509fe0352aaec1010241556e036806900de07c43f087b90f4e047c00680aeaa2f01b4034800f0026545aaacc1f32aaf1f843d355558fba1e8c0575517815e545c090555382060482aa8c8b90f7f1efcaa7c7b50241553600680b0aa971f943ec55498fc21ee2aa3c34303ba0862aa2c66912cd54fe048953eaa871c6c3d5554185fe00caa9fc0c90f561c6c05840d3813203c4069553d85ea0d5418a535d80864d72a9dc099018554e62f6948aaa6f154c3925535820a04caa99c0e101be44faa98c095019154be07680e31fc154b63f0879497b71e5444a866497b3150c29f8dfe92cf11f44b348c197b623041cf83a717b154ae3bb8d8aaa5351d470c55278eee36baa92c11f0f6a1efaa91c6d10ec954864078316aa3f0bd4a64551d846a4d5aa6dc72729b5546e1ed83b12a31512e393944aaa330e441c9871f0d3a1db2a8bc7a50f6d545604082eeaa27125425f55118e761d22a87c25b076e0e3aa86c68d0701542e1d192aaaa131a043b0550781ca02d261ccc59074630e2a67c6ad299d54162a085baaa071ceca80c5a90e9153fe1058338a9fb0fa4a6354fb876a4bcaa63c3b5298d53e63c48760a9ef125c36984f2a9eb1b6c32c54f387ae2d12a78cb2f07562d6294fc3b105f64a7aa5ac76f0ee21c7ca5a54ef8d1216e2a65c7290d5e532aa76c86710e153ae39d876ea9d31cf432c54e78da2324aa72c73d29ad538e07681d8a9c30bd439494c8a9bf082c19d54dd8e76535aa6dc6ad0ec152fe17c94bea9b31ab498454d786ca1d32a6ac7370e723832a69c20b0c6d534610982b8a99f1abc60a54cd8e6e084ca01936ba6d60d32a65c3ab0ec1532631387371195531e17d83909e531b4c79454c584c20e4aa61c497092a3702a60d359039d52fe17a8cb2a97b1a8415254bb8a8615046fb54b982ba04fa38cc8150e3152de1208222a96b1a741c754b3825a15f2a58c43d0af552be10588a8a95b0bec19a545f876e517a14cc2990d4552ae10594a98d7618f2a53c53f0ac1529617d8724a947030426f54a181460362a4fc25b25e5527612f8261268150be24e942ea937148ca4cc5e10c41525e2f1861ea90b1cf4a425495875a) (q (ReplayFast.packedGroup 6 0x527abadd5cb26660e52bacc3970d3a1a843b985d18e3a1742babc4c709aa1a8abaac6270e6e5d4e10996e6aea3150424a85beae9f10a4351574d8d221a6c26b574b8cd25d2639e8654ae8f06bc07b941aae8b080c019572dae4a5cb422557438852112aba0c669290a5cde31b863b08fa109c35c844aae635cdcb988c32ae7f11e4b51573d82c204bab9dc69b0ba15ce698d85beae6f0b2c1628c96ae6b15042df573380a2013c0e644318862154ab98c2c917ad5cbe2f98e109c1f385470785f31be15cb6b92808b0912083431b572b8056154ab94c18b0c02572c9998396ae4f1ce431384532c8222dc1a5887790ee164ab92c63d2bb20832b91d20f20ba156c8ff57218d6e1c02b8fc25705f2084c40dc34d05721ffc40d571dae3a0f241e28d26ae3b35ac1e68cf4ae3703342885719821604eab8bc0c103595c561618702a66b1c8c17f93350ba15c4e30097118bc605ee252817b094f172c2e68551094e00ca252c54f094a1722b87c031085e5bcab86c1ff03d95c2e1f483e32e1305d4b83c2fb28bd4b5629a92d4824b04940d542a18d6e096c15057058e761db2241c48308b95c0e29184992a715c062f19296a8ab12542ec9454ac871b4412b83d5115a20b444583810e2e16fa9c5c537271559063139640ac6b0534b1a4547828e590a083c547020d559e2439566a643189c99048b1892a22c2ab4c0432ad15b2e0a696caa73305549cc485d81d22172191c15f064558560a69614aac311fcab041e98e3e07a2a0fc055283d4c3e24a930eabaf0efcaeb56d588f65b52a53c727294d599e0829666adff051c0e85471890a51c22f2c5e90bc94e3e2a0938ea5f700dc97d56f585f25bd2b79c6db2de55bf60ad813caab711ecaad56d1829e5b42b13c14f2c4d09f6073827cac67038cb1955dd81c65772b1cc47d2c7158a60a59628adf7051caf9561381e6584aaf2c6b72bc95be60a68120aa7f0374a9f41f1846607c2a30c60528c156661da9598a8db1cf4a36549b8bfa526a467c0ef119d0bc607b82f0adb7120cb6d464b8906192a268c0f109a159c61219670aaf7057cabd48d18d962342afac6b32b6154ce0719532aa5f03bca9748c38e5e230aa67c6a7299d22e60a288b8a5d710ac975480381c20b54afa8802ac2f03ccb0b55fb81e257ea4eac73f13a95bde23e9470a83311fca0c46418d261902a16c1e128594c0623e9300adeb09541e98378ade71cfca3548d585fe23529bbc49b26ee05e41ca53ad82a24eb2b78c73b269d19ce3398444abaf082c45495d704ba096401982ff024a0ce2b77c83106fd5bb695f8764add7064c07e538984964e22178c245051a0bc2b74c24504195b9e46488170699167eb4c844a8b37166c036859eadcb225c43f56e388fe13ec23145718ae21c92b70c1b128855b7e045808505cd5b760ee81f2a84703cc06a961728455b6e326845eadb303d428181b928855b5e34a8514aad314cc29c956908955b5611d96d382ae1e5aaadc1570b49545ea8b955aada30c3c09156cf82e20762b66c2af2c215b2e2ae9614ad93103c0ec56c7804a112ab62c40d03b15b0e348869d054158f603680692c795b0607a80d4ad4b03e4b5252cd849a4b32053c0a9014e1a8ab5fc4c9035d5af607d824d0df20baa325c64b09fa117a46ac2fd006515e62138578831b23540c68032ad771ab424a85d909714e4e17c835127260de2a52c75729491a1e346868710b2227c27786e70c855ae607988dea94f176ca5356b7892612e2b5ac71d0e995ace5de8bab0be62f0ab58c6c705795abe31386c1115d5ab63358750ad571ae426e56a98e3a1d22b03c1012c0d591e238842509ca5942aaec1452ab92176b2384e510b9460e28889672cd2460c36e8514ad4f1acc31b56a5899a030ab51c7952d432254330569f88ba58dc230569d89665a6e048969aa5631ae4958569b81ba02c2b4cc6b90c6d5a5e14386a2ad2b009c06a5693807611c49ab569189020232b47c74525e95a36af880b0ad1717ac22555eb837e57aab3cc47f2cf15a269ab968790fe168ab42c0491dd15a0e3e981d0ad0358bcafd567f812603a49d19652acfb1f340e842a9861e0d8214fc29f0d2e0aa208cc11b023159ee017845cacf313fc22e4137826e59de28b8458aceb0fcc0eb56738aba217ab38c64d0441577eaef81d0a70b4e1445c566f8f9a07629c2d38503ad59b6af1820cab0356040e7566b8f6a5952b34c42708fa112ab29c0e9096202c2b27c0930161217e0a6965290bb217c42e88350e36593c2358454accf051c9d98134accb093c04656638bce15242e747c5904a1f12b03c1450f7e581ab30c24106dd597e04880dd0191597633886b30df9596e3e781d0acb3073c9aa835eacaf120422e56558f9e0762b29c1012c2959462c6845492ab15242e5495192aa2544046564f802202c2ab6c04d2ad9593600c80210119592e0f28304ac93005c00f808c86430c84392564788d6139428e5645836a587ab21c04929815906464889b0c9158fe39e8460ac7b01bc136951703e61f743ef87a30f6e02bc0068120864704bc1918724ac7714b49de5639884e259c22e96378dba1952aa9c14d2aa5027604e809f0d4558d601b81d90f9e1f443da879700160482aeec4e9019108f611e95dcac67139c0645631855e031aaa7c0830116030c015844aaa77) (ReplayFast.packedGroup 6 0x4b4a55988129fe1104aa0553b820254eac42c4951159620e1d1839f1989579616d95e4af371ae4bcd579f8bc65e7ac27c731309d5fd61ec97f4b1031aec1df812d2956082c15394ff088202dc46a587faff603cc0e6582b85f260ac9ef587d84ae4c649ef587ba9921e6ac3cc607269d61de2ed97cab0eb175c2ed8dd6b0e70f4459b58718d36172233ec5410bae07543b0867d0cfe232c44492a0ad6f1cfcb5b586f9112223c465936d0d160dfaa17c5ff285d61b61f0876eb0cb0224c325737a85a5cdac35c245084161a62a0853f1c15619e1e88b448313124c0c45865810214eac31c3d118754f7e17c93de83a717c40e9586182ee071a1bcc25706f1074e0b381d2a9bf04b4a6f550da55a4cdca8657cf8db2144a9cbc0eb272d25562f38954af1f17ac95c53bf82964efab0ec0392f1e587299dc5810afa111c99d550daa1a1702a1dc6ad2f9d17962f2943ab0bf1a6c26f585d84aa1aac456585b8a5661663028620a89b51343b257fdb0a217dcbfe45158b4e1892251d5632ece128c28a48f3a66e16f2417d36d11e620bc3c685430bea1d9434285c0b0af174c312584d8bc66132c2ac60112a95e26bc485beb0a717e46d245258db21492c28c6cf0bee1d92c27c6cf0bf21d92c26c5fd0c4160f62f0983c851f1a5434d86fc84ff09fc14786a28f231e4413c584b81f61882c24c3eb0839611e97e8420b08b0434b9e58438a661c0ac20c6272aca500ac1fc89f280560f62998620af471b0c3678ba883a75e8c0d6851903a560de05c81730359135e35c849b09ae00ca977c1590279135e21f84d6a4f7095cc1c4609acd249ea2e8c021306d128630484a10ba24bbac1dc6b70df960e61bc9369a6d21d82c1bc075025d60d60c0951ab067092c974583181020baac17c051009e0712a90d52111c160b631a96692901074e05684bc82d305a40b581d2abcb091cb6195e4b057084c4158819069953be476876483a700540e941d591c2236c465888529dd074e3e9806583a601940ea57278d965c9a292c52526a55636ac68140aa134ab43c4950906f160a612a976389265d8ac13c2430445609617b831aabdf57bc18d57158a325c52c11c8cb304322242dc581fa6365d92c0ec6d3092622bac04c3a53012512abe6c4972f994d461de9350b03700543e958198d3a0a92c0bc6b705495fd61d897f4b02b5f7c4705613847e584ac09c23f05d560460c0945eb01f0384b66580d83025c1ac05c0df03a1182e250860b0b9960269b4937ea853172c2e6871d2851601e31386cb26795d16bba9744afb74ab4bed92a4a9a3094c16294d0b00b1a842e7571982b25c623fdc6270d9a084c3fd57998d765e62324c2130c91600e2fb93b4b0034cdca775793a55a5e4abffc7a901955ff695f93a0aff707340e480a101a902ce04880dd01655fe6afd81c6aad70214ab552ef8c124bbabd5c0bf05cd5d6630683df03165d62bc9d7db11914b86306979283ff0efc12d92e1115207fc9bb552582020514a925445a88a04d24ead7ab13a95ade36d865283130624b5b57f78c1e2752bc8c5412f215dd602180410c795d16ba29774afeb05d41c857f387be4de2bf8c4532c8145667bc915d09624562bf7c15f025d491e92384b11f515fb631386cb092e22b2bf5c1cb260a558c0d35799841618f4bcc94feafd305d41f457e782ea531abf2c0eb2fc708e477457e18bb6175c6ec57cb85f21c9cbe5579d83165e7299ac2fd26695f7e39397dd8a7e5e0abedc68b0e2a0de2be5c53f2f955f662f993f6afaf00f401f81a8afab175ca8257358bae5cd2a2ec2fb28b9147623c851cafa71cf432957d181820ba2bd1c61d03561654bd157cf892622b2be6c6d311595f2e39c92c8af931fac3e957c780a6015432c47c3842a1fac3e1556faade1f3abe2c08b04415f0e2eb8bc0aecb1504bb257c1892a12f2bdfc95d0a395ef61db9700af770ed4b8044c1807600d426057b981925ede9ce81d0af6b051c431568d81260394b4657b38d7218d2a92d5250265577e081814d2bbd5ec697c81d0af5f00dc01d8568af5b3c1445748778e6a189c24b85f308a621dc34757838c4e5e0abd5c5f110515ea63f68786af4f12842fe85cca7c300bc01893e0af4b146cb5b546fa8de15a2bd1c11d0ac95e862ad9184916f21b445b579f82ee18042e555138baa544abcec60109395e6e018843f2e495e6621a811d0ad15e5e1fe840922c13e7e7d084af1f3d5e56300979382ee1272bc8d7892ea15e0e39a88caa6530ae49948644a6cf05dc9b342058bda0304bc18204ae2f17b4b8b578f8fc21e1ab86c2fd2e1957562a086c704ae1aa4ba895d50e1a1c54bc4578d8db61cfc32a578b821a04babc4c889111e232c9b6868b07015e1e243844aaea31754ba85785816e06b2bc1c3bf02525d72bb2c4970b7d57562ea84952ec9081635e869d2ae65754b00820525a95c3612c970caf031a5435082a6a6cf17fc2f19366ae9f1aeca55974f2eed5caeb958190aeff010401e829eaefb064408681aeaef717fc24e57758c7a5dd431b577988565dd2bbbd4ab29a65dd6244844aaee7148c24c84dcaee300bc0c8576f82320642bb6d23509623e8aba9c6272ea55dae043808105cd5da624984beaecf03dc0615765a6365d42bb1c6b111595d860ff82a6aebf10a4254575d8bda03040d7549f8766)))) (q (q (ReplayFast.packedGroup 6 0x17c4b5b849d1ae24d9c25083df18b217c4a4686f7078633ec1ee8d471aaa1ab4ae58d5f092662b45fd82130e6e296452a9323114620749ec8cb3266a1cecc5d854f0a925ddab5bc1770941572e2f89314a8e75d2c35d866928e537be33496b689432dfc6f78181094137be9b38def168a060439d85f1129a2524bad839916da2eec24e8b9d0d5a52343b58bc50d36084c52885cd26462ecc2e9889b0e4e53e26f7cb6d07b60f0c2f88c7d158e2b146cb95cb0302517466b82f506aa1ca42f8948d1bde1cec39b97530ed614f4b9d5367a6ce17c446e5367a6ce2dfa3b9c18b2eb21c7c3918772ab9b35fc5e48b1716265732538ca7114e60232b48c0912f714bc623f92f10a7613d4351532d86860862992c0552d211e3e36982f9078a1ce410993231136228c956878f103a4f7c9969324a4af0bec92b58cb8366587ac64d3bb264558ae0ad962a85731b3415c482f8e6220bac63c8850e264e82c62c24b05d5630e1dd978eb1830f4cbe5550d8bfe5c429c3c5f50a8620bca86838111d64e1ac5fc2f70e5260e2c5ec65b11a14c8e39a9322b1771d5439258b98e5e1d92c15c737305562de957984ea9131504a4458b587864d4295cc3bb257162ce38987070e1a1c5496457c18d5a1764be05355a6aa0762b7ac3a52de94f5e2ec8760885b196432a842d09050ae61e893df04264f5c15c5589a85a08741208332a8d756241c883930e3e0c0c34b869d04c25c94a358427006562c6180825f072d62beb5e841cb15b094c16287faa6471b2c99155c387b24de2952c6cb08a6189c3cd92a5264e2154ae188d0ae6f05d4a2e56b78e7e1b6cb5b97370ca94d4e36b9352b1573564c458d628ee75cec3b955cb8716572ac54c3a51819629e1d683d90835607e24b981e911b03cc44658a587320e42c51c3d507ae33c25d6cbaf0bea2eb2c50c5d331154f160aa80ed2789627e20a8702b00b178c0c0980528b9627628c862486b3054c0ec935506b1626e36186d1190546fec0e884aa01747cc80582af237d626612992a4af9b095cbe65897a7ee175c98454498a665122c48c7330ec9623e24a95aeb07b181428856ed8a325b862f18620accb1cccbfe5409aad64f9e07d853aa737178c429445b88b651aa9b8c60524d3148c2f68620a3f30f748fc41ff8d7a07fa931c3bb084107fe10281fea4bb0eec20d5257875a0e42929c6d72b59490e2fa96ed27c5489e1ef91f98c0e1dba8e4c6c50d8e31fa8cfc5a90e99442636b90d58e7656b2248c4911e5141d6473984e9afb0b7c6bdc6710e0535d636b873b1add198eaf486629adf1acc338965d282a4ad437d93710e95359e35b939a814f029cbb74d5d8256160a6a9c5a929b9351622484d92bb24b525bec48d2cc91bde37b8b7c99f3183c98a4c5787ba5002528c5490bbe172237bc6f71afa181c5288d7b0ef635141ee94ea94a31bdc6be8a4f8c0e5bc237bcd6f149e294439886f71ace14fc83a8d750bae1ddc3ba8d451af643546a985330d6a315c8848d5d19f25ff2884c60528124f9c8379380a1ab35bc83a8d750bea1bdc6b3873118ae1b44a268cf987ae33e283ac6f7149e294430087770eea35146bd907521aa188c29b8539259e19c43a850d5949e294430c85b10b6619c438250758c0260f4808c4a50c3e16c47d5c44b27911bde37b8d530bd61dd46bd85331e5f16a431246f78dee35d43e0c5492f3d1bde2f58d6f0e62150c2ec87751af6616c67c8c571aba18e61eb97fc863b047418e40138f821fa400945ad8122031a294c40f07f6101c20683ed23f2489c921988f0a52036c07b80fb01e63eac92e9011039602440ca9075029a07443e687cf0f521c6c06480af2ca6138c8b1826524a64c04afa82e88a535ccc125852924ba03b42d6926302aa11dc0e887cf0fa21ed443e863920ea1bdc797830706de056cc484f2f8246047c2ad810124a6435402193c28def055492e847701da07443e8887d0c7241d43e787b501120dbc18381232bbe1564884819d24cd18e60ca832d03924c142aa85a48b5b5ccc1258f2f02c618e483a832d2d1e4ba42d6812e8c73058c92e80ed2e66092c01b814d03a21f343e887a90c721bdcb70848f090249a492b956d046a08bc8cf91c9312b0cacc49c28b04795b86b2480d48def5ccc80886f722c61204046801d08b91bde064809131320b9a31cc7d310c21f343d4816324ba092c27186392022144406484810122023401e8faa8c73138c125989724a60bbc23886e10a3d14a612582ef2e66092c37b86f9312a498c294815f02b6624483a4529ae6618e4294848524a65b84c499074adc305549d7855b2bee04049d2910921aa21f4b7087d13016404231cc6390119625637c86f709164e2431cc043008218e2c47d88f312962661488faab12b0fec1f6840d244e101c921840f23f2092cc4a9075029a516c18383bf027e4354080811f0f6a1f3c0e880db05cd625e2438043009e03cc9c4589582be624e196836eb123073486a81010286020479797fb2a2a0b9c35b82910502141c7d5925701ca4eccb14588f87f61034913816302b64354040840f23f2092c203924307da0b9c13282911f565bec884819d0c3d25964b29402afd30604bd3550faa1e5fa4a2f588d8bd652cac45c5430be64e82c2ac5df30a96226448882cb10f4efc0018798b10317cca6c5541877e) (ReplayFast.packedGroup 6 0x237c56b53338daa4ccaa11c3650e3e467aa03c7270bee625a53dcb1514f62892983c3d52a1529ee58a8a7b0bc64c1c4a450e3807e00f42f181ae8d3300fc0208399280e1a6253dc04314f64f2457d4a7b94f6010c87182f52845438e53d804321c6508e9e489f6a1c7175c2a0872721c6532c58a90f11321438e39981d50bea2c545754a7ba7b629ec3bb90e294f71c9cae58777279629ec35286b70bae43744b553698bae1c9c356930910514c1e0bb97d695571bfc55552e386ca1d2a878c041008652a2871d3f3146943761e983a531c1432e17c9838a1830ec420e50b7809254ea857c73d0cd61d227edc99127a2262a7b7c5f529b13a762f581ae962b010402186b30c792bb63529774955b1ab4a2a4a8789625a6a52bd1712f424102513c77b1519273635e82a29327114c98849718d5e637a2d6c09101ba550c2d648df8bd6209a37fc6b92ee9143617b872b0bb61ab42864491807a010c24846518bb66022286c3a326d20dea283c93d0bf224d2051d69b09ce5efa02dc0a30d72016a176c0f33025016e05186b3008e3f6c871805b21ce087e07a991680b7016c7b790e30a0e43c410f8aad05da1432283c50700b63dbc05180471fb6012c85b82430c5a18bc86e90af096225c413690c101e60baa286c05b1ede438c55684b10966437487684272d15141e35d80a280b7028c35d90e3008e3f6cafd84ff21ce138cab184ab2152016402d886285db11fc23e90e709624372051c0471fb6028c07a90e701e23dbc07990c10106012c85b90e3043a088ca1681e70c9e193485782a321e21bfc136821f1325028e0238fdb009642dc8718e9d0146141c0f382ed0439087e10f86eb21810bb6871804b216e4b8c32690f11d3a011c7ed80a30ca2141c128850d11be13fc873823f0482430437f90cb0dd627345768a270e724c1c58a82ed2c5a295c1e183dd27262a1c1ff90a8a60f011c02583d70da20b049838764a5c7438c02590b71d3a011c7ed80a30a0e079c11240a381aa00ac01480a3014a4b8cbe2845e843f1b840238fdb009642dc8718e9d01e608fc17599192c26087c02590b7008e3f6c74e90e33232193ca1184ff0dce439ac8cc6e1009642dc0238fdb047e03cc17590e30d7a1b9c873991788fe13fc29d56138a0e584c3279422b08307c4b13d5492c4d0b4e15782d2ab03051cac056a18cb649d639b9840a4df5a8493a84e724dd5a8627684e924d559deb3b88b88f8701a403396a081a306f406841338f8604cabacc71b0f6a5d64058591582065852c89c46b26ad64462379356a8c703cca31590f88f608ec9c8590d881207629aec24f26b9642e20492f6b2131024a605907af6e5842c82c105277d640e12792e8a60313fc98056078686581a401c091100554ee0a2953ab2031fb43d856d388da5b4ac7fc3a50ec115a629f8568aa87550c0574883826a1f1c44185a2b1fb1624b3358fbb1f6176c2ec8baeb1f72e642eb8b94b1cb0394b334823881258623f5c149068663941af87eb104563e620493b0b1ef024c07380ae85531f44410814f04660aa2c7ac6170b915b2607596c8b1e7024405758f185460f02c77c0eb081e5302c76c4b3016963ae06e85acb1d303b40e858e7809608bc3c958e5845a0d0c10a4c3d879a30f2c71c3c51701638617c98df84aa60e2c6ec0df31b75e9c06358d984861d2ac6bd6112f4f1ea4b37571f8e6e1b341e8971e81130224045836eae635cc4bd38db6b1ab28c4587821313ad5bae17496eab1a71dec6ef5863b0c632d2c68cca7074633f2c67c1bb072963366a483d11a194e9e9d383ab074a32d26f6c8d11bd962ee1dc842085af08dc07582d6b13300e411994c0b03f03ac1ac57c78bd615eabdcc77b1b195e9e63482c718195d6e6fc8de70be637fa43bc54310ed5d6600696f8aea7368c3bd8e048dfb1a5c34e86fcae7705340e756d7892a125c6c056b78c4e1b2cc0f538d89164e32b3dcc65058e301aae6c6912dad572e3bb87751509548635d86690c6d4d9ea908760a66b19e433d808c948759ec5268a43009e015499a95cb2b9a28fcb3d8a4d149217cc02996b708a61bdca4693d126ce2982b5bd33500aa17b4942567bab965e5449355cd8a461442ae5d5cb14b24cd43ba877b14c228dca7583dd124d572e01280790b523eaa9b0c6d900aa013c24c9360a88f19a437b5335a66a29343008926a6cf1dd452c533594864cd239fc6db0e7e5f1a521c5a90bae290a99ad367266a28fa9b3c6130c2e17c4029859526ce249c303860114c2292452687310a864e84bfe888910e61644a2384e723a60adc4d5544780a6013c7fe834b14094d9e02a804f00a2438487284e71fb14cd630289268a1f1b6434a84f70df5129e240848b0a1d06162528185094d4cce33597d2a1031abcc4c4fa1890259ecaf04f8d9f1a3e8440ec2410439182e2f1860a89432b1c56280328317062c250881d03022f2446e89558bc65e9a46ecbbb0bf22ea22f0c585210112462f0852309b1062e40e84a10be2062c46e95cd162e2c4c1ec93332eb6325c6db83992f3a377c35689551c0a1c9c2ed876111c6543c2f197e918665cc417485cd1e0a12446f948dd903a062c2f8877711ba0f642f197a71b5217e46cb48a3a88e032240ec5e3094235fc40e8d5f0bf235c240ed7a702ee2dfa2a7c7771a8d12869b384a107be)) (q (ReplayFast.packedGroup 6 0x8161df8204940314dcab449fd884e55824e9c6a92f49272ebdb95dc938b0cc4c494823846e208a08fc101023d26ee07699128f5f0514080858d0f5e57e24d6c9ad073e0ea458f49ad96e20e9459040bb802e11242a69341093602ec26f49a18d1a1a2c2a09489304123360c088cc93331a4434a851293233e0c8bf84b122e1262e1e798a293033da425990d88c87180c5c28b8908a61cd436585ff1716150c24b85f11302196c32188d91232226c2ca8519266e615cc4549818e76180c5c28b8908a61cd42ff8b8b0be2540c3a48b870b2a4c4443893372fb125de19f83f3187d25ae0aa81d092c3005c5be49598b1a599a13ec26d04fa003c0f94949890e59a4213963f0cee1ae499f969e9267037cc8a484581be641a3d7c7af108a03240088454925b0404b144425884a11a421d491f8aee55ec24387470e8a167c21583229233190c44ec89d09dd245600b92cd0df24a4a47ac5f9176d237e0a996c4904f0394b2747c588e211e49384791806e00d47a946ff89261b142774699845a0d0c1af87c5027115ae15882af238d158e8018ffd055a403a270c6ab04a60b1c13a43af829604d2189d6cf2bfd09c62b587090ac501f600b808d271209343a5407b802e03ec96693890e95010e35986710c6d010600b8051278500fe39385d726125cd201ec2550f224f7a00ec03501ca151a00cc6910d3a0a9a00bc017062600f400c93db1469006601e804329560104021863d0032005c4b5896105f20104021863b0cb60c4c34c866911e9006e301845c80330e9401e93db002e0c4c02080430c761acc33489ad1509005e0208043002e18f43598270802f1bfc00c803f002d006600b86e1104e0ebc1f68313003601f4a0096f1043a25841f0860f1fb626043c78976802f1dec1d7873b06260fb400b83e1104e264446f876c802f1bfc1d78cf92b722bb44138019002e006c00e8257073e0f1c03d82c9144a128458393ed27bd01ee1cf807b00fa0fb4177803d09c2262a46fc3af07da2822413c3af07da0c4c1d482c50ef61bfc4138a2505722c1c9ba93ef2919209e1d783ed0626209c52783e0904f50041d746ff8ef60ebc1f6831314aa5bc49f79400875f29ec4e986ff13320b141d746ff807a0ebc16184e1877e5dfa1d7c31314f629741cf89d3003601f410e8a2d05721dec58693d116250c4e9f9803c84e31dec4e5403f8d6e4f2a01ecb15007e2aac01e803f0ef61bfc532403d807a00fc1d7873b23f224b201ec271007a0eba14fc73b23f101fe394807e84e30c4c1d783dd07b60f0c138829f2b72246446f803f09c21bfc55244e184261cdc363891f05ea0a7c39484b7147a2904523853f2fe112de1d1950b057220b4374983e86270ebc1ed83c304e20a7c48f89a114021ca435382f70746095ca8598391056174c41395b9142a2884bef8a18807b00f402194eb2e0a1a4434d84e10c2a137a138cb15075e1cec8fc894880ff0e8c93d403f853e2c5401f8ac500fe1dec535407f807e0a7c1d7873b23f224ca01fc07b00fe2c5414f84ab0a760ebc01e801d008201f401f89cb0a3643c417589592b7211744dd89c508a63ed48d0826d240500fe58a83af21e200fc4c8877b12d61cec8fc8914807f00fc03d8b1500fa43c4175807f053e12ac29d83af002e035448f801d0086094ca46845f202609c41898a27151a482c2769202862700f40208f4d1fe609b480042718d62124c48f8b150a3612bc58387290756601c3b0403fa1e200fc1d7891f162a146c4c88729075617fc575988115f500fe2f8807b162a01f487882eb0da601fc14f84ab0a76247c020804313fa289c5408253151a465477f976311c647f4138804100f601fc58a829f095614ec8ca891f007e416c18984b7096a1d82546c3af162a010415882c7058a09b44a48a8507ba4672540c3af0c0e2452513c03f007a006c0208f5b1f123e5c18782af1f1927f603d8b150da6124c03f829f095614ec00b80d5123e00fc01e8041008640547a68ff31f9627f427884b706220c4ca7c885494131a4454049fd807a010c80a84b51e990ebe53d8b1516260a7c56583af11c6224435389d30d8e010402186ff1562146c87889990c760b1c248c65b0ddd0ebe46f8a7b123e2c54589877b151a2b742488a5d13fa266412d83af0d7658024fed4cb07622822248ca7b0d4e1ca41d187610bb61bfc558429f923e29ec94c90f113320a7ca6585d3104e2b742ed85d715621244580429f94f64a644e9829f14ba247c46d92c1280a542a14fc9fd14f62c5494c8b13144e29ec4e982c3058e0a7c4cc4a2794f64a6401e8043144e2ac429184990d72136a513c9fd076229ec94c8b15162627f435389d30d8e247c01e8043144e0a7c4cc83ab04a63bdc8f58f91095a12d445788db2995289e58a807b00fa51524feca7b162a4a645138b12853f00f4020829e93ef1b7c301877093c30c3c88e491f962a27dc53d89fd0ef6278439d91f9123d56e600d801d00fe1174b7950e38a8616fa504ca7b0bae438c580498b92b2258415c898a935b26b44b582c714112a0603d803d008201f434e86d72b7128264d68a81146a282415cc257057149be8aa840f23d140661099322a02749bc80a901909ca404aadcc2ef054554ee36c852b0bfa56e2a2ad0f105d52b5e25991fc94f71dd453d429f875e0a7a53dca7b162a) (q (ReplayFast.packedGroup 6 0x124cc0e87f1109609dcb8a84ba84f719fc486859304f60dd499a872f0c4e1dd457c8a2315d24acc0c58ad505f21c9c29f879d10ca526c99d8aa88f17149c583467f8b2609ec1ba93350bea23ea1bac375157617d455b437586ea2a4c33f85f1292d19fe482890d0e5e189c01d85950b522ad455b87270a7e529c498886523921e7451d82f914210dd6482867e84f724342c986c90e5e0dd4482827b152619fe3398775158519ce33898430ce62df42d9936e84f7241401a80390d5a1dd45619377142225d44d983d704a61d9447788eb10a21fdc956934104f65bd455d83ab147649ec4f44375a66a1e2c1ba87750e4e2aa499885db15f217f433f886926762ba233fc6ad109e5bb426043758e4e4cd448686c90e5e189c3ba949b15f2150458585d710ca21a444288e70f3a238495097d50eca0bcc33f816706ea0f0c3b098a514a51e2e48693350f1616a447f478ba66a1e2c47fc77515a91e2e99a92b3269a1e2c47dc77515d11e2e3c5877515f11e2e2a1878b0d5a50cc98693408f171cbc3138a0d11f6279439482f50f3a20343ba878b0ce22aa247dc3650ea219c457248d38a564f1a43bc54128ca4fda3c5c039006e16a4a1c875106a60d944f287292649164e486878b0b2623fc57588fa8b271dd4486878b09c6164c32d86750ce2118c51188d1264e23b4c2788a126e6226c99b85f908a61b2401d887715f2150c24b94332fb223642778aa911a62b54224916c8b271dd4486878b0b26255c511495f86a61d424abc77515d6272243bc3d3128e472452945938eea24343c585f908a61b241f6862700ba017c031806126ee010c9e492d712ce45ec4dc895f15d626fc4ab86af06920f4c4d38593225625fc8e845938786150c1a3834b2e4e21dc3948251292a26721a4c5430bf2114c397984f158a5ff4476875910e653241a4859292bf00d401c8a1d12be267c24b86af04a63ca4457888b0fe2622c3af827aa2f7245c4918aeb87ae2baa4dcc3ed00ba017c03180610c024a248bd897f8cca1f5e0eb88ab0fad1e2e39789090eea2ba49bb8a1712fe1abc4dc83d70426094c49d878b09d6124c24b96f515362b84bce8a44a3930f648e45341806a00ec24a85d9097d4cee01d80370bb615a2992c2f506313ece1b6836b233a1892585c5d714fd2c161b2926295cb1dd45544ad38ba6188255fc039006e0e8cc124aa3806a00ec01b8fb3033e41f253fc5412f5d287e2a187312ff927ce18d93fd04f52626434880f2f5e1c5c18d4943873e00e401b872907360bdcaf7490d921a2c143bd877514fe2c2c39d91f9128524369928abf121a4d0456983990ebe287c4e18aa313e64c9455f9341143e2b944c449c3806a00ecbb44989921a00d401c867126ee4e044c489c30586094c13b4a1fa64a2afc42588e7143d27ce53f83a707520e7c4f9898903fe1bda57ac6710df52b4e9a0933b15ca4e1c53f877716161b5c86a8af50bb2175c55195a515a54e1e01a8039270e262413d825313852b9657287f0a70f24349bb5381806a00ec38198430a324ea4551537785be010c33882070e06235c86e936f86da1d429a0c90d0d5e1ab44c48aa31aea19c4c218b0b05be1ddc53f533ba676236c572c8e7264a2afc50fc90d1aea2c2c50f89c307ae613c572533b921a1d84393872915a627cc6ba86710b522c2c3a8877706ca29fa992d325160a4cd63598671279d4cc639385d70a825ebc4358851006a00ec3569512a64b1dd494c8b0aa6130ac450c52df8686549296ec0e704564e8cc7b445f84460894045803108bd215e39a84530d9617cc24b854310ae13ba7dbd27f09623eda00bc01727194b5600b946aa59f005c99a52cd802e543294bc0172649061600b8184a527005c94b4d45802e35126bac0171ae935be00b8d6e8e0b005c382527b802e5eea0ffc01703fd49c600b9540a487005c99d44d7802e135a913c0172f7947ae00b9710a393005cb9451a1802e5d1a8cec01725a905ee00b817aa32b005cb8950f1802e5c0286ec0172715436600b9376a02b005caeb48d5802e23520c6c01703193ffe00b93889fe7005cb1d4fdb802e51ea7e5c01725993ed600b95b29f27005cae24f91802e52727c6c0172b393e2600b95669edb005ca0d4f69802e4e7a7adc01728193bfe00b93bc91af005c46b4b7d802e4e0224dc01709352c5600b93409627005c96e4b0d802e4b7a019c0170065023600b808c960f005c9674b018da228f256bcb0115ae482425891fe95af12d456b4b019f323e5c2578f9295f712c47b64aed8e3e1d32575c21315892b761158237237109ae137826b1f112b2e8f791ed09ce3ffa254c6d707d102a605484a8958b4c8c998984e9563088ca5b82430ea12aae38e87212b19088636d8220954b005c245936e951b1334103954e950b11dc9e248778d9621da4ddc04d137509f6118827c9503054cc85431381ca0c4a169c0e105a529ee072975894d70414ac04a658d5e437203fc2f700fd297607296fe94ab0134b6947eb845a1faa523c3a3317d29063989386947b1cc49214a358e4e625a0eec04b03b91bfe28d86fe85af102416b4a2d8d5e63fa513c3cd31c510b634d842c944b0f44c15411f828a047a068c0f301a1288639d92269433037cb08477387be1dca50ac6c3239128262f197e880b7012402d478b8e5e1e2a0eec1dd2c39) (ReplayFast.packedGroup 6 0x4d4c4824813807600dc56a8ae90bae19fc138898f10ca5c0c44297d915851c662d885b30bda14ccc2193d5048a55cc05f808c8b272a5c55489030bae150433f80430ce2164c4b7852f040e3bfa223c5a90bd61c6455489032792010c338941503fe1d442239459048e4ba238cc5eb0b521124a1c86b92b4a57642c18675121e04ac04680bf1a891c262d486658e761d322d1c77b0d5a4d044258885266217642d183a9074e1c244098719311650cc2f885f50cc9204e4f5897b0f1719c4a6947198b5217ac0ff93c90ce25054223875128b224244f6836725d11c2656a890f13ea49c44c745a38d5a4d0442888e31096221424a85d90ec21c243bb85b90be21994c4585a28ccb199456493351621199694c873b269e2b0a2d1caf10e764d3c5744455890a085607c853a80bf121429d4005800a09ec02f85492f3e0854494431b848e0dba10ad2c50bfe1524bcf8777129d017e2f585a900be15f40958a79042a1dec57c421594f2242c2f585a903fe4b3ca81821483ff14e4312405f94f21c742d4877b282a2be2003c631066d001613d890d1142240446c890d04f622844808005000e0e641d4839f00be23ec3bb891721e2603447c405f8e4e242c52589f1130a07fc54f86ad00be08563bb8afe80bf00ec01b92990e762aeca5289c30a7a51ba003c727121a00ec01b800700be238446d886925825ebc2b4853d148a1ddc10a8a1d27be26fa10ad39b10ce2a6c22a8ab680bf1c9ca2587610ef61ddc356805f11fa5e5448e891311ee405202fc90b13e2261480a8a9e800f1c9c313803b006e0dc400387350a7e15a443288690f3a2384179944b0ec21dec3bb86ad12461e2c54f40078e4e001c47088692f5e14f4570980513d9001e39387610ef61ddc3568ae1030223f4bbd8af0800b1c9c02f806300c200e401d8037074e24ec41588e10ec21dec340871906362044409889f10da09c4bd785690b461c3c44088790fda22544208665000e0014522893715c100161d3800500c2250c9b282148e331c9c1d3893b11c21d8435687770ef6532c17982f705ea1c644988a44927700e401b8988926f0e9c3938a0903022adc22a8a9b2ef61ddc5784719874e1c9c3138039007600dc39a853f0ad21c6443288690f3a238417994cb0ec21dec3bb86ad1262292c529910914b524c650e892391fa0604c08977b132d24064808a6f14f21c9c49889df126e28cc50490f114d20e6422a8922926f1c9c01d8037157e204c436856914e924c6480927b146629d43938627007600dc39a853f0ad221943ce82f9140d22864508a6f14f2176c491ca632f2a24a2450c8a112161dec3bb8af91aea2bfa450c9230eee1dec45049238eee5e544a791090ef6251a48bca5b0e76494c3bd8a52920b1ddc48848a191fa176c45048fd955e442455448fb91fa43c44ed48d995a21dec3bb88a195aa442456d464791c21d8222ac6ad13864cbc3b04007800e018c32286470d961152433d42f15e11e2e4c289f12b32292a3b5c3df0dae181c3b8467f8e4e175c53f94792895164e4819415266a35d43968a93155e28341e697fc8a5f14e4170870289831adc29792cf279d12ee24986a90a3612ea1bac0f705d50c6630294610f16188a13dc90d04f60dd42c9829f15e20c6432d829f0d4e1b0439a867f09822b6c3b58ac908a6234444d88a1266e4dcc43385f10c021bfc57f8aaf092e17a4c4e891890cf4b1430f98a115fd1dae14f83190cfe1a9c32d84c115b628ac3b5884f264e500c4e844c1853e219c564860511f6187c311886b0ba61464291885109822aba433c727007600dc468889b266e219cbec856915fe174c300861e86330a7c3138a2b0e6e2bc418c87510b522b6c46c82f505f227ecc538a5a86330a7c01c803706a60d944fd872905ea0c6446c880d15b61e742a187c115fd164e1ba8593120a253a46cc53f0e4e00ec01b879d101a219446c943d0acd2416486875325321ceca8187490e9616542d88365296e118c339893b006e241455a89b71426114c109904c920b1cd4313803b006e1c9c29f856710d6219444f879d05e61c944828a1105ea27a2482c035007600dc22988d120f23d64a4786e7099a41fa2c9c59306e923fe34d8a508b27164c4a748fb8e4e00ec01b856926762b4c2918aae91b300e401b835306ca27ec39483188ed74acc9a68aff26822aba33fc65b007600dc2ca85a915b62bc4393853f0ace21ac44f89d1280628aa2c9c675121a1b0494c84630b2624c42ff867f29ba24ec4918917127e247439a84530426150c39482f52c8119fe2f8865b0b2a16a449d893708a614fc46c45938e764a643a986750cb61a9ca75876b07860f6c34e85930b521d1c48b86e10cfe23ec4988453127523ee93183bb252a23fc47d893091ff03ecb5e94af0a7523ee47d8035007200ec3109013034218c47c348fb807200ec01b88fe8cff00ec01c80370ce619fc47d845311ff411c318907891f728444f484b7147519fe50b89ed096e2912339d2f52e79164ea7583db07861ceca6e874d06a6187c2e986731246164c48e4673806e267c4ce89a70e520bd41d193668b270bd4a664375921a189c1ba829f0b2619c44a34593aa060a7c39d87490e9616cc1b5894727921acc36b8a010df50dd601a803900762444588867126ee4cd433989971592274455786af04a6))))) (q (q (q (ReplayFast.packedGroup 6 0x2c460ad8112961717ac09684cd27f520962f5882495e31ba4821405780d2015c5784aff88f642da57ccae115ca2b84000809115f211ec7ae4af9808e5302578cae902461edc9ab886701c23d22574c151028a4292572d7a701912b860a3815520552b567e880911ec52b463ba9730956f0b2c164895a95575924b5248258b521ee609681af0356026ca5985830e4653fcb524419809a64421acc14d02464be49d84113822604f2154c6e905860aa48aa80eb24de1554096906b029a0c1c56842a988160aa40a48237025a0c1c2aa835920861ee4aae4359860e0aa40a4823727620c963e8882106c10aa62058419025a17ac1ac872305fe0c94a5988250b56053c09e90ab21620aa49d84825abc240ba1acc359025a50b419b4359846e0c1c2aa8359029e2adc09187b30f6a1ea43e793b1215644cc19f916b15b643dc55581bd15aa2092555c5eb155520960de96cd1fe10d662f58237025a0c1c827902f208603ac0a98359067e41dc56d9035104a2aae55594b92965209607581bd104a3f4256dc1b32685106609683070aaa10648aa906b244203ac0a6840315a359ac0914419825a0c1c2aa979715a210640a4823715b62adcaae83430f6a44cc3e793b095b708dc82790430686607a20cc4192f1d209615798d688330c1c11b979715a210640a7855502461ee63dc882506c11066acf812d205e05048279797058606cc20c9077055a2afa56ac0e11fe12b460968ad095a71bb47de4ad1a85a0cea561c6ed210d2afe19f8c3e957713a46344ab7829e561c0914ab587a60f546224aaf88e259fa137c26f25b92aa61948724953f0a34bb34a9b8096011c7ef4a97952e2a6c11c822b23752a6e54b91a7045e47a254bc22d047608dc8d94a93845e08ec8934a7fa26608b48aa44c5898a030a212d571084929e60a9989894eb53140194a6f80625c92535c3c530e5004e15780128f5f13b43d74a69881a103c8284a63896612c480b4a5b8a32296c7db926c94b712cc2578fae8adf1c942b7977883ef13b40fb4a538b5a13c2485c257121510f621e803294a31c7c9714a4b8e3e1d2c33a8677011929161b2841a9477150ca2b988a946703dcc624a2b85962f4248ec91d0a6e14e446b8b0705c6107a511d48d26ea06ec1f04a1d8d761a8a00bc04f002d07de06e87ae801f047c3db87a50fbe07e40fb8067001e02ba50bc46b2ca10a1e1438a1383c60832508cb89172217d45c54a0d809263ba2cec1550b39281e07a804f02c62582500c0fb0df2123429d49fb820257b22bfc45d2dee152c2bf49f58b1204049d649f1a85a090c44149ed810e60c24f5c63d2e4a00b40f2953693931784618487188a6232443893108d0f1a1c952493180522722494c929126127a68b784b51efd279617b82f9194d1cbe399872f0e6234aa4efcc9d05f232aa4edc3d107aa3462498c93117f92746079808c932f0f544cb49c9804e0c12226c44d2909270e0298243011925d617a927492d325a4b96844b12e926fe0a98822916f0b1c01e45698a7e22dc2b4499984aa4c4a135c26b133126e636386c50d8231ea4dbc52d0a4e02324d9c23b02a64d541b049a791b232624cfc08501160baa4cec99d0dda1ba488b499da1f61b9c87f4999a33609b47d3499787a6310a4c7c6e9241526260d881a692632f341eb8be6925324a4498498587a62d1a4bfc3d507a22dba4bdc733069925d60f2863c92df196c4af4969805e00c4182495781aa071a4a1c5532b2524fe1618d7a927732c417a8cf6926f33f417a8cb492632fd41e88bd692530f541e98bca92475224444491d8a7214dc58387510df2107a48bc36524b9244e11b9908921f56a4445439181020dba0c1c30303060e42324c6cd0c912426484821c92171b1c457490984826362483c5fd23d524164cc870092070f4403f4901a9ae343247ec3bb256d23ee47d8d9d0bb2360a47dc5d70bb6361a47cc6c90d86539a47bc32b0419201615683f7100923a613695fe91b3618c1e983d7186922860728a6a91070ccc17e821c90df0404b05486d899a112a433c03501ce4d5a40ac14b11051a163428683304513a64c58c3f07a6312a1bec25530ba20b41be413382660b2c1638c5c8267362c1628c72802708ac00987ad018e00340078132819713a4065481381ba5edcc75471987aa548a321c2450665178639e86690e95168e36498b88b27175c24b803f2eca1a04b77409d813a030a1d9c3b32e0e096c17d94ff0d76082c0c982a6888f0304bc0948a84f70d0c5354005921a189c13d80050b26168c531844714de1c9c2eb854116162194434888511ce238453a87352fb21e7453482f325325c0c54589690d9217d49f1867f145a1d940b3839914660f0c1c844478b26168c48685a914c617b42238775151623a496986428b47164c48685d9092a4cc42d18a6f109e212c2d488850bc2277c3948a0705ea53242a18a748bc317ac01b94b3025a14f453a8583211216e44b385e08b471ab49a045938ef6168c2c983a9074e1c640218671102625bca6989e4902717b4299984327aa55cc122828d2f551c664878aa9131e40544fa45938b46111c2c985ed0e32204ca24803515aa1c9c2eb867f14fe263c4379015018220544fa8fa9157e0edc529481380ee01d4483890f0cfe19c447c875129a60dba38cc595102614cc02186710e32) (ReplayFast.packedGroup 6 0xa440d549e1a072278489a4fc7a3023fa427691749f8b054cb2c4fb9809a012c0238ffa9f3b00a47ce4f57806e00ec01a8f5696172c2c7dc4fbfa50211a493b4fbd828e054c8664123809a048a0a2c145204e052481d4b0b81d62c2a7dccb0b01de039c7bf4fb780565dc2099c13317fd3ebe7d4851b1a02365465c84b71a793ea662e8cff1a7632dc25b8d888f8b11ac3e24f4b9e9608cc11d91a486970d2c91190d1068647121a5c34b218e0cfc85a434b86820d2c8dc460fac06183cafd4fa7aece2a7ca544f9d805a06427cdd0e7246e445413d91d49f2b051c0a990c69f0f02545724f7381da01240a396932d053dc60248f712aba3dcc4df907f08d241ea7c2d05720a2412c11696929e9b44d484e91252c0e40e2201c0491e990ffe1ff921b0806478a1fed13f229a0ff48ae4f8181da07443e887d30f2e26ec3e24f5d807603b47ae4f5180923d427bed1052492433c4ac924e92ef03ac4bb438d87620e340d5442f885e25da7b9d03320d225648314f719ee240c482f905920b603b44ac4f71aaba04043d996150f7a03b445c92030b1a482a548c14d152110be077842e9ecf02f40464f65acda00c40f0969e9ec7024497b98db0f9e0b1caf34c7b98f611c423c92009ebb11c4a6043ff87fe10248f74f59926206427a9c17d00653d46026804b21653d3602580471fa93d2e8cc8235247532ae0248caa9e93014c11f808c9e8f011c7ec48fd91fa1c7ca6b4d2bacbe54c47b94cab808e3f4a007c5eb001d2a6e05081b703212a4e8b98a9b14fe1e4a0a2c14f029a051484f4a7f952629fa64ec471087530fe61f905a93a3013c4e84c9980a6023263dd20d08ea47f2621cf7f0dce3e124c2c98518910d761a1835c987f478c85e92df235d2f9e37390c297a70914125833a97974004373900496233e743738f9693f73d9c7cd8f950b1a27ea585cb0b01ca03b47cb4b0b9eea03a489f47b98f723f8406e8f7495ff2bfc58580e901c63d22585cf7f01ba3fa257fc0e501da037c7a64af9a3c60fcc8fa45dd8b6e1772578c52330b12b567f486e71fe12aae37082e89523054c0a390289447013c078808c92ef54cca979000801f16a4007496da27e1b9c8a24901a0c21b9c82d400f801e04b4aba8748904b121441247b981ca037c7a54743a096414482a9039155625da2c0d14520c2401449990fe801f003c1df85810e8e537a2c0c12d2966160c3918631067115363ba877b1521003e2c0812d15aa0da43a394b30a9a160c244959b0e86093c32d800f0c3e18942f885190f7220941da81a902ce25b448092d3144626e4353877b0dde2cdc45f88bd264e4ab457488a716bd2ba637b8d3d11a23502480c167073214f43ba877b152231a44808db11a92467412b83d12dae4df256ac5a9025a2adeaba874c8b0304b41dd8365256e0cec39186310b012aae82582b71f8d1e9639787648ca759ec16582c917a5003e2f587a50e4604b455b8653001e1d1c555836525a62b463bd8b37058e2c8255bc3bf29fd2aae00786530e8e17ac1b286e10c4a1ee41df8ad092db26dc302801f0321209607c8aaa8f4b003c32987473119194e2d486528d3f1a4c34f84dc8f332adc4d782c712d91e4620291468ca704b4a2c874c8aff0534574447da12e63dc7b5442f81c23fa2168c2d106b32ffc28d8c0085a31b841638133059f146c62f42cd80aa11f404642a9804e04f2007c00f025a155437492d9060e0d6456141f984da02d2091c0471fad003e2d4800e80af03840738f48801f003c2f582a9104a0c7c195812d060e1554a2c94b30a9a18dc34886972dfa0b340d482d1059e00dc1ac812300ce015a091cae902461edc3ef87a5047207e485b847b1f0258f488f41f99eca426c13681f8859f0b3c3c89037204e40fc7a99043046a09b40fc804908f6052c073952c85a3013c05084ff162a194ca5b81ec859f2b8407584e3179613ec167823905a201242178fcd1e8e3f3c23d80350b0e1e62217c23915c203ac57c81d105925ffc3e642d195c240ac7a88fc503a211ec01a804726b10b3e0758f6320923f4456a826d2a86597a166c2a9001e14b42f594b30a9a5bf4412832b025a160c291945909c60efc18385550332030cab19585011e0b3c1ac8ae902461ecc3db87a90fbe0b4411c842f01c20b340fc8fdc885f138c0648feb1fa654747ee42d1a1ee3fc40709530859f2bc4167881d2c710b3e07586e9206a40bc84598fd2105003e154882506560efc1dd812d060e155437085eb059e15fc007848b0c2e10bc29d80db01f20b441ac86e90f4b448c8558f85046209b4a8b90b6801f15fc16785eb05522094195812d060e155437085832dee017c06d80f917961e9457481230f6e2bfc89190ab1f0a09b40074aff95d200dc11c841922ee2bfc850457f8bd60aa42d4857e8f4b0534bd881228aff056ca59854d02790b3e2d482ce86b3103c1ac42d185a22bc2217d6f708ba10bc2c042d18dd240bc7b19083209242442c6826d081e3012167c2a90a6217ac0968b0b03522c44255882506560efc1dd83070aaa15fc5e582cf01d60b4407382cd1f023d947be858918090b3e37482cf224642ac8be918704622f9a167c14d06b2048c16582cf0f6e1e94a838fbf1f723dc45f3c46d216d2f2e3749043205e422c7b19083209203ac5708049006a11b42c482310f31)) (q (ReplayFast.packedGroup 6 0xfc6b87855286970d2c1f88d08864f1bb489a91251fc244e41fa8abe821f104c0d740b9821e17fc30386170c2602e430787670b521d4c370909120a60934339832701ee24027cacfbd0dce3e527c0cf811dd23f4c7df50918b521d4c82987470ce6498c19380bf210a19dc77f50858ef624aa193d2f509b206b41938725085710ac2a950538b521d4c5654fe98b525a3c19186730aa60d9c0128efe95971ae431b92f513c355ec3a5460f8c0e02e4b8c8603021e4dd414c860e92030304175460f8c26185c30384ab0dc25c14ab9860f033e0304a8c858105d228cc20d4581883a2b444d691ef23da44dc85d8acb08d65ed20f5cad11dd2053448040b98c2606ac1cc89e12a364fd408780bf0776030405c85a90e76180c30380d3015a185c2ff87531fd21da4209858103d6250ebab8f88916f051437689431eba414c77445818b023fac35385d716562dec5a088b716d13fa62d985b10b521cec3a986e12e0a1a44ba68fe9083e0bac126905b848a18da7f4c74706d62c1cb2680250aa6167e7f4859e9f131ae4bcd89ea93c316cc39d86070ea627843d096212b15278608793f50dc2030417486130be217fc30186070c2e4fd408780d3085e06ac1cc80bf018216cc2d88ad113c21d1c4e18f8923c64114206905a9f1316a4371877b17972e1c5c58a35170927862178bcb133a25b44808103012a577c0a6830703a23e243e6837127e1250e4f0905084c72c6c1d28b4a83d7098c018802d03d6250a828d09d226a449496f90388cfb1c9c33e504b892e4a92822d0fb235e44fc8f1827b21790c4637690f286170c44828830b2089015e07580569fef4214376905c9f133e240d54fa7817e06b27c4c1a901820f024bbc69130bd10be4bb842e8ba33fdc27391ac821f16a4087873b209617fc30386170c2616c42d981ab035a294456185d100ee41a2528c73b0e8e108483480f7003e3e247d345d18dc22b0c07b82eb1dfe0a342e88a5121170d941995087845a4702825c6e10bfe180c0878613035a17c42d486070c2e06acb8c80ad01a6412c841c5b30b6241fe39d906ca0972b0c3a398fb209225dc8259209222643941fe86e52cce2e1c5c58b830a7e4c3a825c6ed217e43f48f99003028e101c04a8ae50a362e0a802c6e70dda4804903904b200941ee207905aa0f3107420d80f71ffd41c62038401226941b607b931d00ee01f2835c07d00ee0bba834c0f700f92f9e3768be6a0c71034a604b118f9e0192569cb110dd22b4a82fc6e921d1412682f917e958763ec7f54581933a25b42c086e9120224cc5e5458192da25dc4ce8581081e3f445614fbb92021ba4561410fa0921b840d1810f1f760eec1df82e8973341843bd8b98a0c31dec5c14fbba0921d4c39d81610b5241825cccb8726d22e2a087c617021d1fae8a090a71fda44bc8a882af0fd5043e82486072e3217c43a985a90bfe180c5cc819f02c2043c097833131f63eea827c40f11f53eee7dd920922fe439488991a304da5bea087c111021e63ecac98fea973316c43a9873b033e413c56b83990d4e2e620eed09d21e63dd488e9125020a024c0ee5061a5ea04ba5ccd055172628d45cc504f82c25e1ca47802f0e4a0c9c0974ad78dda2b5a7f5d04f1fd5417e3769140a0b725b489f87470816453282bd2010e8e477a824c5b30b62184c39d90491f9a06a407b9767003e01f2826caff1f063fb48bc917125ca412e25880a2a093184c30b86030bfe181c2d490490f421d4cc7d904b2b2a3faa825c7532b2a413a824c1a901a6412cc7d8feb241245fc84291130e8e25dcaef9235209a4122825d05520ae1bb4a97904b20ba42fc8a090fd0e8e577cb1291e506860c3c82cd1b1285a465a82bc5db0bae2e6282acba10a362e52829c46b23f5413e376904a863f1c943a5831f20e1408680086e920412abe1168aae92d325a42b7504da85a0c3c8d1504b8dce484a7f5d2090dd24a2a2b1c66f01190ffe1ff85631fd647da7aac3fb081a47724b6d2d912d927ee4fd8f5498133024bef8c049e9b15747a642878d7218dcbd982872ead4126872923523a6407c009c1490025411e82e9047217d3fee2439787291e18dc3929035294a51f257ccba117465f2c5ba449f893e5aaa3a1c3110e850fc61f88ffb15f1403680684e72495402602490e094f729ecb2d4a75abb6060c53a4feb856e46c27d7c8d5066932be08592ee99530e7c6574c37996e32a461b8cbb2baa32fa167cfa91f5e0b3a188cfeb06220c348c847afa012493c92490cf0f5e41b2823d1e525be46c2818cb0b206244b487a913f25ba3dfa009c34300252afe15b8abe824701240914fd39f023f4c7745043890e5d0a81bc4870856167a81ac4a51f6d40ce0ae811284433f4c94541e183c20882818c005298140be14993ea9f2f09344e846998b1a1a622b5c24513a10ffe2b5856287fb0ffc1fe429598f6482c82d90011f2e480c0fb90bc85070a0c14a86a2a0570f740e45029873e620280bc69529792a463489818828b2a440a242998902118a142c28505313fee20483f72445289e5138b5d07922dba7f8d64d2c9206427f5d19323b60c3c8294fe9ac961c9214dc29b2d2d34266848d071a0a215c6804fdfa0b60c348f14fdd87462c7a7ebc0371fab0534a604fd388ea11bc935426784ce0aac2d64fd1ae764be4aa94fcd8352) (q (ReplayFast.packedGroup 6 0x29a482b9673217111f682e9205242242fc2c688b8870f450489d8f4d20710e0e04d94410d221cec194c3290e95035e0c083e0816b026ca7586e10352069c06b8413016a0ba41db85d30786083e3bd86a70b01036628d906081af06a430c809b291a00142d985b1034e0e642e985a928821a4498a829929d60f0c39d875316160e0c1f683db07ba10441de958f0e9625a406c81451386035c7a883872026083c7e3904515ba3ba42349111245e437c13d91cc841f404c188851b1eba1bb459c8b61041e17421c3caf916c50e0e04d94410d221cec19481a90c322c2c04d85b30b62174c0d394410d3a1a4498a94eb0e761d4c3a5847d29720e0c24f874301b2270c56883868e872c2ca20869d0d2253ac1e183b7054609240f083870dca41ec2c0cb71169a01fc59b449f828a2c2c04d948d000a16cc2d894410d224c5414c849f01b2270c7a8831103a21f4c8428eff044e092445b969313761034914449f8d3a1a4413282a30492078400843838ade18c41c198f088fb1cec3a581a90c322c2c04d948d000a16cc0d394410d3a1a4498a829929d60f0c3a98a212b1e0f0413282a30c6209240f08011070e41ec56e8f51028a2c2c7d4903125ca07443e7871b0f6a11f47b884371f6257f48864387a27e478c2069044869713b480043298e8e505a05ac5b30e760a7c19480f3032100467a88145062207443e687cf10821ef438d834b2be602bcb0680b50022442c84a910f0a36285a1a5c6ed13f50c4618886ed224a44d47ba8aaf22750ca639d875303d7563c0e340d981fa03640149724832316cc2d8906a817349243d784692489026e05c809b032607ac05c809b032e04340b085a9025e1cec2ff86070c2e136424f92eb294a06420f5c0b90136064c05c81eb0c06160405c809b021a05842d4812f0e761d4c37085ff0c2e0ca41b296eb1fd10ca604d80b90b521d4c39d834b0376185c57f85ff0b021da40868161025e06540cb96450e960ca4199872305f60e1c0c88fb70c5a023cb2b81230e8663ec91a91a324fe45fc939924d080211a453c47438bfe06ec1e181670e8521be25984af1ef5028e7f28f790146456a3a1d8fb209a1d0c1f680650f9a1ea43528a5b2c66298c7a746a58d4a2c8a3a1d8fb135a491c83046a5b1f64154c048b72865306ec08683290e4a10c4307862f2825160605c834b013616a43a9873b037617fc3b4810d02c204bc1d980d28697026c05c810d02c216a409781950ea61cec0cb96450b2a1b849ba876d05321a7497986a50bfe181c30b85b1148a3e747db860f05d22424225832306962b5c2c046a58e761db4201c69d0d22082c15343878e4a0e2405343278aee578a185d05f217907ae303860328a5034e35d80a6813702e43a9873b0bfe181c1c3809b2ede02e41c386e106160c9c0cc975d1466034c1ed841c81a7180c18587470b6616c41c38327017217fc303873b0ea6185c2d48119017e2c4cbc680050dc20664bae8a3312da034c2179645080617c43a1876907120e2c39297570862154c35180250d4a0234113836707fa24040f547438e765c14348869d25e6505a1fecb4d16420eac5e5432786161d1c30383870172026c2d985b10b52184c30b85ff0e76066419383db20f210740128a9f2f0e18ea193c6e120da2b0a185c3870172066418583db08350c2e05c85ff070e0c2c0cc873b0b521d4c54d975d295a1d0c43780b90c0e185c0cc86e10e7616cc2d8906d07fa451c30180d3017e270c19347438c2e180c303838701a61b8439d85b3153616c483680b92c8a0c2c2ff86130b521d4c05f89c303325d74a56874310df1da41c589428e8752b42d4859526ea5c141a58b372e9a0ffc31886ed0e8632ec2eb8cbe86171b8454d85ff0c060e1c2d485b30b6202e430386170c26066452890832c8a1cec2f887530b2a19a433b811904462afc3b483890716564c29e84310d462004352862f10de451cc7d8ad10616411a437c0d3085e051405686e1166e2e640ec87cf0f6a23ec8058ff710de0b44329930f026521be8f2886f217d2e6647d9048957f0d2c0698abf228e0c9e2038326957f2cdc47d83fe95371cec3a547678ece03b406f901e8ecf048c7c043878c26185c30385ff0e7602e43a983870ece127cbb747678c0e02e42ff83871f6e184c0d787670e8e16a4bc38a9b08220f8254dd4512e090e1e3b38613035e185c30380b90c06514c57f87470b52184c2ff873b0ea61b841c2838726ea5c1414c95730e4a4bac1db83b105d225b45698feb11f624041fd840f200a47d23b3c5a90c26185c30385ff0e7602e43a987670d221da4ab98a9b1f6e06bcbc38abf24ba0ef44f54abf8c2602e42ff8607153616a430b87672ae63edcbc3860328a61b6c3b485b30b621cecb2285950dc22afc17480fd0e96270c1a58ad720c12afe2d486130c0e02e42ff8a9b035e1cec3a983bf0e9604647ac860f2b252a6e30981af07620e6430b86070ece184cab985a90bfe17c45cc4901881e31ea3b3c613035e5c1405c83850e761d2c2d486070bfe1d4c08c860f2b261d9c2d4860701725c141c2873b0ea604643a5860f2b261b8448082e90c0e02e42ff861703225c1454d801f0b6603f452549018ea61cec3a580b90c0e16a4b828385023217fc7db86170c26064424f9787295218bc053476787763d62307c5c52e55) (ReplayFast.packedGroup 6 0x49da05cc5eb035102ce07a853a8147026c31040118136510400880a305465afc05940a38022028c30c81ae81471d4c39d809b28821a442d480a3017207947ab874706ca1b840f082e929d6076ca469315053252dc7a88367060e2c2c4b68ad31f760534aef899d059e03f477f8f810f3201bc802829483cb1d1c243948f064218da0f0c09b2882028c00884028173026ca2080a300221ceca7581db060e16a434d869d262a52344dc829907861b8419a833b0e9652b4179872303ca0bfca1682490cb6123c1058631054610cc16583dd08420b0c4f693e71f2e0bac57f862100e6174c019808f0156059cb7081450d4e083c05c81e10dde074445e88bb0f9e4ab4426871b062209a4346849509260e046ad4269897a02bc13483812d5e1bda188cb2316e626645b0420f8d4a41541078b250ca22dd2165c09b28821a6ca4693150532028c00883350e461cec3a5833b0dc218c421982a3041650b4a5694eb03b60c1c1f082e9034e06bc0b986191f5e1e6461f849f14ce146c536401181460eec39d809b2882028c0ed80110b520a8c3a982cb0e8e0d9c1959037063d0b2e39d809b29d6510405181db00224c541df85ed0352059cab985350a3216cc1da82a3073252344dc83c30e96196c194833705e6292c52186a70f320decc4486ee8023028c04d94410d2200443a39382802316a405183bf0dc2026c1dd83b507320c1ca46931529d60f0c39d85950e96123c165801102ce06740bb86210a3214ec04182230ef61a9c37082e9137223ec18690470ca65b5cc59803f06fa300a008c09b291a00140d4861900210b2e1dd83b5070d0046370809b05d22c2c39d80a30e960c1c2d4948d262a0a640089827028a30fc56e877b03c207443e8882106c24404aef906483c34534851912d25be40f2008c1450dc20ba41838011066e0bf4112831109b60784165840d23ce478485c895921f107860e887d110421f344208f510dc20ba416884c92f0e108c0f091e723c202d485c44db8ef60d62188c6e105d21bb48284011828a1b841748631285a3d4418881d10f9e1f4c3da801109920b2c7c2840d023e42e2264c1d10f9e1ed43e986e105d20b447c292fb023e424a008c6e105d200420f0c361046608b48c7918d215a02d62728a168147026ca7580a3016a132420981e08993028c370809b288202d4174869b0e7654e407d8190816b028c05a81e18bda06ba05ac1e1013652340519441054653ac20883dd07b61a441e1873b016a16cc19486370cee467423eca43124a246c4a284b712410ca6318874a859f06dca2941e1813651040f080a305465afc05a41e18136510405181e105471a6c34889770c32136a0f0c09b28821a7434880a3016a1324a7581a9070a0f04151873b03c1015e02b87b883c318c4a0b41db8ea6043e0ae958e816b026c0519441016717b4ab940a38ea61cec2d4810f013653ac05983db0246510434880b503b6028c2d885b30bc63e740f09724841f146c35241f781721b9c80641e185ba0b647f84123890e523c9f097868167026ca75810f0146174c1e1820f0dc2026ca7594410d221a7405a81db0146632ca8a945b07120ba4087948d262a0a642d4819d054e09140f087530e760ca42f1800504ca518c30c8aff02ce16540598123080e2e345c48b851716036442b41238172415406c86e317262e9424a803e8167051409192e5016607dc32d95930a7a0b3c2008b4d171a2cdc5af875b12e90b3e57f847d0171028e370809b262a043c30c94eb016a076ca3198cb02ce16a4a20869d0d22523414c83c30e7616541ee83df2a2a0ba457f945b028a06742f182a70652028c0e887cd10820b3c05c84070eb630dc1d1830d8dee34f46a088571a850b3e167840d080e486490b90c52c8e487a051caff25ca0c340fb8401014602e20fbd15322963f8c84f903b03ee3dda23ed2e515fe028e8ac80a2861b0b3c05c8fc7229a40f41868cb8865318c419440b395fe310c9728a7f15261e1438d87a915aa597c059851b1f8d043e04d94eb03b64c54370810f060b55ac9f3862083b7026ca7580b5262a0c141ed83dd28a6076c30c80fd0b6216cc0ce85e308420dac7f841db813653ac05a98cb291a4c5414c830507ba514c1ed83ed02ce16a481a9787035e10441de8145035e0e64a208691262a52344dc94eb07861b842d886210a3214ec04180db04460ff432d97250c7a076c0f785810fd607643e687bd08fa14341638b351672194459e450d96462c9c58d850d163d160635385810ba20b1c27087f90ddd174659c85db1679160659185db164d0ff6a289440870745e42768fec860b0c141c1809b29d602d4c6585a928821a74348948d262a0a640ce82a50b021a9c3a38ad10bc6127c1fe8b89170a17cc5c54581a8821a74348875329d64c540ce82a50e8e123c1e1873b291a0f7c0db89690b66186458580fd13861604460914705a202e22c0c49f059e47bc7ef8c3e893f41c48a34305860a02d404d94eb035e0e141c3c73b30d90c160d7809b28821a44a7580b5070a0f0434e82a3291a0e0c124820131964c5414c81e10b5218c41cc873b0ea604643a3865b02ce0f0c0bb83050e4a154c0128eff01b60e1c372877b1f5223ec24f87270ec230dc471850d113e2ba224fcd031a7e31844818cba870f05141c381d10f9a1ef423e88fb081a)))) (q (q (ReplayFast.packedGroup 6 0x28c370801101ae04cc0c883db082a4a54a2087530e7615d42f6869103461a6c34e81970156174c14c82c3023a165497a86730e96196c12685e302f60bac0399745041e18f421981ef0a7a1a9c4dc820303c21bbc09180d9117a22ec12982690f121fcc13b84ad115e5abc3838a2d0ded078682a81e104d2146c5b18ba716ea2cec17c872724e909a65b08b3917362dcc1d282b8841f1a9c32d85d3086a080e4dc820f0dde22fc45e8869264e2134138820313a62e82107d05504e221ac44f82030a362d8c5d394031675080e5b08b3928062e6a0f0cb230a362c920bdc17b054d0646a2081a30d3a1a4417482a705d21cec3a9857502f7082c33941338146026ca20869d29d61cec370813308261054310874b03c25af44bb8631115104ce370809b0146510434d86910e760c1426e85350321028e008813303421d4c0088133033e0584051842103ba5a3c2d4812e81471d4c008873b01365104099819f01ae1a6ca468595032609a405185cd0a323fa414a82a28267035c39d80110ea604cc2ba81a302f60774339417b8022026c2ba819728821d4c39d869d0ce65174c3641338022035c04d94410e7652340b087530b2a04cc08681950b5204bc0ee80a302f614644bb891f052a0a8c0c0986c83bb0d94210417b802204cc08681610136523406b85a9025e5104348873b032a165437080a30a32122c29d808300e607743a38295041e18f4101817b0545083ebc39779294a40d20eed4410d3a1a443a9873b032a0a947fd86348267004406b809b0e761d4c2d481ad0ce60ed41dd986c81af026ca20869d0d2253ac00881610dc20f74657813305d255ac06b819703460684153856b038d035ea7583dd05d2510434e81dd01ae0bc4454830483bb53ac1ee81dd049a612c17741dda9d60f7417494410d3a1a4439d81dd021a065419389e1054d0776a2094eb07ba32bc1079573060904ce008809b195e53ac1ef83dd28820f0c39d948d05321d4c2ca82cb0aea065c0d181a11522071c06285ed0c320c44585865b0e8e0a5433980050bc60c1c4f8813303ba194c168830d04d63df47cd83a5180217cc602426b9ea24b9487a8f7f229a428c8ae912d029209ba0eec295161641141ac82bf213a3dd489d913d22861634258885c8267026ca2080110e761d4c16581a30dc215d42f683110e8e19cc4f883070bc60a5432d8619032e32bc0e380c503422a44a7583df07ba0f0ca4684350ade5e1c31882f308460774329813305a25aec135884f1812300a0eec295161641140ee8359057f01943e88821063e0e9437b8cf1057e312a18fd1db283a0d6a188c011013651043a9873b0d221d2cb4783108597004404d8caf059657ec0c981c68597026c0088caf29d60f74a4681610b2a028c28c831f0e8e0ca40ca8295067605dc165867723390cee3a9809b2882004439d86e102c21a4434d8caf01460c7c19481950e8e0a54548816725ea122c28c94eb07be0f741e1948d053204742ca853b010601cc2d48223025e05cc0bb974511f60c3419d865302665b5c1a584330a7a16fc444888f10d24db49bf8c030e4e15921a5c4352ef21c9417996bb109e212c43492c104e24ce4630433ba17e4504902921123ca46c40a386988653071c33b8016863f026ca20875300221cec3708caf0146083c08686910e960c4648f863485ff051c7b1420f89161cec3a981c701ea14ec2d48aca83ef3f34bb34011802205743a9873b2b1d079607b824d05d60a3431e401183ee17b400840d78522104c17440118136510434894eb0786079406b948d0dc200440fb80f7033616cc2d485b12106546c2098415041e030c175802917a6553cb92420f851a3da419d847c83ef026c37080a301ae4c5400881e10e7653ac0fb841501825af43a541f78022035c37080a3091616cc83f4123841e2cea06ccb29165a2c9442b8b2a81af1b8406c809b262a004407c848b0a761464a4694eb078607942ca80d707b6048c0cc842106ca11f45834123813653ac2ca81e5262a0044a4680d90a32122c07c86e10a76186426685b301ae0f6ca20869b078606ac1dd847d1f19035e98a948d03ee4c54a46812301ae53aa0fbc49d02471dec15140d98136004406c819b0c41036604d9315002257ec217948d29d60f0c0f280d907b618840d284210e8e25b47dd899d2bbe048c59d8ba716ea12dc5b1412381b20fb404d931500221cecafd842f291a0794a75829907b618840d284210e8e3eec4b6899d1fa21554aef83c306ca11f41b587530bda3bfc09180bd03ee0aae1d58fdc81b3026c98a80112bf6523414c81e5015a188417f85d30bda03647e382ab081e480c1a5920a85572cdc5c68b891706189c22986a70926480c80d84bd055646fa17fc77b17090b3e1c1918885472e145c58b8d10ae2e220f2c1e50136004437094eb07ba5f4404d8011262a57ec0e394eb07ba1cec0f287530546122c26784cd01f216a42d982cf0e8e270c06092e103320a547c483070676092477f8a710f3229f42eb9046859f0794008809b054613341fe42cb94da29f4541885714ed0a8e008809b262a57ec0e3819b0145079600881e519f257ea0f2c2a301360044134809b0dc24c542d881e48547026c008819b038d0a563c8849e84d303e4310420f96822d0c42b8b3e83cb14ec31041e189164f9a0edd2010dda) (ReplayFast.packedGroup 6 0xc1602483049f0308f47f6912f214e45440099140937742a48a191532262004c7f7457f8afe26ec0a590268dd71bac290485d84da07ca336c15510b9158e2b197488c6b19a431a45638cda158a37fc155278113a6a1a86fe87930f24274439181060e426f6c65b1bda38524c9c7351325248e49193b49eff10d4af14465853211927afcd0d18d240646da4af5861e3d7a3e2c7c5184919d63598af4888b19d42224abb9af22aec6994f7d992238541098d329ef7150c2a08d9a9ee33dc462e4f79858e31827bbcf770bee17d46f44f779bd617e47044f759eea17dc2fa8d909eeb614c6c943fb87f6450a7b8cd8d07ae33fa7abc6270d9a621240bcc911a660f2c6d8435184260f5c364862705ea1cc47ab88c92c82205c2c683509ec71cd439c8d369ec30f346324c458c4e0bd4109835507965b9a1e6c3cf079a3112232d37b08c91a1e22986869ebb0f5c387c253092e3d743878713254e61427aec49727425ff4445870d1e513d661e586cd29a13d5e36883d705ea5324a774bcb8eee2f2a7a6c2532875358e3578f2889bb14cc35a84dc89230b0c2484d09ad7a1d42388c2530e2249d267ac8692f3131466b18d5918a233d457c98aa98f7125c24a8d4a9887323c6d78e091c261e3c6984ae595ca37da61fc73d0cd260b25a9c70716a530f639885f5289930dea8a8fca8cdf1f3446f41cd839a044c0e5421b8e7a19bc10d9636981317d49b44c058e4e2992600c4db0e990ee61dc8f6903b92f9e2f086f695af056cac7498b87aa2b5a274c98b187a13a25eeceff0e910f261e484e897a7350c1e68cf697971dd46d44b9987920f4c68342b7856e53da5a9c7130e1a1c54c3785be96971ddc6a14b258eee341a591c7771a752c6e3bb8d8296171ddc6c24af984266322574c78f19012b966928da119061e3c7004ae18ba6187a56ec53f05ea1cacb934ad787a6311a56ac77b1b552b463bd8d489597082ca904ac38eea549a55fc60129312aee9ef8c9081771af405d4aaf8e72084c1e5936b26451516314854511952a7e36e9748953729fc9e486710062112c0448750952f4afc2d14a93892e4c6cc454a858e522ab253fc6710086263c3a8454b8a9652c253cc8ed11d66004a4442fd88a60bf24b7c96f2ea929c6512840b057129be29f95648e9f1cf43a74a6987b2495a531c73905f2232a24ec3d5093a4aaa52dd8b32875294638c92af08790e161c283e2916b22d40e34a278816504250bc6a103d927ee12f830103d9266639189988027038400949eb8d2a1a6c37d49e9866a278638f874a93b71c743a5450f8a1e5f3a4e5d6f12af1207640e984693770cec2bf903e84ef09dc59a8a6b166526667c88396932304ac096836e8c1f4544820830f2241046e08d860e8137026c166498f848e083247bc8f7073e0e9c5a5498596420eac5a6496994de27aa4a1c485291d0aae242974284c70aac131493b944e24de2748b90891312244e1491988da11ec92c4901953e0a3401496e8850703dc141809c91ef2d341d18b7091eb06ac6578698917704a433c8b7c895b12b449d48b7a73a54c2457d15724822a1491f4887960e1082437c47b08de4a0a42ec14b10b921b611d956c90bb055c84f41cf828e073a426c71d0af510f61ea933884bb1af480b934709be097412c843c90971fe45e4480b8a9215f2401d563038910b639e842c8ff32db41e98b7e8fe72fec1d58cb28fd7037c57247c5858e32123dcc98516691ebe16f81dc83f707ec1994799817a03f23c8c3a3074a2f723b9d0a722f216248c2475b98060e9469f44db86d2136a1b3c67b06ce1d423a1c0df1f0d1bb607c809c8dcb07bc02146e3892e221cc2842d785ae03ac40546a598ea276c6ab469987b20722346c6d72e4119de237847524d9194e12a8a468c7b18f48a080e71f0518f607580e51f3118367a5823d152d08863e282208b3f14a48b44593809e0154288458185b60b84046457587a6342a2b7d40f23ce10348a1456b8eee36722b2c2f70b2514d617a867c8a1b19c4a0b44e1878a34ca1e3c3c706f1136e1b3808c899319a4af144bd8eee368225bcb7716a62e5459e86ad00fd12b617c82f71945127e1588802893b4abc38c447d8d5e501a22fcd7707a634c2217c46b2ced108e27498cd15750e1e04a83868807210422c41358f9a1f3c3de871b2a9a04d2185cbe706150ff608295ec87130b1c5fe438781da272a1c1c3d1096d0b2e0a682ca870303a4c764123a96e048a1bec56d206d0dee11f82ee83f3039c0fc435b93ca24da065c0e301950d662fb88f485a708ac169434b8452551a19dc14d15c10ca6242886c864f08a4b6e431f848e23da188c67701350c363068772860b052cc43407b891601ea17ec6cb12310b46394936685970394b4842bf879662b2153c6a121b10a8e3de88b884ef0f2c1e38b5c84df4f842cf426b809a4022134c64d08bd089620482371f89083e90a898f2519081e23c86608407037c075900283cb3d84b4d8fce832306444c841e19f3e12cc25a922a832321bc4f4417babc2071a099c153028e4322091d42d044a0bf419940d987120faa06bc2892ac5026e10395828023026c98a8010816707bc27040ab8bae36f2051c48b0165004600880ab0342026ca7586e1014602ac841841528821a4407b873b0e96079431084cd00bd02ae04d948d29d6)) (q (ReplayFast.packedGroup 6 0x2a446f792990ef62ce65c6903b170a2e2499193bb2fb12a463bd8b868867314437b401982ca17ac2f685d32532537400c94c316da52ec2198b9d1f221ab44b4872717522eec5bf8b590be60e8ca6c49699906337c03f8d688867174c1ed951b26ea059c2df8bb316b22f1444487272a3d0066353816529ba17b42e9801908662dcc5b08b4f12062ce225bcd4d199234444818c6c8867537494c873b0bd617b42e983b107b6546cae99375296a107420d81670d3a17c430a901f05e612dc5ca950511121e3447284332fbe2e6a219cc112996332a00cc16529ba4a6439d87530bc617ac2f685d30032188ca2094eb0a321a441ed8fe9086625a442888e329b60e641318a91256a08524b4c6912f825aec056843512d22cf61de8a908033537494c85eb0bda174c2f88615003210cc9b4839929ba1cec13184b78d761d3495a836d160e3da405e879929420a92219cb7716ca12dc1e88b3c80331254a6e873b0ba60ec41ed951b2ba6576c9ba841d0836059c0cd817902fa1a7434d8749203e16f4019957705e61c8c44588890f1a10cc42888e5086a18c44e980191832150468e8cd52996306a68ec7272fbe532468e4c1999a6532c60c4c3f90e651d23fcc1791ea505960b285e317821dd40b287f892df0bd44b789748ff3178c5e141658bd617b42e98165187e3f1c7e68fff0a821c9c809877516da1fe439982f914564b242f883a30c4630c45ac4c3f8bda2e7c0b285eb0ba630fc7e34cc7959636d261fc6ad17022ed45b78c3f0be2188c6188b5b12062d1a61fc7270a820be4414936911120e8ca648b5b29ca2f1a618c3bb06ca23f40ee875102523f2a0b2c1651f8d1aa6393878d11ca22242a0877b198a3434a65951f181a18be6da84b98d7630fa0b2c5ed0ba618bc0b284b90d523f3256dc3d728991aa63548adb0bea402256dc72b0a821dd45b6873305ea1a14a79944c8d531dd45ac44b982ca17ac7ff4491a9960eac4718ef7115905962f68b9f0bd6178c3178bb518620ec42e98cc70c4614645ad84912d6614b42938b0715da106c210945f1ed2065c56d816489231cac2a08829111221cc2488b6d1c22547c39c9528892320a4445889110a212542a0825b0d524c3c25c80ad086a124426490048923222c44886c10921401664a86c709231aecaf184910549331e2f585e30c5e2ed46188611198e1b74a394cc796b62dbc39585f1105222242a0951f178d30c62f685eb0c5e2ed41d885e30ba6331c3118d0906da0dac4db96b3186134266848420998f174c2f88c3197921a9c6188cd11ba6346460b83ab200930c62a08495105222243c6904d198e30c45ad4cc790521e3447288890a8241448228cc717e94116a658873208a30a2828c829111221cc2a08ce7194e411639c947498631cac618951f208a094c5fa4c31998e30c2826cc3b17ae331e1d593688c5f0ec43ab85e30bd617b417d88fd29ae331ca72836503ba065c094872d2b420f0c3a882c3072a18bc32d8fcb04a21a7435096b90c4617c4308904d11f24c84828944d0eea376a828c7751c0141362f88bc90d4e40ac5cf849510521e345a39045178d40ae6e68c851a4e380c24a87fa85530f740e6903d2d820aa481550498a865ff2515c5410d0a5132364c6c918791de63bc8d8285930b2451550478be217dc311852b1741411631386cd0d1d40fe1cf97caa07b0284b6049cb81f6272a7f4ca011fd140ee5c68b5f04262cda81cc73505f940de16f98baa06b0d645d250318eee2e12813c0f52885407e20a8417071d2596313825712c9406e2fb86ad0e1d405e35786ad182d404e3ba8b7ea01b2ef4804c7751775401639c8534a0032d8c17a8b5092f7500c109865b12be25ea7ffc77517653d763ba8dfc964f2e845938b65167a1b3c3578f5c9ff71dd45e04ff78ef633127f7c77b1b6107560ea87609fd310543a84f618d2e1a7437d43cd879a3d841eb8d069fa71c7ca0a4fcf9f9e2f227e3cfc70eea3f4a7f2c8972d0d36fe0ad8b12800f0d943a894d706ca1c7c0034d0fa9b22dea58fc25704a62c7a663c3ad1489061eaed818698d7420447543519b72331c6358d0f1b7636fc29f83509fc71ddc5c54c8d8b461e943688c8c91e712544794fe18e5262027efc68711153f7639a86869fa72e3c7e8c77717913f3e5cf851b17553f363ba8b9c9f8f2f243bd8b909f7f1ddc3ba8da09f7b2e1c3bb8bb49eab3d547b1c7770eea362a7aad8d31b19148623885208dd711e4375450f8a1e144251dc5e9147507a60f497d2986f1be461b44c7881e3d521aec14906b9027e04f84c69a8b1cc47b142ab89860aaa506c147141921de3938876900b08ac4024a3b8d723512112c0eb044927d62f98a3a86bb08b41ae495d88da27d2290c4b101d2594c4ae85208807100c3c24fb181f6122c7ff4971874a25c27d7c5a92e793ea60e095be9f3f071c49e4f9d852e0c7a7c8cb6d30ce2dfa535c1531f2109de13b8b5f14d62dc27cdc343225d3e460a481572149147e2358457290e147a53acb45178a28945bf418794ea061c0194f8d9aaa377c1ea8c729f13633c1c74807899a59a230dc52b0c350e261c48c5a85a708ac15782d3042e1fa440347018db25734380457f8476421a263c4c72ebd127e11b849e86770cec2bf4f8785120a743514f85a11e4a3c2ad927c9f0732346d682c91c25) (q (ReplayFast.packedGroup 6 0x355468b8d8b18e6376c2a08727073e0be412b8737258e34021bbc6ad13720f1c2a0872709d60e7ca6d803f3166238c470988504ae0ddc62394c9192513ae67d8c590dee0afc4b78bfb19660efc46243c79a4a35a46418de51c020be41cf825704261cdc27583c69373351c6858da118ce36cc17c85410e4e3bc2354c5ed0bd6174c510860705521aa43539299291a26e45db877b1a7631746c48d8104ae3352354d299291a188c5588519139628543bd87270a8226e424a86a71a7a1aa46828c631b4e0be4778c2571a03189cc3d46a98e4e15044dc84950d4e1aa412b8d010be6620454994251e0e4a941d2862b05a63bc2680cd951a02189c39b82f9311d1aa662f85f30d5134f624a86a71a7a1bdc6a08cf12fb217cc39b8fde942b12542198a150d4e1dec6308d9f1b1e361612b85f325490aa630383dd0c4627dcc3282a883d3178c0f48d851c2e2b0c6c281e90bc6006470b8f530bda375c35685eb1bfa174c6bb87271a620be4647890319d20d94a728e090ea2384c29f96a09ea7178c61e8ac29b0b07a400c85e31b0a31ec35387751b83178c2f585d31af237fc6998727192261a417c890319d60d94a7287512d4238526c2c5e3187a31ee3ba8fee987b17ac0b24c0187463dba5dbc77b1b0928563bd8d9a912317c430293b51b851a6633486bb305913266348d0d02ea5cdc17d83b52e0e094434e825f2b125cc43fd8890863305d434c83b107b24af453497ea83d317ac2f685d3063207a450a84c9097a0f243bb8d8b18ce1b445db44c99afe38146ef8d391b6e0e7c2a087270d5a4da41e282f90ec217c4964897111c6188c39b8c3310a2146470c96bb086a132250ac1e9063200642f585ed0ba628547df952b0eee319c68586d107ae2ede61e8bca942b377c3568e050e4e15046db8d39192e0f2c50a8cef074e25bc3b08e1911c2203ca9e81ef2e8128566db8d39192e0f2c356849502ea1d5cb9b83b52e0e09441748c332e6238443fd8295075247c4a6c85871c320da485d873d2b1d1aa62a09369261e50941d285ac8c734da451a8dc283d30c6400c85eb0bda174c0f487750c725ee445a84950d4e1aa44b4877b1a9228544818cc4942b285439386a70846352417c8971181a534c565865b12ca36d2354c72707c61a9c30294610c46149c4b4877b0846352417c825712065754c1c8cc502ce0e6460084db03921c7c65783348c731dec6d141e98eea17b418c97b9063222d40f485eb00320c6431c8bb70ef6174c2f685eb0d52366460dc5f31b551aa63548828976f12540ba86a72e6e0bec1da97e72e0e094434e825f07865cc4ac489690ff61dec448d74b1b6907a62f58019063218e430294610c4622440f488b58ef634320f4c6050c461464a3095790e4e15040ba86a70bda25a4363877b198a2edc9bc950f07861c7c576896f0e92093c45a8db5043e14140f44bb7892a174cb988c0d04a6532c24888e303462144c4296bb1e06156c73a49698ef631a2448c52705f60ed426d833506661d440948249136d18e63ba97528633178c00c85eb0bda174c44889690e4e15040b28c1b06323e346aa8d170e660be496497fd074637045db8cce863315040b283190c72262c63d8c470da230f46964c7b8e4e1ccc17c8f77145518e667d8c591abe1ccc31c43198d5a1c9c2a081650c0a0c6431187511862196c63d898b1be2311c03f8ca49be31c9c2a0873305f228ac96485f50746339263dccfb18b252fc93a8be6983735fc6ef8d39192e125435683d11206095c67794e50776306c70c49698bd605942f685d31c0a34946e58d69092a1ab41e98d69190625a412b94e50776380460dc1dd05861fea448c5eb003217b42e98c1b0d4e05947a98a1518f622443ba8c751b863ffc12b94e51ba6377466ac627152522463ba849502ca3d4c63d86a711220d6c66a8df1194e6344624807f29b64da401f82570786238c2f8816703965fb4311821f290a34da6f8c7270a8237c41e889031efe1d441a99755201233b27bfc7270a823f326f8c72718760e8cc408c8a99ab31fc690890319b1224650a94e518620d9493186230ea20b0c2f8865b1052222c44f88910dde146c63f8d21280637c263dcd1d0eea31ec50a87270a821a9c6b08c5b19fa401466a835b196a3dfc37b90098e7a1d227bfc6270e6e547cad7884f04a6274c7bf8bfca00b1a9ca6b94e51ae61cb437b97d90be63f7a7a9c6a70c0a0c643118751186233547a987751fff1a9463a807f19a13d4e66a85410d4e1dd4393835b1ea63f34c6894db0cd2238469797df1a6d3f3632d890324ea19a46764f53987619a41d18c8b192a6054a6d4d1d8eea355a66ac7270a821dd4628c65b18b60d6c67e9275288d306e2f580190bda174c35381650eea2dda5dbc6051862188a5bbcd6b1a4e321456e83d104ae53941b29263058640aa56ecd27190a240c67041658eae05d41d897f507b24af420d841d0e3e1c8c1818a330646069a00cc01902ca178c5e04165803205942f585e3175e1a9c2e98add0ef62e2a56ecbb716d214fc393929929ba2e945aa8b4112062dec1d883db26ea52d45df85f115ba25ba548c77b1b3900660b28019152217ac2f68b7698330e7c1d38cb296ef2ecc5ce873b16ee61b42f8936916fe0e7c5c74b778e4e4a645d48bbb171e62041d383a916b20ecc5974a918bd6) (ReplayFast.packedGroup 6 0x2ecc5bf8c05165d1aa61de8f69309119463dc897f170114861dc8c2689d70244290419d833a0a6639e86d51add0676275843d0c2616cc2d885a90c320a642f686510b0206749e480430cea5e1c34e80312e6e5ba20ced6f107d21aa40ce95db008619d4b74869d29f51aa6b7883e929fa62c4b7480428ca72e1459b8b5f171a2e245758b908a53114c4fa429989d610f430996f10c32178c328933507c616cc14c852907c64a5449d863922c6167c5c246398c725aca328c43d0c3235ea31cc359206914a60e6987f01e65a54af044eb887a16cc2d8861916fa35ea1acd6b306b217d45d144bf9b624da46c644b7874e32a2256c6cf0e1d11f66ce8dfb1bea348c6f08ae91ac910f600c8d7501d110ce17a83a70cf90fbe9fc93d8878f1ccc3688ada862b2d1cbaa8bc684230ea45fc40e9803217ac2f685d3078e03a410883151ad63734356878b15b90d4662483c518b50c562f680190a5203a40e183c707c6084418a88d307de188c29c853706a10fbe35b85ed0be21854ad8878b069f0d6c1a6867d26d235146e9434db10635241d38cb484230c542f680190a5203a40e183c70bc617ac2e983c9069a084458d434d878e17b400c852901d2070c18a85d306990c562f680190a5203a40e183c70bc617ac2e98315003203a43c585e3078e17b400c852901d2070c46984ad069e185429c853707c60d46bfd8671062201043a8434f83d21adc31195b10be2323447788ed164a1ddc44f881918ca25ec6d641c385be4d441de888708421c0c0e1836d0f324b3a108d0af11a62a5c3bb8f7483d32e645e940e983d20f1c29480190bc617ac2f685d304220d3c80b80e91b9a321424a90af17d903a62f685d30bd6006429483c703d2178c108834f11a60d4485784b70ba617c430a80e90d4a108c1f7936881d303a46ab8d191b1a40fc6e940e98e4e405c1f1849526d220a444593c9008619c46bd8851113e10d4b3482092dbe5dac25f938f2d7624644e880e9086636641cf8d6088673f9c2038f5f0dfd0d46393901711821d8446d8885096e17c49b48890869f0f241a68b1b215e12dc2f88a96869b0f2446990af0d9108461088315902e13aa108c56b16961c9c592877714ca301a0f4c0190bd617b425b85d30bda17ac2f180190a520f1c0f48d051b82185421982111aa2304c6668ab50ca5084625685f111a60d443938d0507da4f2402194150ce235ecafa8a7f2cd207bca16872d0ea223f417182e5000a00a4016835306da023406180d5025e5bf42338aff1f72071419d8167062a1aa464688ed11d62064956843d1fce3f240328ee90f9e1ed41088cf70ca22fc2108c34f069a047c10883ab185510f663c843d1ab50c56256876111c2236c40788e7062a323446c8ca286a3371c6918d65183e378464083d72dea09541d286cf14b620b20f4c0190bd617b425b8529078e174c2f685eb0bc6006431c81e911a6185421987170e4e1504a0a95f50e5a0d44bfe89290d5211f238bc5f126d220a43c688f10d5219d4afa86bf0f491aa649483a50756269a0f4c0190bd617b40f484b78d52188a0f4c01911a617ac2f685d30c2a07a2219c3bb117507a62f883ed0dc2505433886751af657d4396875111fa1afc20b843306ca265c0f487650d5e0e9412a88ef096e62cca1d88ae8c73234c80b8b770a821c9c31c86230a7214dc4438c31160e0e641ad96ad0ec21cbc4708e0f2fbe53246974639a02e17c431c839911764e9a1e3c0190a5205d41e38fd328bd0f1e00c85290bd617b435483c70e2d263e1d48a348e2f19d43388d7b0d3a5b7c3a897370722263a354c5390a6e263a1e3c3d907625fd438f83c68a5300642f185290e2e1aa44e544eb9bb237fc6998db11af213ac64849cb9fc62f0a354c3eb123a1aa4311498fa792010c338844b0ea200c426d898e8e2f14a400c85e30bd617b42e983eb0e2e188c48e852b1276272c69e90470b3e2e1a4e5c3eb0c462474295893b17225acc2cf41e9981e30840f48bd08e5f4e9c80b8b770a821c9c9b486a5176e31d2294cab10032272c50a85288d931ddc39785412ffa36546c886c9192514a659390af0a512c9e7e9950e8a53188c29585eb0bda174c2948b271a7b34f42fb90309a7b1ddc2a096d72542222c4288d3d1ee2324a69ec5192d76335621a93c8964f411c59345298c4614ac1f485e30bd617b45da8b91173e5acc9b4852907de45a2558ca150032178c85783e915623f8c66a4d058d5e1ab46094cd5902e3df46d891b72252101c20791bd23560edc1da8cb3aed6516a649ccff2cca360254bc7771ef6367c54b9430964f2e5424a86ad164e32145f6cd271c06309415f8da2942b00642f185ed0762221c3118a150c2123f6c4f8f9291770d9447e81dd11763e4a443c91d0a5614e429b8fe9110d2ede68c8ddd12de334250ad3350031272e00c87178bc61aa699a8610878f107420d82e305ca0db49678bdc83d31b4424a86270b4623bc47688eb113e206499b908128622fb438b897a803300640f4837786ee17b42f185eb0ba60aa4303929914425234a2094eb0d7e0f0c1e3877b1bae37f46bb8c8f1a6213ae3568727073e095c86543c79b0e36bc6a18d0718ca364c6d686ad04ae124c3fd86e912c90dde2f685eb0ba61aa4154860725322884a46944129d6188ca6194090d3a1afc1e183771b96)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ccc18c8d4f02da187c310985b0b6216cc29c8dbb18de2df458392cf0842498c4ed839919965e7c24e85f71b9d0c6626185eb06311c463648dd303d71dd46e840a3814661940f546ff82ea29a2364c6072de23744354c01106ef0ddc96946a58c0e53aa305c1770c150ade22986270a86125c46496412b5e215415b92c68ac7189c39a8a6f11a1108e109871086a3108c4d48350898f50b4441440b86ca40da1fad90131d50a9626382a507ea0fe489a42a5898e452420591388543160435b825b076e0a8415282491ecd14860e48bc88a37146c4b48c968a371dd4264c77718cd130e1d8817511e912f6390857c894f1dd462d43c9afee11821a8c3c906a2108a248c4cb09861a8a226c14b020222e42ac87be8773350c1d28c06862b62a46a442bf891e27ac253421b970e2ce45c5420f8836518c21041c9841e2eea0b6c19d003216a408b8011057e1dd4ba9819d0032045c00882bf0eea2b5408b877b0ba6067400c80b3022e00442f1821b057e184c2d885b30bda1dd430c8315116a1ce4c34872702ea1a9c3ab83711b1a12540e495e1195e03fc18195952a1e31a4606973105d21b1c129896d1f76267403292fb0f9a0bd424887c92b5e06940b680931c7d07266c6849502ea07240e383c3018a31a436383b91b320334046844d198a0c4460697312996094c47187ff2d6111360ba81c907861a9c26443b98be6146ca12431580223fba15fc19d043630f4059421b833a006408b80111f8e067400c85e3022e1a9c00880b30b6616c42d4821b057e17b41d88bc3173e2ed45a38541092a1c9c36383b916b60bd418a8f6916620eac129803f1a02059c5e392d5082a178218acb5b05ea107421083c306a61d143a3836b062a60b4a4097410c663d921dccb470762245c1dc836503ba0f0c59882c304a61fec1b9c5e1178d0afe10d8117033a00640088b6e84371dd408bc0b3033a00642d483730bc6148451084bd0166067400c83730bc6148451081171796384208bc727033a00641b985e30166148451085ed0eae16cc2d886130b2a14fc34c87390d4a385c6ef8db70d5a125410d95e10606045c64b82bf1c321cf4392421b892a36dc39c853f02ea174c0e38c97057e386410d8df3089a27d210dc73d019a023436e821b1212158a15fcc45057e33bcb848c328d4b17b47a985f50eee3d8c1e38c668d334a6c69c45218c2616542e98b6d1f8e4a64a4686c8897b3efc70243738166067461e85e3033a006430980b32b7616a45b685ed17662f245dd820f17822e741e38b44841f17d45e040b3833a00642d486130b2a174c2f685e30d5202cc94c94eb291a5104008829f07861afc10794d5097a0dcc3938ae51bc912f66b88d771abe14a437b4373841e535417c83732976530c964839f1b161ab44dc4373988637aa107ccfb1a4a34b468b8d311a3e342c393902881671aa42f185ed033a00642d486130ba612f429080b30eea5d4c3ba8fef30d22b4456a871708460be439389710d4e1c5cbe58d8d18d23034c4184950d8e095c6808cc68167174c0ce80190c2617b42f186a9097a148435385b30b6216a43ba80b31bfe35ac6e68add190a12541dc86c707a230941d293df3166617441640b38ba6067400c85b10b6617b42f186130d5212f429087750d4e1c9cc3483731aae35cc6bc8c5b0d8e02cc1e18917039a0d6c10783bd1ed21072107c49517fa4e9c12998811a02358437b80cd0dfd02ce2e9819d0032184c30c85ed0bc61aa425e85210b5216c42d9877506e635cc6bc8d57092a61a439386a70d3231440598f690622578c1078eff2cd217ccb8d8d60816732d462d86a717fa0e249d3825329961fec47186f70fee02ccba046998bc635e42f68d57092a316c2d985b107720d945fe838904a61fec5f343738b6216cc25e877530d21c9c35382f90e5e0dcc64583d1120625c467383b918510dce17c87270d4e16cc2d885a906e60f0c1e886a5122e073461d83a30ec262044708c7f2992033437f8c9486e71ce417c87270d4e25c4be58373182e0ee47ff437387460e6417c872712e21254bc883730f323da41dc842118760d4c3a297550d3233b23ccc6a717ae4c0c36383651a022722397c2f919220f44481897119d60ee461745218eea346469988b5092a16a469387271a5e33f435385b30b62312429083c3122e07341ad98d10ec262044708d212fbe033469b86ff960e1782290c6c70d4e01fc65383b917ea0e9451698b330ba238a25ec5b30b6216a42ca86ff097a35fc7028e110a4236dc38bc3c5207d148670885a91c0a16cc2d885210e1f0f4464b45218e4e0be4be58971074630cc1dc8cee897b1bfc3998521097a1c9ca9383c90eee36a46a38d8b0bea0be451545218e6614846fe8d691bee372ca5d83d30bea50c43c688f131361d92290c70f297614846aa8d710bea0f1c62c45218e4e1ccc17c83d314ca4b241d18717145617d42908df08e2f30541dc8cce8e1f1c9c6bb8e0914ca630461683a3077233a237fcd3919f634946968d171a621c9c2fa8f6f271e0e8c1d28435194a52ac5f946a98bc6067400c86130b2a174c3549299291a00445b686c9a9aa2f045dd8ba90a522f12354c19d1f8e067400c85b30b6216a42e986a90d921dd45988bb516de2e045de83a50ca25f2a364c19d179206745b680190b5216c42d986a90ba6) (ReplayFast.packedGroup 6 0x613c22988ef10b250ec27982b5135d0b7e28782df13ae144412b825314c2266c33880772a1e5c2ca054511800e2acc356849315e601549998b0f0d96189c3cd9327203228c216fc50f13ae01549998b0f0d96189c0038ab315e6124c16f87030cb6234444d90811afa266a16fc6ad09260f0c16182df1336094c3fd8a308a1f0f0c288850f12fe2b3c4c6c6d70ce925fe02a93331582009403c85a311d64cdc0038a95157250cc55e89631f55143e02780550ce2143a4bcc5eb1e5d25de301859292e718144a8451180aa013c2f8851112d317c4b788acf1572141c2fa88d51579259657b85d9154d258e2f18f2e923305dcc17490980aa014c0278a6113ae28c4c6a8acf07a223f67fc91c309ce471247bc05500a62b3c58786dd29d123d61d888cd0c22239e1ec8175305d2356027805130c1192639b864891a706b4c2281ae91931b34c3e40c381f2030a45dc47b2fc507ee01488d509b607ea395c72b2fb922de2ff9428916b23dc2f183990c025e7c0bb985503561544b9e861e915f1ddc1a648a987c24d12448c19d11ed0ade12b82b6887f0be43998a5084bb17a41de80c12eba04ac093825d0d6a14c421f488f9e0a6212443c5ab1ab9220e5c783c516fd21561d682fb2115206e3668964884b10940904817865e08f228bc51707f920061a181472a690f361e688168ff33dd460d8db08fe3037c45b980a8f7f12344e14387829a0e1a050c0a12abd1e6627d96f68a2b1acc04e444389565a3221fc5eb0a2a3da21a4c44309b10a9e1db825b115208041534347860605e4a2f42a7876e0a9c40080c10bda25dc0d6843f0ff106761a38cc3000e06721a3c9e30eea331430387be833b1e6465d8cb70bb6278c5278cc5033a0d6499a8043279232f438e872d0e7a32e4a1696f72f3e326c66085f9197e0d24313845310ee0d1c8e747998f321c743f88cc50eea330c2d494148f331e6466287f18c0e1f0465f85eb291a4b4c3108cc10b2a32f4008851910ae330cc2d8cb88f331f0465f85eb0b5215ec21a87750c4a187c66185190a6617c465b8cbd2d764c34a1946fb8bce3f6a35ac5ef1ed20972292c213058a094c40d450d8d5e263a1f7c61308790d3e37c86248437176ca6d41eb83d6086c14c8b5a83d7086c0f585d7000e293c66889ff19ce3314356819d30b633642f98a3507320d342008405080e05d48a8914103560e4404498328437155400393c9043601e4b63421b8aaa07ac10d8007279210d40218a4f0a82175c393834f202e2a6c2ca97870ac200bc01888692e7a0834470819d01061d841cc8f6c869f15541ac871f000e4f24b3493330ce2293c188852f1dfe1b242f8950f069d0d66359850c8437086c14cd6f10dae1ceca0a86170ce9086e0038b9f03d6086c1d38b9084374da499a835883d70a6439d98790aaa001cc7d873b27a60f0c94c98790aaa001c6f78727043607ac6d28e0719c6321c69486ad074e1cdc10983ef0ec1086e2aa8b55043614fc39383a716d2149447094db154235d2292c2f52f062efa14cc727000e5f84c348dd919d636c435683a70ec2238414c8e152a3e34ca14ccb0305310e6e1cd8c9089bb1cdc3cc427395d6246a003c671308614cc4f585ed09ba03dc35a86fb0d3a14949a986210c4a16cc2d4888300ee008c0108043051a083417383bb06ca276c3a58855148609cc1d2800684e714cc2f6862511064d4c29285b30d6a1bec34e984313d6137407b80770b52010c14682e7004608341dd80210c420d944ed885513d2064c2e7874b0e5a245c1e181ef0be202b435f82c3000e1abc13987f111ce4b043b28abb15be28d45674883b08614cc4f585ed09ba03dc31286b520b63bfa42ad4770c225cdc0ba812f0355001e39e873b1306266c4b1898d000e25cc9b0897915d6256a003c71d10aa25f42d497c700e6008c03b8671008635ec53f8751065e001c17348558956009403c85551f551c8639084208e5f011c07280351dd119961fb82b131b9191620a86450e5e0b6416e8eff0cc91e66366821326511cbe441872f0f32191420a841307ba0f6c1e18855087a1f2242ac5b3002216c45be8bbb165e2ecc42a83a52f865f2a441c4150e11215639d80b30bfe1b2431085b300f51cbe322841508260f7439d872f16da1ee6008874c8f33191420a841307ba0f6c3cc87b901661f240088b7e8f93342431247bf80221b223dcc73b0c8a105416e82d91dfe1d323ccc645082a104c397c2df0e430b941718eff087a34247ad46c9887a187a00dc5ff1f6e006a263c23f098d19161ee83db124e105420983dd0e4219141d183a513b2258ca6e9037002228a2322c91b0e76095c397873704261b3436487fd264e191432d874a8e5f1cfc4a2472187ba0b0c397872112351cbe1ee89248e431cfc15c89448e2304042ae81208c3b10f430e46c9883610841e193e88c8f176c356872705ee0e8ca4486468d030044a6e42098412010a15bc735056d130e1cf93f7146a223c340936d26c907ae3648b9683872e5c3648dd316161b246e984c30be218043028dcf1b76125c36781c31a9e0ec437f817507b24af46658d1318de30441d5873307ae1d9478b8c6a83871b246e981eb0d92374c26186051b761b3c3008dcf0be22a74689873307a61d944759337255a4fdcb7a8dc5182216a40e144c38d92374c54e87111a26)) (q (ReplayFast.packedGroup 6 0x1cfc14c82cf05be288449542df80ee01d41b780530ef62c2451489f9139e1cdc2d183a706aa0bd436682130a4a46d41db8994859f008414c82cf07320b7c1c7873f073a2c245148a5913f20d5451289ce873b008414c82cf05be1dec1c7c73f15062a2451b8a0b13c60e0c4d742df877e0b7c39f877b161228a452c8995073a20b43ff8f59139d0b7e39f838e859f0a64010873f059e0b7c1c7ca83151228dc50583dd001e0be453992990e7600443a48a6d14ee196c2b142df85321cfc3bd8b091452273c52c839f14e10b3e010829900ee01d41b782cf12561dec4a642cf80e601dc1778377052a004454441df830222a204bc5e3116d008614c80770e760a7c94c8753003e01cc01080790a7617b404b81df2ba60f6cadd83b10d3a185c20e841b071e0bac391975d289e0c8a0efc07500e601dc03c8ff10bfe187c008894c812f01e400f929900e614ec39f829f2ef6546c49a89451282246c4a6893d124e1a9c24b8d84808b17642eb8a98804b2bcc00f80250a662c5c3bd8523159e025c16f8adf00ea01cc03b8079020e2c3c02285d7160618044a8404588a61cd400f86170c2a17c4488851900ea01cc02a8053008a013c028807700f21dcc941901d239e165c2cc80df29822544117860105fa125c581410780aa014c39e86690cad009600f809705be01d4039802500ee01e422589510c0a01cc03c93c90a75025e579851100ea01cc03b807909d20b7c56f8447162e1c9c00f807500e6013c028807700f2025c2918ab312a2071c0b2973302ce29841e195d513ad025e2eb8447162e1a9c3938911003e1464039805500a60114027805100f22b3c29d86c5092e17cc9fb85ed284a222c16791d721da4a147a288ad028e037c0e8858f08a2025c0ef87cf020e1e02223c01f088e1284581444780ea01cc03b8079088d144600f807500e601dc03c854d162e2bcc25084e99606111e46a895085bf17ac961801f0c2e17ac00f8af3088e2c0c2a184a1162e1a9c2a6800f13fe28c430f87290e720b7c2f884e90a462b3c24b84f329262c3a279c6270d0e22ca274c54300e601e4559853b2866138c444978311ed12862a1851900aa14ac2999333159e2acc58785f3092e176422986cb121e16e2223c07900ea01dc03987c112a10b7e17c82f514c24a7c4ff42b587464b22011caf708a62af200fc2b505be007c01143dd8e4e1ca4539800f13c5008e2a68a890eee2c5a00fc2df056a0154010801f0046009402783dd162e111c1e1894d307a12844e78a290e6625e456c8aef0bf2613c29f8aeb11da30fc584444787ba0ad44bc891715b227e44a680550042007c0118025009e239cc1e982f12322964250816715fa0e8c2b243dd856a0b7c4bc844700aa013cc1e88e707ba0e6435384e92e6624642f8877515be2b3c51a8b0289d3111c1e1877515be2bcc5308a312f9661dc2eb8ab3157e2c0a1eec44700aa013cc1e88e700e6007c02883dd0bda178c27484f312ae188c0b38a430eea0f0c4eb8adf15662c0c39395d489e70f0c2e985f10c261dd44eb8af315662b3c53082570d4e291c24992a513fe539458744e9888e5cccc178a450be2059c3ba89ff15662c0c53083a315090f762238055009e60f4473807500a60084312862107ba04bc0d581bb08361d1c3a286570eea2422223c07500e601dc03c877512a10f76039807703ba0bac1ee820b088d0f76012977685bf0ad44bb8021003e008c01282df094200441bb893485bf0b7c288873f09e613a45848a59129a0f7454489cf0f1e28a2274c4f300220ddc39f894508a6188c31285f10bfe174c2f68941311613a449744f395de1aa449e42df8d4a246c4bb82df0e7e13cc492451185be1cfc2888593144225dc48d84f3926a13cc10989448b270f7c4a683db07be4212288ca2112490b7e16f85110b2628a42d1c3cb1512239c4a645938a220b7c1e1873b0eda1a7451094fb0dbe53ac2f8873f128a24d44908627124a1cdc1e582f5125660d44a0887712720044a41451185be288448d42df87860b7c352891a85bf0b7c1e8892507861a9216fc3c329d6181c49342b585be0ad4288940100aa013c43985930db2241446688fd0b46246c1eb892491fb01cc03b88e726f20b9a466c8cd14c226ac1eb8a04919b21cc2c985a307aa0f4c4d24873959e26d43cdc3cf07aa29b449a88e7147d144616f94010a21168e03a807300ee01e44b94511856a1444567896912fd144636c867489e70154029804f11f90ad616f940100ea01cc02a807700f213cc9dc93332756189c36582b512a2001c559982f0d5a05dc0ba8b0314c21764549825713ad0ad6279877712560ad4c178175146e143e1ea89ae89e735f42794273928a09cc49244f3804601dc48b820d00850b7e4c6850f07860b7c3bb82b51afa001c02a933309e6168c3cd862710e6174c31086250be216542d4851090e71b3c43981c31306406c57148738d9e613c47788eb266e622c5508f4d130d1e6e4b28ae7143e2bda2d1c0552666001c27996e112c6178c2f886010c4a16544a285118d9e189c2d188ef11da21cc28882532876070c4c98a988a23260c4c9897c89e71b3c4d889c7137a256c31385f9309e23bc475889f287660a499b88d104a226aca19865b076227044f585e311990ad600386cf00aa4ccc5418a6714ee189c56284930bf2) (q (ReplayFast.packedGroup 6 0x22a223ec47d175d15ae3fa856b175d1fd660f88ad119a337443b87f51b3921de60f88cd19ba1b941d587290d5e320412988771a461c8417a835306d60db49ff82fd127d1fd637283ab0e521abc6408253058a09d43fa880f2a7a348a466c877116e36743bb8dff14422eba45bc3650e4122b64178165175d22a63908f5c90ef0ec46ce88770eee37fa43bc3b1053220ba23eccf908f921ce00886070d9111f636b92a30c0e4d14a4683df08f902ce66e8d650746215c6ff87330eea37f46fa80b3190212745d685f930b6378242bc29f175d20be5488dfc8ad75fcc0ba8dff257a15aa09cc147276604e240cc15d0ac519ae335879b8e7a54021d0c3a109391db62d4873d0acb15948cf473f8bbe187a0fdd2f52fdd007e00f81fa84bb007c12e4721803e1c821f7c01f07dd187600f861c8d93007c36446fb803e1bea153c01f054d1ad600f86b481d3007c07442a1803e0a82059c01f0165045e00f81168033007c00c443d803e10f20b6c01f02d9061e00f81868e0b007c7d846c3803e2f72354c01f186d1a6600f89988d0f007cc1944db803e136a2c0c01f0b01195e00f90688c47007c5254615803e35ba2d1c01f136d166600f891c8b2f007c9bb4593803e241a2c7c01f26b9130600f84c08acb007c7d940bb803e02ea2b1c01f154901f600f807c80f7007c03d454d803e2452292c01f12c1144600f99028a1f007c9674507803e4b320c2c01f030913be00f929289d3007c51d44d7803e1c12250c01f24f5126e00f927088a3007c9214447803e135a21fc01f244d10b600f91ea87cf007c8ce4205803e08121cec01f23290e3e00f90f085fb007c86e42ef803e40520c6c01f03190b7e00f8ff2859f007c7ed4273803e3f2a083c01f1f69023600f8f9280f3007c7b44077803e3d6a03ac01f1dfd01ce00f88d680ab007c24d4053803e2c52028c01f25d100ce00f8032809f007c0464045803e2c1a011ca6b0cda453a010c9db31e9007e022801f004614ac17e8020808b007c011852b0042181446a839d00ea008c30297330786013c02881c702ce239c00f8523059e00844178045136228e44538a0e808b008c30297330786013c02881c702ce007c29582cf00421dd42ec8b01139d008e039801f00a614cc01082cf0e6201dc01189b5126a2a54368879b0c021d94a338abc804701cc00f80530a660084167873100ee01d4011892f1362239c3008a3915420f5438c84970a865ff44758045266e4ab4ae3930702ce630c4f3402380e601d40298021059e1cc403b8055266601e4011984f0e320f5c13988e71409008e24980210d9e0b3c03b801f0a3223bc4758859266e13bca198453004618044a2407980420b3c3988075123626944738601135627041e985d9209101ce00f80530a660b3c03b80210a3201549998073078601e44da89b1138e1b3cc27849308a656aa03cc0552666007c2998021059e1cc403b86d10eca23bc4758859266e01e40838aa715d6283a083c2cf00ee007c28c8493286613bc229802311aa251203cc2cf00ee24d454a88d528662af2039c05526665ccc167802104e624d2029c2df139e041c00f8617158e01e4039853b0bda0b3c03a80210ec6014c5148aeb07ae2c24c2794e5071e10b447589f90d3a4ab447a930714b1041e03c801f00e614ec16f8ac70bda0b3c28c861f0b2a041c584885715fa23544a642df8eea0082167c93d137a007c167861700ea239c524807700420f5450d873305f21c6447788ed11d6227c40c92ad12f6542c57394e513dd0b3e03a88e7149201dc01082cf02ce286c21f89bc80ef008400f80770bea0bbc295877515dd01de010801f05be17e403b8abd0a560e763ba8afc80ef17c4010801f11aa01dc29582fd8eea253216fc5f115c6235449e42cf809e01447cf407580ea4edc010407585be0e7401082fd0e6201d4167804f00a229cc495853f0c02071453e83c30bae5ff21cec2cf009e01440e382df12550bf60108bf7003e14ac1ce4077804217c446a850680eb0b7c00f839d0a6614ac010851900ea015403b8a6d14ce124c53b87310bf20f9c2d4933305fa2a0a1f3c39d07bb17ac09685a92aea50521cec0210eee0e721c7c05500a653a2167c2cf00421d8c00f82df071e29f42ec83dc871f0b7c1c788d512550f7653385330a9a2a221c7c2df0be2007c30b838f07ba0e761ce8a8887bb008400f851900ea015403b852b0a664ccc5368a6714ee2a0c249873105fb0bf432d836f0ea10e3e00f861705be0b3c1ce8a890a66299c2ec838e873b00843b1854c871f176c53e959b14e50bbe2fa85f715710b3e16782df8eee0082167c2cf02ce0084495860502ee05d45368a7d146e29dc367850f14790b3e01082cf12560b7c1e7891a85bf0b3c010876305be25040c085e307ce0154028926721a649542c6893c85bf0b3c0b3893d0042007c3988543147a5ff436189350a562532167c1670042007cb99817702ea0f0c1678a4d14921cc42a18a3d2ffa1b0c51f852b14b10b3eb99817702ce0f0c0108763003e0b3c9db87311482150c51e97fd05f21b0c5fb852b0d310b3e3bb8a7c804b064cc0b402180e6014c03b80250e7e008414c82cf14420bbc16f83b512560e3c3bd8b091452273c4ca821307520b148d4438f80420a64167807300ee0bbc00f807926924a6429d42df8042) (ReplayFast.packedGroup 6 0x34477b80011e3e03bc45b8eab010e3c940df81c11d7e398478b83f72f4e4c22043c001010e17c430e4087a0663aac45680371d7e121c0ae80d11dee000478f80ef116e040c0438009012a024c7308e43037a288c78b822707ee5304b0a846b0aaa252478d408782063afc01b848702ba034477b80011e3e03bc45b862b0c52021c73098e92c2a1f342aa877f009a012c78d8ee71f4225240668c98810f000478f80d11dee22dc1c386651e4a070478b40019d7e22b40438f1b009a034477b80eb00023c840ae88b7006e031c2aa813d022611e40178eab0652024c72140c782ba147cb0a408781a23bdc07580011e4257844fe80ff02161554b0a8e78800312140688ef7116e3afc0758087018e0004b8c8e790282056c78582370812079c10e8f1b100e155444096351daa11ec47e421d81d60134236891283cf12142ca8087018e0004b8c843d035d069e314862708da100a0a0d719009e4d8c07c81a6818f00dc01a8e791c86056407c804e80030004793847b01a23bdc11c8ebf01d6087478d8427116e59e478e8e6080033afc0688ef71c4e031c0008ee7027e3c6c0f3821d0462050210ec04d01d622dc314862726ae1e143e9884108b216146578f251cf2070478b83f72e75079e01c8140827f109c325862d027d00061158000818f034477b8ebf01d622dc713806f08da3c6c213864b0c5a04fc77380c70fca59f209fd6710c9a079ca0c86a2818f18ac313821c810f034477b8ebf01d622dc31586270106021c113813f018e3c9c12787bf1e163b9c20481d70f9a1f9410ec217055a0abc78b81bd1cc1031e11380eb116e11ec0008ee704823c2c20487d711e9000607588b70c56189c0008e61037a3c5c15683f7042e5f240eb4001809618ac31382af042e1f943f487850f5a0004063413f810e04fa068cebf01a224147858caf1cf221e479088192066089c1228eab043a3b5243cc0d1195e39e445b89091e46156443c84ab099a390c0728a7a90f303444828f0b195e39e44848f230ab221e2440c23311ee5524b6848798b2a22dc31486270c3e1e6478d846d0b4a220443c8895108223d422b8f2709c62802484c5950879241612589048e5f11ec7f288f4859b23d4b72955a81e710f479140d181a239840238caf1cf200dc75f8f1f059a3c8423b80ed01e63c2c45b89dd116e5b543cb8f27046605063188ed481a324247218caf1cf23afc78f82cd1e4211dc07680f31e1602640688f1712221cbc0a0491187e600dc01692fd1dce012c1168fd4921332bc78f80ad121239844889343034d2446657898892133afc6578e790596163e27184e72dee3c6a23cc62b0c5204f407f877f2cf90b360798f0b1e3e389c0ae8487059a3c9caca813c859b057445b862b0c5208ec23c82cd1daa091402789d101ee39847218047006a55fc048877f0a3f03fc09e42cd847640cc6578eab1cf20876b1388f681e7056c12580f30b1e01041668f27090e3c6c75f88ad1e3e03b43148627043a390c4848e6109ce1b9c28f4909ac061cbe0df861c843b047478f80ad043a39844c4815b26c6069a10ec4e7059503ce78f88b701e603dc75f8e611c8624247908477043a1cba484ce272b210876125815b12123b9c10e802d02792426114822f120f23f476a4905890a03ec020427d8fb61c6c40396691c8612ac13e48fd8c623c9a47bc62b061e07d247ac627047611ec33048e78c52156c21d48d791aa3c2a11fc0ed01d63c7c77b823f0ac523563a38f26919b1f4403248b79d7e051c749814d115b32bc73c432f8c560c1c19781f51da922a67d2923d23ce48cc0738239083106360c685cc8e1b590c1ea87130e0e1c3438a97888d6f178433483650d6d05c60b898e890ef01d400c8076830f060c0c348719fee33ba2a8c3b10355005600a9604894f52e4b8c957485930b247bc8c028817169c027418f831e316c438840b186a1ca44548c4b166a063c62d8c530e6205b443b8c4f000e31341ce8c553102150c2ec83ab2ffa62d45e6439d8c025e7c1ce81772dc2187c2a880290a7257844ab440b9152312c1dd84a718b2102c45b48a9831e1ddc62d4877966a063c62d816d30b621c2253c18f094d21c63ba8c58831f063c5278b34831f1cec0c78c4b23f22cd20c7c77b18b106360c7818c90af14fc313873510e11ff612c976088b71b7422d45bdaa0a16f424a82a88ef35df40d642a987961ff46e682a90ef11ff61e580110dc2006430f860717290aa61548b9488fb05b431242a9879611f46e680110dc20aa235bc73d28da1784ba0948506d659a47b2447d8eea0f2e1e58d831b9605b46e2847d1b922e5462b985b1b9a34446dc8aeb18d90f2e42b8c6d08fa37246e283cb1a9a34443c788768797215c6e2847d1b9231b43668d1104260f2c35b8c0f279a1ff4993901910ef4a646dc46b79b96215c68886b710ee3324a4f83df172921de6e58dc518da11f46e482f506aa4f74557865b279e36e242bc7771b9920be1da84ee88fb11f46e547f58e06189417282e300e911f69999669279102ce059882f0fea37fc23e86811bf902ce2b5882f0166348a417c47d105d1fd67ae847d8fea15ac23e8d9d1a460eec05947f58fea1ebc6ce847d8eee11f23fac7af105d11f623e8dfe8f5f1ebc42b8dfe8f5f15ac69180b30fea1dd43d78dfc8feb15ac69180b306ca)))) (q (q (ReplayFast.packedGroup 6 0x994785820f06ba3bdc4468ee682e3032c7908f1f1d7e03b471387cf0fa61c6c43081f90dd63b5479387411551044e78f8ebf0336019c78c80e301963c840c98e7900023a4c08080ed116e63a4b0a87cf0fa615543ed88610342033678d96f72cd2138c25588630a3a01bc79386310e8e0332071c19b1e3e00047498e6102e239e408080e30122390c0008e9302023afc7308f1f01da019c78c80cb1e42121c45b8e2731d258543e687cf0aaa21043da811f060e044c0da8f1a822711ac08941b5adee259cb3495452306142454f84d5267e0a1a0b8cebf1e3e22dc0c981971c863c8c0b8969c83373c7c0008e931d5604140cd8e61012a038a0cdceab00ce3c640f380931c86066c2e981a11e36142c31041a19e3e3afc45b98e90f9a2104314862708d606d422b419b80023a4c78f80671e32032c7908f230ae6134c0d096691cf23c6c0cd858d0c263c920f3c0011d260414024862b0c521e043e78ebf1e3e22dcc7441c18002554474941b589c657ea0cdc6290c4e10ba065c0cb1d7d038e07180671e32000474980490b1e034631586291145032e78f847700023a4c07680cb1cf203447928587033503460338f1900023a4c0688e430336162478d81b50aaa1564b3484d31e4506d6000885f1d25066e0008e9302024efc9cc88b90aaa3c8c07787c681a300047498101006e012445b862b0c5207443e687bd0efe22e404880d11cc103be0338f1900023a4c42480c91e3617b4b3440d180ce3c640008e930b12142c78d40cb9e3e165430e80ed08ee019c78c80011d2603442aa859d0b123c6c28596f71cc2138c06587a90f9a25aa065d5312cbe032a068c0ed08ee019c78c80011d2622dc0e887cd1082032478d96690956218c27196f6819703bc75540c98c52189c2c4845880cf0324790862900ce11cc06540c981923afa066cf0b11ee3b52064c0cd1e3e000474980c91cf2040403386290c323c8c2ae96cb00d210ea066c0c91cf203347858ebf01da18a40338471087212c47218c9d0aba3c8c0008e9303363aacaef962506ae3dca066cebf11aa03b401d80011d26012445b86272e7e089c11782351dce568c76a40c980ce00ec31480c91e4e11d421c8ebf019a3c2c06880011d26012445b86270e0a3bdc11c80eb00e206c645581418dd2197a066cebf0c52019c0648f2708ea10e40b0803b00023a4c313823b036a3bdc0668f1f091603ec2b18f49048a3b9c76a834b0cc222ac3f740c982c200ec06481411e3e09cc77b81b11e163afc0dac0011d26012445b88228367065c75541b182823c7c3148067019210e40b085250c3203e479184b51c85050631480670192033421c40d19e3e033625884af1c86068479140c980de01a423884691e3e3c6c75f8013891e004c7308a0701ea3c2c07987e50cdd004e0b082731dee123c0008e93019214444e18f0b00263b9a064c62b0c4e03e472180c91dce0abc1fa8216819303e4721809104d2138c06487470f5219bc7854067907a20dc41c883f0fda1ea43e787bb1d7e019c233806f00d211cc238847508d23c8478f8f271e36033477b80d11cf203cc07a80f91cc2390cc75965f055e138c1348ee681a31ef406840f380023a4c315862702c214444e18f0b265a3b9a068c0011d26582408f973b06aa1d1c78540cd80ce11d479384711e3e11cc790883f0f76000474988b704e6058473c87110c323c8a033cebf106e1ef40008e9301a23c840338e7902c2033407580ed047e03cc77b8f1f1dce3aac38288011e15033601d883f01a23c840008e93009222dc03880cd1dee08dc11c88d6819b00047498049116e20fc01d8071044e034479080671cf2058441c85631e3e033473089d1091e3c9cc7382351dce50b476a40cd81a23c840338e7902c220ec3d18837108200ec0898f1b019a03dc5438e42822718a4313814080cf3afc0688f2110721f3c03381128283139c22b40679d7e20fc3dd883d0fc2000474988b700ce03ac07280ed1dee390c78f8705023e1c4478583071e4623dc26789011da9044e00096ff1d25034675f883f0f76000474980d11cf204042ad96f881e70394077c1931c85034641c887b116e4e9441b803b00023a4c024862b0c52155c79181971d5604143bf80930342390a066c83f107a00047498049116e189c2409297044e01c407180ef1cc23bdc7cb87c31e4d031e7738f0b06963b52043c093020a1dfa000c8ad010e033475581b11cc2000478c80c71e4211cc75f88b711ce20e43e7980a819b000478c80c71e4211cc75f8caf1cf2156c47395712aa5032e21d855701e5031e0438ebf00023c6401d88b702ba044c75580c71e4a06fc730804701be025423c40c782ba044c7558ebf195e39e409e80ff005a00bc04380011e3200ec45b80c71e363e8424084e30fe239840de9679019a3c5c0c183c91e3e013c1a8847101da089c774804b103a3b9a063c8b70c52189c23484250aba3c8c30c8f1f31d21394b0787cc810f3afc04394b91e41021eb8c8e7900023c64239855b11ce20fc3dd955326863aaa000c0d11dee22dc75f80010fa65b22000c0872972021cb8c8e791d7e00dc0688ef7116e3c840008f1b043a56fc785400180023c7c790886101a23bdcb7b84e3119d021e0688ef700023c7c07788b7010e06c40d981b51d7e398478b8f2505620fdcbd380ca810f) (ReplayFast.packedGroup 6 0x220402c806d012a05ac7c18e5c80d738b4710874711023892009c0010026019c0358139006e18ac3148ec303323ab408195530f661ed43de88930f9e0ff474b815d1e6e57ac731814f808e053a0aec5b700ca1ddc2fd414f812a005209cc14d1d8501ae0cc806b004e023c04c80f3027203b601b862b0c52399c0768ec682731334242811f805616a422540f38202040c74395e11d6103be01b862b0c523a8c72c8eb7020603b6023814d0029038e318809b9d4639644998eb680b3031c3ef87b70fb200dc3158629110201b4081812100b21dfa036ceb11d5216ac292406b81f2066424280372d4a0994148829700d6038c7508ea31d4e3ac444080c701d63aa43ed8163162614947528eb50136639c2378eae80d7099431586290c4e050c035806d029a053c75b8ebd03e614943ec809b1082116476240e382060994242803702421ecc3db87b50f7a1f7c3e780c71da23adc76e80eb07fa3a2c0ae804f044e038c04d8ee108323b6a071c74731f23b4a063c62b110207cc193823504623b8c77a8f09161a3c0a033c62b034a3cd40cc8ec91d66053403340138002054400980b5034a3cd205ac62b033206947598ec900cf040caa987b70fbe019cb52826505220a5c7828edf046207ca033c0370c5618a40478099002a011c73440138002004c76181991d5a040cb1180692c29004e00085d3099a0664009805d8556250c15485cf0bb202ca009c4cd090a00042e98595023a55d425e801300ba019c10a85011f0e1bb4316874880cf03e400084cd0ba612f4aba80610de25402030cf870a2901762ca8ae0802715f42a4809f09ee187a000c05d1e4200047498061002639e408083af0f7a1f343e388b7089a554475f8f230aaa074403480ee80bb004c73c80b51d7e031c72180e500ba3c6c0008e93116e185c0e88f250f9a1634151405d80ce3c6421380c71c86595c0008e93002639e4080805d016a012427184ff1cc2037404880d0819718a4313846f08ad031e06580671e32031c2aa80b5002639e40008e930c2e3afc792858d10be3c6c06f947109fe3982065c0c70aaa004c0e08e78818f004c73c80011d26031c42487c7117202d40338f19100e3c6c00080cb1d25031e0338f19016a201c78d83290056031c793846f00023a4c314862708b2032e2c68192818f02d40338f192d4a099407c80131cf2000474986311daa031c3ef87b7023e0c3c78581630a49031e0098e790c560c9c0f88ee7161a3c2a009c0671e3202d4242862b01c605842bb80ed0026390c26680f901960ca40278ed5005e553cb9e826529a607ccaa580f28027019c78c80e30aee058405a80c700263bdc1398f2708de27f478d4013818e01a40338f1901c615dc0008e9300263c9c2378f1b2cd212ac09c871b0f9e297475f4139816a02c4b4d80931cc20284755401381da038c0b080671e3202d4242862b02721ec4009804f01e609243f38ed50fb6217209cc0c700d203b40338f1901c615dc02e80b5090a000474980490c5618a43f687e101e603d475f8e61012204e43e680130f5a1e0c07f973d065e3c2c20481ce8027038c063806901da004c05a4139816a019c78c848501da038c3f680f301ea398404887e10aee01740008e93009218ac31487a90efe63ac07f82af2e7a3b9c19789f0818f03b4071805d00ce3c6405a848500023a4c02488b702721ea43f280c71dee039c3ca889502e23c9c079801381ea3afc73080132cbe3c6c27681938c2e3c920b8c0ed0283189c0a040c781c605840338f19016a12140008e930c4e1c1407d85631e920914063413981da01740008e93009222dc3c280e51d7d03b60338f1901c6058405a82270ac63bdc11c8231120d038e05a80671e3200047498f2100c2038c72180ed1e4615e478d846d0192212475f87c707fa06ca071c0e300c202d40338f1900023a4c40381931e363afc755846d0a2e0322076c5d301c602b40768ed5027203b476a80671e323c2c47e8061116e1cba09cd57b021a06b2076c0671e3202d424280ed046208cc77b8f0b022703ec34340ed80c222dc0768f2708f61cbc785968700ba019c78c80b5090a00047498049116e4d5c43380db0d0e3bda076c0ed1e163afc030805d016a019c78c80011d26012445b8e2701ca069c09c8f1b068604fc77340ed81c6018402e80671e3202d424280011d26012445b815f0a2209cc75f80db1dee069c0e88f1b04fa1f3a071c061116e15540718e431d7e03940e887d110fa166a071c55500c2000474981931d563afcb3380693209033623685a10191018e07c84cd2dee18cc27e84f505360272030c0b500ce3c6400080e31d25017605a80671e3200047498037007200d4030806300ba39e476a8e4301963c840668555060a038e2c385891e4a1e6478d40cd80ce3c6405a80371cf200e476a80351c86032c07c8627121a121454680510e9d032e07c848502c215dc546804e816b019c78c88b70c4e3c7c75f80b50072018476a98e90fa2210c10388fc816b3c7c75f80ed01963c840338f1900023a4c45b862901c63c940898e79020258540e885550f9a1f3c3e988410fb6218405a80cc8227038c0cd81970c41038e0898e4301c6066c78f8ebf00ce3c640658f2100023a4c45b8e2725d6184c79184b331d21f3c3e881af0e3620842bb810d2e7a0e0448f830702e2)) (q (ReplayFast.packedGroup 6 0x20d43e7806311be39da04cc8272d3639b481e8e50811f12ac04c87051cee39bc07281532be2023a04cce7f013239dc255809b1cdd023eb4d80b11ca2023caaf409b82ae03940e887cf0fa21c6c421950711ea0994b5e8e84813339fc25589051cde0cec73580e50f323a0c0e88587026901b673898951ce5005622480148083093c292804102c639ac73f806788da0322031c705120a39fc0648e6a805718ac13681f30fba1e8c0fc40159c66155400a8e7500562804b7b8e851cfa013423780351cde03940318e770e0a241473f8e6b06761624066406382a608ec831402b9c66005473a8e1d09c639bc03084fb09ee140c2808e7d1ca240bc048802b07da105c73b81530fd500ae07d854d1d0a0ba417386e1044e00aa030c5eb2585005601a84851c3a039c00a8e8500c2018c0338e7d2dee18cc271852b09fe13f427a92f11ca20a140f1831f1cee39bc035c09102a610243f540678472019c29d84e30dd200aa033c46f009a189c370865f115601c40a182fd048e39dc0a98e6e80c700540308e850472039c01a80f50a5a39bc728804701225bdc73e846f00c626fc3d187ad1cee02bc1958265047a58c47394063906a03d47288e6f019655b427681551d06185c73f40619d0a08e4073862b1ce209b40f987dd0f46018402cc0f500b101863158e7103e61f743d187e311561f644208e850c4e018473e846f0196197c271805f8dc2017a030d6a7043e0166c798e508057189c23780cb2616197a00ac0131cde18ac3188e71046207cc20787db1621004e13686311ce10036314862708da115a005c00100160054009800d033e00ac0d28e80805703e42668199033e39b470e84850ba600ac3488695053a134403096a51ca20854013808f0c66011c2718e6f1ce2037c01c953101a21ea408287cd1cd625acaf08e7e8057067c70e84cd01f2017403592ff005639d403195cf12020eec178402b833e39bc07c8e1d00ce39440cc8e6d005639fc2b68451267e586c7398e77055e054c422402b833e38740338e5101f2133402e8059005501ae07c84cd033239b470e80671ca20254023805d0c5618a41328291052e39d4738802b046200e473f81f30fb21dfc07f81052bc239aa033c0f9099a0174b40406385225af431b405d8d3a0a2404e4059833e133407c82970c623a14ac2831f059a39da015c0e1008e133470e862b1ce200e4118805903e60994b5286ed005618dc3258e6f1cfa05549ad4059899a03e43ec88410fb639c401c85952aea4d2c70e84850c52189c31b80591cfa11b422b879309c6050c287805e80b3507c33392f0802b1554009c00d099a0aac1948199128600acb528291077a067c0d28e751cde3a042e7904e801b067c73d400b8002002c2aa800d099a0aac19488070332250c01596a504ca0a4414b83bd034a173c00980150ab223ec763840f1e05005601b862b1e823c1476f8f3d1d92054423680eb046201349ca4013801a133407c81990aaa0ca401596a505220ef40d289430556173c00a8103006e01747648e2f029a004c7c380591cd101762ca800d099a06642aa832900565a9414883bd034a250c15585cf002a0a5c13288070c56189c02e8ec51d763adcc20823100d607cc76687e308de06c202ec00d0aaa0ca401596a5099a250c07c8199055606942e783bd11f60a4400a8103006e0534009840f1c4639747c380598a0a035200ac5551d4e3a848278eb2802718ac3148012801b04e400681991d59003676180370c5618a4081800d1cc6004e02380953036602a006c62b1d8600341328291052e3bec76c96c9046255ba006c1a509a2558c04c80f926be0352005c0010026002c00a80671e6604e400681991d5a040c09087bb1066016473195630956177430b8f3680b3040c01b862b0c52053a00ac0370c5618a40a8800d03323ab408180591e620174775804b002a023c04a955f1cc5017602c8f3108fe054408181210f6e225c715803701f218ac31492e71e7211ec47a8f0d0482010496d8e970c9e01242c38ec3002a3cdc02e808f012a13ec77d84c52c2e398a02ec23901d642da02cc10302a200dc3158629009a16242c280151d2e3cdc04a95eb1cc50036315826505220a5c77d8ed9046222040f98f0d0fbe1edcaae81211d2e03fcb7e400b800213340cc805902a202d42e9805d0b2a054405a85d3099a047425e800b0132035cab1829d2c5e5b02005c15101f20664242862b00165a941328291052e026c4408063001a04843db87df03e608c475380951cb9018e03680370c5618a4076801501fe0404081809e801716540a880b50ba6047425e8029004e023c0a880f90332121401b862b0c52031c07180ef1f3a018c076800b002a01340238e648017054401b800b02063a8472a8eb501be643a076c0370c5618a40368ea902060052063c485006e03e43158629110201b400a810102063aa404fd6fd1d0d01b60258049008e394c72f8dbf1cb5016600084cd03320164b529563004e023c07980ed090a133408f96a480b3000403385d3099a066402e8001052e0a4413285d301f2066402c958300da3b7404d856d0c2e13e42e5809e80db220406387df0f6e01acaa98eb10e8e3aa2035cec70e8e3af202cc00101f213340cc9663076e0ef41448297053a0a4413286272b0601ac7c3957d00be58bc36e80e30dee) (q (ReplayFast.packedGroup 6 0x50c78689c51db208cc01592e71e610196116806c809b3b0c0258f0d00ca013474b406d8c56189c996406582b201940258f0d013a1f343e787e50e3601b204ec15331f101b60258f0d046e039c246862b0c4e23a4afe8ed904ca0cc4124823d009e3bac07a8217055e398a025c48d032a057c2888ead04e6036c07a8ec31df6398c0258e9702165bf2025c047012600d43158629028e01c408287cd0f3e1e0497b95fd0f560b1450c400d8002002c004800d0096391c77d80e71d8606547568caf1d2e051c0314065832a3ab2026c1530812039c0ca8ead00e259ba025c001001600340258e4f1c7e08e400586271c72103c37480650fa2210c32e404b8002002c0068009009a32bc0368035013a065405780e7013e3a7c7448e8708f608e40aa95f31dd20994136804b1d16205c746409f81ce00d4024814b013e3a8445d8eb4813f052c02480e7006a18ac314809300e204143e6878112d6027c76640af9d763a9c74780e512d6028603887cc813f11ec11c8792813b00d477a8f151d2219b475e80e7047211ecb42406d80da065404e8ef51d223af4754814700e21f3407381d0813b15dc0b0832d2e7a00bcbc384cb2c360f9a036cf031d363b1c0738147032a3ac4031c0712cf90136000800b001a00246578001009a16544af40598812054c031404d809a0654036857700b101b60728f031d363ac420480710f9a073a02cc19501ca189c46f87d11086016475a8ea704761ba432e40598f9a01640388e9e80b3054c07280350f9a1f44038886d00b101361a98035032a3a849768ecd1d763b1c744809300e2039c2bb804902921e7c3c280b108de12acb348ec48083013423689be804709b47674015837a5c62009c62b0c4e3c0c76e8e67081209b4169400d801218ac07d800d0026122c0b085631e92089c12280151d9a393c79c8f151de63b8407280350aee065475a809311be01b43e78e9f0fb64c1418381f4802b002400981610ac6008c00a8ec51d8615dc4a44015802a004c0b0848b01f63d2400680411e1a122c07d81611e923bac2b182451db200d40ca8ead012601b474b809b82165782036c04b0c5618a4313834b020a5ea2020c577032a010403689fd1d5d01b60a9857701ca27f4776840d136609ec183930500b33a642219668808327f478740238012005400981610ac6091424580fb1e92003416180231d7a03940ca86171d523c4c4ac806c804711bc11385950d0618ac38387130c4e1a2c0118ec31d7215dc1be82ab032a3a840d18ec90b9e185c76585b70cc202cc452856710821f9443580cb0432085c3ff84ed067e0af2011c035044e03940a9809a802b004c0b08563044e00343138e411c8e15dc71c89fd1c9211bc330840d10862332009c00d0026016400a8e411c96391c724815711ea11ec44b887f0b4a15544fe4015995e00d40118f3b1e1e3a64762847b0cda01240728014804700d40208e891d8e3af4011804911ea027445280dd00e2395c0508ea0810f039404881d10f9a1f3c3d4871b2cbe02c427184ab27cd0106072804103a2021c3e687d100e2210c74d88f51d21027623d8014810f01040e887d11086065475488f51d6101660068e4f1e723d0c78a8157013e3b3402c81591d3e07443e68071032a3ad2038c049006a18ac314808680b33d0c7668157090a03ec7a48ef3032a3ad40e887cd0f7a200402c4013801a004c7278f431e2a00d40ab809d00e2027e0728ecc813b08cc1168ee1138a3bca038c02b00b332bc74f4013801a11bc00980591c82392c47a88a5108203246578e3480b30104237804d006a039402c801500e208bc11a8ee5138a3b4a038c04d08de0054015806d995e3a4202cc0e5006a0164020c15302aa3c42009c0131c7200d40208ec702ae3af2020c04100b302bc788404188de013475e8015847657a447a40139c720374763846f0c52189c75e8e5711ea22944208459019216147449719037e3b2a006c32d082e092ca3440099cf638cc2428035002a0024b34844b1cfa00bc0068e7700263a140208e750e0a241473f8e6f1cd60cec072802b045e08d40364041806a039c7378239008239fc0aa802b2dfa39aa020c23908de01340b18041115601c40a3813d1cd5010611c8140802739ec0068e772cd239f4242862b0c6239c473780e5013a39d4009823103e61f8442387a700b2010204ec4170d510036b348e7d009a00d404e8e75013e39fc2368157018e3a143188a011ce2138c119800d108202d43c240c782ae11b40268035047623d44558071016b0394737409f813a39d4b348e7d006a39bc0728153013e3a14057c23b0135027e12682df1401026e026862701350276b348e7d009a00d431380e7046e39bc0a980991ce218c4742809b88de5a8a04cc40902a608dc031c0e70c5609b40f987db2ca9002671980631cea0024737402b809216240d34009899612ac004871b0f9e00ac7428a811cee093c04c402b8956132c004871b0f9e039c0158e7702a66432015c4ab047200ac738824701332974735815b07cd002607380351c3a541c41381f92d3602c41328e6d1ce2394400486311d0a026473b832b048e284cb17903c813326fc2378e7d011f109cb3c40639c66023c73e8e6f00c639fc3828e7701ca12ac29180990e361f3c46f40639c6639bc07284ab08da148c04c87a30e36) (ReplayFast.packedGroup 6 0x8f4040409388a6227480c40918c320062047c08f05322f0a047c087177e114c00398fb09c61d8c2fc861127925bdc0b69284810f1b5439e861481031964241865480e3351c2ba8db680df0d940209262809701041d681dc80830104322940080830b8c1728041009501b610680311f55007e018801e80d7037c42f40699f7e5d4a026c4090099017634b805c80cf00c422d40658d122d4a031c4992d5501662a08a78809b054c16b404b80ea03a41a7875080830b8c172804100ea10f403b404186da0b8c17e403987462e0201ac2730ac61d42015c0c10d69008eb1795fa802b009c09740139eea3662006c4e30ff1002e00c861e80130d8cc3583328007002c0008009001a012c0018caf0c5600540098023032a3a8471c80710fb218c475b823110b9008e75e815f04e63aea009c015091a004c0158023006a18c4769403582be09cc3188ed0805738fc0898e40804712340728023032a0cb40af851104e63a9c03887cd039e0fb41c8402381ca00e40a3848d1c4a3bd437c827302c23c440438e5f011e3c3c0158589045263947728ea905da18b481e82812c5d004e31580eb004600e4118803504da004c0f987dd0f4601040ca8ea8808312340ca851101ea019201ac049091a18ac3148e41032a0cb40af85111c6e03d40828e31012a1e043d5980f261238f472284112cc1008e01186311c75008e0758147032a018c3188ea2802b3a4471a819502be3a1c1398e891d1e0134009c62b046209b4aac88e88007012c00180131d1205641398ebb0c5608dc71c80cb0c623adc13681f32aae63da009c62b02a6004c71a810b02b209cc71f823701d6102401180151c7a18c42448e3b01ea00e47188047006a1f3c3e887db0f2e07d41839305032a15dc71b8e4b0e8611b427182691c9100d60ac8273013a38fa011c7e50f9a4ec200ac2370c56189c10c8217067e0abc09d8e45037a38c2009c015195e004c0a98e8d045a008c7478409045a00d40a9862b0c4e4ec402087cd1d321f942138217055e59e4729402381ca18acb5e826500460a2c0f98e8a80471f6c3e781d907da1aa200ac01301ca00d40a98631002a008c02c8e8f01f61be405a8e9507e607643e88a55018e3a6202cc6311d160054315826d03e61f743d195ff032a3a1a011c0e5006a054c315815904e6122407a8023032a016413681f30fba1e8caff8065b1e6395202cce5d008e25ac77487cd08da1ea477e8d2b084e138cb6d402382b209cc3188ed11c42039401a8a810fa2295404f4015846601bc745815904e5004e0098227046618c40378e8b10323b72009c1530026008c31880150aee016200ac0e50c563a6c76e815904e6122478180f504da399c0f980912aa9004e02c85771d36056413981951d62024c3188f0300263b7400a826d100a3cb202cc19500b23a1c04d8eb080b3054c02c8e9b02b24c1413983311e063b74204826d062501660a9816104e6026c74795f304da01363188e8a80473a34777810b02b215dc0ca973d04e63a941988ee3004657ca001c04b00ca000c03380e5009a065475280a111bd0136025800300ce01340a4863100b201bc03480e503a21f3c3ed81950c560334753406981ca018a02cc0fb0df202d2026c6310006019c072804d04e6122403780f500b210240348ed71cb20bfc24f40698c5609b40f987db0f9e02c202ccef907e60d0445080ae809b18c40338003009a01a4037806d084e1934b6d930109c601ac02c8e23027d01ae768806b1cb101be11982371da101b60728035029200ac77e80591db501a60b08f0301323b72026c1610c62000c033804d1e5a0fcc1a088a1032a3ac2026c0e5006a052402687d90fb621043e7806f005601a40a49674809b039401a814901022104037804d00da153441083ed0fa2073a063c64d12cd01be03782330192388404fc13f1db5020607280350292207c3e6806d04663b5c1f992f680db0524015804d0a9a0fb41af834100d338a409f8f2a80cf019400181491d7218c475b8233013e02040b08ec700d23aec37c80b51d820d04033881f0fb201b2033ce1f108204fc0338ec480d318c475b862b00d1027e3188eb70c5609cc75d806984da07cc3ec80710195000e71c80651c7a090c09880031c9605842bb801707ce0aac0ca86190c2e17340e398fb1c99000e0328e3d0c6238ec11980391c36052404f8e3f01f61be405a8e450682000c03480df1c620bb41498281009a584c3ec8e491082032205ac41306f5027e70d814901d600ac09f8e48800718a4313809f1c9211b40158589000604da04fce1b027d01960a480650fca1f3404f80b531f238e205ac0650fda02d406380ca819b217475140cb832a3a82063c035009218ac3148093020a1e1a05ac0650fca1f34058c40902924ec204fc09f00ca1f943e68e3f1d76039446f40af832a3a9a04fc0650fce1f6c116862b04e6058404f8e4b1d8e02bc1f6854d04ca0a2c0f98edc815f01943f287cd02924bda04fc0650fca207c3f387db068608b40a4806d809a027c2a6404d8df203ec315826505260a0414581f31c763adc710803501ca00ac76d842725e2192c248404b8c56391c01a804b1e1a013477d82730286056474b8ec301ca01b4775822d068601943f387e50fb6207c04f854d04ca0a2c0f98ed8813f0fb41af406d84e6056474b81611e66))))) (q (q (q (ReplayFast.packedGroup 6 0x15cb6c8023037e56fa011c0210dfa5aa42be803708fa1904003833b00ba01248c291412316429c11c8101275e45c402d86b3004618f2024c021000e0124875928f241e103c11c80eb0a8e016c04f40498042001c0439099223643f4207804908f608e4b0c4087820657dc04390ef242649f407596692cce1624943408788f6021c85f91ff102a59a42c49204810f08e4075805b21b6103c2a3405da1124104847905d205a11ec207823901d6151a02bc6fd00a210f4b54857d006e017402b40378042001c01b803b000a41f4b34933280bb11f429c8537087a1b240228051004258acadf815b1f52293c589813d07fe04541cb835120e6403c8b3910724c205444224057887a5aa42be8021000e0cec02b928f21de462c84792130406103c0eb87cd0fa21ef443e892d250e59a47c293a524f9015e21e802100ae08e411a822f20b1015e010843d010e0cec364847d000e1b8402b820300b60174b71863f0cc611ec04fc47524f1021e0248f4680bb10f4101833b04d619dc9ab87d300ba4e44b64972280bb43ac506920e80b71b84b34826b10de2f6a02bc33b230a32ac8a08fed08f60384b4493910ee659a452b405182be11f417e824700850086010801d0b52174c31285390a6e1acca0a961b00a255d2010c01d0b52174c8cf943f2aea19ec010812b05f900864bc801d810e001c02b82a90bb202cc057801d00b6008430086c88043174c02b80070552176405980af003a016c29b85390c820084b5486c90a22170c2e2957d035601740d44021803a56fc02b80070552176405991090ba602d401080af0a3202ac06385370a72136c02d8463011e19c414780a10b9e06041f2971d24ca496486b895d20ed023e379808e803b02bc29b85390ba6015c00382a90bb202cc05a80cb14021bcc4ed87512f3e16cc30b8073003a027c21685cb003e5e2c8d040cb815e015c00382a90bb202cc06586012f3e1b244ed867b00e5032e05785190042174c02b80070552176405980b52212032c1f482a5018d032e8848599059e0faa063cda31b1e366c6cf84930bf240e2057c057000e0aa42ec80b30ba602bc310860108fa1d1c88480c700820b3c064c3eb083d031e02b80070552176405985d30c4218048848fbc815f00842e98057000e0aa42ec80b3221227ac38187f50192276c2e78181015e031a064c5d30fea1c0c0108057000e0aa42ec80b32212092c063843f094232ca063c5d307c60d4492f84b31f5a03dc03b40218cb6008438180c706a60b0c2e987f513d6015c00382a90bb202cc05a9109019217343008fbc8193176405986ad03020324249875f01961ddc7018d6b190a349c31388c88197340c6cf8d3f05723182064cde31a363564b8f8c76818f196c01085d30fea015c00382a90bb202cc88489db018d008632d8057000e0aa42ec80b30ba614e429b80c90b66185c03a842d00b6276c4f080210b923d241228a1680b714e403a86170e0a016a064c5d300ae001c15485d90166196c88487512d5202ac063d79f1f7902d629586d90bfa54ec30d84a5057e1182055c36d06d602ac17e874708f90086381828f004102c62d88641000e1d1c381853901623db2050c15f0d0e5e2c050406d8bb62e0a02bc06d08fa001c2e9867100da1d4402182470156176c0e1853f0e4e175c2aa8057279259a499982990a7214dc26d80b50c0234546388dd5079a25bc66640b58a724cd42aa867100da1d440478007279214dc26d85d30086091c05585db038614fc393869b2d52015cb349333053218442e780b5169e2e6c2e8896f16c102d60c0835081570db417e87f4811f010c12393c90c82597433a80fb0a6e0aacae784db04fe284a036c057000e15549e4966926660a6499a80430ce216cc2d886170cea35ec26b8581048a01b44e8808f0c0212a42ed8b8301561ddc6e140ab815612841a840ab9fce1ddc3af840d1bba346463a8a250942355a047c67100ae185c2d880070aaa16cc26b829911f61ddcbf04057800e15549e496692666001414c93350d66010c33885d30dc2023c017861f0b2a188429c8073044e082499f8a8d2c360914469973d2bc200740d497fb207a0e141f685db00ae1554b348f51028a174c04784a5038602d44dd81d91dd21f3c3e887d30e36208442188a903ca0d842af83090156113c42b865d251102d62aa85d30be2031c2f985f9016a3762063c5f10aaa174c2eb8dbd016b1294047d7870c3d00762d985390a560bf430b96f1015e016c31c801c80b716cc28786fd051e05b42d885c90e46276c1238b1303da10b200ec0070b5216cc0b6852b05fa185c29c850f015e089c00e81952c3e409c0cc805731f6016c8c49211252242342078fd708de11d43049284803b16c40b68539003a06a4047874509b601141ac408f8c2e001c2d485b302da0bf429c850f015e15bc00e960329720514c7d91891e8a4844948908d247243b481191190406089449989b32cce0d1419e87431246023a00ec5a90a7216c432080b1033e0072058c74509b619ca00ec5a92e3205b430b85b30a72143c003852b05fa02bc11385190ade50dcc7d91891e8a48449488fc121da408c88c8133003a57ccb46881304ce1d0c23a86b105660622057c2450085028614785ce813f1604c1d409d8b6616c42c0868d0c2e5bc204dc3f907f50266b47891e812b) (ReplayFast.packedGroup 6 0x2fca0a8c15902a105560aa8bf502b61dd45f9415b82aa2fd40ad877717d1056e58e86e102b62fac08b985a82b7056c5f8815517ea01045f787310a865ff41e190c11251056e0638b1c82ab05545f4815917e61b5c9518b1c82b321cc58e41558532055204bc181012d055e0bb809682ab1dec5f941518eea2fd20a7c9c313b5053665781c48137026c2cf414b965e2dfc5ac82f72b4d05264418b6c821307a46bc84e11b61019e39e806681c31b3412b837116da3e444a3894b16b20be410987370e520e8ca85939314ea0ae4416882b029208dc3ff889f29920b04a018649021203842c5846f2889050e0a1829916da1a045ae8b490e520a645b686a700221b242f8816d0e76509c17b83a316662da45b186c7146a536415b8b6516c21db45b54143853204045b64095a5625e6c04a414185ee5e4a09fc5410a86336a09ec19d00d904ee57a8f8a8273022c041853a826f0784bb6922c826b17d451541318a5625e2097c6190879048663d8ac31c2d047e3ba8ad0822b1cd42944113914e20c4ae3410d8c260062085c583035e0416266845482070a341ba41018bfe037a07fc4970a8613ca029c05308a204ac093803300a611042bd95d9081503d6096932a81e703044e640ef82e65e12076c49708a617cc48795c681d705d45b640e99b42320c1628c2281cf01d430f40e5af9a222a071c10d0645031e2f1860b0739012e0128d7b05f6009402583950d3a19d2025c671053205d402080251ec2012a058c25309b901f61f7934e80970fa49794025804a0da409494ac804b00941b382fc804b0bec01283350672058c12382fc804b009439d807d01c6012c1f4402582c201ec17d80b128be096c01240b18eae0bec09692f50e4a01f4063945d032e0604218957d01621d2a063c2610716186429980c3035901f60b0848b05f6527c979804b018e14e403e850f0df9031e3a287410666031c37e40e3afce0f7c1ec82fb0eae1864299973702ea543c0d686970d3a1bb206ec24b0c85031e07d95b6816b143c381406d818e01b45c780370aaa17ac0ff8023019602d406bc12b0a1d034601b806d171e031c5c880cd80461c22063c5a9006d01b601b85a90dc23f1c06680370e120d4c063880d00da2e2c2e985d90ebe1d645c1800f169a4ac422481ef063a160a066c06d17162e2494c8b850be6125c01b95030d4e622c4458fdd0cd22e32063c6e100da2e2c06385d9170600dc44c8fc72a064a6432d8b8517122344a498b8c818f2214370806d17163f1c94c8b8531162e22036c03700da031c5c780110bfe1cfa063c06d0bfe01b401b80c70a92077c2e540c78bce00da036cfc7006e177c01b806d170a2e442a487550b5215f4a3f80c70ae21cf42538b892dee2d7c5c684530042008c870923106860d0456240c78e3e00dc011919e80db4acc01bc0c7006e2dc459b806d170e1c9c56594d3171a196c5af8b8905f214fc93a406d966e00dc5b88b870e4e035c0368b21135a28b446d92c127be2d7a01bc0c7006e12845c540c7818e033401b8b8b116a2d345b880c7172203441e98b5e81a30bdc06b8b8700da4b2c5c440cd972200dc5c58a0917122e142fc80cc818f00dc5c585ff28821b5c5c78011292d00de06b8b830d5a2e1c393806d0a82125406e803701a22e240638b4d16be0bd439c94410be21a144d08d0109722e32063c0d1006e03741d994ab086a031c1f0877081a3035c5c18b8701a2086c1cc8b37006e1aec06e85410d3a1b6c36b8b8d171e0c4400895110cb6038c105931f1189038e5c38727169a25d45af40d1806e037406b8b83170e1504393806d11c6238442880d10dbe1b6c36b8b85171a2e3c4e984352956038c5a640d1966e00dc06e875301ae03945a683b32e9e09441f080d081cb035c5c18b8711b6221441485f111c215045c38727291a2e34071d51f16bd00de590803704a62cda01bc0dd01ae2e0c3568b8700da00dc1e18b3704ee034410d839926ea52d4a8c8b8d0c06059cb5b8b8481a3035c5c186ad170e238c46d8f57110a27545c6403781ba038c59080d7170612545c385410d5a1c9c0368b37006e26145af8def171a189c36684230ff65ce432d82c3058e059c5c786fd28b900de2da80d717061ab45c38037043617c44718f5701a1038e59080d7170e1c9c0368b7112e20be45af40dd81ae2e0c24a86ad170e01b45c88b370da203745b8893704ae038c59089ad289662cc99e40e381ae2e1c03680dd16e22cdc5c186ad126e01fc5a6878b1f8d037606e83b31f8e0d6499a873d0ca503767e386b3266a4f9432940d781ae001c5c740d781ba2e145c380e30be2035c5c885ff17164fdc445849717121a9c7ee8def1719038e06b8b91000e2e3c06fc0110d91037606b92991721035e00387631f8d0346a468b8c819b3f1c33893c9000e4cd406584352dee2e0c5c285950b524ccc5c38b8d294e53b44c940cb80461d42063cb870e4e17fc3018b8b170a2e242eb8f7b2fb2222c444889f10d215842ca95110cb619a44688b8c816b2adc5c34087816a021c6cb40b58ef61ddc6f940af8a9e35fa050cc0b0eee30ca04fc5d70bb20aa2047c77b0eea3312043c7751b3101760c5852080b7057cbc540578bb2176c3d740518082107a024c0190c4900de5c593691705008e338847d087a0144b54857d011e11f4364843d00a2)) (q (ReplayFast.packedGroup 6 0x1ddc036816d00de40045b1873916a21ca40bc8ba500c240420bcc5b50bea150ca18861111123d1446540df81be0a645d440df96c6037c5d187390ef601b4ae9944121aa1a0459d8b750be20fbc5d28b5120020e8c39483830cfa53645d38ba10eda2e4a06fc0790dae1da406f8ba880df1dd40378ba882630f6c03c40a989ee171c21480a882471334aa7882481af054c19294e2819b033409185a901ae0ddc09840d78b52008c065919f0bd607fc06b9574819b1dec0918179000e04c46118c27019a33e45108c1d02a22fec2f984c282f31ddc3bd8123009605e40988c23184e30540668cf90e4e620460e4179949e309460b8c290436238443486710196165466a94a682630fb43bd80a082471ddc59882990ef62cba066c1570ef630b45278b2a814f0c04a87409d85b6579414a407d85c2359a025c123014e0e9c1d4839907da04c43b1873b010201f404e80cd0b52012c0f58be0813b029c09880810e7601f404e80cd80460332098c123014e0e9c1d4839907da1d7c3bd8777080205e41d9887103d6339c67085eb0b5219ac098802319da11940d28cd882f32f940258c3282e345447cd90a6824b05e40924123814e0e641c740cd8ebe101c2009150814f048c066878b014e0e7c1f680ae8247029c1d4839f0eee2ff2053c77b019a0e7c1cc8171014e069c0bf8607291a1b24091970d0a0e1654303948d0dee33e45278d5f1ae235dc2ec811482ff01e41f683e0814f05c406683990d7a030410287fd02fe141c2f687530e76029c0d6417f840a181ca20417187520e7c3bd829917f50336066877b183103361f688af0ec60fb446088b503d6027406684b682b7181400541498c6a5bdca42414387a662dc98b413980824f2433894151af6121c3a585390089043600386412792010c3389415090e54043a58359291e0c82079c5a90ac903a612a86af310a176441688e306f21c2c51640d18c8a01e63528078812f2f042ec8b9c80f34dd403c940129d60434074876301e6025c0a48b4502721d7c8fb840501a104e65b680d1178a29c45bf40f3a6ea01e4a0080e901022db420f841d06a60e6453a40e9a80201e45b68079012e4dd44fb816d01d20b0c7c88b7f168a2f045e28ba904ae0ae424b875d0ff5025e39d93d3010101e6b8286910dc253ac086873b002218940a1809701f66314abc836d256a01e204bc6e129d6043400886250272050cb82869b0d2256f439d809701e61d24105863129461b84a75810d0022189439d8749091a5c144fb9865042a2cf40bf40f38dc253ac08680110c4a5c1434e89f72d8603cc1df83bd30ca0dba09cc1432e0a1a74ade86e113ee091c125813901e6025a0a1c73b0f7103b659f8b43168203b459d40e98bfe1dbc3b8871d30e1025e35289f726ea02040088763012e1bdc5968bbf174e2ee41d286ab0be605b451a877b17621cec068800f2a06467c5ab824f06da189439483e729b22e6a04bc9f726ea020404b80e916522de41d282c705722d9a074c08129d6043400889f702b653ac2f8873b26ea025c3b1877b01a2535c312841f04c60d4c1b5836d04460f9c0a183ff144a1d6468781a0812f063c59f8b1916862d0459d85f304aa1aac8254095859203a2040c73b284e288404b87530ec605c436d948d2b8217c406881b117822db404a83b5294a5c3c040942d2b6a4aec09683f0812b2eec39c8ba916b20e9c394843331022ecc5ce82a7012906c63b18a210e7605c436d95c1036905c639d942714421d8c0d88011037a0a9c0da817108fa0b7416c8a010d8506f60088a210ec606f40dac77b01a106c639d94271442025c5dd8b45178a2f045d481b10b2a06d40d981bd87b60ec40b8847d08365744c6241b58e76509c5108ba9012e2f045dd85f3168a0a9c5ce943315f22db20d9c76301a2125c3138b450da617cc59790810a1a226c5d998bd2a0506c624b84530e6a189c2a185f3022a16442ec8875173a358c1538b2e81132bb43a483910112144421e81aa80ab015426f41a799e6069c6ab8775036235540d381b31a760104295870308fa05b43a3985907d601420d8c1b10dee069c6ab8d4b03862bac0c741b3834e1ddc6ab41b1834e355c0d887751aa906c60d38d57164619ac35b41a796e6181c0d096f11aa9068668e887316e500ae1de80c12eba04ac093802b0a620d22084c3b107b2570cc57401d824236c40d38d79073e06846758d3302120f7400e80b32f96382a0d3c121034233ac0d1c3b50095068609081a1185e0c1c0d182a71bb21ab46d883a70e5200840f58e0b0ec202cc47185a90cd604c444f8ded019506962299230834735e40d181ef1b620e6c6d883a70e5220ac407953d1a65068e6d8877b0086385a0d0cdb10346238c3fb82650341068e3bd81a31c2d06860908c2f1b62068464841a38d5e0e9c39480210ec1068635783a7058a094c0cdc6e504e9065e8728afb21b5022e7b88c41079e3462042c72912e101de045808500ee1234a80419381f2122c022410f8eae05d408781c683170ee41cf8210830b18040c2411f863659840f6403980722d6a057c11f015d062630f85630c4105ce2a186d30be62a4c383871503a905c61ed90c081c706b40d7811b01c505ae5ad83ab1661057624b94cb11c6236cc638d6282b750dc31241599ff62f0a0aac0211a2d05460aa81510042) (q (ReplayFast.packedGroup 6 0x16402e87171aee357c08a86f680bb347c69a81151a6101660258d2d1ae232245388e0c806f155401b805901023f4202ccfc707c201e202bc0570ba6175c2ed805917822e741678b7f00c6526c02e90d50db62d140708bc480bb2d641d18bbb17920274398849d168901662aa81650bae174c0919875053e385c6bb87271a62117c39980631c1233a429f83a3028223acc278af11bd5015e02b805d053e05b4031812300b233bc6bf83a3053e384469c870f2f95048e0c286010c1605dc014802d2dc2002cb60817a80b3018c02c8ce91a6235dc70483a331810166393854102461cc42fa8059194a33ec17b83a30cf901662fa87310a821c9ca5f86850cfa0e640588c3907ae0f1c580876502ce0164b8b8cce824734b46b88ce505f21ccc1e982b480bb15540b2405780ae0ec41c78bc10a8202045e483710e4e018c5b68b590e660bd402e868500b253ccc48405796fe018c5ac83a316da2eecc6097cb00ae2f2205dd2b1040202ecacb40fb81f611242f493fa82073ddcb978df281f7111422485e90b5221343a694390a22057c05f84e881cf095435785e9089216a4426811d256207bc39482f713e602b4274815f0b5d02c63f983a3074a2f8a054c6fb02c9018e5828009122d015e1e18078806b53649b48df8803314dca4140098082001600280fb0152006420984152d7a0bac4f08008800b001400c86450826105402485b307d6015c0b680350c41015e07b81030c460cca01ac1bb035900160b680a913da1054209801905f6002401a804905d6036c42a8103295a0f64b8c81bf098e1d5c183864507da0624417959f0c22018c073800500ae564c0588f95024604cc37398fb246904cec7d923a824707643e8882113660d842bf822d0ebe4762058c0b10dce45843af918a816345fc3af915c80af006420a80a9037e104c32283d9295a0bec4f68009006a0624417959f0c22039c00288550206018c17580db2e32131c18383c30586276c215865b0eea015c68c8c75182e02c46ee405787da015c09b8191032e054c0ec87d110420d747c791d30962472a073c73d00ce154ca52400587b22db405489ed082a104c00c82fb001200d44cf8855020606fc4e881890c8a52b4024882f0c22018c0d681670be20bac06d9719098e1d5c18383c307da00145ce805702e204cc0ec87d10faa2084463877d01ce23e43d295930c6223bc475853d026e227c99b85bb06c2230c70940e78b2a2e7402b94ad023a5c641838123086a59a407386bf0f4a23b44758869266e09c42de856a82470fb409b819100ae26cc8128fc324fa13ac94540e78a26410c5ce83ed026e064402b81530ece26cc11691d88153006432280a907660faa00cc41301ce01040b6841501521f244f6801911a6040c1ba824d03621884091863a836305b44698375049a040c0dd81ab2e7a009cb4c976681530b6416e81b48033104c20a89790b5250fc0df86c904e6006409588870056042c25e81af035606c405481bc837f25e4b5e943e81cf191401281c101ce05ac3ba94f081cf191401281c10eba1d7c0b681bf082610541e182c305b20b7412d887701ce01d428c85f115da1d441ca865b02ce07245e48b470d8e1bbc1c782a7117a05644798b9e83931d7c3ba8b6d168a1ccc3688765071e0a9c475815911e62e720e0c645004a05b420a83c30586070416c82dd10ee039c03a85190be21d4432d81c90eea2db45a287330da21d94477889f280617845e241c997922dbc5a386a70d8e1bbc45f932728060dca0e0c41300021914012816d037e10543e485a909de40340ac854303822cc45ad8b6f176a1abc39491650bae4b420e0c77503921cc45ac8b6d0a6a2eca0dfc64507d506f62808a1c836b0104209841510ee01d43648605006a06ecb8b98648207091408141b18d421a7434b84cd050503fe39a80fe834b268c0d28a0307aa28ba0d2c9a307ae0f4452f419b8e3e19cc57640cd800261f2039c073032d02de2908853013b23745e4409b80960c52039c981096a12bc7b540538bd602f405b8052804b01cc0128021034a01b404d81a102da05fa04dc02101961c0c0b686172de224ec1f29167081e47da039c025034a19c406583e100f20332012c025013606d40cd40258362001c32081a500da032c2d4816d036a1c0c29c8073004a027414a874503f63db20dac299019b0694036804b019906c614c809b07320334065819b8df211f2066c007034a01b43bb8b9f0d5a0b0c2d485b30b623ef42c0821b019a2d1c47182530fee066a0c6d5930c49026e0d2806d0ce200840658703051e05b430b852b00e605fcb788241048e27ec1f4809b0c7212940c641a5834a0a6406580411af604e42cc8745285506960d281a10e420ec40d0805105320faa0d2c041284206863a3802282ff289c8a8840f23c905e60208702828717c436440df84aa050a01cc5a90bd21794308861e8007000c2f486e11f8e16a407984491099000e35386e101be1dd47e78b9f001e2d6c394800f16b617ac03784930d8a1b847e385a912f22dbc36482f50be21844a3f82cf101610d45c08039023a000cc3e817910220c5c1a9919f287e1cf432d9039178d05e624986c510a22164c148a530975037e3ba8bbc80df01bc06f8bab0eea2ea43bb806d02da02ac338808c80df037c5d58775175200840038b931746) (ReplayFast.packedGroup 6 0x2db4425873305f200ac5ce8097177614842a194330f1a23c4031989116b21ca4342402b800201bc291847c800300040158fc7005600dc5d980590b6a024c07d8096812700ac5dd808116fe01e41e1800100da012c02c98b33116222c0518b448057000401b802b1b42012c03480950102181ca468d691a4a29c4700402b81f6024c00080c50be2181c4bc851900b2125c0508f550d5a176401586cf1796150c3989433261e5ff444583c310b24de427880af07aa16b2015c0591b6e384402598810e52126c4384001812602a40158001013b037c4bc40018056000402c809d17f635c412e85430e62069c2ec818f2ffa0f5c67d409d8056000402c809d17aa09746398c890bb2150c398898b2ff902762f586cf00b217dc24b825707aa02740708c270a861cc4c2786e311d6059c05897da813b095c2f586cf00b217dc24b825d077a027435685d90e1a059c4bc81ad0a3202b4458409d87aa01642fb81c30a861cc4c2786e311d6059c95692b9260e333a015c059000217dc24b8037184605946b48c8307aa37dca5d8731309e5ff447585d3013e4cdc04e4001853e30cc01b829f1c0a01642f595c300560ef46bf8ddf0d5a176464b86d304ae00045498e10800300dc70280010746126c67740a98126016424b85b5006e2ecc59780b916fe02a45a28bc904ae01e45dd83c30be62db408981670bd600ac5ce809725721ab45238b5881531d8c01b8bb309c601642da80a8818b16a400540b9806e2ecc27180590b6a04c4054c61100c102761de8059006e00acb8b95c91bed024e0668093018a04246338095013a02a45a285a904ca016424b84e30b6a04d47088d7f1a72040c2f5812d296603d42a18255078a5aa4b5a847d26fa093c1b4882502ce02e204ec093019a02a404980cd012a16a404e8b450bd64b4c70840a9992e28845a2409d81260314066810902161b2c04e9503026a02a204ec09d00b1042e04980c5021209941e08001019a016424b810b013b21c439498810139042e357826500f20f0c09a8b7f0296095498c41098096319a066c0c501261322062c0931912024c0628b45053e325a062c0c5012603345a240b1a57202c2066c5a90092033406fd7f502121c7ca8040cd84ca018c0588c4701be063a062c093012b00dc641409380b2125c01b86d3012637dc5d985f3012a0a7c7028731006e0a7c702806302ca337c1d08d68812b1abc13280371b420ba404a804b0eee38143038a211e0e3494c3e8d688127024c06280cd1796024c06280cd09c601642da813502061abc24b877702163ca4477984f07ae342a085c5eb00b21c1c07d8d8b29b20e6405b89790b5204b408540cd80b204d412986af1c2236dc0258d390e7205cc2ec809c818b09940498059177601b43bb8bc92a0606cc054c6691789024e27180590b6a16a4066829f022e040c4bc8519012602a4696873100c6329439483ab07420574c408cfb02aa0f641d8854b030d02a636986af00b2125c39983d7095a1d9442d85d911de23ac0628d63266e4ab438985c12dea059c05483d90d320714657857c8127138c02c85b502061b4c24b8e111a72024c0318e1919de1db439483ab3102377a066c6d30d5e099402c849716da04845e480790e12354c098841116fe02c4066412180b216a427185b50ec6184400540b780960eac09e40098012106a054c0fb034d028e01b8bb300b25f3435680fb1739027601b8e0501f6377a02cc059013a028c054806d006e1bec5d940a9813a016401b812101523682051c3ed00b2027401b80a3061a048403440a380b202dc7e8409d813a028c02c80b78e7600dc0998bb28147027402c80a3006e212c0918bb317762f245bf85490bbe4acc2d4880b0e720be405b97a300de04743b288ef11da227c407815306a60d940a08b5882a700dc5d9919f287e1cf432d88d11789050639483a3062d048e04e8fc682431f0402c409d80b2045c0914059806e02cc5e080590732012c6d7809d1aee0e8c674836528464a7204ec04b1b5e048404e8ce88243012c37f8dae80b32f0402c8d771442028c70b812107ae323a090c12100b22f046bb83d907da05d41d8910322ae05bc3e58b1080b3028c7048739006e02cc0a08e170b52054c36480630be201646744153824205065e08037016604d62d483768147028c69841338bfe23fcad640a381462db2070c0fb299d028e01b87c11a4902761d595c3185901c62a094e080130024210405d8a7e459202cc49d191d015e0d581fb000b1084002841a806f015c01b805900ba1d542f186010c1605dcbca979f0e3a002c051862080bb048402e8db71a161ccc03880e11b2e02746d440e18a82175cc0197fd0f1a0f0c47293792fce302ca658cc2813b05b42fa86050c42319c29183c71b1501c602e8d0b1b6e1ccc09085410bae1c9c6a3807105f22994bfe8c0b1b2e5c0c6c581351b51017609085d700ba02743bb8d7f0e2e384202ec05d013b1ddc69c405d82ea048402e877705d2012c2a085d70e4e5cc4619816d1e0a47cca2583b511b638448b28cee80bb012c2eb9707076e517c38f877719de0224188835502da16cc1b7921c80b300dc0408cf90c0e52340ab80590bae36bc6478e131aee34c46f5878f1c1101660ab83770b2a181ca468cf900b236bc6cb8db3022a36a202cc15706ee1654303948d19f2)))) (q (q (ReplayFast.packedGroup 6 0x3d41f540e380c6038c076812301da018c0d382a90e4e1ddc0108a6502722ffa076c0630281038e3bb8cfe81a705ac068c16d01e903262fa81c28177000400140a190e601ba04fcffd1fb20d0c803409d877a0022049cd731a5e0f4464540918b6216a43a2865711a5021e04e815280f702dc302906f021501e6055805080af18040054029829a032a00fc00b0c02000a005c01f001610b401496e12d826184001401f803e178c0c2861f005a578200fc5e3085a00b43d0861e801717f4c2680b700166134291852d0a4e4e6c39185930bc6255450492b30b660b7c0fe807900ae007c26d8195066d015e0fe87232f16015c12c81ed023e053a03cc5b3309a14b49cd871d00f6182c2938a0925320114064406f82b6000a036c04b07462242033c1a705ee277a02bc3c11ed901560fb81a8802700340094039868e185cb9e81610b4e00e40aa80a88073169c2d58134806717bc06086bd01764ac4224812704020152012cfbb0151006e002800300c61dd43bd86a702ae042455583e31a1a303436382fb04a65cdc00784a1076a05b412f82611b4600746d580872b1200cc2eb91b11e0a084c5498db500ce3662002c8730007015c002802501221464036800300f200e41e180d102621d4c39d92990d021b24037943704c604040a186c5013e467c0498077082204cc3bc81ad005224c40b3801b103a1c94a7a853d01da2c7c80587590142125c556937d034d02860128003253201bc3628057012201b403c873b013e467c2088077012604cc0d681670a3200e408081310ef200a440e86c9003653d4076868116aa2da45bd8383177d027e01c800300da01e402b80250262001434086c90e7602443a9809f08221d3204fc00906d60db407183e701f2030c00a8f6c80af11f401cc0250022000a002c02500da000c03c81310ea61cec00881010d921da4069802500da000c1de800906da0dac1f39299012206b40998105091a578a001c0250eea01b4031800302b2178c1678b8116de2d6c0b98005178e0e0c5a340058cd21adca42949b2dee5eca001c0250eea01b401c8b8100ae16a4002800280cb19a43cd4057804a1dd40bb8bb50bae00e45c087570b6a01b41d880a102da00240d68057013e1d1430886c880730094036816d0eea05dc5ad83a316de0bd439485b5129e254c1f68bbd0e7201945cf81790cfa2ed49a6803882f317c4934863882ef018c036c06d0ef600920b9d2b30005025e35693d68003025c00040818dc20202002c6e10009015e370805680330064000417183420002020c04100010096012800080fb01f4000405980b200020b7c1a3000105663708158820b1b84082400b8dc2002a010c021000102ae055800082d71b847aa402380460002024c6e1009102d605a80008197032c00041659ec200020afc209000105760bc8000800f001c000415b949e00020abc6e10a350556150800082a71b840b240698dc201a20a6d57d00010246370809082971c0400041418dc23d8a09cc78b000104d62c0800082671b8410a41258dc228ca091c3dd000104860ff8000822f35ec00041138b2e0002086c52f0001042e26080008087010c00041098dc25cc2083c50f0001040ea24800081eb616c00040f385fa0002075c107000101460288000811b023400040e1a792000206fc6410001033e3388000819b1bd400040c78de20002062c6d9000102e633c8000816f14ac00040b18a720002057c537000102a6381800081430284370808102ea16a47e38005000502860ba81810dc202045e18bb50a82175c39386a702ce3f1c1d8806316de05b40048b5b05ea016c0d7809f00de5d9424b8889007e53240b58bc7054e12e204fc3b100120dac1b686e1000a168c3a385b10e8a195c7f54095813e02540508021000e025c0638c6318ba05b40d18c650e62616c0ce854318be1ca4bfe9881078602dc9bc8bce8143027c04a876b012e31a204fc0950ed6012c3bb8007191631d4063816d03463244c2d8c3b1fc231fa04bc04107b2430204ac09702ea62c405097f5076202541c9809f014617b47d3838d01aa0532051c3b107265fd4954831907de0e340d68caf1005027ebfa83030c0a027a050c0810a35025e04083d90a3502560be94c4812717a4079401b8c0e006a00cc5a70031021e1da812480b304e4086401f8106007a01bc5d5145500ae2fb84ac800300043bb8059012634e2000c059006e349402c80950056000468f80eb1a160f641d880870bd662c40c19837012d0166049803700b238142d48059012600ac000815b1be5021e302831880b301640498001010e000401b8de5012a02740154059812a00ac302805907b205d4bfa81cb31620c0c067809f8632025e2f68523088d01663bb8059006e368463386d107ae36a42fa989111d64cdca1980fb1b1501962ec86ad0a860bdc1d1876111c21514465862b1d9205a403240958126000402c85b5012a018c04b809f1be6040c6f48cd70e620e8c24e8c7c813f018c015809300b200dc3029269001616a47028df719be0f2c3948c00812f00ac00080371abe35a43028060812b024c01b8069005616a40ad80930002021a049c02b000200dc67c81351bc900ae000806f25323f1c0158b7f000201bc01b8bb30b52001623e83b10a5a149c022800480572f2401b8bb300b216d41b88fc70b52) (ReplayFast.packedGroup 6 0x2362069c067274d033603398688193019c0d240c780ce2f62062c0671591030e0338acc817f019c5fe40bd80ce349a05cc067194d029e0338d36814b019c1f540a380ce3252050c0671ae502660338c8a812b019c673409180ce3482047c06707c5022e0338c3a8113019c697408380ce33f2040c0671af101f60338cea80eb019c648407380ce3852038c0671a6501be0338cd880db019c676406b80ce32d2034c06717c901660338bd680ab019c617405380ce3382023c0671b45010e0338c248077019c6b5403980ce379a01ac0671bf100c60338e02805f019c642402580c6001200dc0b70151005e059975b006900463a2805902da00140088017000a0d9400883b111a602fc021401786ca0dac3a281630e8e010c2d883e70c4202fc469869f09b2105c04c80fd035206e408d811904dd0046002816306d60d9400880170326234c30b8411039a000a008c053000a0d941b58745000200443a38feb008616c400d80392f0e00bc018973d004a1a4c01d86370966083405e8ad2804b523c002949127c2054c86080d90aa1006e3a3896d096a12bc56980f12042006c01d8ad70ce60c2c035802480773cfc3748f00803712bc8108047007625b421b855d1f7632bc0fd830b1e7e006c7804053800a0d940b184170121010e2d880448073076c37486e723f900b606295630946052a014c003000a001c0ba80390eae05b40148caf0352009c065847d019a031c37640278352001caf080272b2a015406180a8805300140b6816f02ea00e43ab80290106036c09080b1072216a4021819b2e7a00b4088818d02c9010e0d480f7022d00b631085a901ea001c000803f00421d5c0cd973d1f1200bc0168111033e1174bc3820d031a2a8c039813703223d2c110840d0a8d00a6002816d01ea001c0b7817500721d5c021956301aa06a40138261014a3ebc014847c808700140ba81c70086033c0654043800a16cc03a8617016a09140214039800a0edc12d807d00de05b40b7800302ea01ec077950f0356035438f8038807f02e42d880ca8067524c000401b828e5f92002c77b0009003667e8d6b00e21bda002c01f00ce31ec006801b0eea00146a4401b810216d400d86a7007e004c3ba8d99054e30340198cc5075628d407d8da28067006c0408775054e00fc6cc84970b6a004c0078da30bae4fdc3c68088801b019c3ba801b00a60dc400682ef0699003601f8d990d4e0034034801b0066014a006c5b50019014e01f83710b6a1a9c3ba8c0d062a36640298da3001b003451a4053803617b400785a9198a11240738582807f006c9b88002803700143ba8001003e007400d8da3007e1764606800f198a532c47185eb0bb230343538c69155604243638253111d00fe00d801f00021a9c01f8775003a2a2c5478da31a92176424a800f00da3314394876111b622146d590e302ce17ac042890b18d100fe00d803f001e1dd46d1403f8eea006c00f8001003a368c6628729092a176468682f5007e1c7c396873d28be36d46d581670c4e150ca3290e2807f0edc05383110d76014c8cf89911d39006e00f80010d4e155439385db0eea31ec24a85411a1a006c04a803f05e6022c17d808f097236d431386c12a3e1cdc0b68d01109e22243ce89a12ea221940e9408b8eea007c63d801b007e0bcc0458d491a1a000424a85550d4e12e4a698db50cb6206c634408b9a1a1504393855500020d3410d84b911c253246da403f812a006c3ba8d0d003e31ec000808b007d025600d87751a1a007c63d85410aaa00041cc83bf0436023c47094e10c5d00fe3ba8d4905f22a3c54585db0e4e00fc0b3816d035636ac042811d0e7215a432384352956023a01fc541092a176c39386a7007e16fc1a68cf51111022e00d87751a1a007c63d8541000212542ed87270aaa517c0b385bf111212e41d98db52a3e023a00dc001003e1dd463d808b181a02541d5808f0036000a044c7750112055a04ac775181a12542ed86a70436236c0ab8aab02121b1c129816d2f59022e6068d0d0bb61c9c6a482f906a225c2044c6c70d4e2aac606810904a605b4782868e8037006cbf340778b5225e42f5804500be213403b40858c5618a475981691d91019e05080028003000c042806700021dec01080571bb205b407a81c31b86033c02c80cb0e7a165408a8ddc810b01bc3bd8067800600040508d8d0112028c0d380010042018c089816d00f2019c6688c1707860212044c003000202846c680a3034e015c353806319a2070c1d1872905ee022415486b72fc237743b0872b11c1022602b80011bb2070c05181a700c6334417b80610be218146e180ff00ca3772000c0030eea038c000876301a6038c3ba816d011623ac3c481750ec602541db97092a1e06b40d5871f2bf600e60448039021d02563ba80e302de0402045c08b07860252045c08b020a02560648094820b038c0ba88eb0f12038c95494c70201025607180950da21d9439881c282031dd43bb8cb717fe0084a65408b81c602543b183d70115028e0ba83d9014503263bb85f1001603246c340e38eea038c03381a70042070c080816d022601e4055879107864b2c15485a9233e50fc09095750256041a080c77503860084080877701c6019c0d38cff1b020f4cc2788eb00da32dc394950882031dd43b180ed01a6000a076c16d00f2)) (q (ReplayFast.packedGroup 6 0x403386ad00961ddc00e8011006a031c014816d0076000c07a80d90072005ca18870701ca00ba008c0070eee003c0008067000a001c025821b11c221a439380cd0022004c2ca8561086a0382009c005019611f40588106802316cc006c43d000e11f400280b70206008401180cb140205fa003c16d000a009c006800f000e0e6400a8011016e02c40578a01234204a434380f313c20372008c47d000a002c0068015000e0e640078027234204b40108029002203bc04784c7238e48948b3925b045a035a006c01b000e0e64009800d035e00140578015016204a40af804e803704bc009c005022d003600a800d0026006a013c0050272005200dc005002a001c09c809a8027004c0028015000e000c02b81390315004e00280150246001c009801b02721d6a00dc005000e0e9400a8727003604e40a8401b800a16d4007800105f21ccc1e98037000617c47ba80b700f600b2009c005001e000400a812319e2350469f85f5078e063a003c005000e007c00280150246006c02380ff01fa0344009401b8002000c0028015001a015c091816d01ea004c00d8d411a7e30246a1401b800a00540918021003612547bd85b926d21e346cd88f10e621c64630401b800a005409180211b4a02ccc608d06802b04f4005c003000a00c406585a9002200cc0288307011a010400d815d01620054c658009032a0514010816d033218f41f6802b03b2009c3e690c920ce3e8c3de800b2c1100ae0028031019616a4008803300a20c1c0468041003605740588015036e632c0048195022605b40108f810c1d009e0028031019616a4008803300a20c1c0468041003605740588015036e632c0048195028a00840b681990c7a044c30683ed03b23f143e98809007a0b540058f4f02760abc11e8f8e801700140108033008200c4065816d0b5200440048307011a006c0ae80b1002a066431e83ed00a2632c0ca814503b21f4c40481130c1a06dc01e82d5004e1f5446387cd0f520bd4136800b1fea08f404f400bacbe001400380010d6200cc01880cb0b52004400483b107320234005805107860fb4010877d0e521d844b8802b11b641d46b6403d800a010431e83ed03b21f54463921120063e6482e90bf0efa0b2c2fc9384804f00140ec87cf0e364e5c80198f31f31005600281130b5216cc0b680df000600549828026802b5fe44ab8015035100ce0148005006600c406585a9002216cc0b6803f00420c1c1e08265026a023c07791f722ce013491240338006001401880cb060e16a40b688d3005216cc01f80f50066043409a808f2bf602d430b81cc8067001401880cb02da03d402b83070b52234c01480110b66001c01088c1243a457c206801324a2185c0549767002a4682018c005019d00960038000801f0014003400d82de0016043802500921dd4069800500aa038c006803b017e020c03580f7031e1ca400786f70c4e1cdc01888b30a860282018c2130c4e094c36380550d4e1fdc3ff98852fda09e4a9f82ba801f094c36380550d4e524c00085d9012e238c46d9885110a1c4ca1885f100c1003601280490eea034c00280550d4e00342e985d9000203ec35c8105005e010c05e803d057202b401897730291003601280490eea034c00280550d4e029400687070e52030405c808b00d2035436382b901d200cc007400d8eea1a9c0028025014a038c02480d30ec2238c46d92c100b20034032800e80b301640738378801b1b0431380550d4e0954c4280fb0001001601280550d4e1dd400283ed0aaa1c9c2a085d702da01b4006837104aa036c1d28a2d12e219fc47088db02020324960837f00b6059c02f97df010a4dc453186b7014d00360028055004a1dd42aa85d70e4e1a9c02e800907320ec43b0806b11c21784006405d80de00140b680550bae1c9c01280490d4e1dd41cc83b1082e1d84041806b01ee3c1446d805d014101be1a9816d00aa175c01280490d4e1dd404380d301c601ac07b82d123e6047409281ae80db01542eb802500921a9c3ba805900d205444818087017d015600f80490eea015403a8253058e01c400186a7000a018c03680d300fa02040788383105a01cc3fb873d04ea07bc33495012e81017e4428775000a0fb42a1988b018601bc0628091010a459202dc0890132240c04a400f8d4e1dd437b80a3001e240c053404980060014031805b00921a9c3ba806d012a028404c809300fd016e03b800500b600042ed80490eea00d2024c0050092016c00085d90bb601dc00f80b2809300140318005077a1a9c3ba807702da021c00480a506da0dac008853f0c3e01242f8851907ce0004001805700be0f0c0dd81ad015a4c3c03e808100fe01d202fc005077a00241b6836b002201242d183e7083a5744500805f2bc50296029803b017a240c0174077800a0ef40b6808712f2018412e800906da0dac2d180772ba203e40d681bb0149021e001806d810e0012007c031001e01b2060c069058e022a02dc0c1077a04242e9825d2eba06b402d80088213018c033c0050041005e0338016801b019c00640ed80ce03b2009c0670025024e0338092820b019c3e2409b80ce026a00ec06700390406033865081ff019c25f40fd80ce284207bc067071103c60338aba81df019c1a840e780ce24a2071c06706b5036e03389e481b3019cbad40d580ce) (q (ReplayFast.packedGroup 3 0x3282004c015000e003c00580130022005c6718ca3016663046584007873200340048006800b0f0c003816d000a01e2007c00500410006356800f000100660028025000e00140068009076203b4008800b0032005c66940198016001c00a8011001a00241d88cad013a2f7c39385db14ca327a006c007000a003400c80a9016202bc0224019800a05c200ac0150022002c0298017800a001c00c85eb015625e42d4919f016203ac0959458802b00440058007000a00840b680790156025405c83c300120e641d897cb00d5004e0038005017500460318006801b001c0028040800f001c2d4800c800f007c0028007001e) (ReplayFast.packedGroup 1 0x18057001200440058017027e002c00b8011002a00640008007001e0014bfe94070e66)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35640 : (runProg 6 (evenMask 217) (s35640,get4 s35640 0) p35640).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3902 := (m.poolC true [21] [1, 2] 0 1 (by decide))
  have Z3906 := (m.poolC true [22] [1, 2] 0 1 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4121 := (m.poolC true [21, 22] [1] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [1] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [5] [48, 60] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [48, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [48, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [48, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [48, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [27] [48, 60] 0 1 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [48, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [33] [48, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [48, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [48, 60] 0 1 (by decide))
  have Z5953 := (m.poolC false [5, 6] [48] 0 0 (by decide))
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
  have Z5961 := (m.poolC false [5, 10] [48] 0 0 (by decide))
  have Z5965 := (m.poolC false [5, 12] [48] 0 0 (by decide))
  have Z5969 := (m.poolC false [5, 15] [48] 0 0 (by decide))
  have Z5973 := (m.poolC false [5, 17] [48] 0 0 (by decide))
  have Z5977 := (m.poolC false [5, 18] [48] 0 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5993 := (m.poolC false [5, 30] [48] 0 0 (by decide))
  have Z5997 := (m.poolC false [5, 33] [48] 0 0 (by decide))
  have Z6001 := (m.poolC false [5, 34] [48] 0 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6021 := (m.poolC false [5, 51] [48] 0 0 (by decide))
  have Z6029 := (m.poolC false [6, 9] [48] 0 0 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6037 := (m.poolC false [6, 12] [48] 0 0 (by decide))
  have Z6041 := (m.poolC false [6, 15] [48] 0 0 (by decide))
  have Z6045 := (m.poolC false [6, 17] [48] 0 0 (by decide))
  have Z6049 := (m.poolC false [6, 18] [48] 0 0 (by decide))
  have Z6053 := (m.poolC false [6, 23] [48] 0 0 (by decide))
  have Z6057 := (m.poolC false [6, 27] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6069 := (m.poolC false [6, 33] [48] 0 0 (by decide))
  have Z6073 := (m.poolC false [6, 34] [48] 0 0 (by decide))
  have Z6081 := (m.poolC false [6, 43] [48] 0 0 (by decide))
  have Z6085 := (m.poolC false [6, 45] [48] 0 0 (by decide))
  have Z6101 := (m.poolC false [9, 10] [48] 0 0 (by decide))
  have Z6105 := (m.poolC false [9, 12] [48] 0 0 (by decide))
  have Z6109 := (m.poolC false [9, 15] [48] 0 0 (by decide))
  have Z6113 := (m.poolC false [9, 17] [48] 0 0 (by decide))
  have Z6117 := (m.poolC false [9, 18] [48] 0 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6137 := (m.poolC false [9, 33] [48] 0 0 (by decide))
  have Z6141 := (m.poolC false [9, 34] [48] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6157 := (m.poolC false [9, 46] [48] 0 0 (by decide))
  have Z6161 := (m.poolC false [9, 51] [48] 0 0 (by decide))
  have Z6169 := (m.poolC false [10, 12] [48] 0 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [48] 0 0 (by decide))
  have Z6177 := (m.poolC false [10, 17] [48] 0 0 (by decide))
  have Z6181 := (m.poolC false [10, 18] [48] 0 0 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6201 := (m.poolC false [10, 33] [48] 0 0 (by decide))
  have Z6205 := (m.poolC false [10, 34] [48] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6225 := (m.poolC false [10, 51] [48] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [48] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [48] 0 0 (by decide))
  have Z6241 := (m.poolC false [12, 18] [48] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [48] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 33] [48] 0 0 (by decide))
  have Z6265 := (m.poolC false [12, 34] [48] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6285 := (m.poolC false [12, 51] [48] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [48] 0 0 (by decide))
  have Z6297 := (m.poolC false [15, 18] [48] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 33] [48] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [48] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [48] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [48] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [48] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 27] [48] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 30] [48] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 33] [48] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 34] [48] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 43] [48] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 45] [48] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 51] [48] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 23] [48] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 27] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 33] [48] 0 0 (by decide))
  have Z6421 := (m.poolC false [18, 34] [48] 0 0 (by decide))
  have Z6429 := (m.poolC false [18, 43] [48] 0 0 (by decide))
  have Z6437 := (m.poolC false [18, 46] [48] 0 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [48] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 33] [48] 0 0 (by decide))
  have Z6465 := (m.poolC false [23, 34] [48] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6485 := (m.poolC false [23, 51] [48] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6505 := (m.poolC false [27, 34] [48] 0 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6525 := (m.poolC false [27, 51] [48] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [30, 34] [48] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [33, 34] [48] 0 0 (by decide))
  have Z6609 := (m.poolC false [33, 43] [48] 0 0 (by decide))
  have Z6613 := (m.poolC false [33, 45] [48] 0 0 (by decide))
  have Z6617 := (m.poolC false [33, 46] [48] 0 0 (by decide))
  have Z6621 := (m.poolC false [33, 51] [48] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 43] [48] 0 0 (by decide))
  have Z6637 := (m.poolC false [34, 45] [48] 0 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6681 := (m.poolC false [43, 51] [48] 0 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h62 h64 h78 h80 h87 h91 h107 h112 h114 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u48 := (R u112 Z2454 112)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u114 Z2974 114) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have u128 := (R u64 Z3264 64)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s35640 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3543,Z6976,(R u1 Z4 1)⟩,⟨(R u114 Z897 114),(R Z4314 u91 91),Z7665,(R u114 Z897 114)⟩,⟨(R u64 Z1619 64),Z5116,(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨(R u112 Z2431 112),Z5779,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨(R u68 Z168 68),Z3730,Z7154,(R u68 Z168 68)⟩,⟨Z1104,Z4450,Z7821,Z1104⟩,⟨(R u68 Z1853 68),(R Z5269 u87 87),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2725 53),Z6153,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3922,Z7347,(R u1 Z389 1)⟩,⟨(R u121 Z1279 121),Z4646,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2011,(R Z5432 u91 91),Z2011,Z2011⟩,⟨(R Z2909 u128 128),Z6472,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4154 u107 107),(R Z7476 u80 80),(R u78 Z635 78)⟩,⟨(R Z1473 u61 61),(R Z4978 u15 15),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R Z2187 u122 122),Z5587,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3319,(R Z6788 u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3583,Z7025,(R u65 Z25 65)⟩,⟨(R Z967 u91 91),(R Z4350 u91 91),Z7695,(R Z967 u91 91)⟩,⟨(R (R Z1658 u80 80) u128 128),Z5152,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R (R u112 (R Z2504 u80 80) 112) u128 128),Z5898,(R (R u112 (R Z2504 u80 80) 112) u128 128),(R (R u112 (R Z2504 u80 80) 112) u128 128)⟩⟩,⟨⟨(R u65 Z212 65),Z3791,(R Z7195 u80 80),(R u65 Z212 65)⟩,⟨Z1124,Z4484,Z1124,Z1124⟩,⟨(R u117 Z1911 117),(R Z5317 u91 91),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2751 117),(R Z6233 u80 80),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4060 u15 15),(R Z7407 u80 80),(R Z462 u14 14)⟩,⟨Z1316,(R Z4908 u15 15),Z1316,Z1316⟩,⟨(R Z2056 u48 48),(R Z5463 u91 91),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u121 Z2940 121),Z6549,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u78 Z696 78),(R (R Z4194 u87 87) u91 91),Z7546,(R u78 Z696 78)⟩,⟨Z1505,(R Z5002 u15 15),Z1505,Z1505⟩,⟨(R Z2266 u60 60),Z5613,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3373,Z6833,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3642,(R Z7078 u80 80),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1004 68),Z4382,Z7736,(R u68 Z1004 68)⟩,⟨(R u114 Z1746 114),(R (R Z5210 u87 87) u91 91),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2623,Z5985,Z2623,Z2623⟩⟩,⟨⟨(R u78 Z274 78),Z3829,Z7235,(R u78 Z274 78)⟩,⟨Z1155,Z4536,Z1155,Z1155⟩,⟨Z1950,Z5347,Z1950,Z1950⟩,⟨(R u53 Z2807 53),(R Z6313 u80 80),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z4092 u15 15),(R Z7430 u80 80),(R (R Z545 u91 91) u107 107)⟩,⟨Z1347,(R (R Z4929 u15 15) u87 87),Z1347,Z1347⟩,⟨(R u57 Z2089 57),(R Z5512 u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u124 Z3086 124),Z6673,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z750,(R Z4224 u87 87),Z7595,Z750⟩,⟨(R Z1548 u126 126),(R Z5032 u15 15),(R Z1548 u126 126),(R Z1548 u126 126)⟩,⟨(R Z2321 u61 61),Z5659,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3425,Z6878,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3692,Z7116,(R u4 Z150 4)⟩,⟨(R u117 Z1069 117),Z4420,Z7787,(R u117 Z1069 117)⟩,⟨(R Z1815 u107 107),(R Z5237 u87 87),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R Z2690 u50 50) u60 60),Z6061,(R (R Z2690 u50 50) u60 60),(R (R Z2690 u50 50) u60 60)⟩⟩,⟨⟨(R u4 Z340 4),Z3876,Z7274,(R u4 Z340 4)⟩,⟨Z1224,(R Z4589 u107 107),Z1224,Z1224⟩,⟨Z1976,Z5381,Z1976,Z1976⟩,⟨Z2859,Z6393,Z2859,Z2859⟩⟩,⟨⟨(R u68 Z587 68),(R Z4130 u91 91),(R Z7451 u80 80),(R u68 Z587 68)⟩,⟨(R Z1420 u60 60),(R (R Z4954 u15 15) u91 91),(R Z1420 u60 60),(R Z1420 u60 60)⟩,⟨Z2157,Z5541,Z2157,Z2157⟩,⟨(R u62 (R Z3183 u61 61) 62),Z6745,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨(R u65 Z840 65),Z4262,Z7636,(R u65 Z840 65)⟩,⟨(R (R Z1600 u87 87) u91 91),Z5078,(R (R Z1600 u87 87) u91 91),(R (R Z1600 u87 87) u91 91)⟩,⟨(R u112 Z2376 112),Z5709,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3495,(R Z6934 u80 80),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3548,Z6995,(R u1 Z8 1)⟩,⟨(R u114 Z905 114),(R Z4318 u91 91),Z7674,(R u114 Z905 114)⟩,⟨Z1623,Z5122,Z1623,Z1623⟩,⟨Z2441,(R Z5792 u107 107),Z2441,Z2441⟩⟩,⟨⟨(R u68 Z172 68),Z3737,Z7163,(R u68 Z172 68)⟩,⟨Z1110,Z4456,Z7830,Z1110⟩,⟨(R u68 Z1860 68),(R (R Z5281 u87 87) u107 107),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2731 53),(R Z6173 u80 80),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u1 Z402 1),(R Z3938 u107 107),Z7367,(R u1 Z402 1)⟩,⟨Z1291,Z4696,Z1291,Z1291⟩,⟨Z2020,(R Z5438 u91 91),Z2020,Z2020⟩,⟨(R u57 Z2917 57),Z6485,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z640,Z4169,(R Z7483 u80 80),Z640⟩,⟨Z1485,(R (R Z4982 u15 15) u107 107),Z1485,Z1485⟩,⟨Z2198,Z5593,Z2198,Z2198⟩,⟨Z3331,Z6800,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3591,Z7042,(R u65 Z29 65)⟩,⟨(R u4 Z973 4),(R Z4356 u91 91),Z7705,(R u4 Z973 4)⟩,⟨(R u65 Z1692 65),(R Z5164 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5918,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u65 Z219 65),Z3797,(R Z7199 u80 80),(R u65 Z219 65)⟩,⟨Z1128,Z4497,Z1128,Z1128⟩,⟨Z1919,Z5327,Z1919,Z1919⟩,⟨(R u53 Z2756 53),Z6249,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4069 u15 15),(R Z7414 u80 80),(R u78 Z478 78)⟩,⟨Z1322,(R (R Z4912 u15 15) u107 107),Z1322,Z1322⟩,⟨Z2062,(R (R Z5473 u91 91) u107 107),Z2062,Z2062⟩,⟨(R u62 (R u57 Z2953 57) 62),Z6564,(R u62 (R u57 Z2953 57) 62),(R u62 (R u57 Z2953 57) 62)⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),(R Z4199 u87 87),Z7568,(R (R u78 Z700 78) u80 80)⟩,⟨(R u62 Z1515 62),(R Z5008 u15 15),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u124 (R u112 Z2280 112) 124),(R Z5621 u107 107),(R u124 (R u112 Z2280 112) 124),(R u124 (R u112 Z2280 112) 124)⟩,⟨Z3382,Z6844,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3651,Z7093,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1012 68),(R Z4388 u107 107),Z7748,(R u68 Z1012 68)⟩,⟨(R u114 Z1755 114),(R (R Z5221 u87 87) u91 91),(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨Z2639,Z6001,Z2639,Z2639⟩⟩,⟨⟨(R Z303 u15 15),Z3835,Z7244,(R Z303 u15 15)⟩,⟨Z1191,Z4549,Z1191,Z1191⟩,⟨Z1961,Z5353,Z1961,Z1961⟩,⟨(R u53 Z2817 53),(R Z6333 u80 80),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4106 u15 15),(R Z7435 u80 80),(R u4 Z554 4)⟩,⟨Z1355,(R (R Z4937 u15 15) u91 91),Z1355,Z1355⟩,⟨(R u121 Z2115 121),Z5520,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R u124 (R Z3099 u122 122) 124) u128 128),(R Z6716 u80 80),(R (R u124 (R Z3099 u122 122) 124) u128 128),(R (R u124 (R Z3099 u122 122) 124) u128 128)⟩⟩,⟨⟨(R Z754 u80 80),(R Z4237 u87 87),Z7602,(R Z754 u80 80)⟩,⟨Z1557,(R Z5053 u15 15),Z1557,Z1557⟩,⟨Z2342,Z5667,Z2342,Z2342⟩,⟨Z3441,Z6892,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3710,Z7125,(R u4 Z154 4)⟩,⟨Z1084,Z4425,Z7794,Z1084⟩,⟨(R u4 Z1822 4),(R Z5246 u87 87),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u124 (R u114 Z2694 114) 124),Z6085,(R u124 (R u114 Z2694 114) 124),(R u124 (R u114 Z2694 114) 124)⟩⟩,⟨⟨(R u4 Z347 4),Z3881,Z7281,(R u4 Z347 4)⟩,⟨(R Z1230 u87 87),(R Z4605 u107 107),(R Z1230 u87 87),(R Z1230 u87 87)⟩,⟨Z1986,Z5393,Z1986,Z1986⟩,⟨(R u64 Z2877 64),Z6412,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨Z618,Z4137,(R Z7458 u80 80),Z618⟩,⟨(R u124 Z1436 124),(R (R Z4958 u15 15) u91 91),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2161,Z5547,Z2161,Z2161⟩,⟨Z3257,Z6756,Z3257,Z3257⟩⟩,⟨⟨(R u65 Z851 65),Z4269,Z7641,(R u65 Z851 65)⟩,⟨(R (R Z1604 u87 87) u91 91),(R Z5089 u91 91),(R (R Z1604 u87 87) u91 91),(R (R Z1604 u87 87) u91 91)⟩,⟨(R u112 Z2385 112),(R Z5721 u107 107),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3501,(R Z6940 u80 80),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3568,Z7006,(R u1 Z14 1)⟩,⟨Z926,(R Z4325 u91 91),Z7682,Z926⟩,⟨Z1633,(R Z5129 u107 107),Z1633,Z1633⟩,⟨(R Z2453 u107 107),(R Z5813 u107 107),(R Z2453 u107 107),(R Z2453 u107 107)⟩⟩,⟨⟨(R u1 Z176 1),Z3749,Z7170,(R u1 Z176 1)⟩,⟨Z1116,Z4468,Z7849,Z1116⟩,⟨Z1871,(R Z5291 u87 87),Z1871,Z1871⟩,⟨(R u117 Z2737 117),Z6189,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z422 65),Z3970,Z7377,(R u65 Z422 65)⟩,⟨Z1305,Z4717,Z1305,Z1305⟩,⟨Z2025,(R Z5444 u91 91),Z2025,Z2025⟩,⟨(R u57 Z2922 57),Z6513,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z651,Z4174,Z7501,Z651⟩,⟨Z1496,(R Z4990 u15 15),Z1496,Z1496⟩,⟨Z2210,(R Z5599 u107 107),Z2210,Z2210⟩,⟨Z3341,Z6819,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3596,Z7056,(R u65 Z33 65)⟩,⟨(R u4 Z982 4),(R Z4368 u91 91),Z7714,(R u4 Z982 4)⟩,⟨(R u65 Z1703 65),Z5186,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u114 Z2602 114),Z5953,(R u114 Z2602 114),(R u114 Z2602 114)⟩⟩,⟨⟨(R Z250 u14 14),Z3803,Z7213,(R Z250 u14 14)⟩,⟨Z1137,Z4510,Z1137,Z1137⟩,⟨Z1937,Z5332,Z1937,Z1937⟩,⟨(R u53 Z2763 53),Z6273,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z493,(R Z4077 u15 15),(R Z7420 u80 80),Z493⟩,⟨Z1331,(R Z4920 u15 15),Z1331,Z1331⟩,⟨(R u112 Z2067 112),(R Z5484 u91 91),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u57 Z3011 57),Z6601,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z742,(R Z4208 u87 87),Z7574,Z742⟩,⟨(R u78 Z1529 78),(R Z5016 u15 15),(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨(R u124 (R u112 Z2285 112) 124),Z5631,(R u124 (R u112 Z2285 112) 124),(R u124 (R u112 Z2285 112) 124)⟩,⟨Z3388,Z6857,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3675,Z7107,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1023,Z4404,Z7763,Z1023⟩,⟨Z1776,(R Z5225 u87 87),Z1776,Z1776⟩,⟨Z2659,Z6029,Z2659,Z2659⟩⟩,⟨⟨(R Z328 u87 87),Z3841,Z7259,(R Z328 u87 87)⟩,⟨Z1202,Z4557,Z1202,Z1202⟩,⟨Z1966,Z5362,Z1966,Z1966⟩,⟨(R u53 Z2821 53),Z6353,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4118 u15 15),(R Z7440 u80 80),(R u4 Z561 4)⟩,⟨Z1367,(R Z4941 u15 15),Z1367,Z1367⟩,⟨(R u121 Z2128 121),Z5524,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R u124 (R Z3104 u122 122) 124) u128 128),Z6731,(R (R u124 (R Z3104 u122 122) 124) u128 128),(R (R u124 (R Z3104 u122 122) 124) u128 128)⟩⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),(R Z4249 u87 87),Z7616,(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨Z1564,(R Z5063 u87 87),Z1564,Z1564⟩,⟨Z2347,(R Z5676 u107 107),Z2347,Z2347⟩,⟨Z3471,Z6899,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3718,Z7139,(R u4 Z158 4)⟩,⟨Z1093,Z4430,Z7801,Z1093⟩,⟨(R u4 Z1831 4),(R Z5250 u87 87),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u124 (R u114 Z2703 114) 124),Z6113,(R u124 (R u114 Z2703 114) 124),(R u124 (R u114 Z2703 114) 124)⟩⟩,⟨⟨(R u68 Z361 68),Z3885,Z7290,(R u68 Z361 68)⟩,⟨Z1234,(R Z4617 u107 107),Z1234,Z1234⟩,⟨Z2001,(R Z5418 u91 91),Z2001,Z2001⟩,⟨Z2891,Z6437,Z2891,Z2891⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4143,(R Z7464 u80 80),(R (R Z623 u14 14) u15 15)⟩,⟨Z1447,(R Z4966 u15 15),Z1447,Z1447⟩,⟨Z2171,(R Z5555 u107 107),Z2171,Z2171⟩,⟨(R Z3261 u128 128),Z6762,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z885,Z4281,Z7647,Z885⟩,⟨Z1611,(R Z5094 u91 91),Z1611,Z1611⟩,⟨Z2401,Z5746,Z2401,Z2401⟩,⟨Z3527,(R Z6944 u80 80),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3575,Z7013,(R u65 Z21 65)⟩,⟨Z941,(R (R Z4334 u91 91) u107 107),Z7690,Z941⟩,⟨(R Z1653 u80 80),Z5138,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u112 Z2491 112),Z5865,(R u112 Z2491 112),(R u112 Z2491 112)⟩⟩,⟨⟨(R u65 Z202 65),Z3784,Z7184,(R u65 Z202 65)⟩,⟨Z1120,Z4476,Z1120,Z1120⟩,⟨(R u117 Z1900 117),(R Z5313 u91 91),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2743 117),Z6205,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4054 u15 15) u87 87),Z7392,(R u65 Z430 65)⟩,⟨Z1312,(R (R Z4904 u15 15) u87 87),Z1312,Z1312⟩,⟨Z2030,(R Z5453 u91 91),Z2030,Z2030⟩,⟨(R (R u57 Z2929 57) u61 61),Z6537,(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u78 Z686 78),Z4186,Z7518,(R u78 Z686 78)⟩,⟨Z1500,(R Z4994 u15 15),Z1500,Z1500⟩,⟨Z2246,Z5607,Z2246,Z2246⟩,⟨Z3355,Z6825,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3633,(R Z7070 u80 80),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z989 4),Z4376,Z7727,(R u4 Z989 4)⟩,⟨(R Z1735 u50 50),(R Z5204 u87 87),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u114 (R Z2609 u113 113) 114),(R Z5969 u80 80),(R u114 (R Z2609 u113 113) 114),(R u114 (R Z2609 u113 113) 114)⟩⟩,⟨⟨(R u78 Z263 78),Z3823,Z7227,(R u78 Z263 78)⟩,⟨Z1151,(R Z4520 u107 107),Z1151,Z1151⟩,⟨Z1945,Z5341,Z1945,Z1945⟩,⟨(R u117 (R u114 Z2785 114) 117),(R Z6297 u80 80),(R u117 (R u114 Z2785 114) 117),(R u117 (R u114 Z2785 114) 117)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4084 u15 15),(R Z7425 u80 80),(R Z518 u15 15)⟩,⟨(R Z1339 u122 122),(R (R Z4925 u15 15) u87 87),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u112 Z2076 112),(R Z5505 u91 91),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u57 Z3015 57),Z6621,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z746,(R (R Z4217 u87 87) u107 107),Z7582,Z746⟩,⟨Z1537,(R (R Z5024 u15 15) u107 107),Z1537,Z1537⟩,⟨(R Z2316 u61 61),Z5653,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3418,Z6867,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3684,Z7111,(R u4 Z145 4)⟩,⟨(R u117 Z1056 117),Z4408,Z7780,(R u117 Z1056 117)⟩,⟨Z1789,(R Z5231 u87 87),Z1789,Z1789⟩,⟨(R Z2665 u113 113),Z6045,(R Z2665 u113 113),(R Z2665 u113 113)⟩⟩,⟨⟨(R Z333 u87 87),Z3868,Z7266,(R Z333 u87 87)⟩,⟨Z1219,Z4576,Z1219,Z1219⟩,⟨Z1972,Z5372,Z1972,Z1972⟩,⟨(R u117 Z2835 117),Z6369,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4122 u87 87),(R Z7445 u80 80),(R u68 Z574 68)⟩,⟨Z1415,(R Z4948 u15 15),Z1415,Z1415⟩,⟨Z2149,Z5532,Z2149,Z2149⟩,⟨(R u64 (R u62 Z3170 62) 64),Z6741,(R u64 (R u62 Z3170 62) 64),(R u64 (R u62 Z3170 62) 64)⟩⟩,⟨⟨(R (R Z784 u14 14) u48 48),(R Z4256 u91 91),Z7628,(R (R Z784 u14 14) u48 48)⟩,⟨Z1582,Z5074,Z1582,Z1582⟩,⟨(R u62 Z2356 62),Z5686,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3488,Z6913,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3725,Z7145,(R u68 Z163 68)⟩,⟨Z1100,Z4437,Z7808,Z1100⟩,⟨(R u4 Z1837 4),(R Z5260 u87 87),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u124 Z2709 124),Z6129,(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨(R u68 Z373 68),Z3902,Z7332,(R u68 Z373 68)⟩,⟨(R u57 Z1248 57),Z4633,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2007,(R Z5426 u91 91),Z2007,Z2007⟩,⟨Z2904,Z6457,Z2904,Z2904⟩⟩,⟨⟨(R u78 Z631 78),Z4148,(R Z7470 u80 80),(R u78 Z631 78)⟩,⟨(R Z1469 u61 61),(R (R Z4970 u15 15) u107 107),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2180,Z5565,Z2180,Z2180⟩,⟨(R u64 Z3273 64),(R Z6783 u80 80),(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩,⟨⟨(R Z890 u50 50),Z4300,Z7657,(R Z890 u50 50)⟩,⟨(R u64 Z1615 64),Z5107,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2418,(R Z5760 u107 107),Z2418,Z2418⟩,⟨Z3534,Z6962,Z3534,Z3534⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3545,Z6978,(R u1 Z5 1)⟩,⟨(R u114 Z899 114),(R Z4315 u91 91),Z7667,(R u114 Z899 114)⟩,⟨Z1620,Z5117,Z1620,Z1620⟩,⟨(R u112 Z2435 112),Z5782,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨(R u68 Z169 68),Z3732,Z7156,(R u68 Z169 68)⟩,⟨Z1105,Z4452,Z7823,Z1105⟩,⟨(R u68 Z1854 68),(R Z5273 u87 87),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2726 53),Z6157,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u1 Z392 1),Z3926,Z7353,(R u1 Z392 1)⟩,⟨(R u121 Z1280 121),Z4648,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2012,(R Z5433 u91 91),Z2012,Z2012⟩,⟨(R Z2910 u128 128),Z6473,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z637,(R Z4156 u107 107),(R Z7477 u80 80),Z637⟩,⟨Z1474,(R Z4979 u15 15),Z1474,Z1474⟩,⟨(R Z2188 u122 122),Z5588,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3321,(R Z6789 u80 80),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3585,Z7031,(R u65 Z26 65)⟩,⟨(R (R Z968 u87 87) u91 91),(R Z4353 u91 91),Z7699,(R (R Z968 u87 87) u91 91)⟩,⟨Z1659,Z5153,Z1659,Z1659⟩,⟨(R (R u112 (R Z2505 u80 80) 112) u128 128),Z5906,(R (R u112 (R Z2505 u80 80) 112) u128 128),(R (R u112 (R Z2505 u80 80) 112) u128 128)⟩⟩,⟨⟨(R u65 Z213 65),Z3792,(R Z7196 u80 80),(R u65 Z213 65)⟩,⟨Z1125,Z4493,Z1125,Z1125⟩,⟨(R u117 Z1913 117),(R Z5319 u91 91),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 (R Z2752 u113 113) 117),Z6237,(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩⟩,⟨⟨(R Z466 u14 14),(R (R Z4061 u15 15) u91 91),(R Z7409 u80 80),(R Z466 u14 14)⟩,⟨Z1317,(R Z4909 u15 15),Z1317,Z1317⟩,⟨(R u112 Z2058 112),(R Z5465 u91 91),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u121 Z2944 121),Z6553,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z697 78),(R (R Z4195 u87 87) u91 91),Z7553,(R u78 Z697 78)⟩,⟨(R u62 Z1507 62),(R (R Z5003 u15 15) u107 107),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R (R Z2267 u48 48) u60 60),Z5616,(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,⟨Z3375,Z6835,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3645,(R Z7080 u80 80),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1006 68),Z4384,Z7738,(R u68 Z1006 68)⟩,⟨Z1749,(R (R Z5212 u87 87) u91 91),Z1749,Z1749⟩,⟨Z2634,Z5989,Z2634,Z2634⟩⟩,⟨⟨Z277,Z3830,Z7236,Z277⟩,⟨Z1182,Z4537,Z1182,Z1182⟩,⟨Z1951,Z5348,Z1951,Z1951⟩,⟨(R u53 Z2808 53),(R Z6317 u80 80),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z546,(R Z4101 u15 15),(R Z7431 u80 80),Z546⟩,⟨Z1349,(R (R Z4932 u15 15) u87 87),Z1349,Z1349⟩,⟨(R u57 Z2095 57),Z5513,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u124 Z3087 124),Z6681,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z751,(R Z4233 u87 87),Z7598,Z751⟩,⟨Z1553,(R Z5035 u15 15),Z1553,Z1553⟩,⟨Z2332,Z5662,Z2332,Z2332⟩,⟨Z3427,Z6879,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3696,Z7121,(R u4 Z151 4)⟩,⟨(R Z1070 u87 87),Z4421,Z7788,(R Z1070 u87 87)⟩,⟨(R Z1816 u107 107),(R (R Z5238 u87 87) u107 107),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R Z2691 u60 60),Z6069,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨(R u4 Z341 4),Z3877,Z7275,(R u4 Z341 4)⟩,⟨Z1226,(R Z4592 u107 107),Z1226,Z1226⟩,⟨Z1977,(R Z5382 u107 107),Z1977,Z1977⟩,⟨(R u64 Z2873 64),Z6401,(R u64 Z2873 64),(R u64 Z2873 64)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4132 u91 91),(R Z7454 u80 80),(R u68 Z592 68)⟩,⟨Z1431,(R (R Z4955 u15 15) u91 91),Z1431,Z1431⟩,⟨Z2158,(R Z5542 u107 107),Z2158,Z2158⟩,⟨Z3211,Z6746,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z843 65),Z4264,Z7637,(R u65 Z843 65)⟩,⟨(R (R Z1601 u87 87) u91 91),Z5084,(R (R Z1601 u87 87) u91 91),(R (R Z1601 u87 87) u91 91)⟩,⟨(R u112 (R u78 Z2378 78) 112),Z5712,(R u112 (R u78 Z2378 78) 112),(R u112 (R u78 Z2378 78) 112)⟩,⟨Z3496,(R Z6935 u80 80),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3550,Z6997,(R u1 Z9 1)⟩,⟨(R u114 Z908 114),(R Z4320 u91 91),Z7675,(R u114 Z908 114)⟩,⟨(R u64 Z1624 64),Z5123,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨Z2442,(R Z5795 u107 107),Z2442,Z2442⟩⟩,⟨⟨(R u68 Z173 68),Z3738,Z7165,(R u68 Z173 68)⟩,⟨Z1113,Z4465,Z7838,Z1113⟩,⟨(R u68 Z1862 68),(R (R Z5284 u87 87) u107 107),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2732 53),Z6177,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z415 65),Z3942,Z7370,(R u65 Z415 65)⟩,⟨Z1299,Z4705,Z1299,Z1299⟩,⟨Z2021,(R Z5439 u91 91),Z2021,Z2021⟩,⟨(R u57 Z2918 57),Z6493,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z641,Z4170,(R Z7484 u80 80),Z641⟩,⟨Z1487,(R Z4983 u15 15),Z1487,Z1487⟩,⟨Z2204,Z5594,Z2204,Z2204⟩,⟨Z3335,Z6802,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3593,Z7048,(R u65 Z30 65)⟩,⟨(R u4 Z976 4),(R Z4365 u91 91),Z7706,(R u4 Z976 4)⟩,⟨(R u65 Z1694 65),Z5167,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5922,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨Z225,Z3799,(R Z7200 u80 80),Z225⟩,⟨Z1132,Z4498,Z1132,Z1132⟩,⟨Z1924,Z5328,Z1924,Z1924⟩,⟨(R u53 Z2757 53),Z6253,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u78 Z479 78),(R Z4072 u15 15),(R Z7416 u80 80),(R u78 Z479 78)⟩,⟨Z1325,(R Z4913 u15 15),Z1325,Z1325⟩,⟨(R u112 Z2064 112),(R (R Z5476 u91 91) u107 107),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u57 Z2956 57),Z6573,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R u78 Z701 78) u80 80),(R Z4200 u87 87),Z7569,(R (R u78 Z701 78) u80 80)⟩,⟨(R u62 Z1518 62),(R Z5011 u15 15),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u112 Z2281 112),(R Z5624 u107 107),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3384,Z6853,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3671,Z7095,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1013 68),Z4389,Z7752,(R u68 Z1013 68)⟩,⟨Z1760,(R Z5222 u87 87),Z1760,Z1760⟩,⟨Z2645,Z6009,Z2645,Z2645⟩⟩,⟨⟨(R Z306 u15 15),Z3837,Z7245,(R Z306 u15 15)⟩,⟨Z1197,Z4550,Z1197,Z1197⟩,⟨Z1962,(R Z5354 u107 107),Z1962,Z1962⟩,⟨(R u53 Z2818 53),(R Z6337 u80 80),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4107 u15 15),(R Z7437 u80 80),(R u4 Z555 4)⟩,⟨Z1358,(R Z4938 u15 15),Z1358,Z1358⟩,⟨(R u121 Z2117 121),Z5521,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R u124 (R Z3100 u122 122) 124) u128 128),Z6719,(R (R u124 (R Z3100 u122 122) 124) u128 128),(R (R u124 (R Z3100 u122 122) 124) u128 128)⟩⟩,⟨⟨(R Z755 u80 80),(R Z4238 u87 87),Z7608,(R Z755 u80 80)⟩,⟨Z1558,(R (R Z5058 u87 87) u91 91),Z1558,Z1558⟩,⟨Z2344,Z5668,Z2344,Z2344⟩,⟨Z3443,Z6895,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3712,Z7126,(R u4 Z155 4)⟩,⟨Z1087,Z4426,Z7797,Z1087⟩,⟨(R u4 Z1825 4),(R Z5247 u87 87),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u124 Z2697 124),Z6101,(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨(R u4 Z351 4),Z3882,Z7283,(R u4 Z351 4)⟩,⟨(R Z1231 u87 87),(R Z4606 u107 107),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z1990,Z5396,Z1990,Z1990⟩,⟨Z2878,Z6417,Z2878,Z2878⟩⟩,⟨⟨Z619,Z4138,(R Z7459 u80 80),Z619⟩,⟨(R u124 Z1438 124),(R (R Z4961 u15 15) u91 91),(R u124 Z1438 124),(R u124 Z1438 124)⟩,⟨Z2162,Z5550,Z2162,Z2162⟩,⟨(R Z3258 u128 128),Z6758,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u65 Z854 65),Z4273,Z7644,(R u65 Z854 65)⟩,⟨(R (R Z1605 u87 87) u91 91),(R Z5091 u91 91),(R (R Z1605 u87 87) u91 91),(R (R Z1605 u87 87) u91 91)⟩,⟨(R u112 (R u78 Z2387 78) 112),Z5728,(R u112 (R u78 Z2387 78) 112),(R u112 (R u78 Z2387 78) 112)⟩,⟨Z3503,(R Z6941 u80 80),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3569,Z7009,(R u1 Z15 1)⟩,⟨Z935,(R Z4329 u91 91),Z7683,Z935⟩,⟨Z1634,Z5130,Z1634,Z1634⟩,⟨(R u112 Z2481 112),Z5828,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R u1 Z180 1),Z3750,Z7176,(R u1 Z180 1)⟩,⟨Z1117,Z4469,Z1117,Z1117⟩,⟨(R u53 Z1874 53),(R Z5303 u87 87),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2739 117),Z6193,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4049 u15 15),Z7384,(R u65 Z424 65)⟩,⟨Z1308,Z4718,Z1308,Z1308⟩,⟨Z2026,(R (R Z5445 u91 91) u107 107),Z2026,Z2026⟩,⟨(R u57 Z2926 57),Z6521,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u78 Z683 78),Z4175,Z7502,(R u78 Z683 78)⟩,⟨Z1497,(R Z4991 u15 15),Z1497,Z1497⟩,⟨Z2215,Z5600,Z2215,Z2215⟩,⟨Z3351,Z6821,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3613,Z7057,(R u65 Z34 65)⟩,⟨(R u4 Z984 4),Z4369,Z7715,(R u4 Z984 4)⟩,⟨(R Z1706 u113 113),Z5189,(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨(R u114 Z2605 114),Z5957,(R u114 Z2605 114),(R u114 Z2605 114)⟩⟩,⟨⟨Z251,Z3805,Z7220,Z251⟩,⟨Z1139,Z4512,Z1139,Z1139⟩,⟨Z1939,Z5336,Z1939,Z1939⟩,⟨(R u117 (R u114 Z2780 114) 117),Z6277,(R u117 (R u114 Z2780 114) 117),(R u117 (R u114 Z2780 114) 117)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4078 u15 15),(R Z7421 u80 80),(R Z514 u15 15)⟩,⟨(R Z1336 u122 122),(R (R (R Z4922 u15 15) u87 87) u91 91),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u112 Z2070 112),(R Z5487 u91 91),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u57 Z3012 57),Z6609,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z743,(R Z4209 u87 87),Z7576,Z743⟩,⟨Z1531,(R Z5017 u15 15),Z1531,Z1531⟩,⟨(R u124 (R u112 Z2287 112) 124),Z5643,(R u124 (R u112 Z2287 112) 124),(R u124 (R u112 Z2287 112) 124)⟩,⟨Z3412,Z6859,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3677,Z7108,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1027 53),Z4405,Z7773,(R u53 Z1027 53)⟩,⟨Z1782,(R (R Z5226 u87 87) u107 107),Z1782,Z1782⟩,⟨(R Z2660 u113 113),Z6033,(R Z2660 u113 113),(R Z2660 u113 113)⟩⟩,⟨⟨Z329,Z3854,Z7261,Z329⟩,⟨Z1203,Z4569,Z1203,Z1203⟩,⟨Z1968,Z5363,Z1968,Z1968⟩,⟨(R u53 Z2822 53),Z6357,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4119 u15 15),(R Z7441 u80 80),(R u4 Z563 4)⟩,⟨Z1394,(R Z4942 u15 15),Z1394,Z1394⟩,⟨(R Z2131 u107 107),Z5527,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6733 u80 80),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u48 48),(R Z4250 u87 87),Z7619,(R (R (R Z781 u14 14) u15 15) u48 48)⟩,⟨Z1566,(R Z5065 u87 87),Z1566,Z1566⟩,⟨Z2348,(R Z5679 u107 107),Z2348,Z2348⟩,⟨Z3472,(R Z6902 u80 80),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3719,Z7141,(R u68 Z160 68)⟩,⟨Z1097,Z4432,Z7804,Z1097⟩,⟨(R u4 Z1833 4),(R Z5254 u87 87),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u114 Z2704 114),Z6117,(R u114 Z2704 114),(R u114 Z2704 114)⟩⟩,⟨⟨(R u68 Z366 68),Z3886,(R Z7295 u80 80),(R u68 Z366 68)⟩,⟨Z1235,(R Z4620 u107 107),Z1235,Z1235⟩,⟨Z2003,(R Z5419 u91 91),Z2003,Z2003⟩,⟨Z2895,Z6441,Z2895,Z2895⟩⟩,⟨⟨(R u78 Z627 78),Z4144,(R Z7466 u80 80),(R u78 Z627 78)⟩,⟨Z1455,(R Z4967 u15 15),Z1455,Z1455⟩,⟨Z2173,(R Z5558 u107 107),Z2173,Z2173⟩,⟨Z3263,Z6767,Z3263,Z3263⟩⟩,⟨⟨(R Z887 u50 50),Z4293,Z7648,(R Z887 u50 50)⟩,⟨Z1612,(R Z5098 u91 91),Z1612,Z1612⟩,⟨Z2412,Z5749,Z2412,Z2412⟩,⟨Z3528,Z6953,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3577,Z7016,(R u65 Z22 65)⟩,⟨Z947,(R (R Z4336 u91 91) u107 107),Z7691,Z947⟩,⟨(R (R Z1655 u80 80) u128 128),Z5143,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R (R u112 Z2501 112) u128 128),Z5874,(R (R u112 Z2501 112) u128 128),(R (R u112 Z2501 112) u128 128)⟩⟩,⟨⟨(R u65 Z206 65),Z3786,(R Z7188 u80 80),(R u65 Z206 65)⟩,⟨Z1121,(R Z4477 u107 107),Z1121,Z1121⟩,⟨(R u117 Z1903 117),(R Z5314 u91 91),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2744 117),Z6213,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4056 u15 15) u87 87),Z7393,(R u65 Z431 65)⟩,⟨Z1313,(R Z4905 u15 15),Z1313,Z1313⟩,⟨Z2033,(R Z5454 u91 91),Z2033,Z2033⟩,⟨(R u121 Z2935 121),Z6541,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u78 Z687 78),Z4188,Z7525,(R u78 Z687 78)⟩,⟨Z1501,(R Z4997 u15 15),Z1501,Z1501⟩,⟨(R (R Z2263 u48 48) u60 60),(R Z5608 u107 107),(R (R Z2263 u48 48) u60 60),(R (R Z2263 u48 48) u60 60)⟩,⟨Z3357,Z6826,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3635,(R Z7071 u80 80),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z990 4),Z4377,Z7728,(R u4 Z990 4)⟩,⟨(R Z1736 u50 50),(R Z5207 u87 87),(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R (R u114 (R Z2610 u113 113) 114) u122 122),Z5973,(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R u114 (R Z2610 u113 113) 114) u122 122)⟩⟩,⟨⟨Z264,Z3826,Z7228,Z264⟩,⟨Z1152,Z4521,Z1152,Z1152⟩,⟨Z1947,Z5342,Z1947,Z1947⟩,⟨(R u117 (R u114 Z2786 114) 117),(R Z6301 u80 80),(R u117 (R u114 Z2786 114) 117),(R u117 (R u114 Z2786 114) 117)⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4085 u15 15) u107 107),(R Z7426 u80 80),(R Z540 u91 91)⟩,⟨(R Z1340 u122 122),(R (R Z4926 u15 15) u87 87),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2079,Z5509,Z2079,Z2079⟩,⟨(R u124 (R u121 Z3026 121) 124),Z6633,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨Z747,(R (R Z4218 u87 87) u107 107),Z7586,Z747⟩,⟨(R u78 Z1538 78),(R (R Z5025 u15 15) u107 107),(R u78 Z1538 78),(R u78 Z1538 78)⟩,⟨(R Z2318 u61 61),(R Z5654 u107 107),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3420,Z6870,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3686,Z7112,(R u4 Z147 4)⟩,⟨(R u117 Z1058 117),Z4417,Z7783,(R u117 Z1058 117)⟩,⟨Z1803,(R Z5234 u87 87),Z1803,Z1803⟩,⟨Z2666,Z6049,Z2666,Z2666⟩⟩,⟨⟨Z334,Z3873,Z7268,Z334⟩,⟨Z1221,Z4585,Z1221,Z1221⟩,⟨Z1973,(R Z5373 u107 107),Z1973,Z1973⟩,⟨(R u117 Z2843 117),Z6373,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4124 u87 87),(R Z7446 u80 80),(R u68 Z580 68)⟩,⟨(R Z1417 u60 60),(R Z4951 u15 15),(R Z1417 u60 60),(R Z1417 u60 60)⟩,⟨Z2151,Z5534,Z2151,Z2151⟩,⟨(R u64 (R u62 Z3171 62) 64),Z6742,(R u64 (R u62 Z3171 62) 64),(R u64 (R u62 Z3171 62) 64)⟩⟩,⟨⟨Z811,Z4257,Z7633,Z811⟩,⟨Z1583,Z5075,Z1583,Z1583⟩,⟨(R u62 Z2365 62),Z5698,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3489,Z6914,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3726,Z7146,(R u68 Z164 68)⟩,⟨Z1101,Z4438,Z7812,Z1101⟩,⟨(R u4 Z1838 4),(R Z5263 u87 87),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u124 Z2710 124),Z6137,(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R u68 Z379 68),(R Z3906 u87 87),Z7337,(R u68 Z379 68)⟩,⟨(R u121 Z1268 121),Z4634,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2008,(R Z5427 u91 91),Z2008,Z2008⟩,⟨(R Z2906 u128 128),Z6461,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u78 Z632 78),Z4149,(R Z7471 u80 80),(R u78 Z632 78)⟩,⟨(R Z1470 u61 61),(R Z4971 u15 15),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R Z2183 u122 122),Z5577,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u64 (R u62 Z3279 62) 64),(R Z6785 u80 80),(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨Z892,Z4309,Z7660,Z892⟩,⟨(R u64 Z1616 64),Z5111,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R (R Z2424 u15 15) u48 48),Z5763,(R (R Z2424 u15 15) u48 48),(R (R Z2424 u15 15) u48 48)⟩,⟨Z3538,Z6964,Z3538,Z3538⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3546,Z6980,(R u1 Z6 1)⟩,⟨Z901,(R Z4316 u91 91),Z7669,Z901⟩,⟨(R u64 Z1621 64),(R Z5118 u107 107),(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨(R u112 Z2436 112),Z5785,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨(R u68 Z170 68),Z3733,Z7159,(R u68 Z170 68)⟩,⟨Z1107,Z4454,Z7827,Z1107⟩,⟨(R u68 Z1857 68),(R Z5276 u87 87),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2728 53),Z6161,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u1 Z398 1),Z3930,Z7356,(R u1 Z398 1)⟩,⟨(R Z1282 u91 91),Z4693,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2013,(R (R Z5434 u91 91) u107 107),Z2013,Z2013⟩,⟨(R Z2911 u128 128),Z6477,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨Z638,Z4157,(R Z7479 u80 80),Z638⟩,⟨Z1476,(R Z4980 u15 15),Z1476,Z1476⟩,⟨Z2194,(R Z5589 u107 107),Z2194,Z2194⟩,⟨Z3323,(R Z6791 u80 80),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3586,Z7032,(R u65 Z27 65)⟩,⟨(R (R Z969 u87 87) u91 91),(R Z4354 u91 91),Z7701,(R (R Z969 u87 87) u91 91)⟩,⟨(R u1 Z1663 1),Z5156,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R u112 (R Z2506 u80 80) 112) u128 128),Z5910,(R (R u112 (R Z2506 u80 80) 112) u128 128),(R (R u112 (R Z2506 u80 80) 112) u128 128)⟩⟩,⟨⟨(R u65 Z214 65),Z3793,(R Z7197 u80 80),(R u65 Z214 65)⟩,⟨Z1126,Z4494,Z1126,Z1126⟩,⟨(R u117 Z1914 117),(R Z5323 u91 91),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2753,Z6241,Z2753,Z2753⟩⟩,⟨⟨(R u78 Z472 78),(R (R Z4064 u15 15) u91 91),(R Z7411 u80 80),(R u78 Z472 78)⟩,⟨Z1319,(R Z4910 u15 15),Z1319,Z1319⟩,⟨Z2059,(R Z5469 u91 91),Z2059,Z2059⟩,⟨(R (R u121 (R Z2945 u113 113) 121) u122 122),Z6557,(R (R u121 (R Z2945 u113 113) 121) u122 122),(R (R u121 (R Z2945 u113 113) 121) u122 122)⟩⟩,⟨⟨(R u78 Z698 78),(R (R Z4196 u87 87) u91 91),Z7562,(R u78 Z698 78)⟩,⟨(R u62 Z1509 62),(R Z5004 u15 15),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R (R Z2268 u48 48) u60 60),(R Z5617 u107 107),(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩,⟨Z3376,Z6836,Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z88,Z3647,Z7083,Z88⟩,⟨(R u68 Z1008 68),(R Z4385 u107 107),Z7742,(R u68 Z1008 68)⟩,⟨(R u114 Z1750 114),(R (R Z5214 u87 87) u91 91),(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨Z2635,Z5993,Z2635,Z2635⟩⟩,⟨⟨Z281,Z3832,Z7238,Z281⟩,⟨Z1184,Z4538,Z1184,Z1184⟩,⟨Z1954,Z5351,Z1954,Z1954⟩,⟨(R u53 Z2809 53),(R Z6321 u80 80),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4104 u15 15),(R Z7432 u80 80),(R u4 Z548 4)⟩,⟨Z1351,(R (R Z4933 u15 15) u87 87),Z1351,Z1351⟩,⟨(R u57 Z2097 57),Z5516,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u124 Z3088 124),Z6689,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R Z752 u80 80),(R Z4234 u87 87),Z7599,(R Z752 u80 80)⟩,⟨Z1554,(R Z5047 u15 15),Z1554,Z1554⟩,⟨Z2334,(R Z5663 u107 107),Z2334,Z2334⟩,⟨Z3428,Z6884,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3707,Z7122,(R u4 Z152 4)⟩,⟨Z1076,Z4422,Z7789,Z1076⟩,⟨(R Z1817 u107 107),(R Z5239 u87 87),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R Z2692 u50 50) u60 60),Z6073,(R (R Z2692 u50 50) u60 60),(R (R Z2692 u50 50) u60 60)⟩⟩,⟨⟨(R u4 Z345 4),Z3878,Z7279,(R u4 Z345 4)⟩,⟨Z1228,(R Z4601 u107 107),Z1228,Z1228⟩,⟨Z1982,(R Z5386 u107 107),Z1982,Z1982⟩,⟨(R u64 Z2874 64),Z6405,(R u64 Z2874 64),(R u64 Z2874 64)⟩⟩,⟨⟨(R Z595 u80 80),Z4134,(R Z7455 u80 80),(R Z595 u80 80)⟩,⟨(R u124 Z1433 124),(R (R Z4956 u15 15) u91 91),(R u124 Z1433 124),(R u124 Z1433 124)⟩,⟨Z2159,Z5543,Z2159,Z2159⟩,⟨(R Z3237 u61 61),(R Z6749 u80 80),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u65 Z845 65),Z4265,Z7639,(R u65 Z845 65)⟩,⟨(R Z1602 u91 91),Z5087,(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨Z2379,Z5713,Z2379,Z2379⟩,⟨Z3498,(R Z6936 u80 80),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3563,Z6999,(R u1 Z12 1)⟩,⟨Z911,(R Z4321 u91 91),Z7676,Z911⟩,⟨(R u64 Z1625 64),Z5126,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨Z2443,(R Z5807 u107 107),Z2443,Z2443⟩⟩,⟨⟨(R u68 Z174 68),Z3739,Z7167,(R u68 Z174 68)⟩,⟨Z1114,Z4466,Z7840,Z1114⟩,⟨(R u68 Z1863 68),(R Z5287 u87 87),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2735 53),Z6181,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z418 65),Z3954,Z7371,(R u65 Z418 65)⟩,⟨Z1300,Z4706,Z1300,Z1300⟩,⟨Z2022,(R Z5442 u91 91),Z2022,Z2022⟩,⟨(R u57 Z2920 57),Z6501,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z644,Z4172,Z7494,Z644⟩,⟨Z1490,(R Z4986 u15 15),Z1490,Z1490⟩,⟨Z2207,Z5597,Z2207,Z2207⟩,⟨Z3337,Z6812,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3594,Z7049,(R u65 Z31 65)⟩,⟨(R u4 Z978 4),(R Z4366 u91 91),Z7708,(R u4 Z978 4)⟩,⟨(R u65 Z1698 65),Z5168,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u114 Z2598 114),Z5934,(R u114 Z2598 114),(R u114 Z2598 114)⟩⟩,⟨⟨Z228,Z3800,Z7202,Z228⟩,⟨Z1134,Z4499,Z1134,Z1134⟩,⟨Z1931,Z5329,Z1931,Z1931⟩,⟨(R u62 (R u53 Z2761 53) 62),Z6261,(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩⟩,⟨⟨(R u78 Z485 78),(R Z4074 u15 15),(R Z7417 u80 80),(R u78 Z485 78)⟩,⟨Z1326,(R Z4916 u15 15),Z1326,Z1326⟩,⟨(R u112 Z2065 112),(R (R Z5477 u91 91) u107 107),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2999,Z6581,Z2999,Z2999⟩⟩,⟨⟨(R (R u78 Z702 78) u80 80),(R Z4202 u87 87),Z7571,(R (R u78 Z702 78) u80 80)⟩,⟨Z1527,(R (R Z5012 u15 15) u107 107),Z1527,Z1527⟩,⟨(R u124 Z2282 124),Z5627,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3385,Z6854,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3672,Z7100,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1015 68),Z4392,Z7755,(R u68 Z1015 68)⟩,⟨Z1765,(R Z5223 u87 87),Z1765,Z1765⟩,⟨Z2649,Z6013,Z2649,Z2649⟩⟩,⟨⟨Z316,Z3839,Z7246,Z316⟩,⟨Z1198,Z4551,Z1198,Z1198⟩,⟨Z1963,Z5355,Z1963,Z1963⟩,⟨(R u53 Z2819 53),(R Z6341 u80 80),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4108 u15 15),(R Z7438 u80 80),(R u4 Z557 4)⟩,⟨Z1363,(R Z4939 u15 15),Z1363,Z1363⟩,⟨(R u121 Z2119 121),Z5522,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u124 (R Z3101 u122 122) 124) u128 128),Z6725,(R (R u124 (R Z3101 u122 122) 124) u128 128),(R (R u124 (R Z3101 u122 122) 124) u128 128)⟩⟩,⟨⟨(R Z756 u80 80),(R Z4239 u87 87),Z7612,(R Z756 u80 80)⟩,⟨Z1560,(R Z5059 u87 87),Z1560,Z1560⟩,⟨Z2345,Z5671,Z2345,Z2345⟩,⟨Z3469,Z6896,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3713,Z7131,(R u4 Z156 4)⟩,⟨Z1088,Z4428,Z7799,Z1088⟩,⟨(R u4 Z1827 4),(R Z5248 u87 87),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u124 Z2700 124),Z6105,(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R u4 Z352 4),Z3883,Z7287,(R u4 Z352 4)⟩,⟨(R Z1232 u87 87),(R Z4607 u107 107),(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨Z1995,Z5411,Z1995,Z1995⟩,⟨(R u64 Z2879 64),Z6421,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4140,(R Z7461 u80 80),(R (R Z620 u14 14) u15 15)⟩,⟨(R u124 Z1439 124),(R (R Z4962 u15 15) u91 91),(R u124 Z1439 124),(R u124 Z1439 124)⟩,⟨Z2164,(R Z5551 u107 107),Z2164,Z2164⟩,⟨(R Z3259 u128 128),Z6760,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R Z859 u113 113),(R Z4277 u107 107),Z7645,(R Z859 u113 113)⟩,⟨Z1606,(R Z5092 u91 91),Z1606,Z1606⟩,⟨(R u112 (R u78 Z2389 78) 112),Z5731,(R u112 (R u78 Z2389 78) 112),(R u112 (R u78 Z2389 78) 112)⟩,⟨Z3505,(R Z6942 u80 80),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3570,Z7010,(R u1 Z18 1)⟩,⟨Z938,(R Z4330 u91 91),Z7685,Z938⟩,⟨Z1637,Z5134,Z1637,Z1637⟩,⟨(R u112 Z2482 112),Z5831,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R u1 Z186 1),Z3756,Z7180,(R u1 Z186 1)⟩,⟨Z1118,Z4472,Z1118,Z1118⟩,⟨(R u53 Z1879 53),(R Z5306 u87 87),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2740 117),Z6197,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4050 u15 15),Z7385,(R u65 Z427 65)⟩,⟨Z1310,Z4719,Z1310,Z1310⟩,⟨Z2027,(R Z5446 u91 91),Z2027,Z2027⟩,⟨(R u57 Z2927 57),Z6525,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 Z684 78),Z4176,Z7506,(R u78 Z684 78)⟩,⟨Z1498,(R Z4992 u15 15),Z1498,Z1498⟩,⟨Z2242,Z5603,Z2242,Z2242⟩,⟨Z3352,Z6822,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3620,Z7066,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z986 4),Z4370,Z7719,(R u4 Z986 4)⟩,⟨Z1712,(R Z5194 u87 87),Z1712,Z1712⟩,⟨(R (R u114 (R Z2607 u113 113) 114) u122 122),Z5961,(R (R u114 (R Z2607 u113 113) 114) u122 122),(R (R u114 (R Z2607 u113 113) 114) u122 122)⟩⟩,⟨⟨(R Z254 u14 14),Z3806,Z7221,(R Z254 u14 14)⟩,⟨Z1141,Z4513,Z1141,Z1141⟩,⟨Z1942,Z5339,Z1942,Z1942⟩,⟨(R u117 Z2782 117),Z6285,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4080 u15 15),(R Z7423 u80 80),(R Z515 u15 15)⟩,⟨(R Z1337 u122 122),(R (R Z4923 u15 15) u87 87),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u112 Z2071 112),(R Z5499 u91 91),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u57 Z3013 57),Z6613,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z744,(R Z4212 u87 87),Z7578,Z744⟩,⟨(R u78 Z1532 78),(R Z5020 u15 15),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2295,Z5646,Z2295,Z2295⟩,⟨Z3413,Z6863,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3682,Z7109,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1032 53),Z4406,Z7778,(R u53 Z1032 53)⟩,⟨Z1787,(R Z5227 u87 87),Z1787,Z1787⟩,⟨(R Z2661 u113 113),Z6037,(R Z2661 u113 113),(R Z2661 u113 113)⟩⟩,⟨⟨(R Z330 u87 87),Z3861,Z7262,(R Z330 u87 87)⟩,⟨Z1207,Z4573,Z1207,Z1207⟩,⟨Z1969,Z5368,Z1969,Z1969⟩,⟨(R u117 Z2833 117),Z6361,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4120 u15 15),(R Z7442 u80 80),(R u4 Z564 4)⟩,⟨Z1395,(R Z4944 u15 15),Z1395,Z1395⟩,⟨Z2136,Z5528,Z2136,Z2136⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6736,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u48 48),(R Z4251 u87 87),Z7620,(R (R (R Z782 u14 14) u15 15) u48 48)⟩,⟨Z1568,(R Z5069 u87 87),Z1568,Z1568⟩,⟨Z2353,Z5682,Z2353,Z2353⟩,⟨Z3473,Z6904,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3721,Z7142,(R u68 Z161 68)⟩,⟨Z1098,(R Z4433 u107 107),Z7805,Z1098⟩,⟨(R u4 Z1834 4),(R Z5257 u87 87),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u124 (R u114 Z2706 114) 124),Z6121,(R u124 (R u114 Z2706 114) 124),(R u124 (R u114 Z2706 114) 124)⟩⟩,⟨⟨(R u68 Z367 68),Z3891,(R Z7301 u80 80),(R u68 Z367 68)⟩,⟨(R u57 Z1239 57),Z4629,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2004,(R Z5421 u91 91),Z2004,Z2004⟩,⟨Z2897,Z6449,Z2897,Z2897⟩⟩,⟨⟨(R u78 Z628 78),Z4145,(R Z7468 u80 80),(R u78 Z628 78)⟩,⟨Z1459,(R Z4968 u15 15),Z1459,Z1459⟩,⟨Z2175,Z5561,Z2175,Z2175⟩,⟨(R u64 (R u62 Z3266 62) 64),(R Z6781 u80 80),(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R Z888 u50 50),Z4297,Z7654,(R Z888 u50 50)⟩,⟨(R u64 Z1613 64),(R Z5101 u91 91),(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨Z2413,(R Z5753 u107 107),Z2413,Z2413⟩,⟨Z3530,Z6955,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3579,Z7018,(R u65 Z23 65)⟩,⟨(R (R Z964 u87 87) u91 91),(R Z4337 u91 91),Z7693,(R (R Z964 u87 87) u91 91)⟩,⟨(R (R Z1656 u80 80) u128 128),Z5144,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u112 (R Z2502 u80 80) 112),Z5882,(R u112 (R Z2502 u80 80) 112),(R u112 (R Z2502 u80 80) 112)⟩⟩,⟨⟨(R u65 Z207 65),Z3787,(R Z7190 u80 80),(R u65 Z207 65)⟩,⟨Z1122,(R Z4480 u107 107),Z1122,Z1122⟩,⟨(R u117 Z1905 117),(R Z5315 u91 91),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2745 117),Z6224,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z440,(R Z4057 u15 15),(R Z7399 u80 80),Z440⟩,⟨Z1314,(R (R Z4906 u15 15) u91 91),Z1314,Z1314⟩,⟨(R Z2052 u48 48),(R (R Z5455 u91 91) u107 107),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z2937 121),Z6544,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u78 Z688 78),(R Z4189 u87 87),Z7533,(R u78 Z688 78)⟩,⟨Z1502,(R Z4998 u15 15),Z1502,Z1502⟩,⟨(R Z2264 u48 48),Z5609,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3359,Z6827,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3639,(R Z7076 u80 80),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z999 68),Z4378,Z7730,(R u68 Z999 68)⟩,⟨Z1743,(R (R Z5208 u87 87) u91 91),Z1743,Z1743⟩,⟨(R (R u114 (R Z2611 u113 113) 114) u122 122),Z5977,(R (R u114 (R Z2611 u113 113) 114) u122 122),(R (R u114 (R Z2611 u113 113) 114) u122 122)⟩⟩,⟨⟨(R u78 Z268 78),Z3827,Z7232,(R u78 Z268 78)⟩,⟨Z1153,Z4524,Z1153,Z1153⟩,⟨Z1948,(R Z5343 u107 107),Z1948,Z1948⟩,⟨(R u117 Z2789 117),(R Z6305 u80 80),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R (R Z543 u91 91) u107 107),(R (R Z4088 u15 15) u107 107),(R Z7427 u80 80),(R (R Z543 u91 91) u107 107)⟩,⟨Z1344,(R (R Z4927 u15 15) u87 87),Z1344,Z1344⟩,⟨Z2083,Z5510,Z2083,Z2083⟩,⟨(R u124 (R u121 Z3027 121) 124),Z6637,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨Z748,(R (R Z4220 u87 87) u107 107),Z7588,Z748⟩,⟨(R u78 Z1540 78),(R (R Z5028 u15 15) u107 107),(R u78 Z1540 78),(R u78 Z1540 78)⟩,⟨(R Z2319 u61 61),Z5655,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3422,Z6872,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3690,Z7114,(R u4 Z148 4)⟩,⟨(R u117 Z1059 117),Z4418,Z7784,(R u117 Z1059 117)⟩,⟨(R Z1813 u107 107),(R Z5235 u87 87),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R Z2688 u50 50) u60 60),Z6053,(R (R Z2688 u50 50) u60 60),(R (R Z2688 u50 50) u60 60)⟩⟩,⟨⟨(R u4 Z335 4),Z3874,Z7269,(R u4 Z335 4)⟩,⟨Z1222,Z4586,Z1222,Z1222⟩,⟨Z1974,Z5374,Z1974,Z1974⟩,⟨(R u117 Z2844 117),Z6381,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z581 68),Z4126,(R Z7447 u80 80),(R u68 Z581 68)⟩,⟨(R Z1418 u60 60),(R (R Z4952 u15 15) u91 91),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2154,Z5537,Z2154,Z2154⟩,⟨(R u64 (R u62 Z3173 62) 64),Z6743,(R u64 (R u62 Z3173 62) 64),(R u64 (R u62 Z3173 62) 64)⟩⟩,⟨⟨(R u1 Z814 1),Z4260,Z7634,(R u1 Z814 1)⟩,⟨Z1589,Z5076,Z1589,Z1589⟩,⟨(R (R Z2370 u14 14) u48 48),Z5701,(R (R Z2370 u14 14) u48 48),(R (R Z2370 u14 14) u48 48)⟩,⟨Z3491,(R Z6932 u80 80),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3727,Z7148,(R u68 Z166 68)⟩,⟨Z1102,Z4440,Z7813,Z1102⟩,⟨(R u68 Z1848 68),(R Z5264 u87 87),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2722 53),Z6141,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z384 u80 80),Z3910,Z7339,(R Z384 u80 80)⟩,⟨(R u121 Z1270 121),Z4636,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2009,(R Z5430 u91 91),Z2009,Z2009⟩,⟨(R Z2907 u128 128),Z6465,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u78 Z633 78),Z4152,(R Z7472 u80 80),(R u78 Z633 78)⟩,⟨(R Z1471 u61 61),(R Z4974 u15 15),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R Z2185 u122 122),Z5580,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u64 (R (R Z3289 u48 48) u60 60) 64),(R Z6786 u80 80),(R u64 (R (R Z3289 u48 48) u60 60) 64),(R u64 (R (R Z3289 u48 48) u60 60) 64)⟩⟩,⟨⟨(R u114 Z894 114),Z4310,Z7661,(R u114 Z894 114)⟩,⟨Z1617,Z5114,Z1617,Z1617⟩,⟨(R u112 Z2429 112),Z5764,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3539,Z6967,Z3539,Z3539⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3547,Z6988,(R u1 Z7 1)⟩,⟨(R u114 Z903 114),(R Z4317 u91 91),Z7671,(R u114 Z903 114)⟩,⟨(R u64 Z1622 64),Z5119,(R u64 Z1622 64),(R u64 Z1622 64)⟩,⟨(R u112 Z2437 112),(R Z5791 u107 107),(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨(R u68 Z171 68),Z3735,Z7161,(R u68 Z171 68)⟩,⟨Z1108,Z4455,Z7828,Z1108⟩,⟨(R u68 Z1859 68),(R (R Z5277 u87 87) u107 107),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2729 53),Z6169,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u1 Z401 1),Z3934,Z7366,(R u1 Z401 1)⟩,⟨Z1288,Z4694,Z1288,Z1288⟩,⟨Z2016,(R Z5435 u91 91),Z2016,Z2016⟩,⟨(R u57 Z2916 57),Z6481,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z639,Z4160,(R Z7481 u80 80),Z639⟩,⟨Z1479,(R Z4981 u15 15),Z1479,Z1479⟩,⟨Z2196,Z5590,Z2196,Z2196⟩,⟨Z3325,Z6799,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3589,(R Z7038 u80 80),(R u65 Z28 65)⟩,⟨Z970,(R Z4355 u91 91),Z7702,Z970⟩,⟨(R u65 Z1689 65),(R Z5161 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5914,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u65 Z218 65),Z3795,(R Z7198 u80 80),(R u65 Z218 65)⟩,⟨Z1127,Z4496,Z1127,Z1127⟩,⟨(R u117 Z1917 117),(R Z5326 u91 91),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u62 (R u53 Z2755 53) 62),Z6245,(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩⟩,⟨⟨(R u78 Z473 78),(R Z4068 u15 15),(R Z7412 u80 80),(R u78 Z473 78)⟩,⟨Z1320,(R Z4911 u15 15),Z1320,Z1320⟩,⟨(R u112 Z2061 112),(R Z5472 u91 91),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u62 (R u57 Z2952 57) 62),Z6561,(R u62 (R u57 Z2952 57) 62),(R u62 (R u57 Z2952 57) 62)⟩⟩,⟨⟨(R (R u78 Z699 78) u80 80),(R Z4197 u87 87),Z7567,(R (R u78 Z699 78) u80 80)⟩,⟨(R u62 Z1513 62),(R Z5007 u15 15),(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R u112 Z2279 112),(R Z5620 u107 107),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3378,Z6842,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3649,Z7088,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1010 68),(R Z4386 u107 107),Z7744,(R u68 Z1010 68)⟩,⟨(R u114 Z1752 114),(R (R Z5218 u87 87) u91 91),(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨Z2637,Z5997,Z2637,Z2637⟩⟩,⟨⟨(R Z302 u15 15),Z3833,Z7242,(R Z302 u15 15)⟩,⟨Z1186,Z4540,Z1186,Z1186⟩,⟨Z1957,Z5352,Z1957,Z1957⟩,⟨(R u53 Z2810 53),(R Z6329 u80 80),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4105 u15 15),(R Z7434 u80 80),(R u4 Z551 4)⟩,⟨Z1352,(R (R Z4936 u15 15) u87 87),Z1352,Z1352⟩,⟨(R u57 Z2102 57),Z5517,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u124 Z3098 124),Z6713,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R Z753 u80 80),(R Z4236 u87 87),Z7601,(R Z753 u80 80)⟩,⟨Z1555,(R Z5050 u15 15),Z1555,Z1555⟩,⟨Z2336,Z5664,Z2336,Z2336⟩,⟨Z3430,Z6889,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3708,Z7124,(R u4 Z153 4)⟩,⟨Z1079,Z4424,Z7791,Z1079⟩,⟨Z1818,(R Z5243 u87 87),Z1818,Z1818⟩,⟨(R u114 Z2693 114),Z6081,(R u114 Z2693 114),(R u114 Z2693 114)⟩⟩,⟨⟨(R u4 Z346 4),Z3880,Z7280,(R u4 Z346 4)⟩,⟨(R Z1229 u87 87),(R Z4604 u107 107),(R Z1229 u87 87),(R Z1229 u87 87)⟩,⟨Z1984,(R Z5389 u107 107),Z1984,Z1984⟩,⟨(R u64 Z2876 64),Z6409,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨Z599,Z4136,(R Z7457 u80 80),Z599⟩,⟨(R u124 Z1435 124),(R (R (R Z4957 u15 15) u91 91) u107 107),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2160,Z5546,Z2160,Z2160⟩,⟨Z3256,Z6752,Z3256,Z3256⟩⟩,⟨⟨(R u65 Z849 65),Z4268,Z7640,(R u65 Z849 65)⟩,⟨(R Z1603 u87 87),(R Z5088 u91 91),(R Z1603 u87 87),(R Z1603 u87 87)⟩,⟨(R u78 Z2381 78),Z5716,(R u78 Z2381 78),(R u78 Z2381 78)⟩,⟨Z3500,(R Z6937 u80 80),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3566,Z7005,(R u1 Z13 1)⟩,⟨Z922,(R Z4324 u91 91),Z7678,Z922⟩,⟨(R u64 Z1626 64),Z5128,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2447,(R Z5810 u107 107),Z2447,Z2447⟩⟩,⟨⟨Z175,Z3741,Z7168,Z175⟩,⟨Z1115,Z4467,Z7844,Z1115⟩,⟨(R u68 Z1864 68),(R Z5288 u87 87),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R (R u53 Z2736 53) u61 61),Z6185,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u65 Z421 65),Z3958,Z7374,(R u65 Z421 65)⟩,⟨Z1302,Z4708,Z1302,Z1302⟩,⟨Z2024,(R Z5443 u91 91),Z2024,Z2024⟩,⟨(R u57 Z2921 57),Z6505,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z645,Z4173,Z7498,Z645⟩,⟨Z1495,(R Z4987 u15 15),Z1495,Z1495⟩,⟨Z2209,Z5598,Z2209,Z2209⟩,⟨Z3339,Z6814,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3595,Z7051,(R u65 Z32 65)⟩,⟨(R u4 Z980 4),(R Z4367 u91 91),Z7712,(R u4 Z980 4)⟩,⟨(R u65 Z1700 65),Z5171,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u114 Z2599 114),Z5938,(R u114 Z2599 114),(R u114 Z2599 114)⟩⟩,⟨⟨(R Z249 u14 14),Z3801,Z7212,(R Z249 u14 14)⟩,⟨Z1135,Z4509,Z1135,Z1135⟩,⟨Z1935,Z5330,Z1935,Z1935⟩,⟨(R u62 (R u53 Z2762 53) 62),Z6265,(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩⟩,⟨⟨Z490,(R Z4076 u15 15),(R Z7419 u80 80),Z490⟩,⟨Z1328,(R Z4917 u15 15),Z1328,Z1328⟩,⟨Z2066,(R (R Z5480 u91 91) u107 107),Z2066,Z2066⟩,⟨(R u57 Z3010 57),Z6592,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R u78 Z704 78) u80 80),(R Z4204 u87 87),Z7572,(R (R u78 Z704 78) u80 80)⟩,⟨Z1528,(R Z5013 u15 15),Z1528,Z1528⟩,⟨(R u124 Z2284 124),Z5628,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3386,Z6856,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3674,Z7105,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1016 68),Z4402,Z7756,(R u68 Z1016 68)⟩,⟨Z1770,(R Z5224 u87 87),Z1770,Z1770⟩,⟨Z2658,Z6021,Z2658,Z2658⟩⟩,⟨⟨Z322,Z3840,Z7251,Z322⟩,⟨Z1200,Z4552,Z1200,Z1200⟩,⟨Z1965,Z5359,Z1965,Z1965⟩,⟨(R u53 Z2820 53),Z6349,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4117 u15 15),(R Z7439 u80 80),(R u4 Z560 4)⟩,⟨Z1364,(R Z4940 u15 15),Z1364,Z1364⟩,⟨(R u121 Z2126 121),(R Z5523 u107 107),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u124 (R Z3102 u122 122) 124),Z6727,(R u124 (R Z3102 u122 122) 124),(R u124 (R Z3102 u122 122) 124)⟩⟩,⟨⟨(R (R Z779 u14 14) u15 15),(R Z4240 u87 87),Z7614,(R (R Z779 u14 14) u15 15)⟩,⟨Z1562,(R Z5060 u87 87),Z1562,Z1562⟩,⟨Z2346,(R Z5672 u107 107),Z2346,Z2346⟩,⟨Z3470,Z6898,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3715,Z7138,(R u4 Z157 4)⟩,⟨Z1090,Z4429,Z7800,Z1090⟩,⟨(R u4 Z1828 4),(R (R Z5249 u87 87) u107 107),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u124 Z2701 124),(R Z6109 u80 80),(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R u4 Z353 4),Z3884,Z7288,(R u4 Z353 4)⟩,⟨(R Z1233 u87 87),(R Z4608 u107 107),(R Z1233 u87 87),(R Z1233 u87 87)⟩,⟨Z1998,Z5414,Z1998,Z1998⟩,⟨Z2882,Z6429,Z2882,Z2882⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4141,(R Z7462 u80 80),(R (R Z622 u14 14) u15 15)⟩,⟨(R Z1441 u91 91),(R (R Z4965 u15 15) u91 91),(R Z1441 u91 91),(R Z1441 u91 91)⟩,⟨Z2167,(R Z5554 u107 107),Z2167,Z2167⟩,⟨(R Z3260 u128 128),Z6761,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z864,(R Z4280 u107 107),Z7646,Z864⟩,⟨(R u64 Z1610 64),(R (R Z5093 u91 91) u107 107),(R u64 Z1610 64),(R u64 Z1610 64)⟩,⟨(R u78 Z2392 78),Z5743,(R u78 Z2392 78),(R u78 Z2392 78)⟩,⟨Z3506,(R Z6943 u80 80),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3574,Z7012,(R u65 Z20 65)⟩,⟨Z940,(R (R Z4333 u91 91) u107 107),Z7689,Z940⟩,⟨Z1643,Z5137,Z1643,Z1643⟩,⟨(R u112 Z2485 112),Z5834,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R u1 Z187 1),Z3763,Z7182,(R u1 Z187 1)⟩,⟨Z1119,Z4473,Z1119,Z1119⟩,⟨(R u53 Z1885 53),(R Z5309 u87 87),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2741 117),Z6201,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4053 u15 15) u87 87),Z7386,(R u65 Z428 65)⟩,⟨Z1311,Z4720,Z1311,Z1311⟩,⟨Z2028,(R Z5450 u91 91),Z2028,Z2028⟩,⟨(R u57 Z2928 57),Z6533,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z685 78),Z4185,Z7508,(R u78 Z685 78)⟩,⟨Z1499,(R (R Z4993 u15 15) u107 107),Z1499,Z1499⟩,⟨Z2244,Z5604,Z2244,Z2244⟩,⟨Z3353,Z6823,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3632,(R Z7068 u80 80),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z987 4),Z4372,Z7720,(R u4 Z987 4)⟩,⟨Z1723,(R Z5195 u87 87),Z1723,Z1723⟩,⟨(R (R u114 (R Z2608 u113 113) 114) u122 122),Z5965,(R (R u114 (R Z2608 u113 113) 114) u122 122),(R (R u114 (R Z2608 u113 113) 114) u122 122)⟩⟩,⟨⟨(R u78 Z262 78),Z3808,Z7224,(R u78 Z262 78)⟩,⟨Z1146,(R Z4517 u107 107),Z1146,Z1146⟩,⟨Z1943,Z5340,Z1943,Z1943⟩,⟨(R u117 Z2783 117),(R Z6293 u80 80),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z517,(R Z4081 u15 15),(R Z7424 u80 80),Z517⟩,⟨(R Z1338 u122 122),(R (R Z4924 u15 15) u87 87),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u112 Z2073 112),(R Z5502 u91 91),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u57 Z3014 57),Z6617,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z745,(R Z4213 u87 87),Z7579,Z745⟩,⟨(R u78 Z1534 78),(R (R Z5021 u15 15) u107 107),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2299,Z5649,Z2299,Z2299⟩,⟨Z3417,Z6865,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3683,Z7110,(R u4 Z144 4)⟩,⟨(R u53 Z1038 53),Z4407,Z7779,(R u53 Z1038 53)⟩,⟨Z1788,(R Z5230 u87 87),Z1788,Z1788⟩,⟨(R Z2663 u113 113),(R Z6041 u80 80),(R Z2663 u113 113),(R Z2663 u113 113)⟩⟩,⟨⟨(R Z332 u87 87),Z3866,Z7263,(R Z332 u87 87)⟩,⟨Z1208,Z4574,Z1208,Z1208⟩,⟨Z1971,Z5369,Z1971,Z1971⟩,⟨(R u117 Z2834 117),Z6365,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4121 u87 87),(R Z7444 u80 80),(R u4 Z566 4)⟩,⟨Z1396,(R Z4947 u15 15),Z1396,Z1396⟩,⟨Z2147,Z5531,Z2147,Z2147⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6740,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R (R Z783 u15 15) u48 48),(R Z4252 u87 87),Z7627,(R (R Z783 u15 15) u48 48)⟩,⟨Z1571,(R Z5072 u87 87),Z1571,Z1571⟩,⟨(R u62 Z2354 62),Z5683,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3475,Z6910,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3722,Z7143,(R u68 Z162 68)⟩,⟨Z1099,(R Z4436 u107 107),Z7806,Z1099⟩,⟨(R u4 Z1836 4),(R Z5258 u87 87),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u124 (R u114 Z2707 114) 124),Z6125,(R u124 (R u114 Z2707 114) 124),(R u124 (R u114 Z2707 114) 124)⟩⟩,⟨⟨(R u68 Z372 68),(R Z3898 u15 15),(R Z7305 u80 80),(R u68 Z372 68)⟩,⟨(R u57 Z1242 57),Z4632,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2005,(R Z5423 u91 91),Z2005,Z2005⟩,⟨Z2901,Z6453,Z2901,Z2901⟩⟩,⟨⟨(R u78 Z629 78),Z4146,(R Z7469 u80 80),(R u78 Z629 78)⟩,⟨Z1464,(R Z4969 u15 15),Z1464,Z1464⟩,⟨Z2177,Z5562,Z2177,Z2177⟩,⟨(R u64 (R u62 Z3268 62) 64),(R Z6782 u80 80),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R Z889 u50 50),Z4298,Z7656,(R Z889 u50 50)⟩,⟨Z1614,Z5102,Z1614,Z1614⟩,⟨Z2415,(R Z5757 u107 107),Z2415,Z2415⟩,⟨Z3531,Z6959,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3581,Z7023,(R u65 Z24 65)⟩,⟨(R Z966 u87 87),(R Z4349 u91 91),Z7694,(R Z966 u87 87)⟩,⟨(R (R Z1657 u80 80) u128 128),Z5149,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R (R u112 (R Z2503 u80 80) 112) u128 128),(R Z5894 u80 80),(R (R u112 (R Z2503 u80 80) 112) u128 128),(R (R u112 (R Z2503 u80 80) 112) u128 128)⟩⟩,⟨⟨(R u65 Z208 65),Z3789,(R Z7191 u80 80),(R u65 Z208 65)⟩,⟨Z1123,Z4481,Z1123,Z1123⟩,⟨(R u117 Z1907 117),(R Z5316 u91 91),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2749 117),Z6225,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4058 u15 15),(R Z7406 u80 80),(R Z461 u14 14)⟩,⟨Z1315,(R Z4907 u15 15),Z1315,Z1315⟩,⟨(R Z2055 u48 48),(R Z5460 u91 91),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u121 Z2938 121),Z6545,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 Z695 78),(R (R Z4193 u87 87) u91 91),Z7536,(R u78 Z695 78)⟩,⟨(R u62 Z1504 62),(R Z5001 u15 15),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R (R Z2265 u48 48) u60 60),Z5612,(R (R Z2265 u48 48) u60 60),(R (R Z2265 u48 48) u60 60)⟩,⟨Z3372,Z6831,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3641,(R Z7077 u80 80),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1002 68),Z4380,Z7735,(R u68 Z1002 68)⟩,⟨(R u114 Z1744 114),(R (R Z5209 u87 87) u91 91),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2613,Z5981,Z2613,Z2613⟩⟩,⟨⟨(R u78 Z269 78),Z3828,Z7234,(R u78 Z269 78)⟩,⟨Z1154,Z4533,Z1154,Z1154⟩,⟨Z1949,Z5344,Z1949,Z1949⟩,⟨Z2806,(R Z6309 u80 80),Z2806,Z2806⟩⟩,⟨⟨(R (R Z544 u91 91) u107 107),(R Z4089 u15 15),(R Z7428 u80 80),(R (R Z544 u91 91) u107 107)⟩,⟨Z1346,(R (R (R Z4928 u15 15) u87 87) u107 107),Z1346,Z1346⟩,⟨(R u57 Z2086 57),Z5511,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3036 121),Z6668,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z749,(R Z4221 u87 87),Z7593,Z749⟩,⟨(R u78 Z1543 78),(R Z5031 u15 15),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R Z2320 u61 61),Z5658,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3424,Z6876,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3691,Z7115,(R u4 Z149 4)⟩,⟨(R u117 Z1067 117),Z4419,Z7785,(R u117 Z1067 117)⟩,⟨Z1814,(R Z5236 u87 87),Z1814,Z1814⟩,⟨(R Z2689 u50 50),Z6057,(R Z2689 u50 50),(R Z2689 u50 50)⟩⟩,⟨⟨(R u4 Z339 4),Z3875,Z7272,(R u4 Z339 4)⟩,⟨Z1223,Z4588,Z1223,Z1223⟩,⟨Z1975,Z5378,Z1975,Z1975⟩,⟨(R u117 Z2846 117),Z6385,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4129 u91 91),(R Z7449 u80 80),(R u68 Z586 68)⟩,⟨(R Z1419 u60 60),(R (R Z4953 u15 15) u91 91),(R Z1419 u60 60),(R Z1419 u60 60)⟩,⟨Z2155,Z5538,Z2155,Z2155⟩,⟨(R u64 (R u62 Z3174 62) 64),Z6744,(R u64 (R u62 Z3174 62) 64),(R u64 (R u62 Z3174 62) 64)⟩⟩,⟨⟨(R u1 Z823 1),Z4261,Z7635,(R u1 Z823 1)⟩,⟨Z1595,Z5077,Z1595,Z1595⟩,⟨(R u112 Z2375 112),Z5704,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3493,(R Z6933 u80 80),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3729,Z7152,(R u68 Z167 68)⟩,⟨Z1103,Z4449,Z7819,Z1103⟩,⟨(R u68 Z1851 68),(R Z5267 u87 87),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2724 53),Z6149,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z387,(R Z3914 u91 91),Z7341,Z387⟩,⟨(R u121 Z1271 121),Z4645,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2010,(R Z5431 u91 91),Z2010,Z2010⟩,⟨Z2908,Z6469,Z2908,Z2908⟩⟩,⟨⟨(R u78 Z634 78),(R Z4153 u107 107),(R Z7475 u80 80),(R u78 Z634 78)⟩,⟨(R Z1472 u61 61),(R Z4975 u15 15),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R Z2186 u122 122),Z5583,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3317,(R Z6787 u80 80),Z3317,Z3317⟩⟩,⟨⟨Z895,Z4312,Z7663,Z895⟩,⟨Z1618,Z5115,Z1618,Z1618⟩,⟨(R u112 Z2430 112),Z5767,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3540,Z6972,Z3540,Z3540⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35640 ok35640)
