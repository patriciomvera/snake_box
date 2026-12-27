import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1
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
private def s26904 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 95666438111278) (lf 90117) (lf 90117)) (node (lf 8412490009117514285188) (lf 1035923578652377134) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8117504253868195217548) (lf 138003474497562) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2056419) (lf 8560172043696106668064) (lf 2056419) (lf 2056419))) (node (node (lf 1138699) (lf 981902375437156438) (lf 1138699) (lf 1138699)) (node (lf 1062946280693907596) (lf 1035947767908483124) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 9002984002601856041108) (lf 124809335210040) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3326217) (lf 990910678028714046) (lf 3326217) (lf 3326217))) (node (node (lf 12013707411) (lf 102258474123292) (lf 12013707411) (lf 12013707411)) (node (lf 1405154423310975000) (lf 963882478765523020) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1826911) (lf 6493974566855176880140) (lf 1826911) (lf 1826911)) (lf 3293511)) (node (node (lf 981886983751221386) (lf 126452159528988) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 8412634141899923931268) (lf 1022399588314824718) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 909411) (lf 990883187419037716) (lf 909411) (lf 909411)) (lf 8925904924))) (node (node (node (lf 1335431) (lf 8926494772) (lf 1335431) (lf 1335431)) (node (lf 1384489) (lf 8043744282121173909550) (lf 1384489) (lf 1384489)) (node (lf 16040845511) (lf 1022435873407041568) (lf 16040845511) (lf 16040845511)) (node (lf 8523800679) (lf 990910676283883556) (lf 8523800679) (lf 8523800679))) (node (node (lf 42334217805837) (lf 119855828041818) (lf 42334217805837) (lf 42334217805837)) (node (lf 105015105872015) (lf 8322416692) (lf 105015105872015) (lf 105015105872015)) (node (lf 135804250415303) (lf 1130517868833275972) (lf 135804250415303) (lf 135804250415303)) (lf 3293461)) (node (node (lf 954846693886673028) (lf 6442893340) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 8389091381) (lf 117655261151318) (lf 8389091381) (lf 8389091381)) (node (lf 1585320401457250336) (lf 1044956069225103372) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3440987)) (node (node (lf 12819112087) (lf 981879282806980652) (lf 12819112087) (lf 12819112087)) (node (lf 4899528773) (lf 1022405086275698708) (lf 4899528773) (lf 4899528773)) (node (lf 2056395) (lf 6789122477532624715798) (lf 2056395) (lf 2056395)) (lf 6442680327))) (node (node (node (lf 1105927) (lf 954865384510095418) (lf 1105927) (lf 1105927)) (node (lf 12416524453) (lf 102258474139700) (lf 12416524453) (lf 12416524453)) (node (lf 14027432137) (lf 1022439172210409508) (lf 14027432137) (lf 14027432137)) (node (lf 1908953) (lf 8191291208715307974694) (lf 1908953) (lf 1908953))) (node (node (lf 1187983) (lf 126452763689062) (lf 1187983) (lf 1187983)) (node (lf 11879702701) (lf 119854284357686) (lf 11879702701) (lf 11879702701)) (node (lf 103971162662587912732344344) (lf 1022439175163199568) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3178789)) (node (node (lf 5972893719) (lf 112156629106716) (lf 5972893719) (lf 5972893719)) (node (lf 1564847) (lf 125352647884896) (lf 1564847) (lf 1564847)) (node (lf 130307766132933) (lf 7674593210272011567118) (lf 130307766132933) (lf 130307766132933)) (lf 3539303)) (node (node (lf 999887088542466190) (lf 8043744281021662281772) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 15638012101) (lf 1022401787874983958) (lf 15638012101) (lf 15638012101)) (node (lf 15906676909) (lf 8191291199919214952470) (lf 15906676909) (lf 15906676909)) (lf 9060728860))) (node (node (node (lf 79791760605869320014184452) (lf 954875280114745420) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12550758539) (lf 981896874993221684) (lf 12550758539) (lf 12550758539)) (node (lf 14698569875) (lf 1022431476434206768) (lf 14698569875) (lf 14698569875)) (node (lf 14093884496544902398014) (lf 8191327243009885143088) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10805715087) (lf 94565516541980) (lf 10805715087) (lf 10805715087)) (node (lf 29140480991253) (lf 963872582355566650) (lf 29140480991253) (lf 29140480991253)) (node (lf 12765696388194831515674) (lf 1130531064717836382) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3211577)) (node (node (lf 14564139161) (lf 117656066375708) (lf 14564139161) (lf 14564139161)) (node (lf 14161600707) (lf 1022399588180606988) (lf 14161600707) (lf 14161600707)) (node (lf 8781695141208057757862) (lf 999920073085534222) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3375485)) (node (node (lf 2617548835) (lf 837765192095268910) (lf 2617548835) (lf 2617548835)) (node (lf 1679437) (lf 1130525562327777302) (lf 1679437) (lf 1679437)) (node (lf 974965) (lf 999920073890840602) (lf 974965) (lf 974965)) (lf 94566926499884)))) (node (node (node (node (lf 286727) (lf 8925921332) (lf 286727) (lf 286727)) (node (lf 1368103) (lf 7527109347266800336942) (lf 1368103) (lf 1368103)) (node (lf 8707854109071898083468) (lf 1022407286104293408) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1728691) (lf 990910676015448096) (lf 1728691) (lf 1728691))) (node (node (lf 2885902347) (lf 1035945570965700694) (lf 2885902347) (lf 2885902347)) (node (lf 34637904994343) (lf 125351037239348) (lf 34637904994343) (lf 34637904994343)) (node (lf 52232775721031) (lf 1022424880303865918) (lf 52232775721031) (lf 52232775721031)) (node (lf 3260685) (lf 8560226106682844512324) (lf 3260685) (lf 3260685))) (node (node (lf 14161207443) (lf 119852807651356) (lf 14161207443) (lf 14161207443)) (node (lf 4228341787) (lf 112158642667596) (lf 4228341787) (lf 4228341787)) (node (lf 69825364451415) (lf 7231862344203410636812) (lf 69825364451415) (lf 69825364451415)) (lf 3244369)) (node (node (lf 15944730714125) (lf 8456732700) (lf 15944730714125) (lf 15944730714125)) (node (lf 1630279) (lf 1022413881966198798) (lf 1630279) (lf 1630279)) (node (lf 109412288176133264657432618) (lf 7674674278363839266836) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 8925921308))) (node (node (node (lf 1335443) (lf 112159112134710) (lf 1335443) (lf 1335443)) (node (lf 7046766631) (lf 8412697177994545545262) (lf 7046766631) (lf 7046766631)) (node (lf 1071978771065159878) (lf 1022439171941974048) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 7986798647) (lf 7674638259462424887334) (lf 7986798647) (lf 7986798647))) (node (node (lf 81000834017453136398098436) (lf 126452763508832) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 8781505959783715651726) (lf 963872580610506806) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 135804116066455) (lf 1130525565414785092) (lf 135804116066455) (lf 135804116066455)) (lf 3227927)) (node (node (lf 10256632912558071889926) (lf 8321941532) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 3557138461) (lf 1035945570361720918) (lf 3557138461) (lf 3557138461)) (node (lf 827491) (lf 5903633721598635327502) (lf 827491) (lf 827491)) (lf 3375457)) (node (node (lf 14966841505) (lf 94566321913900) (lf 14966841505) (lf 14966841505)) (node (lf 5436416069) (lf 1022413882368851988) (lf 5436416069) (lf 5436416069)) (node (lf 1941613) (lf 7305658333195195957270) (lf 1941613) (lf 1941613)) (lf 125353386082332))) (node (node (node (lf 581639) (lf 102263641866298) (lf 581639) (lf 581639)) (node (lf 15637881001) (lf 8456159284) (lf 15637881001) (lf 15637881001)) (node (lf 5839167571) (lf 1022421580158320678) (lf 5839167571) (lf 5839167571)) (node (lf 1108019664322756792) (lf 8191183127821809025072) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 1187857) (lf 8926511216) (lf 1187857) (lf 1187857)) (node (lf 11879686289) (lf 125352782102582) (lf 11879686289) (lf 11879686289)) (node (lf 12691792317210304249880) (lf 124809335472216) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3309861)) (node (node (lf 3825475609) (lf 963886874261880860) (lf 3825475609) (lf 3825475609)) (node (lf 1564857) (lf 8456732768) (lf 1564857) (lf 1564857)) (node (lf 9003074085041039229092) (lf 8191147080333092323342) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3408241)) (node (node (lf 999903581216882830) (lf 963864886713696300) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 5167996939) (lf 1022407285433204758) (lf 5167996939) (lf 5167996939)) (node (lf 8523751535) (lf 8560289131788860375062) (lf 8523751535) (lf 8523751535)) (lf 918828890909671468))) (node (node (node (lf 1646727) (lf 1035940073407561804) (lf 1646727) (lf 1646727)) (node (lf 3288702989) (lf 116554675683380) (lf 3288702989) (lf 3288702989)) (node (lf 12544308434414017740820) (lf 124809335144496) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3195139) (lf 990899682509619256) (lf 3195139) (lf 3195139))) (node (node (lf 11879456909) (lf 95661135872028) (lf 11879456909) (lf 11879456909)) (node (lf 3557072917) (lf 981886981670387770) (lf 3557072917) (lf 3557072917)) (node (lf 122610245066907) (lf 990869992742436876) (lf 122610245066907) (lf 122610245066907)) (lf 3391803)) (node (node (lf 50031738707979) (lf 119854284357660) (lf 50031738707979) (lf 50031738707979)) (node (lf 55531042086981) (lf 1022408384273760268) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129454243941) (lf 7969669061156398088212) (lf 62129454243941) (lf 62129454243941)) (lf 3473789)) (node (node (lf 11476983971) (lf 981880382318608430) (lf 11476983971) (lf 11476983971)) (node (lf 12249124497688531337228) (lf 1022407285701640218) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 974931) (lf 990883188224344096) (lf 974931) (lf 974931)) (lf 95661135872005)))) (node (node (node (node (lf 548875) (lf 116553870114823) (lf 548875) (lf 548875)) (node (lf 88859811120682653817520134) (lf 837765194645454894) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14966988999) (lf 1022421579755667488) (lf 14966988999) (lf 14966988999)) (node (lf 8389566549) (lf 7010555471708161441828) (lf 8389566549) (lf 8389566549))) (node (node (lf 11476770955) (lf 117656804884566) (lf 11476770955) (lf 11476770955)) (node (lf 91277957943850287122169894) (lf 8456503348) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 47834326425623) (lf 1022435875420307518) (lf 47834326425623) (lf 47834326425623)) (node (lf 3244303) (lf 990910679236673616) (lf 3244303) (lf 3244303))) (node (node (lf 1220629) (lf 7516618780) (lf 1220629) (lf 1220629)) (node (lf 105015911276699) (lf 116556689178708) (lf 105015911276699) (lf 105015911276699)) (node (lf 1827035) (lf 990893082486964236) (lf 1827035) (lf 1827035)) (lf 3424599)) (node (node (lf 2214830101) (lf 7527055302971760164908) (lf 2214830101) (lf 2214830101)) (node (lf 98531217821732469624815622) (lf 1022425976594284558) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941707) (lf 8191237155624174780436) (lf 1941707) (lf 1941707)) (lf 102258473926663))) (node (node (node (lf 106501) (lf 8926265398) (lf 106501) (lf 106501)) (node (lf 3825606697) (lf 95665833902126) (lf 3825606697) (lf 3825606697)) (node (lf 1071978771065127054) (lf 1022413883442593828) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 16577781975) (lf 990893084231794726) (lf 16577781975) (lf 16577781975))) (node (node (lf 774698310208405636) (lf 8926494816) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 62125695688749) (lf 102262903357494) (lf 62125695688749) (lf 62125695688749)) (node (lf 9076770979996205891734) (lf 1022435875957178438) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3162395)) (node (node (lf 118207768879251) (lf 963872580610506780) (lf 118207768879251) (lf 118207768879251)) (node (lf 1423205655862673436) (lf 119854284406874) (lf 1423205655862673436) (lf 1423205655862673436)) (node (lf 1859779) (lf 990874390923231246) (lf 1859779) (lf 1859779)) (lf 3514795)) (node (node (lf 12819062927) (lf 94566456148012) (lf 12819062927) (lf 12819062927)) (node (lf 7047094345) (lf 1022425976996937748) (lf 7047094345) (lf 7047094345)) (node (lf 7584194605) (lf 990893083158052886) (lf 7584194605) (lf 7584194605)) (lf 8926396444))) (node (node (node (lf 1630343) (lf 102263507779642) (lf 1630343) (lf 1630343)) (node (lf 3959808043) (lf 981886979388424244) (lf 3959808043) (lf 3959808043)) (node (lf 14430150867) (lf 1130517866820010022) (lf 14430150867) (lf 14430150867)) (node (lf 1007675) (lf 8191210149419573297200) (lf 1007675) (lf 1007675))) (node (node (lf 5435957263) (lf 94561490010140) (lf 5435957263) (lf 5435957263)) (node (lf 3959857203) (lf 8456732726) (lf 3959857203) (lf 3959857203)) (node (lf 14564384921) (lf 1044959922616074328) (lf 14564384921) (lf 14564384921)) (lf 3309863)) (node (node (lf 10805780631) (lf 116555749425180) (lf 10805780631) (lf 10805780631)) (node (lf 1515697) (lf 125352782299236) (lf 1515697) (lf 1515697)) (node (lf 57731273252903) (lf 990896381156114446) (lf 57731273252903) (lf 57731273252903)) (lf 3391859)) (node (node (lf 1297054836503805968) (lf 94566322274348) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 13758980291) (lf 1130507970141470742) (lf 13758980291) (lf 13758980291)) (node (lf 8523735087) (lf 7674638252865355120666) (lf 8523735087) (lf 8523735087)) (lf 981879285692973100))) (node (node (node (lf 1646725) (lf 112159246762060) (lf 1646725) (lf 1646725)) (node (lf 95119232770189) (lf 116556688949300) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510599237829) (lf 1044959919931719728) (lf 121510599237829) (lf 121510599237829)) (node (lf 3514795) (lf 990910677626060856) (lf 3514795) (lf 3514795))) (node (node (lf 14027202705) (lf 981880382318559260) (lf 14027202705) (lf 14027202705)) (node (lf 34638307581975) (lf 8486529196882861523002) (lf 34638307581975) (lf 34638307581975)) (node (lf 9224362949183415074970) (lf 6789068428839538032652) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3195205)) (node (node (lf 10404369013426366930954) (lf 126450683084828) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 112713432342723) (lf 1022424876948422668) (lf 112713432342723) (lf 112713432342723)) (node (lf 15638257865) (lf 6789122476433113088020) (lf 15638257865) (lf 15638257865)) (lf 3408255)) (node (node (lf 1351717) (lf 95665028235310) (lf 1351717) (lf 1351717)) (node (lf 130306155323589) (lf 1022421579353014298) (lf 130306155323589) (lf 130306155323589)) (node (lf 2056437) (lf 990888685782564896) (lf 2056437) (lf 2056437)) (lf 954858787440328750)))) (node (node (node (node (lf 1335429) (lf 125353386082356) (lf 1335429) (lf 1335429)) (node (lf 8486285992611741450374) (lf 837765196524503086) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14966988943) (lf 1022425977802244128) (lf 14966988943) (lf 14966988943)) (node (lf 7852433461) (lf 7674674287159932289060) (lf 7852433461) (lf 7852433461))) (node (node (lf 13624369291) (lf 1026940570868416602) (lf 13624369291) (lf 13624369291)) (node (lf 97318524477583) (lf 125352782102580) (lf 97318524477583) (lf 97318524477583)) (node (lf 119311441748167) (lf 1130525565012131902) (lf 119311441748167) (lf 119311441748167)) (node (lf 3178773) (lf 999920078051590232) (lf 3178773) (lf 3178773))) (node (node (lf 83418980840614172431630340) (lf 112155286749212) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1126002723126591642) (lf 981902374027870294) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 53332689952801) (lf 990900779068473356) (lf 53332689952801) (lf 53332689952801)) (lf 3277145)) (node (node (lf 10805797007) (lf 783720901618548780) (lf 10805797007) (lf 10805797007)) (node (lf 15503777987) (lf 138003474399246) (lf 15503777987) (lf 15503777987)) (node (lf 1958091) (lf 999920073488187412) (lf 1958091) (lf 1958091)) (lf 117656804573212))) (node (node (node (lf 1155205) (lf 8926494774) (lf 1155205) (lf 1155205)) (node (lf 11879653543) (lf 1035923580263383086) (lf 11879653543) (lf 11879653543)) (node (lf 62128917192777) (lf 1022425978070679588) (lf 62128917192777) (lf 62128917192777)) (node (lf 2007273) (lf 8191210143922015158310) (lf 2007273) (lf 2007273))) (node (node (lf 1171471) (lf 125353251962980) (lf 1171471) (lf 1171471)) (node (lf 11215841098488869093392) (lf 981902372551442486) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 53332287348821) (lf 1022435876628267088) (lf 53332287348821) (lf 53332287348821)) (lf 3211553)) (node (node (lf 1253401) (lf 1035930175722176540) (lf 1253401) (lf 1253401)) (node (lf 69823216705583) (lf 1035947769384976474) (lf 69823216705583) (lf 69823216705583)) (node (lf 64328208785445) (lf 7674566188674247294990) (lf 64328208785445) (lf 64328208785445)) (lf 3457381)) (node (node (lf 14966513807) (lf 837764097147093036) (lf 14966513807) (lf 14966513807)) (node (lf 14564270279) (lf 124809334915092) (lf 14564270279) (lf 14564270279)) (node (lf 8389501005) (lf 8191237156723686408214) (lf 8389501005) (lf 8389501005)) (lf 8926494748))) (node (node (node (lf 335889) (lf 102263507877946) (lf 335889) (lf 335889)) (node (lf 11611234443) (lf 102262098051124) (lf 11611234443) (lf 11611234443)) (node (lf 14698602707) (lf 1044959919260631078) (lf 14698602707) (lf 14698602707)) (node (lf 69826975096895) (lf 990906279042613296) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 3288604689) (lf 963864884028997660) (lf 3288604689) (lf 3288604689)) (node (lf 12550824099) (lf 954865383100809274) (lf 12550824099) (lf 12550824099)) (node (lf 1794139) (lf 138003609256030) (lf 1794139) (lf 1794139)) (lf 3260721)) (node (node (lf 12416393365) (lf 117654187327516) (lf 12416393365) (lf 12416393365)) (node (lf 4765294659) (lf 8456732784) (lf 4765294659) (lf 4765294659)) (node (lf 131407277777063) (lf 990906276760911886) (lf 131407277777063) (lf 131407277777063)) (lf 3252619)) (node (node (lf 1297089471455625232) (lf 1035922480751755308) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1794251) (lf 1130517865746268182) (lf 1794251) (lf 1794251)) (node (lf 62129454063665) (lf 8191210137324945391642) (lf 62129454063665) (lf 62129454063665)) (lf 1035922479140667399))) (node (node (node (lf 1384601) (lf 1026937272199315540) (lf 1384601) (lf 1384601)) (node (lf 130303739076749) (lf 117656066375732) (lf 130303739076749) (lf 130303739076749)) (node (lf 134704470204565) (lf 1022425979412856888) (lf 134704470204565) (lf 134704470204565)) (node (lf 3211529) (lf 8560289150480558047288) (lf 3211529) (lf 3211529))) (node (node (lf 1812111379) (lf 95665028186140) (lf 1812111379) (lf 1812111379)) (node (lf 1515577) (lf 102262903799866) (lf 1515577) (lf 1515577)) (node (lf 121510666338508) (lf 6051207673089068548108) (lf 121510666338508) (lf 121510666338508)) (lf 3162439)) (node (node (lf 14698111115) (lf 125351842578460) (lf 14698111115) (lf 14698111115)) (node (lf 117111747322053) (lf 124809334849548) (lf 117111747322053) (lf 117111747322053)) (node (lf 1049465172316979368) (lf 6493992585651732906004) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 94566925828124)) (node (node (lf 88255274414891845003001860) (lf 918829986595913774) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 130306960629957) (lf 1022431474957811738) (lf 130306960629957) (lf 130306960629957)) (node (lf 2056439) (lf 8191183119025716002848) (lf 2056439) (lf 2056439)) (lf 95666437881902))))) (node (node (node (node (node (lf 548869) (lf 95666572329006) (lf 548869) (lf 548869)) (node (lf 1026913085091496068) (lf 95665028251694) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8707800064226900869260) (lf 1022439171539320858) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056403) (lf 990900780410650656) (lf 2056403) (lf 2056403))) (node (node (lf 1006739467) (lf 117656670437462) (lf 1006739467) (lf 1006739467)) (node (lf 1062944631225090188) (lf 119854284357684) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9003002017000365523092) (lf 138003474743352) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3178765) (lf 999920076306759742) (lf 3178765) (lf 3178765))) (node (node (lf 14161191059) (lf 112155286732828) (lf 14161191059) (lf 14161191059)) (node (lf 1515689) (lf 981896876469731404) (lf 1515689) (lf 1515689)) (node (lf 53332690034775) (lf 7010483400919983849484) (lf 53332690034775) (lf 53332690034775)) (lf 3342663)) (node (node (lf 18143888236565) (lf 126452293746716) (lf 18143888236565) (lf 18143888236565)) (node (lf 8412670170696942895236) (lf 1022405085873045518) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 909387) (lf 7231916391796985692180) (lf 909387) (lf 909387)) (lf 3489890311))) (node (node (node (lf 1204363) (lf 8926511156) (lf 1204363) (lf 1204363)) (node (lf 2751782949) (lf 963865984212058158) (lf 2751782949) (lf 2751782949)) (node (lf 14966907023) (lf 1130522264463933472) (lf 14966907023) (lf 14966907023)) (node (lf 8523800663) (lf 999920074561929252) (lf 8523800663) (lf 8523800663))) (node (node (lf 80999653353768227677749252) (lf 119855693922394) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7010555477762724118670) (lf 8456634420) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 119311441649815) (lf 1022435875822960708) (lf 119311441649815) (lf 119311441649815)) (lf 3326229)) (node (node (lf 116558232961156) (lf 125351036895260) (lf 116558232961156) (lf 116558232961156)) (node (lf 3959791645) (lf 117656066457686) (lf 3959791645) (lf 3959791645)) (node (lf 12986944728738332016672) (lf 7674512145478718750734) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3490139)) (node (node (lf 14966595735) (lf 94564442865708) (lf 14966595735) (lf 14966595735)) (node (lf 5436416071) (lf 1130491477332590612) (lf 5436416071) (lf 5436416071)) (node (lf 2056363) (lf 990879889018322966) (lf 2056363) (lf 2056363)) (lf 9060483100))) (node (node (node (lf 122887) (lf 954865384644313146) (lf 122887) (lf 122887)) (node (lf 15637749925) (lf 119852807667764) (lf 15637749925) (lf 15637749925)) (node (lf 14027432081) (lf 1044959919126413348) (lf 14027432081) (lf 14027432081)) (node (lf 1908921) (lf 990910676418101286) (lf 1908921) (lf 1908921))) (node (node (lf 11745222795) (lf 126452763705446) (lf 11745222795) (lf 11745222795)) (node (lf 11879702697) (lf 119855089664054) (lf 11879702697) (lf 11879702697)) (node (lf 12691792317210438565912) (lf 1130525566220091472) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3195173)) (node (node (lf 2214797333) (lf 112157702848540) (lf 2214797333) (lf 2214797333)) (node (lf 12819325103) (lf 125352782102624) (lf 12819325103) (lf 12819325103)) (node (lf 130307766132901) (lf 990883187016384526) (lf 130307766132901) (lf 130307766132901)) (lf 3457387)) (node (node (lf 999903581619568790) (lf 963864884700430380) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 14564335817) (lf 1130488178931875862) (lf 14564335817) (lf 14564335817)) (node (lf 15906480301) (lf 990910675344359446) (lf 15906480301) (lf 15906480301)) (lf 94566925893676))) (node (node (node (lf 1187975) (lf 963882479369502796) (lf 1187975) (lf 1187975)) (node (lf 1417261) (lf 112157702848564) (lf 1417261) (lf 1417261)) (node (lf 1744981) (lf 1130517867491098672) (lf 1744981) (lf 1744981)) (node (lf 14093884496544365527102) (lf 999920075367235632) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 11879456911) (lf 94566321848348) (lf 11879456911) (lf 11879456911)) (node (lf 3825639461) (lf 963872583160873018) (lf 3825639461) (lf 3825639461)) (node (lf 122610379350171) (lf 5903597691702104670220) (lf 122610379350171) (lf 122610379350171)) (lf 3227961)) (node (node (lf 7969822190145161576596) (lf 117656200593436) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8338874188302428700867) (lf 1022401787203895308) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076843046387410583718) (lf 1044956069359321102) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3391869)) (node (node (lf 11208532131) (lf 918829986595897390) (lf 11208532131) (lf 11208532131)) (node (lf 44535388872717) (lf 1044959918186889238) (lf 44535388872717) (lf 44535388872717)) (node (lf 958563) (lf 1044956070164627482) (lf 958563) (lf 958563)) (lf 94566456066055)))) (node (node (node (node (lf 548871) (lf 9060139060) (lf 548871) (lf 548871)) (node (lf 56628540203047) (lf 7822257252446690033710) (lf 56628540203047) (lf 56628540203047)) (node (lf 14027415751) (lf 1022408385615937568) (lf 14027415751) (lf 14027415751)) (node (lf 9224480056518695862450) (lf 999920074293493792) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5033385995) (lf 117656670568534) (lf 5033385995) (lf 5033385995)) (node (lf 26941189316623) (lf 126450683084852) (lf 26941189316623) (lf 26941189316623)) (node (lf 52232775720983) (lf 1022425979815510078) (lf 52232775720983) (lf 52232775720983)) (node (lf 3326221) (lf 8560262135479863541828) (lf 3326221) (lf 3326221))) (node (node (lf 12013756563) (lf 6442876956) (lf 12013756563) (lf 12013756563)) (node (lf 3959840795) (lf 981901275321548884) (lf 3959840795) (lf 3959840795)) (node (lf 1576312652513886294) (lf 7305649320498383061004) (lf 1576312652513886294) (lf 1576312652513886294)) (lf 3342673)) (node (node (lf 1946378261) (lf 783720896652492844) (lf 1946378261) (lf 1946378261)) (node (lf 56630687899719) (lf 1022418280012775438) (lf 56630687899719) (lf 56630687899719)) (node (lf 1958125) (lf 7969822183543728963604) (lf 1958125) (lf 1958125)) (lf 9060139036))) (node (node (node (lf 1597587) (lf 116557158711350) (lf 1597587) (lf 1597587)) (node (lf 3288670245) (lf 981880383795314734) (lf 3288670245) (lf 3288670245)) (node (lf 999913480043151502) (lf 1130525562998865952) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 7986667575) (lf 990888686185218086) (lf 7986667575) (lf 7986667575))) (node (node (lf 95117487743115) (lf 126450683084807) (lf 95117487743115) (lf 95117487743115)) (node (lf 8781505959783715618958) (lf 981886979388424246) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 9076798002144061571270) (lf 1044959921273897028) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3277079)) (node (node (lf 10256777027746147745798) (lf 8456159260) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 8389042221) (lf 117656066588758) (lf 8389042221) (lf 8389042221)) (node (lf 843875) (lf 6124994650483552600078) (lf 843875) (lf 843875)) (lf 3408225)) (node (node (lf 10403111055) (lf 94566456131628) (lf 10403111055) (lf 10403111055)) (node (lf 5973286981) (lf 1022418280415428628) (lf 5973286981) (lf 5973286981)) (node (lf 7584194661) (lf 990883187553255446) (lf 7584194661) (lf 7584194661)) (lf 126450682527749))) (node (node (node (lf 1171591) (lf 1026922976333217799) (lf 1171591) (lf 1171591)) (node (lf 8560118009301034123428) (lf 918836583665713204) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 6107603027) (lf 1022424878693253158) (lf 6107603027) (lf 6107603027)) (node (lf 1024123) (lf 8560118009296671146032) (lf 1024123) (lf 1024123))) (node (node (lf 1140973581) (lf 8456634375) (lf 1140973581) (lf 1140973581)) (node (lf 797232803100295312) (lf 126452293746742) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 119311441764553) (lf 138003475005528) (lf 119311441764553) (lf 119311441764553)) (lf 3162407)) (node (node (lf 5972959257) (lf 116554675683356) (lf 5972959257) (lf 5972959257)) (node (lf 1564849) (lf 1035953266943115364) (lf 1564849) (lf 1564849)) (node (lf 8707908163813707907236) (lf 7674674275065304383502) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3457393)) (node (node (lf 1318945) (lf 981879283209945132) (lf 1318945) (lf 1318945)) (node (lf 6107521091) (lf 1022408384944848918) (lf 6107521091) (lf 6107521091)) (node (lf 7584210991) (lf 990879889286758426) (lf 7584210991) (lf 7584210991)) (lf 918828887084204039))) (node (node (node (lf 1187973) (lf 112159112429644) (lf 1187973) (lf 1187973)) (node (lf 3020201997) (lf 1026937269984591924) (lf 3020201997) (lf 3020201997)) (node (lf 119311307530437) (lf 138003474677808) (lf 119311307530437) (lf 119311307530437)) (node (lf 3260675) (lf 8191237175415384080440) (lf 3260675) (lf 3260675))) (node (node (lf 14026940557) (lf 837765192095219740) (lf 14026940557) (lf 14026940557)) (node (lf 34638441930791) (lf 981886981804605498) (lf 34638441930791) (lf 34638441930791)) (node (lf 9224371956933029675210) (lf 5682263784414951669772) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3244349)) (node (node (lf 10404224881745549475850) (lf 119855089664028) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 97926090784102505085681668) (lf 1022413881831981068) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 62129454227529) (lf 990874391325884436) (lf 62129454227529) (lf 62129454227529)) (lf 3506557)) (node (node (lf 12013854883) (lf 95663954493486) (lf 12013854883) (lf 12013854883)) (node (lf 114912724082829) (lf 1022408385213284378) (lf 114912724082829) (lf 114912724082829)) (node (lf 679987) (lf 8191102054232423186464) (lf 679987) (lf 679987)) (lf 95666437537838)))) (node (node (node (node (lf 286739) (lf 8926265396) (lf 286739) (lf 286739)) (node (lf 127005338443943) (lf 8412553062806469427246) (lf 127005338443943) (lf 127005338443943)) (node (lf 16040730823) (lf 1130507970812559392) (lf 16040730823) (lf 16040730823)) (node (lf 8389566517) (lf 7674638258362913259556) (lf 8389566517) (lf 8389566517))) (node (node (lf 13624254603) (lf 119855693693018) (lf 13624254603) (lf 13624254603)) (node (lf 91277957943849737030778894) (lf 1035953265466703924) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 52232641372183) (lf 1130522266477199422) (lf 52232641372183) (lf 52232641372183)) (node (lf 3260687) (lf 8560262142076933308496) (lf 3260687) (lf 3260687))) (node (node (lf 46732801187861) (lf 8321925148) (lf 46732801187861) (lf 46732801187861)) (node (lf 1126004372998078634) (lf 116556689277012) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1827031) (lf 990896381021896716) (lf 1827031) (lf 1827031)) (lf 3490135)) (node (node (lf 2214830093) (lf 8043564137036567134252) (lf 2214830093) (lf 2214830093)) (node (lf 12027736550504451858438) (lf 1022431474152505358) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1941675) (lf 990906277163565076) (lf 1941675) (lf 1941675)) (lf 102263641554972))) (node (node (node (lf 172037) (lf 125353251864630) (lf 172037) (lf 172037)) (node (lf 7046832169) (lf 95665968119854) (lf 7046832169) (lf 7046832169)) (node (lf 1071978770662473870) (lf 1022418281489170468) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 2023657) (lf 8560118003799113007142) (lf 2023657) (lf 2023657))) (node (node (lf 918813498284261508) (lf 9060728928) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 62125695688721) (lf 102263037575222) (lf 62125695688721) (lf 62125695688721)) (node (lf 9076798002144061472918) (lf 124809335324742) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3195163)) (node (node (lf 14429659287) (lf 981886979388424220) (lf 14429659287) (lf 14429659287)) (node (lf 1564735) (lf 119855089713242) (lf 1564735) (lf 1564735)) (node (lf 1859747) (lf 8191029986742780477454) (lf 1859747) (lf 1859747)) (lf 3375461)) (node (node (lf 14966546575) (lf 7527109346167288709164) (lf 14966546575) (lf 14966546575)) (node (lf 7047159881) (lf 1022431474555158548) (lf 7047159881) (lf 7047159881)) (node (lf 8389501029) (lf 8191183113528157863958) (lf 8389501029) (lf 8389501029)) (lf 7516422151))) (node (node (node (lf 139271) (lf 102262098051079) (lf 139271) (lf 139271)) (node (lf 11745468587) (lf 102261024309300) (lf 11745468587) (lf 11745468587)) (node (lf 14698586323) (lf 1022435873809694758) (lf 14698586323) (lf 14698586323)) (node (lf 2056411) (lf 7674728336952530599984) (lf 2056411) (lf 2056411))) (node (node (lf 2214731789) (lf 94561624227868) (lf 2214731789) (lf 2214731789)) (node (lf 3959873587) (lf 7896125300132025040954) (lf 3959873587) (lf 3959873587)) (node (lf 14564368585) (lf 122060555444318) (lf 14564368585) (lf 14564368585)) (lf 3457327)) (node (node (lf 12416393367) (lf 116556554731548) (lf 12416393367) (lf 12416393367)) (node (lf 1515681) (lf 126452159610982) (lf 1515681) (lf 1515681)) (node (lf 108203214782563847118798918) (lf 8191210130727875624974) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3424627)) (node (node (lf 10625756950164750401552) (lf 94566456492076) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 14698520779) (lf 1022424877619511318) (lf 14698520779) (lf 14698520779)) (node (lf 1958119) (lf 990888685379911706) (lf 1958119) (lf 1958119)) (lf 94566926254124))) (node (node (node (lf 1253521) (lf 963886877416013908) (lf 1253521) (lf 1253521)) (node (lf 97318390243469) (lf 981902372551442484) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510599237781) (lf 1022421581366280248) (lf 121510599237781) (lf 121510599237781)) (node (lf 3547567) (lf 8191327247407931654200) (lf 3547567) (lf 3547567))) (node (node (lf 7674638256168252850316) (lf 95663954444316) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 93696104730989123407855654) (lf 1026922977944174650) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9224371956382669815962) (lf 7010429357724455305228) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3260741)) (node (node (lf 12550627475) (lf 7516979228) (lf 12550627475) (lf 12550627475)) (node (lf 117111747289283) (lf 1022425976460066828) (lf 117111747289283) (lf 117111747289283)) (node (lf 15638257833) (lf 7010483405318030360596) (lf 15638257833) (lf 15638257833)) (lf 3441023)) (node (node (lf 55528894341157) (lf 95665833541678) (lf 55528894341157) (lf 55528894341157)) (node (lf 114912724033677) (lf 1130507970409906202) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007267) (lf 8191147090228696973344) (lf 2007267) (lf 2007267)) (lf 963865986695086126)))) (node (node (node (node (lf 1597573) (lf 126450682724357) (lf 1597573) (lf 1597573)) (node (lf 1035920284480454790) (lf 837765196658720814) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 16040730767) (lf 1130512368859136032) (lf 16040730767) (lf 16040730767)) (node (lf 2007269) (lf 990893084097576996) (lf 2007269) (lf 2007269))) (node (node (lf 7453250302387237781643) (lf 1035947769988956250) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131403519221927) (lf 126451354222644) (lf 131403519221927) (lf 131403519221927)) (node (lf 119311441748119) (lf 1044959920871243838) (lf 119311441748119) (lf 119311441748119)) (node (lf 3195157) (lf 1044956074325377112) (lf 3195157) (lf 3195157))) (node (node (lf 83418980840616371656237060) (lf 116553870131228) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 9224227823600260169882) (lf 981902374833176662) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332287299617) (lf 990906276626694156) (lf 53332287299617) (lf 53332287299617)) (lf 3342681)) (node (node (lf 12819112091) (lf 837764092583641132) (lf 12819112091) (lf 12819112091)) (node (lf 15503909063) (lf 1130525561790906382) (lf 15503909063) (lf 15503909063)) (node (lf 1958059) (lf 1044956069761974292) (lf 1958059) (lf 1958059)) (lf 119855827861532))) (node (node (node (lf 1220741) (lf 8926511158) (lf 1220741) (lf 1220741)) (node (lf 12416524455) (lf 95665834033198) (lf 12416524455) (lf 12416524455)) (node (lf 12396644407632368042000) (lf 1022431475628900388) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2007257) (lf 7674728331454972461094) (lf 2007257) (lf 2007257))) (node (node (lf 1215980696489771014) (lf 125351842578439) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 91882494582086001678942224) (lf 1035945568885194806) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 53332287348809) (lf 1130522267685158992) (lf 53332287348809) (lf 53332287348809)) (lf 3244321)) (node (node (lf 1677910037) (lf 102262098051100) (lf 1677910037) (lf 1677910037)) (node (lf 69823216672815) (lf 119855089844314) (lf 69823216672815) (lf 69823216672815)) (node (lf 107598678076773038304280644) (lf 990879888481452046) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3408231)) (node (node (lf 14966841495) (lf 918828889500385324) (lf 14966841495) (lf 14966841495)) (node (lf 15638012103) (lf 138003474448404) (lf 15638012103) (lf 15638012103)) (node (lf 8389500973) (lf 990900779739562006) (lf 8389500973) (lf 8389500973)) (lf 8321728519))) (node (node (node (lf 598033) (lf 102262903357447) (lf 598033) (lf 598033)) (node (lf 11745452195) (lf 102262903357492) (lf 11745452195) (lf 11745452195)) (node (lf 14430134467) (lf 1022418282294476848) (lf 14430134467) (lf 14430134467)) (node (lf 69826438225983) (lf 8191291214212866113584) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 5436088337) (lf 981879282806915100) (lf 5436088337) (lf 5436088337)) (node (lf 12550824083) (lf 954865383906115642) (lf 12550824083) (lf 12550824083)) (node (lf 12765696389844703002698) (lf 127558584336488) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3309873)) (node (node (lf 14563877013) (lf 1026938369496236060) (lf 14563877013) (lf 14563877013)) (node (lf 13356277955) (lf 127558583541864) (lf 13356277955) (lf 13356277955)) (node (lf 128108608413863) (lf 8191291195521168441358) (lf 128108608413863) (lf 128108608413863)) (lf 3449251)) (node (node (lf 10625756950164750401552) (lf 94566322405420) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1663115) (lf 1022435872735952918) (lf 1663115) (lf 1663115)) (node (lf 13577312605488510992464) (lf 990900780007997466) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 94566926385196))) (node (node (node (lf 1646745) (lf 1035944471454072916) (lf 1646745) (lf 1646745)) (node (lf 792728653582860428) (lf 117656200593460) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 9003002018649834406084) (lf 1022431476971077688) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3227913) (lf 990900782423916606) (lf 3227913) (lf 3227913))) (node (node (lf 1812127763) (lf 95665833492508) (lf 1812127763) (lf 1812127763)) (node (lf 11511025036863824265240) (lf 102263038017594) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14832845012) (lf 8191029985643268849676) (lf 14832845012) (lf 14832845012)) (lf 3211591)) (node (node (lf 14698373275) (lf 125352647884828) (lf 14698373275) (lf 14698373275)) (node (lf 125907840344261) (lf 138003474382860) (lf 125907840344261) (lf 125907840344261)) (node (lf 909421) (lf 7231862348601457147924) (lf 909421) (lf 909421)) (lf 94567060045852)) (node (node (lf 125905692565667) (lf 981880382318624814) (lf 125905692565667) (lf 125905692565667)) (node (lf 121509793800333) (lf 1130517866014703642) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023651) (lf 990896382364074016) (lf 2023651) (lf 2023651)) (lf 1026916381478387758))))) (node (node (node (node (node (lf 90119) (lf 95666438127662) (lf 90119) (lf 90119)) (node (lf 1026915284114751620) (lf 95665833558062) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8707854109071898132620) (lf 1130525562596212762) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1859795) (lf 8560181050895361425440) (lf 1859795) (lf 1859795))) (node (node (lf 1812045835) (lf 117656804655190) (lf 1812045835) (lf 1812045835)) (node (lf 1062946280693858444) (lf 119855089664052) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 9003002018649834291348) (lf 1130525564609478712) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3195149) (lf 8560289153779092930622) (lf 3195149) (lf 3195149))) (node (node (lf 10403111059) (lf 116553870114844) (lf 10403111059) (lf 10403111059)) (node (lf 1515673) (lf 981896877275037772) (lf 1515673) (lf 1515673)) (node (lf 69825498701915) (lf 7674566187574735667212) (lf 69825498701915) (lf 69825498701915)) (lf 3375437)) (node (node (lf 18143888236557) (lf 8322416668) (lf 18143888236557) (lf 18143888236557)) (node (lf 8412670172895966150788) (lf 1022407284896333838) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 811083) (lf 990888684977258516) (lf 811083) (lf 811083)) (lf 9060122652))) (node (node (node (lf 1335435) (lf 102258474139653) (lf 1335435) (lf 1335435)) (node (lf 3288670247) (lf 963865986091106350) (lf 3288670247) (lf 3288670247)) (node (lf 16040648847) (lf 124809335013408) (lf 16040648847) (lf 16040648847)) (node (lf 8523800631) (lf 1044956070835716132) (lf 8523800631) (lf 8523800631))) (node (node (lf 81000833945388945089052676) (lf 119855828140122) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8781505959783715651750) (lf 8456732724) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 118211661586583) (lf 124809335308356) (lf 118211661586583) (lf 118211661586583)) (lf 3162391)) (node (node (lf 116558434312324) (lf 126450682740764) (lf 116558434312324) (lf 116558434312324)) (node (lf 8389091373) (lf 8486529212276024311894) (lf 8389091373) (lf 8389091373)) (node (lf 1585320401054597152) (lf 990873291411587086) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3277151)) (node (node (lf 12819112079) (lf 1026915279751774252) (lf 12819112079) (lf 12819112079)) (node (lf 5973286983) (lf 1022407285298987028) (lf 5973286983) (lf 5973286983)) (node (lf 1663147) (lf 8191075027137100775446) (lf 1663147) (lf 1663147)) (lf 125351036682245))) (node (node (node (lf 188423) (lf 963872583899070522) (lf 188423) (lf 188423)) (node (lf 12416589993) (lf 6442893364) (lf 12416589993) (lf 12416589993)) (node (lf 114912656949392) (lf 1022413883576811558) (lf 114912656949392) (lf 114912656949392)) (node (lf 1777849) (lf 8191327237512327004198) (lf 1777849) (lf 1777849))) (node (node (lf 1171595) (lf 126452897923174) (lf 1171595) (lf 1171595)) (node (lf 11879702673) (lf 8322285622) (lf 11879702673) (lf 11879702673)) (node (lf 12691760790363645214744) (lf 1044959922079203408) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3227941)) (node (node (lf 3825410069) (lf 112158508154908) (lf 3825410069) (lf 3825410069)) (node (lf 12819308721) (lf 126452159529056) (lf 12819308721) (lf 12819308721)) (node (lf 128108474179749) (lf 7674638246268285353998) (lf 128108474179749) (lf 128108474179749)) (lf 3285391)) (node (node (lf 999903581619568782) (lf 8412679162496524402732) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 15638077641) (lf 1022405086409916438) (lf 15638077641) (lf 15638077641)) (node (lf 1957999) (lf 8191327228716233981974) (lf 1957999) (lf 1957999)) (lf 94566925910060))) (node (node (node (lf 1253511) (lf 981896877879017548) (lf 1253511) (lf 1253511)) (node (lf 3288703013) (lf 112158508154932) (lf 3288703013) (lf 3288703013)) (node (lf 48933972254741) (lf 1022435874480783408) (lf 48933972254741) (lf 48933972254741)) (node (lf 115457101795695841518534718) (lf 990896383974686776) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 14026940559) (lf 94566456066076) (lf 14026940559) (lf 14026940559)) (node (lf 3825639445) (lf 963872583295090746) (lf 3825639445) (lf 3825639445)) (node (lf 121510733439131) (lf 6493893502061884063756) (lf 121510733439131) (lf 121510733439131)) (lf 3277113)) (node (node (lf 1269787) (lf 119853210615836) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 1022405085738827788) (lf 1613893) (lf 1613893)) (node (lf 9076870067985174806694) (lf 5903633724897170210836) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3416479)) (node (node (lf 11476967587) (lf 954858784151732270) (lf 11476967587) (lf 11476967587)) (node (lf 12248998395249496195084) (lf 1022405086678351898) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 958547) (lf 990882088712699936) (lf 958547) (lf 958547)) (lf 95666437521454)))) (node (node (node (node (lf 155659) (lf 112159112134708) (lf 155659) (lf 155659)) (node (lf 88858040197222780681601030) (lf 7896044228741662457902) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14966989003) (lf 1022413883174158368) (lf 14966989003) (lf 14966989003)) (node (lf 2007157) (lf 1044956070567280672) (lf 2007157) (lf 2007157))) (node (node (lf 9597722763) (lf 117655261069319) (lf 9597722763) (lf 9597722763)) (node (lf 34637904994319) (lf 7516979252) (lf 34637904994319) (lf 34637904994319)) (node (lf 48934106488855) (lf 1022431477373730878) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162383) (lf 999920076709412932) (lf 3162383) (lf 3162383))) (node (node (lf 14161240211) (lf 125351036878876) (lf 14161240211) (lf 14161240211)) (node (lf 34638576115739) (lf 116555749523540) (lf 34638576115739) (lf 34638576115739)) (node (lf 14967070935) (lf 990883186882166796) (lf 14967070935) (lf 14967070935)) (lf 3375445)) (node (node (lf 1946378253) (lf 783720896786710572) (lf 1946378253) (lf 1946378253)) (node (lf 12027664485213765386246) (lf 1022421578547707918) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1941731) (lf 990893083023835156) (lf 1941731) (lf 1941731)) (lf 102258473926661))) (node (node (node (lf 1597603) (lf 117656670355510) (lf 1597603) (lf 1597603)) (node (lf 3825541157) (lf 981880384600621102) (lf 3825541157) (lf 3825541157)) (node (lf 1071971074081079438) (lf 1044959918857977888) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 2023655) (lf 8191147093527231856678) (lf 2023655) (lf 2023655))) (node (node (lf 112711552835723) (lf 8926396512) (lf 112711552835723) (lf 112711552835723)) (node (lf 8781505959233624260750) (lf 102261024309302) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8191327264458147414166) (lf 1022431477910601798) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3293463)) (node (node (lf 84023517546404981246148614) (lf 918836583665713180) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 8389042205) (lf 117656200904790) (lf 8389042205) (lf 8389042205)) (node (lf 1876195) (lf 7305586271203111387150) (lf 1876195) (lf 1876195)) (lf 3473761)) (node (node (lf 12819062935) (lf 837764092583657516) (lf 12819062935) (lf 12819062935)) (node (lf 7047028805) (lf 1130507970007253012) (lf 7047028805) (lf 7047028805)) (node (lf 8389533805) (lf 8191102048734865047574) (lf 8389533805) (lf 8389533805)) (lf 126450682527751))) (node (node (node (lf 1237127) (lf 1026922978682372154) (lf 1237127) (lf 1237127)) (node (lf 1400875) (lf 954865381221548084) (lf 1400875) (lf 1400875)) (node (lf 6107619411) (lf 1022425978204897318) (lf 6107619411) (lf 6107619411)) (node (lf 1040507) (lf 7674701315354766327856) (lf 1040507) (lf 1040507))) (node (node (lf 2214731791) (lf 9060728944) (lf 2214731791) (lf 2214731791)) (node (lf 1466419) (lf 8322416694) (lf 1466419) (lf 1466419)) (node (lf 14564384981) (lf 1022439175700070488) (lf 14564384981) (lf 14564384981)) (lf 3227943)) (node (node (lf 5973155865) (lf 1026937269984591900) (lf 5973155865) (lf 5973155865)) (node (lf 1564833) (lf 1035953267077333092) (lf 1564833) (lf 1564833)) (node (lf 9003056068993060733092) (lf 8191183109130111352846) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3482023)) (node (node (lf 53328528777241) (lf 981879285088993324) (lf 53328528777241) (lf 53328528777241)) (node (lf 6107521035) (lf 1022413882503069718) (lf 6107521035) (lf 6107521035)) (node (lf 8523735143) (lf 7674593216869081333786) (lf 8523735143) (lf 8523735143)) (lf 954857687928700972))) (node (node (node (lf 1253509) (lf 112157702848519) (lf 1253509) (lf 1253509)) (node (lf 97318390292645) (lf 116555749425204) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510330785941) (lf 1022439173015715888) (lf 121510330785941) (lf 121510330785941)) (node (lf 3326211) (lf 990906279579484216) (lf 3326211) (lf 3326211))) (node (node (lf 11879587985) (lf 918829986595848220) (lf 11879587985) (lf 11879587985)) (node (lf 34638441930775) (lf 102262903668794) (lf 34638441930775) (lf 34638441930775)) (node (lf 9224371956933029675162) (lf 5903624713299868942348) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3350935)) (node (node (lf 10404368996933625331722) (lf 119855223881756) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 97926681115941660810297348) (lf 1022418279878557708) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638257893) (lf 5903651739295679725588) (lf 15638257893) (lf 15638257893)) (lf 3359103)) (node (node (lf 12013887651) (lf 1026916379263402030) (lf 12013887651) (lf 12013887651)) (node (lf 121509793849485) (lf 1022413882771505178) (lf 121509793849485) (lf 121509793849485)) (node (lf 111830139851395718072385586) (lf 7674638256163890004000) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 837765197128482862)))) (node (node (node (node (lf 77978150488493595035746308) (lf 6442876935) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005338427555) (lf 8486340039101441851438) (lf 127005338427555) (lf 127005338427555)) (node (lf 14027382927) (lf 1022424878290599968) (lf 14027382927) (lf 14027382927)) (node (lf 7852564565) (lf 990888686051000356) (lf 7852564565) (lf 7852564565))) (node (node (lf 10403045515) (lf 119855827910746) (lf 10403045515) (lf 10403045515)) (node (lf 97318524510375) (lf 125351842578484) (lf 97318524510375) (lf 97318524510375)) (node (lf 103367511432038939215151174) (lf 138003474792510) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3293455) (lf 999920077514719312) (lf 3293455) (lf 3293455))) (node (node (lf 83417800140907063963435012) (lf 8456142876) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1126004372998078618) (lf 981902372954128470) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332690018385) (lf 8191210129628363997196) (lf 53332690018385) (lf 53332690018385)) (lf 3178841)) (node (node (lf 1946329101) (lf 8412499018511429255212) (lf 1946329101) (lf 1946329101)) (node (lf 14430052551) (lf 1022435872199081998) (lf 14430052551) (lf 14430052551)) (node (lf 1958115) (lf 8191291198819703324692) (lf 1958115) (lf 1958115)) (lf 116557158711324))) (node (node (node (lf 303109) (lf 8926396470) (lf 303109) (lf 303109)) (node (lf 7046897705) (lf 1026916381008625710) (lf 7046897705) (lf 7046897705)) (node (lf 1712209) (lf 1022421580024102948) (lf 1712209) (lf 1712209)) (node (lf 2023641) (lf 7674701309857208188966) (lf 2023641) (lf 2023641))) (node (node (lf 918828891447050372) (lf 1035953267547095140) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 62125695672361) (lf 112158642372662) (lf 62125695672361) (lf 62125695672361)) (node (lf 9076798001593970114710) (lf 1022439174492110918) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3277083)) (node (node (lf 14429642899) (lf 102261024309276) (lf 14429642899) (lf 14429642899)) (node (lf 34638576148527) (lf 8486529214475047567450) (lf 34638576148527) (lf 34638576148527)) (node (lf 59930430971973) (lf 990876589946519566) (lf 59930430971973) (lf 59930430971973)) (lf 3391845)) (node (node (lf 14966841499) (lf 837764095133827116) (lf 14966841499) (lf 14966841499)) (node (lf 13490512069) (lf 1130517865612050452) (lf 13490512069) (lf 13490512069)) (node (lf 7315693645) (lf 990896381692985366) (lf 7315693645) (lf 7315693645)) (lf 9060614172))) (node (node (node (lf 335879) (lf 102263641997370) (lf 335879) (lf 335879)) (node (lf 11611234467) (lf 1026922976333217844) (lf 11611234467) (lf 11611234467)) (node (lf 14295916739) (lf 124809335062566) (lf 14295916739) (lf 14295916739)) (node (lf 2056379) (lf 7969876242132420296752) (lf 2056379) (lf 2056379))) (node (node (lf 3288473613) (lf 837764092583575580) (lf 3288473613) (lf 3288473613)) (node (lf 3691405347) (lf 918836586887086138) (lf 3691405347) (lf 3691405347)) (node (lf 14564368537) (lf 124809469722718) (lf 14564368537) (lf 14564368537)) (lf 3522863)) (node (node (lf 14563877015) (lf 116556688949276) (lf 14563877015) (lf 14563877015)) (node (lf 1450145) (lf 126452293828710) (lf 1450145) (lf 1450145)) (node (lf 108203214782563847118798886) (lf 990900779202691086) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3473779)) (node (node (lf 1297089471455658008) (lf 1026915280557473836) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 13758980235) (lf 1022425977131155478) (lf 13758980235) (lf 13758980235)) (node (lf 16040911023) (lf 990893083426488346) (lf 16040911023) (lf 16040911023)) (lf 1026915281966759980))) (node (node (node (lf 1384593) (lf 981901275925528660) (lf 1384593) (lf 1384593)) (node (lf 130304007577765) (lf 117654187327540) (lf 130304007577765) (lf 130304007577765)) (node (lf 119311307415701) (lf 1130507972423172152) (lf 119311307415701) (lf 119311307415701)) (node (lf 3383707) (lf 999920075904106552) (lf 3383707) (lf 3383707))) (node (node (lf 1204243) (lf 1026916379263352860) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407855638) (lf 1026922978078392378) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510733455565) (lf 7231790286609372577804) (lf 121510733455565) (lf 121510733455565)) (lf 3293509)) (node (node (lf 14698111123) (lf 8322285596) (lf 14698111123) (lf 14698111123)) (node (lf 125907840311491) (lf 1022431474018287628) (lf 125907840311491) (lf 125907840311491)) (node (lf 15638241481) (lf 7969714097152671875092) (lf 15638241481) (lf 15638241481)) (lf 3473791)) (node (node (lf 88253503491431971867082756) (lf 95665967759406) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 121510062301325) (lf 1022424877887946778) (lf 121510062301325) (lf 121510062301325)) (node (lf 2007251) (lf 7969822190140798730272) (lf 2007251) (lf 2007251)) (lf 981880385204600878)))) (node (node (node (node (lf 1138823) (lf 126452897726516) (lf 1138823) (lf 1138823)) (node (lf 1035923583082487942) (lf 918829989951537198) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 13624729743) (lf 1022431475360464928) (lf 13624729743) (lf 13624729743)) (node (lf 2007253) (lf 8560118002699601379364) (lf 2007253) (lf 2007253))) (node (node (lf 1155085) (lf 1035947770123173978) (lf 1155085) (lf 1155085)) (node (lf 105015240155279) (lf 126452159529012) (lf 105015240155279) (lf 105015240155279)) (node (lf 122610110881991) (lf 1022425980218163268) (lf 122610110881991) (lf 122610110881991)) (node (lf 3227925) (lf 1044957174105440350) (lf 3227925) (lf 3227925))) (node (node (lf 117108257235091) (lf 117653515976732) (lf 117108257235091) (lf 117108257235091)) (node (lf 3959857197) (lf 981902374967394390) (lf 3959857197) (lf 3959857197)) (node (lf 1585320401457315920) (lf 990910674673270796) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3359067)) (node (node (lf 14966595739) (lf 918828887084269612) (lf 14966595739) (lf 14966595739)) (node (lf 8486466154191170060422) (lf 1044959917650018318) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1859787) (lf 8560289130689348747284) (lf 1859787) (lf 1859787)) (lf 6442680325))) (node (node (node (lf 1351813) (lf 9060728886) (lf 1351813) (lf 1351813)) (node (lf 15637749927) (lf 95665968250926) (lf 15637749927) (lf 15637749927)) (node (lf 12396716465226405969936) (lf 1022435873675477028) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 2007225) (lf 7674737338654227218470) (lf 2007225) (lf 2007225))) (node (node (lf 9961448974183116652550) (lf 125353252061284) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 11216124826914795094032) (lf 117655261069366) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 53332287348761) (lf 124809335406672) (lf 53332287348761) (lf 53332287348761)) (lf 3277089)) (node (node (lf 2214797335) (lf 102262903357468) (lf 2214797335) (lf 2214797335)) (node (lf 12819325103) (lf 119855224160346) (lf 12819325103) (lf 12819325103)) (node (lf 107598678076773038304280612) (lf 8191075022739054264334) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3424615)) (node (node (lf 14966841487) (lf 918828890305691692) (lf 14966841487) (lf 14966841487)) (node (lf 14027399365) (lf 1130525562193559572) (lf 14027399365) (lf 14027399365)) (node (lf 7315497005) (lf 8191246163922941165590) (lf 7315497005) (lf 7315497005)) (lf 9060712476))) (node (node (node (lf 335897) (lf 102263642095674) (lf 335897) (lf 335897)) (node (lf 12550791339) (lf 102263037575220) (lf 12550791339) (lf 12550791339)) (node (lf 14430134419) (lf 1022424879364341808) (lf 14430134419) (lf 14430134419)) (node (lf 14093884496544902529118) (lf 8560226095687728234544) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 5436219409) (lf 94564442800156) (lf 5436219409) (lf 5436219409)) (node (lf 102266595197074) (lf 8043744288718243676218) (lf 102266595197074) (lf 102266595197074)) (node (lf 12765696389844703002650) (lf 138004280344680) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3424567)) (node (node (lf 12416458905) (lf 1035945568885194780) (lf 12416458905) (lf 12416458905)) (node (lf 13624713411) (lf 1022395190134030348) (lf 13624713411) (lf 13624713411)) (node (lf 9076870068535266394310) (lf 990910674807488526) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3187075)) (node (node (lf 1319065) (lf 94566456721452) (lf 1319065) (lf 1319065)) (node (lf 14698504387) (lf 124809334931478) (lf 14698504387) (lf 14698504387)) (node (lf 13577312605488510992432) (lf 990906277566218266) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 94565516541959))) (node (node (node (lf 1646761) (lf 116557158940756) (lf 1646761) (lf 1646761)) (node (lf 1062946280693907620) (lf 119853210615860) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8117540287063797563540) (lf 1130517868027969592) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 3260681) (lf 990906279982137406) (lf 3260681) (lf 3260681))) (node (node (lf 10134659219) (lf 95665967710236) (lf 10134659219) (lf 10134659219)) (node (lf 11511025036863824265240) (lf 102263038115898) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14832845004) (lf 5903651734897633214476) (lf 14832845004) (lf 14832845004)) (lf 3227975)) (node (node (lf 120409073868947) (lf 125352782102556) (lf 120409073868947) (lf 120409073868947)) (node (lf 125908377247941) (lf 1022439170599796748) (lf 125908377247941) (lf 125908377247941)) (node (lf 893027) (lf 7674584206371291693076) (lf 893027) (lf 893027)) (lf 95666571690012)) (node (node (lf 125905692598437) (lf 95663954509870) (lf 125905692598437) (lf 125905692598437)) (node (lf 130306960629901) (lf 1022435873004388378) (lf 130306960629901) (lf 130306960629901)) (node (lf 2023635) (lf 7305793446681575456800) (lf 2023635) (lf 2023635)) (lf 95666438012974))))) (node (node (node (node (node (lf 155655) (lf 95666572345390) (lf 155655) (lf 155655)) (node (lf 1026915284316102788) (lf 95665967775790) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 8707854107422429315212) (lf 1044959918455324698) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1859763) (lf 990906277968871456) (lf 1859763) (lf 1859763))) (node (node (lf 1812062219) (lf 1026938371710943318) (lf 1812062219) (lf 1812062219)) (node (lf 1433647) (lf 119855223881780) (lf 1433647) (lf 1433647)) (node (lf 1761367) (lf 1044959920468590648) (lf 1761367) (lf 1761367)) (node (lf 3244301) (lf 7969930296323065118788) (lf 3244301) (lf 3244301))) (node (node (lf 12013723795) (lf 117653515960348) (lf 12013723795) (lf 12013723795)) (node (lf 1531963) (lf 112157703012428) (lf 1531963) (lf 1531963)) (node (lf 69825498701911) (lf 990879888347234316) (lf 69825498701911) (lf 69825498701911)) (lf 3457357)) (node (node (lf 2214830107) (lf 8456634396) (lf 2214830107) (lf 2214830107)) (node (lf 8412670172896167501956) (lf 1022408384407977998) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 614443) (lf 8191147083631627206676) (lf 614443) (lf 614443)) (lf 3624108037))) (node (node (node (lf 1597579) (lf 102263507337270) (lf 1597579) (lf 1597579)) (node (lf 3825541159) (lf 981880382721572910) (lf 3825541159) (lf 3825541159)) (node (lf 16040845455) (lf 138003474546720) (lf 16040845455) (lf 16040845455)) (node (lf 7986798679) (lf 6789194543922755797030) (lf 7986798679) (lf 7986798679))) (node (node (lf 81000834017446539126980612) (lf 125351037239303) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8781442908838841073806) (lf 918836583665713206) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 122609976533143) (lf 1022439174357893188) (lf 122609976533143) (lf 122609976533143)) (lf 3211543)) (node (node (lf 1237015) (lf 7516635164) (lf 1237015) (lf 1237015)) (node (lf 8389091357) (lf 1026938371241181270) (lf 8389091357) (lf 8389091357)) (node (lf 1859683) (lf 8191020979543525720078) (lf 1859683) (lf 1859683)) (lf 3318163)) (node (node (lf 14966595727) (lf 94565516607532) (lf 14966595727) (lf 14966595727)) (node (lf 7047028807) (lf 1022408384810631188) (lf 7047028807) (lf 7047028807)) (node (lf 9224444023323630321834) (lf 8191093041535610290198) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 125351036682247))) (node (node (node (lf 319495) (lf 981886982408585274) (lf 319495) (lf 319495)) (node (lf 15637815465) (lf 8321941556) (lf 15637815465) (lf 15637815465)) (node (lf 1728595) (lf 1022418281623388198) (lf 1728595) (lf 1728595)) (node (lf 15638143161) (lf 999920074696146982) (lf 15638143161) (lf 15638143161))) (node (node (lf 1433743) (lf 8926494832) (lf 1433743) (lf 1433743)) (node (lf 11879686313) (lf 8456503350) (lf 11879686313) (lf 11879686313)) (node (lf 12691792317210438467608) (lf 1130531063778312272) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3260709)) (node (node (lf 5972893717) (lf 112158642372636) (lf 5972893717) (lf 5972893717)) (node (lf 12819308705) (lf 8322416736) (lf 12819308705) (lf 12819308705)) (node (lf 9003074085041039229124) (lf 990888684574605326) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3375473)) (node (node (lf 999903581619536014) (lf 963864886579478572) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 6107537483) (lf 1130491477466808342) (lf 6107537483) (lf 6107537483)) (node (lf 7584211047) (lf 999920073622405142) (lf 7584211047) (lf 7584211047)) (lf 837764097616855084))) (node (node (node (lf 1384583) (lf 112159112298572) (lf 1384583) (lf 1384583)) (node (lf 26941055082509) (lf 981901273039798324) (lf 26941055082509) (lf 26941055082509)) (node (lf 12544308436063486623764) (lf 1130522265537675312) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3162371) (lf 8191210153817619808312) (lf 3162371) (lf 3162371))) (node (node (lf 10805715085) (lf 95661001654300) (lf 10805715085) (lf 10805715085)) (node (lf 31339638464533) (lf 981886979791339578) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510733373595) (lf 7674485122781442850828) (lf 121510733373595) (lf 121510733373595)) (lf 3309881)) (node (node (lf 50031738724379) (lf 1035947767908483100) (lf 50031738724379) (lf 50031738724379)) (node (lf 55531042054213) (lf 1022407284762116108) (lf 55531042054213) (lf 55531042054213)) (node (lf 1908841) (lf 6789077440436839301140) (lf 1908841) (lf 1908841)) (lf 3441021)) (node (node (lf 12013838499) (lf 963865983540690990) (lf 12013838499) (lf 12013838499)) (node (lf 12249124497688531386380) (lf 1130491477735243802) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 958515) (lf 6789149504627947126816) (lf 958515) (lf 958515)) (lf 95666571739182)))) (node (node (node (node (lf 286731) (lf 116557158711348) (lf 286731) (lf 286731)) (node (lf 88859811084653856798556166) (lf 8043618181331607306286) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027415695) (lf 1022418281220735008) (lf 14027415695) (lf 14027415695)) (node (lf 8389566565) (lf 6789194542823244169252) (lf 8389566565) (lf 8389566565))) (node (node (lf 10403029131) (lf 117656670666838) (lf 10403029131) (lf 10403029131)) (node (lf 34637770711055) (lf 8322285620) (lf 34637770711055) (lf 34637770711055)) (node (lf 52232641470535) (lf 1130517868430622782) (lf 52232641470535) (lf 52232641470535)) (node (lf 3211535) (lf 999920076843630662) (lf 3211535) (lf 3211535))) (node (node (lf 7748434236364146507923) (lf 126450682724380) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94905178124557991190806554) (lf 1026937270790029396) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14967070935) (lf 990888684440387596) (lf 14967070935) (lf 14967070935)) (lf 3424597)) (node (node (lf 18143888187405) (lf 6862972516317008347180) (lf 18143888187405) (lf 18143888187405)) (node (lf 12027736542807803314182) (lf 1022424877082640398) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 2056429) (lf 8191210134026410508308) (lf 2056429) (lf 2056429)) (lf 102263507337244))) (node (node (node (lf 7158066364012550996100) (lf 119855693643830) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046766629) (lf 95665028595758) (lf 7046766629) (lf 7046766629)) (node (lf 1071978771065159822) (lf 1022408385884373028) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 2023639) (lf 8560081975002093977638) (lf 2023639) (lf 2023639))) (node (node (lf 112711552868493) (lf 7516979207) (lf 112711552868493) (lf 112711552868493)) (node (lf 1450033) (lf 102262098051126) (lf 1450033) (lf 1450033)) (node (lf 9076798002144061571222) (lf 1130517868967493702) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3326231)) (node (node (lf 10256777044238889312262) (lf 954865381221548060) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 8388976669) (lf 1026940568519573594) (lf 8388976669) (lf 8388976669)) (node (lf 1892579) (lf 7674521152677973508110) (lf 1892579) (lf 1892579)) (lf 3490145)) (node (node (lf 14966546583) (lf 94566321930284) (lf 14966546583) (lf 14966546583)) (node (lf 5973352521) (lf 1022424877485293588) (lf 5973352521) (lf 5973352521)) (node (lf 7584194637) (lf 8191147084731138834454) (lf 7584194637) (lf 7584194637)) (lf 126452897726492))) (node (node (node (lf 1368199) (lf 1035930177802911802) (lf 1368199) (lf 1368199)) (node (lf 3154485291) (lf 963872580610506804) (lf 3154485291) (lf 3154485291)) (node (lf 6107586627) (lf 1022431475763118118) (lf 6107586627) (lf 6107586627)) (node (lf 1007707) (lf 990896383437815856) (lf 1007707) (lf 1007707))) (node (node (lf 3288473615) (lf 8926511228) (lf 3288473615) (lf 3288473615)) (node (lf 3691421747) (lf 8456634422) (lf 3691421747) (lf 3691421747)) (node (lf 14564384969) (lf 1130525566756962392) (lf 14564384969) (lf 14564384969)) (lf 3260711)) (node (node (lf 10268893333) (lf 1035944469373550620) (lf 10268893333) (lf 10268893333)) (node (lf 12416589985) (lf 125352782200932) (lf 12416589985) (lf 12416589985)) (node (lf 9003074083391570215076) (lf 7674701296663068655630) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3359091)) (node (node (lf 53328528777233) (lf 981879285223211052) (lf 53328528777233) (lf 53328528777233)) (node (lf 1679563) (lf 1022418280549646358) (lf 1679563) (lf 1679563)) (node (lf 7449927727) (lf 990883187821690906) (lf 7449927727) (lf 7449927727)) (lf 963864887183458348))) (node (node (node (lf 1384581) (lf 112159112527948) (lf 1384581) (lf 1384581)) (node (lf 97318390292621) (lf 116556554731572) (lf 97318390292621) (lf 97318390292621)) (node (lf 117112149942421) (lf 1130525564072607792) (lf 117112149942421) (lf 117112149942421)) (node (lf 3416479) (lf 8191291218610912624696) (lf 3416479) (lf 3416479))) (node (node (lf 14027071633) (lf 963865983540641820) (lf 14027071633) (lf 14027071633)) (node (lf 31339772698647) (lf 102263037886522) (lf 31339772698647) (lf 31339772698647)) (node (lf 9224371956933029609626) (lf 6051198665889813790732) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3178821)) (node (node (lf 10404369013426366930962) (lf 125351037239324) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 97926681115943860034904068) (lf 1022421578413490188) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 128108608659657) (lf 990876590349172756) (lf 128108608659657) (lf 128108608659657)) (lf 3383707)) (node (node (lf 8338730055520019054755) (lf 1035923578652360750) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 121510062301381) (lf 1130504671874973722) (lf 121510062301381) (lf 121510062301381)) (node (lf 2023669) (lf 7969786161343779700768) (lf 2023669) (lf 2023669)) (lf 918829990421299246)))) (node (node (node (node (lf 1204357) (lf 125353251864628) (lf 1204357) (lf 1204357)) (node (lf 783718705347707014) (lf 837765195719196718) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 16040845521) (lf 1130511269347491872) (lf 16040845521) (lf 16040845521)) (node (lf 7852564533) (lf 8560081973902582349860) (lf 7852564533) (lf 7852564533))) (node (node (lf 11476885643) (lf 1026940570734198874) (lf 11476885643) (lf 11476885643)) (node (lf 105015240155303) (lf 125352647884852) (lf 105015240155303) (lf 105015240155303)) (node (lf 103367511432038939215151126) (lf 1022439173955239998) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3326223) (lf 1044956073788506192) (lf 3326223) (lf 3326223))) (node (node (lf 83418980732527781374738436) (lf 102258474139676) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1126004372998013082) (lf 8412697199984778100822) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 53332690018337) (lf 8191237151226128269324) (lf 53332690018337) (lf 53332690018337)) (lf 3227993)) (node (node (lf 10805797015) (lf 783720901484331052) (lf 10805797015) (lf 10805797015)) (node (lf 14430036163) (lf 124809334865934) (lf 14430036163) (lf 14430036163)) (node (lf 2056431) (lf 990910675210141716) (lf 2056431) (lf 2056431)) (lf 117653515763717))) (node (node (node (lf 565253) (lf 7516635143) (lf 565253) (lf 565253)) (node (lf 11342766245) (lf 1035923579323858990) (lf 11342766245) (lf 11342766245)) (node (lf 62128917192781) (lf 1022424878559035428) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023609) (lf 990896382766727206) (lf 2023609) (lf 2023609))) (node (node (lf 918828891648401540) (lf 1035953267681312868) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 62125695672337) (lf 116555749425206) (lf 62125695672337) (lf 62125695672337)) (node (lf 1777753) (lf 1044959921408114758) (lf 1777753) (lf 1777753)) (lf 3178785)) (node (node (lf 963853893275631750) (lf 1026922976333217820) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 69823216705591) (lf 1026940570264436826) (lf 69823216705591) (lf 69823216705591)) (node (lf 57731139018789) (lf 6493974567954688507918) (lf 57731139018789) (lf 57731139018789)) (lf 3424613)) (node (node (lf 12819030159) (lf 837764097012875308) (lf 12819030159) (lf 12819030159)) (node (lf 14027399367) (lf 1022435872601735188) (lf 14027399367) (lf 14027399367)) (node (lf 7315693613) (lf 8191210135125922136086) (lf 7315693613) (lf 7315693613)) (lf 8321728517))) (node (node (node (lf 204817) (lf 102262903357445) (lf 204817) (lf 204817)) (node (lf 12550774955) (lf 1035930175722176564) (lf 12550774955) (lf 12550774955)) (node (lf 14295916691) (lf 1022439172344627238) (lf 14295916691) (lf 14295916691)) (node (lf 1711436586065756268) (lf 8191237171017337569328) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 5435957261) (lf 954857684640038940) (lf 5435957261) (lf 5435957261)) (node (lf 3691405331) (lf 918836587021303866) (lf 3691405331) (lf 3691405331)) (node (lf 977398781112287384) (lf 122060555640926) (lf 977398781112287384) (lf 977398781112287384)) (lf 3211569)) (node (node (lf 10805780629) (lf 981902372551442460) (lf 10805780629) (lf 10805780629)) (node (lf 104465954111648) (lf 126452293927014) (lf 104465954111648) (lf 104465954111648)) (node (lf 108203214782563297027211302) (lf 7969930266636251168782) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3506547)) (node (node (lf 1297089471455658000) (lf 1026915281362780204) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 1663171) (lf 1022431474689376278) (lf 1663171) (lf 1663171)) (node (lf 1958063) (lf 990896381961420826) (lf 1958063) (lf 1958063)) (lf 1026915279751708679))) (node (node (node (lf 1646737) (lf 116557158809684) (lf 1646737) (lf 1646737)) (node (lf 130304007577741) (lf 117655261069364) (lf 130304007577741) (lf 130304007577741)) (node (lf 121510330671253) (lf 1022424879901212728) (lf 121510330671253) (lf 121510330671253)) (node (lf 3178761) (lf 1044956072177893432) (lf 3178761) (lf 3178761))) (node (node (lf 1543675923) (lf 1035923578652311580) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730988573316399126) (lf 1035930177198932026) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 121510666338508) (lf 990873291277369356) (lf 121510666338508) (lf 121510666338508)) (lf 3342661)) (node (node (lf 12550627467) (lf 8456503324) (lf 12550627467) (lf 12550627467)) (node (lf 125908377182403) (lf 1022435872064864268) (lf 125908377182403) (lf 125908377182403)) (node (lf 15638241449) (lf 990879888884105236) (lf 15638241449) (lf 15638241449)) (lf 3506559)) (node (node (lf 88255274378863047984037892) (lf 837765192095285294) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 130306155323533) (lf 1022425977399590938) (lf 130306155323533) (lf 130306155323533)) (node (lf 2007219) (lf 990893083829141536) (lf 2007219) (lf 2007219)) (lf 981880385338818606)))) (node (node (node (node (lf 1204359) (lf 8926396468) (lf 1204359) (lf 1204359)) (node (lf 1035923583015338118) (lf 954858786031042606) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14966939791) (lf 1130517866417356832) (lf 14966939791) (lf 14966939791)) (node (lf 16443547861) (lf 990906278237306916) (lf 16443547861) (lf 16443547861))) (node (node (lf 42333143965709) (lf 119855693824090) (lf 42333143965709) (lf 42333143965709)) (node (lf 96218744414351) (lf 126452293746740) (lf 96218744414351) (lf 96218744414351)) (node (lf 122610110881943) (lf 1022431477776384068) (lf 122610110881943) (lf 122610110881943)) (lf 3277077)) (node (node (lf 83572884127876) (lf 119852807667740) (lf 83572884127876) (lf 83572884127876)) (node (lf 3959857181) (lf 1026938369496318038) (lf 3959857181) (lf 3959857181)) (node (lf 1585320401457315872) (lf 999920072951316492) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3391835)) (node (node (lf 10805764239) (lf 963864884029063212) (lf 10805764239) (lf 10805764239)) (node (lf 1646665) (lf 1022401787740766228) (lf 1646665) (lf 1646665)) (node (lf 1859755) (lf 990876590483390486) (lf 1859755) (lf 1859755)) (lf 8926265372))) (node (node (node (lf 1613957) (lf 918836587625283642) (lf 1613957) (lf 1613957)) (node (lf 11879653541) (lf 95665968349230) (lf 11879653541) (lf 11879653541)) (node (lf 101553901350691461164236816) (lf 124809335046180) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16443580633) (lf 990906278371524646) (lf 16443580633) (lf 16443580633))) (node (node (lf 1215997189231337478) (lf 126452159528965) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 11216124826914660876304) (lf 117656066375734) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 12691792317210438565960) (lf 138003474939984) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3326241)) (node (node (lf 3825410071) (lf 102263037575196) (lf 3825410071) (lf 3825410071)) (node (lf 1564859) (lf 125351842578528) (lf 1564859) (lf 1564859)) (node (lf 107598678076771388835266596) (lf 7674584203072756809742) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3457383)) (node (node (lf 855771900466610318) (lf 954857687324721196) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 14564270277) (lf 1044959918052671508) (lf 14564270277) (lf 14564270277)) (node (lf 15906676941) (lf 990906277297782806) (lf 15906676941) (lf 15906676941)) (lf 8926511132))) (node (node (node (lf 598041) (lf 102263642112058) (lf 598041) (lf 598041)) (node (lf 12550758563) (lf 963882476215304244) (lf 12550758563) (lf 12550758563)) (node (lf 14698569923) (lf 1022425978875985968) (lf 14698569923) (lf 14698569923)) (node (lf 14093884496544902529086) (lf 990910677089189936) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 9731956877) (lf 1026915279751708700) (lf 9731956877) (lf 9731956877)) (node (lf 3557187605) (lf 963872581281824826) (lf 3557187605) (lf 3557187605)) (node (lf 12765696389844702937114) (lf 1044959923018727518) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3178809)) (node (node (lf 14563942553) (lf 117655261069340) (lf 14563942553) (lf 14563942553)) (node (lf 14161584323) (lf 1022398488668962828) (lf 14161584323) (lf 14161584323)) (node (lf 9076870068535266394278) (lf 8191327224318187470862) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3219847)) (node (node (lf 1319057) (lf 95661135921198) (lf 1319057) (lf 1319057)) (node (lf 14698504331) (lf 1022439171270885398) (lf 14698504331) (lf 14698504331)) (node (lf 13577312605488510795824) (lf 990910675612794906) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 94566926483500))) (node (node (node (lf 7379454317793767374980) (lf 116557159039060) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8707655931444491223180) (lf 1026940568519524404) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 9003002018649834406036) (lf 1022435875017654328) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3293449) (lf 8191291221909447508030) (lf 3293449) (lf 3293449))) (node (node (lf 10403094675) (lf 3624304668) (lf 10403094675) (lf 10403094675)) (node (lf 1405154423445192728) (lf 954875278705459276) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 14832795852) (lf 990876589812301836) (lf 14832795852) (lf 14832795852)) (lf 3260743)) (node (node (lf 120409073868939) (lf 126451354222620) (lf 120409073868939) (lf 120409073868939)) (node (lf 7822338331541218279556) (lf 1044959917515800588) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 893003) (lf 990882087907393556) (lf 893003) (lf 893003)) (lf 3489890309)) (node (node (lf 774711505958748292) (lf 1026916379263418414) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 8707854109071898132676) (lf 124809334964250) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2023603) (lf 990899680899006496) (lf 2023603) (lf 2023603)) (lf 95665028186119))))))
set_option maxRecDepth 524288 in
private def p26904 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13c632984f0816b00e405a40b3807202ca0f7c53303dd0d8e2988362824700ec091411f8076047a2b2c52f0ac93b3e01d8ece826f013409b40b7807202da090c03b0241049601d81248a9314b42a4454d8a5a15322b1c52f0ac5158629785608abf14bc2af455d8a5e15720ffc03d03fd081e01e8206840700f41014205807a08121c0c03f07010dfe01f837e870b00fc1c24383807e0e0a1c3c03f070d0c4e32a8312862b195418a43178caa0c5a2a5c52d0a95153e296854e9f63192c7d84ea18ca63a827d4c03d1f513d060278f409d4f00fc75346678cce00521b0c39d0a620d843054fbb8c16043c7da4fb98b3e098412f860b1f6f116c22e802e9f6b167c2ce809b1e6515562e685549f67012c02782a69f63193c3268b3c9f5f14cc2cf820304fd3eb66ff85371bc93eae26884b09f53019c01082028e673a943994fa78a56173c314820b0aa93e960c48be49f47113428484dc9f43142432e44998932182a7cfc2dd0c153e761118c589f173e2c0304f9b80c23e2c0544f99807600fc24084b70a391ce626684aa8d1b1d3439c40bb80861d7434680ba9f2f010c05d4f738b9a154a33dc7590cf6018235fc70b03a61bb435f4f6b9ed6018239bc0611ee607d214bc7370eb61d9a10cc29704313e5624e84a3038d3e4e38a86a58eba1a923a8c7650ea217b27c8c1d31ef33de4354469b8ebe1a6a4dac32113693e3e4d5832113713e361d584c89f173ddc33c4f898d76076a7c3c6db0e4e1a527c2c0f702553e0e3298ef996922ccc2848b228d0b3be43424f8185a20b4c52346dd8eb61b727bfc6170ea71d6c3a985ec8e2f1d6438b4f7d8d6e3dee3ae868c9ef31d6435d4f778ebe1a127bac32506421f0a58bc0ef00fd22662828b16912f226444b807e9ee71b0c33c4f718992156603085590e313dae7b5867a9edf0ebc0a5851b099210fc7b6c7171ed71d643844f6980960ab2362c7590d89195e0b0807e890b3aa4308857f0cad11f623e85f509093d9e1b0835b08f51cbe32883370e5d1c463ad87109ecb03c403f473f8e9a1cfa7b1c44d0a06136a7b0c6210b9a19723b6c71f0ed93d7e2fb82d908f60dcc0174f5d8bae169a7adc37d080d3cf61e783fe9d470f0403f4ea187a6114c27a84f08633195475083191d460b6416d8f3c8d631d743584f598d7a3d5e2ac80609d4319542d2825f04c23a827aac6bb0dc71d6437146e78e4e1b9a79dc44d092d1d0e2e4865c8b131d0c2c447638caa182416c82db1e7613ca337c66f0ec53c8e32783c70b723c8a7a9c65504ba0cf418b4f11818e10ba38ec37d07fd19d6327871f0eda1c7432e86750bc23c4279ac76f0e391db632784df09ba160c79a46638c9a198a397c6250cc11c7e325876d0ee219d433787610e3e3d4a338c6710e5d19f6030867d06013d4e26f84dd0afe179432b4f518b92189432e4f4f831a3452798c45508ae00ba259c6551e6112b625985fd0959197e2e8864d0c4a0cec32f4f4d841638da7a5c3db07ae00ba7a4c64d0cae1b547a3c64d0c42173432f45578a56155a7a2c3cf1e4d3d0e11e82370a913d06297853304311c8e33887229e7f1d9438f4f3d87be3cee1ee802e9e730f541e8802e9d873b0c38f4f378ad2155239ec73d0ee53cd62f4865c9e6714c4299802e9e630cfc18d4f2f88b2143c27947078e9a1c1a796c5dd1e571d8c3b287489e533a943a34f278b863bba792c3c70c9a3c8e3b8866f0e3e1db433a87610cae179426d4f218c9a197a78fc5bf0b4d3c760f5821e9e37031c12e834305513c6605c842c9e1714b42e08eee8dab3c2c3b646738ce61b5239ec75b0e793c5e12782b105213c562d68f138c96195a32ec64d0cb93c463b086569e1f136c1f3871d0ede1c12786c71d1e171dbc3b046d38e9a1b4a784c6d30e9a1dd2783c04f042e175476e4f058072040c08f4f0385fe018433ec6e50ab31d1433e429b809e156414d82189e0300f411b81e304053bfe0278239052e085a77ec14301f204540ea8efb8d363be63af86b882e31164276416f82e200340b74ef781a60742081c1030202182a77ac03b0c3a0492779c03b02b201fa778c1e3040138162df85789c0330641d18c1c9bfb37f470283a11c0137f61d383ad1bf93bbe32a82570b4d3bb62e98eeb879e169a774c04f047601fa773c0ff02b2047a772c051077601fa771c0391dc303fc08f4edf816202cc2e1827c816300e405846c38ebe1b0a00cc04f00313b7611b8edc801f003c00081f50b6e07e276ec04f03c6086a00cc21b003201fa76dc04f0472087276cc011000a0004030838d0cee1be63ae86f89daf0c0c182807e9dab0f1403f4ed382f63b4619f8b529d9f03f40914ecd80e6135a765c5d708653b260ba8179005d3b1e32682d30c4a0c3c759865e9d8b3aec28e4ec38cde1dc2760c6530a2213ba74fce9f09e53afe1cb802e96a7195412b831695372a6c5a94eb18a52185c2db8eb09d7b12e428e45478a5a151a756c6531d593aee75287289d73194c22c850d07b213aa75bc65308b214341ec84f29d6b14b41be854e95372a6c196897e9d671dc4374c7650dd13ac60f9853e9d5f193438e871f0cea19bc3b087710cae15ec32e4ead87b211642794eab85b2086a754c64f0896136a753c35b076a186c30e83829d4b1dbc3b64ea389e2182418c4ea189e23a7e22f8461005d) (q (ReplayFast.packedGroup 6 0x10c26dec049008a36f215dc6790db60aea345c36b0dda1a2a84ec0f10889426e1fa8444a133423c22250978252004c1064fbf87a63efa84ac5ef0bfa11fa849c58b0b321012815c5c320551a8e37686a29e5b16b47965091874e19ea847c3eb07ee169a846c22d006a011409f8f56a117051c07b848d0259422626b861d0c5a182a843cf97210b1a74348410b8216182a841c0f7022d42060f38202a0ff08dc10b507d894604da83dc61b0a9141e603a8578a0ef156c2bc507581fe0482839c0f90312045a392c6930e4941c604780b2a0df1b24350506d85de0784108506b81063e5c0528f770d1d41a608a903f0255419e04180bca0cb025c0c0506388e60482830c3d90a2213ca75fcfb7209e12ac09a8ebea0bf08fc1014f2d9e5a3c4a82ec2410401416e282901a9d4700fc7514b2f8a0e14245974ded819e03346f65059810e3e5a82bc0db01a234da82ac3af1989414e6f890519cbe146c72c504f9f6e12ba826c6211e8e1cf43a6504b821e00ba77ec3b51df941260f081f4964f09cc1004899964e226458f50478c1e3d22822cebb0a41410e0ad8124822712e408990418892119a81fc69b0d4d40f61b1802ea07717443325029845e3d5a2dac5b520511a26344869ea0733d5c81c4a2f8ba228ba81cc71909893ee67dc8312a06f17a481ac58309b515ee3bb876b0cc619842bd85e11e2540ce2e9863107361572818c1f30c2e14f2817c6390ab940b612982a8a057094c2d349bb8b7226ea4eac5b30b762752814c3690a7d409e78986d50cc1409614183fb0a9d3fd62e98ff48ac7186c2b150238b0a136a583c5b9160d4086046802ea03f18b42b24a378ba228da757c6131d5e1db24ddc5bb1375407639e8fa6a0371c7c330501984c20c5a80bc5670abd15f62be8f12a02b19fc3b04f599eb20742809c67b0d2140462d28280a01f039c2014a5994b22a8418f8af894b30cb41938a58a01b08ec10e49dba01a0cb419489daa01b2a8419789a6a01701dc1c050098b021972803c37308f5400e2299002a00b01cc222500387b213aa800c69b0ced3ffe2e0854e9d5318447d78f0d1d513ff675d851e9ff7095c1894ff98b66183c7894ff7812202c27f2c44b1fc9158e31685629feb0e6c214463f8ba617d42f7839b0aba18fc2554ff38c22188c25c8feb0a3d3fc62b68fa29fdf0cf47e64fdd9d5e136c2bf85831fb93fb630c87529fcb18442428eaf09b61dc47f24feb8e561ca43378ea51fd33c4c2bd865c9fcf3a9426d8fe58b0619727f1c02505b9158e2b685629fc31c8c26e4fdd8cba3d0e3b8866f1e25158e2ae85630b1617547a18fdd042d3f7e0f381fe9fbb078c2a44fdb847a085a7eccf3f09b53f5e3088fae9fab0dac376806086f716fc1bd85469fa7097415645ed8e4617b27e8c2490af13f3e15482ab04b6086a7e6c25d06253e8e2df8fa29f9714b41be84811f93040c08f42bd8cf21b6c15e4f178b6a3c5a7e3c235044e15527e2c45309ea0df423d44859e7e19bc2424fc38d4a19b27e0c61f0a8d1c762df871c858b0b14161807e8e6b0f1c39a4fbf89ea3ef622984ea9f5f16e47894fab8b7e187c7d1c37d0a8d3e162dc8f851f373c347894f85889a3dce1e384da9edf08fc1034f63848e15e27afc2c9058e01fa792c6790db60afa78bc3690a753c3e128830e9e0b14b42a3854b0be208fc2d3826d03fd10ae2cc842a9dfb0d6c1ce4ea9878e3aa276fc2db1ebd3b1e0188f9a9d3f193c787476f8a5a3eba242c64b09091d960ab8f048ebf060c77e475d8ca63a7a3adc0391dbd1d6606d8f6e8eaf16b47924755866e3b1a2aac52b0aa91d3e0228f848e9b14ac7b94219809e08623a5c64d1f451d163178faa8e6b193c7b147318b963c5a29dc5290a75045601981148aa714ac2a941f7806a07da0fcc03503f107d601a81f486d700dc1b5436d806e0db2053c031014d028e01880a2814b00c405240a9806202a2096c045025904ae022812a825f01140974129808a04a208cc033023102f602180bc817f010c05f420f808e083a108c04704210836023820c823700cc08d436f806e0dba08bc033022d0e3e024838e872301241c8438d80920e321c9c0490725198632686608e4f1d9439a467f8ede19fa335c7450cd51bce3a286f28d9f1d1436746c78e8a1b1a344c7450d111b663a286d88d271d1434946ff8e8a1bfa366c7590d991aa63ac86a88d3b1d6434e46fd8eb21bf2389c7310e2516263a685888e1f1d343a546f78eb61c3a376c6ed0ded1c6e376871a8e171bb438547038dda1c0a36dc7270db51b4639386d08d931c9c36446698ebe19a2378c75f0de11ace3af86b28ccf1d7433346cb8eba1b2a2f6c7570bd91a063aa85ec8cff1d3c2f640618d02018233cc67f00c119de33c80608cdb19dc03040158cda0052335c66b002919a633480149e6f171c2958f36861f194418746658c9a199226fc64f09bd136e32784da89bb193c26e44e18c9e138229ec5290a7914fe294853e9e3b013c78e429b84720a6a783c2371e0d3d0e2968f429e37175c78d4f2f8ca63cba0b8c65302e13bc611b8ef09dcf00ec7734ee180763b82771c1591dc5085e02782168437013c10d421f809e087a1cec05107390876027821c840300f41004eab809e3aaa277c65309dd13b632984ec8637195418d44f38ca613ca275c65309d5) (ReplayFast.packedGroup 6 0x214051516b8a5a14cc82f516981ba033c5c9516785da0bbc624516585ca0b8c5d2516385ca2e9a8b0c0790249457e60782e5174145761fa80b2a2b708bc1148c2ea2b300dc01a8c36a2af0ec41d68c9e8e6f078439b51558322061c5cf5151a2a219da8a9c0d301b62dd28a8c69b0235453e23b83fb070945260c89148a29b007403180b2a297331428d8cd0a293064c5af42bb8bb20aea8a3d14718e2089462c5147846608a462248a7808e229c62c449d877212728a2c5d9057d450e6668c211852145460e4ccd999a32e428b8cc0999b146c28c8ccca2832edc28d8bb2a27f30540c18bf4a27b32f489dc5d918d144e609e814317b643845db40ed80d603b289bc157024944d60958f93098144ce07f8122a2631c64264512f9dc2019487750e1829e4382896d0a90d6d44ae296853321ed44a663d8c7707c62db2893c5371829449609e812aa24701240228bd4a24302cc011811ea23f17ec30284b1082212ba88ecc25223732f428d8cc8a23314b429982430405445e60a846518414456281844d09b9444e296853108e20e0a3b7c06b00ea03ac078876e893b14bc298849d07390aee14582baa2233ddc05147818f021e1403f510f87de0ef41c0510d85de2f12877c03b21dd253e0ac8124929b14b4297894d12a11bb603086ed06dd25364a785691299442e296852f1222243c2b4890ca21343cc48251078a5a14bc03480670af144160328ee0a2072de40c78bb8a20343b432448af986614dc63b48ab92e215a44b948a78a5a14bc45388ab0ad222ba84dc0eb2135437633d90dca1ff082c49050fd9e020a9287dc17902ea3cca87cc5950b3a012c0288432a1ef090410150f5828608a485350f3981e30241738ba0a1e332d4666848d17bd43be07f808f1e6543b6296852f00f601e42bc40ed80ea03b4073876ea1d711cc8214adf8a12141456f4ae795ba141c57345598ab21302874c58b0b260aa2873c1eb05b9439678090d721c717042a3507d82aa41f2870c0fd023d437e1ad8382a1bb1aec0ec50db8476086a86cc0fd029e04da86bc1e303fd435607480b0a1a70b6412f8312a1a3055c08f4fdb8aca3f6c2ae50cf8a9e090c2a350cd8b860a0a865c15b1dc140be316902f0c15432631b863d0c15403e077900ea18f013402581c888d711ac47c50c382f61d8c0bd90c106351d8e3048762a183169412f82610eb942fe3128f20a17b12041fd847ea177188c2268fdc88d711ac47e503d8ed21c3c2ed476389e60f7c3b1446b88d623ca80fc39b0c6212aa7d0c6231f41406e33d8f889417170414048ef886a159c2ed446b941623bc2e4865d0ee219bc23588fa91df141c477850511e2116450a4eed8a5e3bb27d1cea51ec13ad61e98f2e9453187c75a4a1582f6418236bcf770dad239e47388fa942717242d784370bb5239e30988e6941b159c7d549ef84fa0a0c16480b293d70dcc1b149e588d6278e19689ea93171c9c3a4446b88d63ebc2f085530c26239c19389e1065e27a4769898a8eaf1aec0e845538b9214143ab865c88d7154c2d690b908d627923f2c5bf07fe101c2a380eb0aee15d403f446b8aa611ac2d6861d0fca278c4f783271e26283c3078fc5142527be475832111cd278e504832711d91f962a985ad0b92141433a8f130c2627840b388e68aa711ac2d685c9217e187478985e10c1e184c4f689e30fce1f947f8837d1f8a3e8c2df857713de153c4f485670a0a19d432e81650eea0f3c855873f0e1e07fc2a985db04ae3c2c1c484350966407c30482db015a40f2505c62511d127de23d84958bfa1922235c5ad217242ec23590bd096e172424a8a0b14523c542f285e10c1e184c4fb832711cd27de30e84b7141a284c2838ff11f46197450a85670eea1dcc39f87110aaa125c17889f69d773a9432e4a2994120cdc4fc4a0b9f5e178486085c91415125685e84b711ea12542e489e713c6188c2838a0ba18a3aec32e449588d60ccc47a90bd096e16b42e48a0b0a0a19d478981650bca178430790ab062e0c5432e85a504c2182416d87730fce279c3f289ed005e1c4424a837d07120d8a505c8f513d205ec75049959e52197247ac5ad0c263c4a235c4b7217a42fc8618a0b0b92198c3bb8671218a18742d68f130a3a147c2f0860f0c2610d44f1846b145211d447a86411f4523d61e788f507fe0cbc2e1899494531874241837d13d911ae229846b1452406c0c388f488d711ac2df8f3ca18b10dc28e50c3a17e42f425b85ad0b923c4c2f086131e421ddc33888e72186278c21b851d0a0e279a861c4b709ea279c4f485072036061c28f50c18a0e283419388eea0070c9c4f04a0b8a02141c28290031441279650590b90642279285fc5ad217242ea85ec5ad2172133485dcf130c26279285cc6111e2504c601480230262413a85bc0cd03a142d617381f4a16704dc858c109020e182a815c3cf0bae40aa37ac4730de942be854866ca03f162c2cc84028813407c2bc44018812164420050ad87fa0fb42d346bf81b61afc21d50ab85b2097c2594eeb8dce1a82351c3a106b2045c351836a8deb055c09046c98d921bd2107c551041d15262e0854886ff0e0c1bf85bf1dd542a63528128a14f034c018804501ee19dc34d90a2a14b164c2d28404a147063c08b50a181f2060c08b509f8776156c7028eea88631c0c357442b8856))) (q (q (ReplayFast.packedGroup 6 0x23c0c0528980460482943c0db1f214a1608581809317262c2ed526f9baa44cc6c6526d84a649bc9368f0704f94a0e3138752a02f049c25a42918da61c3c14885dd0412405a940c5910b4a0a0a93fc03d007209ea860c3cf08091d8e86087630965138622583c709c149f604880b2a4f7262c2ee52798b96177293bc56d24eb18b42af527381d648aa938c56916ad49be14091d3054549b614091d3205949ae026804b038d49a62a790cf03fd3c462eb8f10a4cf09741a1831a9fb33e8422685091fb21dc2932c08f016913be346870f0a7a09942ee44ed8ace1772230c5b30c1e14f21efc4ed09de11841ef802e87bb117c1ee84eaa4c7170c203505f8b86433482f828093df009412a89ee8e4f16ac2b48727249b15a47d351b9828646e28c3c4b7230d426607590988fcb186c3f2509f847a427a844c52f21113afe2898ebe9f7319547dc4fcb8c3e3f2a76fc6091dbd3d0e2d68f42a04b16fc81251a3845a468a90dc3b524353f561d08fd4a05f14bc81740038092000a1b0c05106c13a7e1e38e9ea3430ecc9264f9181f63e42573c13d23412b7e56f8ae6826301b409850a7827a429a85bc149216d1d7e019875ea17f172485f5245828a491258bc04d162d46960a291a4a4c3034482c40a781aa029a91dc0d11f2d0e3e1d6838ea34f05048d350498446412289cc14b2271428e0a190a2a0d7032c835420f8452083a85ac22d2169480e1219202a4530f1491d43d587aa48a28fec23d23f946ae1ec91aa81db1634076476f8b1a1dba8c5c58d231545be0c2916e964f08fc5934ded81a237b282bc0dd20ad3f1e3108fc6937716b44dd4ff18c363fc24eac5ad13a93f1630f8fc48aab18842aa474f82761d3a3a6c6210e99086611c821891d711ac47551b3811a46ca92fc15720e9437e1da90dea2270efc8894f0783c63c1a778c03d1de149762eb80c705593d0e7a190bea4b73b0c3325259959a2be419a8a3a8caf091432b44c3847e07fa25fc4bf00be130a92bc3af01ba19b2364c0eb016d11e630f854c86df0eb429b80b301620f84131836f0d92494a237c46f08f2182a92ac045028219ea929c2290a6e07840fb52518a2612b2927c591085d493611a924b829a19ea924c0e92455491e2cd85a508654916173811aa48703ac1fa9070a483023c83880b11e4e060291fc58b0b3609f291ec6d90d7948ee1f88541070d48e631784b49dab091c76a40998132025c2d3523781e2091c165523581de1112907c0eb241d41fe0f1907e8ebb1d740be802e962f054458b42ab9ef61a947cb800d02510a8e155859b0545488e91183fea46707ec0f752319e663a9c1ad860b05b200ba29fc7690d1a14fa917c5310a5a0e0a916c0e72457023c0585229815a489e12c809aa44b09443aa52238b8602c420052218bfa17d490fc3530c914876278819d09d540fe07b903ea10704ec841521b86b60dfa086d1bb0739042e086810aa433020c90c4a298b7e28a290cc0cb0149485e13885a6a42b0ee403f5213830a00c406d91c5827a4712908cf570e32131a907c3f301654576075915ca16318ec31a90b0a41b1a447cb520ba0263e5a904c2e706010a16373830084f709ec2c98284a40f1aac37f838ca40b10c41c852038a8a080a900c15f236147fe01180b0a3fb156c10d51fb89c613ea8fcc359071947de0c491e2a3eb0f041c151f387760e728f8c1ff21c6080a8f7c3fb016544b689681d0a3db039c05951eb81ce02c28f4c11522e71a6c8b951e7877e135a8f2c0d707c602928f1c085014947861d1838c9f2304f47c8812aa3bf092403f517b827e08d409482ff0d5b1b9c356503f827640fc8bd51dd8b2210ca8edc08323b3032c7cb4f5583a23d5417f51d78d72076a8eac105026d474e04680df016547461218ee4a39f03f409b51cd811e1d6a8e5c0ff20c542460249090a393005c00f807ea38f079c16e4ef59dea0482775ceeb023547160228f5886bb0d741c051c3823e3bd677a8102a38318bc316839c9fab01241ac8fd4a37f0f1422251bd9dfa46ee2e9855ea143050c85040918122024c2d3449f8786055424f84d6a37300cc0ed86b90d761a6c33d8007022d46de14780bca1af08dc86b5175806645d28dac937121a0c844bd438f86b215441c751b381be02c28d8c03901ce01fa8d7c26f081f103c20d85a6a35b0f0c22246f187420d641c6836b0de21bea8d5c51109d546a620e84250b4d469e246812aa34b03e41738114814f099c053515b844e456a8d1c6e705f540a601a8141008a0ecc81451a1845a0bb417d506382b6418a766c0771d9907e611181e103f1467e22884cd0c3a120281fd03f022d000e37f8f5700060e3276ac0f11da9467604380bc99d706440c38ceaa33712345f147278a7a1c9c39d519996ea146c5bb4c919922146c646519799a2145c66f5195812a3cca455c8ab12dd464e5fe851b17f146460c38c06a317167c8c5518f98f6146c63f5165a2ca30cc1748baaa31b03345c9518b850645ac14051898bb230728c3c6050be60d942328481129946162398ecea3072e840a38c20a3030f8c06b80a8a2ff0b940a28114a2fb04ec8bdc0f70251456e17582faa2af455c65583a919893e768ad8f9d188545e600981f4a0930ba482451778296050c5db51759eae1a7c08b51738d7207428b8c03d00720a0a8b7c0d322db) (ReplayFast.packedGroup 6 0x2cde2818b36a5a308fc100513da27a336a8c4cc2d23123032927cc3f0a6e32928b7cc1516e22fd4069814322dd48e600690a2a32b04148ca51dd894610a281acb9d19360a3c62c4fa381a6050c0c781d08aaf3d8439e855690bf162c92748478f720ca4410484386560cbc3c0483f8b164772242c849090a0144026883f108e210c42ac4592471210e41f884710be12140328069096e211426b86230a0e3efc1ec9324907f20fc282885e907f210c41f848500a2012c25b842b079e10d4219851d0ba61ca47d1885e90871214028804b08560f840318069088915862b09304890b12dc424885d25a2211c242883f0a021584395851d086e21522b0cf3f0cde3dcc2f28fae890b1404028804b079e21542d6935b085a10d428e872d0e561c3c79f866f090a3c4c42185e5206a15829adc8550b5a14042e285d310be24e433a8f610eee19c428f81870f254b4642e850100ca01a425b850d07b2211426b885f0c464c9427a88550b5a1d0c2e487750ee21c3c2b0858b082e0ffc1be92d11099158642a8051009e012c21684350bb6159c7d5856126b62132992c84900c601440258069107e4c94222842c9f473e8c49c53258b8a19749928854a6b715a449c51d187720f0c2144b219e224d4c98343df87ba3b241ef4b19807a47424f7c9ef0a0e142459849ef9642141458c48c98b8207ec4f748ad809a014425a488ba6b61404445833f1191222e9ad817b0a024d7486390c3115a3adc44548ad8a0205ec86390c30a0e22b29aec33f26b7296449d50178c42082c32f833b0eea1dcc39f86dd202e155a93bd2770b8215b483f907a91932bec46688c921854d6628981c2a42b014490a52c98b4a164c9644ebb879e0dcc96547059d761c129abc45907b24ce29aac1651d8515567a3873d0aa94d4e1db839ca547194c95184f2a6a318843324fed88963fb21edc3db018a10ca1f4c0eb237d0f961f4857f07c916d699a8760852f3f5c14b85b4a69f0cdc85f534d848608029a5c2d904be0c6a9a4c37709054d1e0f98c3494af11342848a56a68b0cfc1ab5343811e00ba823c5b3208d4a3e329928ea683070c04a81c6a67f00240fa533da5a21d2299bc1f126254c4613382b88a7716cc988853a9e2f4cdc78b533b8b4a0ffa99cc5d307364b5c0d58432a66f0a5c7eb53359d4a197a7a6c33b1e993f9e79a8fe6a6670f1c7ec5331865e0c94497476d82ce14143b650b98b6642e2820c4b92081405e17b8389202d4cbe2b4874ca55b188c956532d8b92198a995c0f923d3050c8f453298712155a993c33b258513860b284e09e1b16b485c44e189c23c347eb525b872e12d2794c50924b61d2a790cf291e414c9621b8ec4a6470ee41ce53218c5e19227cdc5b90bd217847cd8f728af73c8c2bd86610e4617a496d51df878a477a98fc3d9260d16f62de80a11d3d409e2838fdd8c461d0a57bc613204d295e3118fdc92732bdc49c832d14ad3f962828fe48ea30b3c30c8750a63b08cc7ac531b88a213342575319804a00a40c05317818e10b214ac23903d20a5410b473784461cda84bc6a90d9a425a272c60b021613940c05315877e00fc02580e30cad40060a380f920011ad6011866b80e6047a0b5c66b0d6a05aa7aec25d1eb94c4e2309311852e3fe2987c453235545be7c5916ea52303dc8ba528d8b7e4a3285dc505217504c60328130a16f061c85b45b58c2a16d22abc6210aad3c5e30a8f16a063144494845b78b6e40c287bc1e721ed42be02390aea4630144918530d828645d2985c1e9043d4c2627f91aaa60f031c76553058e561472981c5c70bb54c0619a89f4a0d303dc83452d78c624b5a97fc35b07014bf630f90e2a5f71a7484152f9818e06fa97bc45320c14bd6760906108a613fa979c4370b5e177a978c5c90bb54bbe2d789bca5db1b5c15c523da47a0742975c505204d4ba619b92c2a26b050489a52e7832235aa80fc513203d4b9606c8f58a5c70d9424149a7a5c6269c18f88e0a5c70c741918910a5c3031c1a0902d8582175c81652df9302075c4b052dd950a059c4895001a002046296dc5051ee54b6606382a683af0d040eb52d7873612d296ac31f13e54b4e13682750b4d48962e8922486eb16fc79c8375005d282e12b8a0a86eb0dd41ff52d18cde3fe2967c01f00ca0482966c0730595405629490151ff14b2e1cb8362a59300fc01c8406a58f499475b526d858249b20ebc513018e4b1a0eac1d500ae075a963c5d720660e6c765924708560f3c15492c5878a42720b8c45909e605c41e984fea58717247a152c1a266048c16d83149d871d2c7618fa0a047193c32e877320461dc295fc08f23d94af63a9872109b54aee2cd82808aaf17342ab52b984720b2a760c3d91d814ade4a0836912dd4ad627f8eb8a5670e6c31885d31fb54ac606382a2a55f082c2ab50238ea63cfc81152ad8a123f92955cf7b017d4aa606381c6a50b0f3c2014387877a0e1a7e1cfc30255026604c928499fb065467e52a79a3a41ac6ae52a5807e00f42a752a38b3a182a941c44925053a162ec8e84a54316fc20152698c3649a224ac5f509294a7e0bd8316a53b18b42ae529b8bee17fc3245299809e01442b25297878e0f9a94ac20b0e614a4e81588eaa50714ac94141038206048a7cfc02b005a3e7a948c3d91e214a3e22c860aa51b00b41ba9268a517)) (q (ReplayFast.packedGroup 6 0x45ac10682eb0696322241ec52d0a5e0e7c36d8f6319551b6e1cf9391074e1b2e9b78c9c841b2ebc0a28227186e0784173820d0d961b7c17d46cd85de0bac5e981a119110e2e04690d484230844177822705fd084617786df0d4a1b2c4618013025104be96882630326028a02ecb8f01960274021852f0a66004c02e89f5035a066c5e98c1501ee04f45d791db0d221b340978c4b043e0a1c36d412f806220f435485fb0c0e180429785f3044e0bbc108867b025e0e7c243838b140f0d8464e49f581ea2fd407c80fb175e2f4c01d804d1f69230e11382ef04191b6e5c780cb20ce1a5436d852f0a66086c76e8f69044230dc9888c5c80bb16542cf805d055a3da4154405d971e322440280830196201c34886cd002614bc299821f189601745e980fb01ee0bc45fa8baf041a089c41ecee718ed01765c78c89100a020c06588071ef61adc34886cd01ea0274026805d17ea3ed407c803b175d01760268c89035e065c6538c1503e6017401d8fa3175d01762978533043e312c00990fb00ba0cdc0c988ea80bb08344fd805d0a0a0762402c52f0a660a1c1478804900f14bc29980bd236e0a1c402c21f189519ce06c923d0571118606680d917110c3e0c18f5883e707cc1438a9e83e714cc2968461040a19cc187852f043e201461781f3060e0cd48869300900b14cc2968461040a19cc187880505d630cc4fa852f100e19cc18783330b3e181c9c3820b0636230c9c141f38a5e14cc10f852d08c20814339830f066620142cf8607188e30bc1768bcb009a07cc18d90e127062e9c173882283e74c0451a81f313711186339830f06662014303852f0a663fec970821f260220f450d8a07188e0bb45e58ac908c20b8c617483d8a5a0c3c33983330c0e3fec9708a350a5e0cd451f8a39107a0abc51e9367264920f6187867325c2201419a8a390a5e14cc10f883d2232167c2c6827c94734b8451c4a3595ea0cd451a49f5a21a27d28c8c5950b3e2bf6025804f05592b26622830f066620141468b87033e0d5a230c1f10ce60c3c296852f25a2118419a8afd12722bd457d860f0e4d29261788bce907b321c1758c588ce720f43399380907b2b3c568852f159614b45648569149120ee2e38f2c861f14bc1878acb0a5a2b2440285fb0be62b3c2b4883b0c92326c1a68c2d232224aa41dc52f061e2b2c567852d159215a45638ad1107620f432090ed14920d2c1aa8ed5192332446084a49a66e167c2c68a48a66f14b499b8ac8949309f44d8832b14913da629785330472086a462c8c5009e3da23a0c741181d3da62ca859f06863da4462527ba4f63112462c60711894b6601d85330a62025407f802ea4f70bbc5e65271836e043a886ca3503e6266285bc52f0a6631c611e821a98931adc0e8430f861e2a7e3038a9f1fde2d5e5aa8aa514ba0c9c48a4b5596aa0cb418f8afc96ab2624190893e953f28fc4fa832d11f927665e58be30aa22f524bec5950b3e4b62230c52d0a5e0abc1608a35147e28f451c85b326ce11823a0d10d1815118693d84608e771334821430f861e14bc2998287043e14b439d820b18920d2c19f8af515fa2d5430781f10e4e2bea39dc30f0a5e24e419f852f0a5a2d3430385331ff62a7c4ec8205268d19ce2cf860706960c4a187cb5712fa0944169852f0a660a1c10f88050b9e082c7d38c4718921cec3a0834b069a1ba43398c4518160c3c14980d9216e02ee04380bb0d6d2d5e2978b570a5e0c9c4c14b55985e167c296858d04fa4da24bed399064e25f2402d38f06924e744028c71066a2d546244805900a181c2cf8349062614b42978af5127215a457d4b5598e24e74105852f0b2a0d442cf938f06920a943038313140e20145aa927106424d929cec8050a5a14bc5648acb0ad22b3a9c3c335140d31c6402859506a2167c9c78349054a28e2503c9390416286a402c6070b3e0d24189859506a24e3c15283530c8614bc62c8c71185a326c40382891436281c402830905e2301c5f181051e66023c9c388fca7373e944725399a4e22d6251cc52d0a5e28e451e856914694e4e9c98c18a0ab41541d983b11971415682a8cd0a72f0e9c1d28cd0a21f14b4298910ea72b33142a88c4ea727302c2a88c2c8a7f16cc307853f1ff14e461d683b319454e3e297853321b54e3664e853718714e2e29b8c3d08ca2e929c4cb7116ee11945af48c5a706499a403c83d118a082c403497d92fa261a938c52d0a5e49c288bd11717414e1e0c98b7ea70b449c616538382e605dc799535fa6be3192980d30114b94e065688a4906422aca9bfc1b509653e3e7d28f8f13b93e967d28afd065e24fa7d2c325064626225cfcfa5031e06145cf52d18a5a14cc9685369a6fe4da4552537f9f1e0cac1928a5ca6fb42f41c0537b96ca30341338c08a6f32fa45f6826716c54dde60482e3181d3e967d28ba0a6eb316c619826716d930c6116823118614dce1b28480857f08c406c82bea6e30fcc1c0536f8a5e14c4251839ca6db30bc29b8c4aa6d711d49825127a24e3022938d27116a14da65a881f313b94d96296852f26c94d9e2e585c714714d9654c8569153d4d8e062842e92fb14b429789830ad225f28c8c19123222efc8e58cdaa6c3037c03f535f9752119462e513ba276336a9aec23d1e814d6e296852f20f301dc83c53258c1e3cb2982c3bf245d) (ReplayFast.packedGroup 6 0x312c4be828905d6277a0cdc05f032a001a0aec5950b3e14bc299819b03320aa410f412d86aa017c00381911829017e0978c77046208b462e916b186d001e0ae8c9f025e31dc0a2800717a603dc0d081150d3e004c363838a802703dc0228c9f025e31dc0a280330a5e14c434c869f0d4a3d5c1cf9157074632741ce8487025a0bbc85b8c4a800f057464f812f18ee05140888033009a0af436586e50d3e20140038b8f008619dc36182bb186e0b9c8d2811517ea03d400981f5107a2dc41338c5d00be0bf241ec5330a6200e49a142bb82ba327c40282bd000e2e3c097916b18ba010c63b8145006614b42998f01223208146258cab04c60aea003c6cb0d3e01340978c77028a001c61b803d232a2fd407c82e50229001e365869f107a31740ae8c9f100a0af4026812f18ee051401982e7234a04545fa80070026465433b80390d862dc413381f4907b04bc63b916b186e46940d58bf4900b037406d883d18b91b2e0ae8c9f0d8e1b2c1c5c0dd01a20e2c62e8b8f18961b6e11c82991e811b2e019815d193e0af40978c77028a3d5c0238c4b025e31dc2968f01186e0b9c3c142bd873e0ebc1d186cb194505760ae8bf501f204bc63b81450342045435086e706c204bc15e8c768d9b021406a80a2834304bc1728c7682bb04bc63b82e502ba30544fa8b710d9a04bc63b81450db62e3c0cd8c89100a068236dc15d03323052366c0d506aa31720aec12f18ee0514088815d01b2034c0668c5d16e22e3c8b58039009610648ca9165194e2f4c108906882bb04bc63b814502ba07421b0c52d0a5e088411a8cab078a15e20aec12f18ee1aec35e86d902ba30dc0978c7722d631741188145006614b42999119040a3c0465582631896424415c8c9d051610545c742bd828a0c020aec6bb0dc605141169208825f057462e8353182a050c09783610d760af4366436181b2074215ec15d18ba08cc1a98c1501b2050c15e80330d5219ec36d8a0682c308cc848415d82c20d84097c15d025e063c5b889f5a48632920b0c15d02c21a6c296853313ea2dc401c808f164e30dc174834f182a050c08a80f501ee3ccc0268bd293eb05847bb89f5146a2e3c04180a304c64b441358c36946b28d40ae81610d360d3c60a8143022a03dc0d58bd293eb034c1b0415d947230540b08f7717ea05745b8818913ea0d3c62e49f581aa27d48b64a3997ea050c51c415d97ea057451e42bd808e0af20aec34f18ba057451cc0f902c21a6c0c58a3882bb057409780eb0072058436181470276328c5e983c31dd22c5c6258241186e09948244a3d97ea03e40b0869b182a44fc0a18a39822a28d689582e9186d0af69c78c4a825f058436181110066181430385330a62327c51c938f1896011c1c5812f18ba08941a98c15028628f464482bd05162e3c0258a35147e00e40469271005d28fe51a8353271e312c0978c5d044a011c51c803316e227d48b74a35825e31749c78c4b0066011c0b086c3071608941a98c150286327c51c8a3d19120af414581b1171d0af664f8a3514720af251ec225008e0a2451a82bc93eb14b4299826304ce417461b412f825e0d823f4d2550d2104be3f48b8f13ea2dc404181610d864e3c625838b008e28e47bb8033028604bc61b8223241527d6299852d164e30dc9c78c4b02c21b0c34d82e92092098c86a808f17ea03e40c5811502860d823f4c1610d36012c8958c37069e30540a187e90072023479980f505d2064408a47e9a71e312c0b086c3225630dc5b8826b20910e2e64f852d0a66037406880d718ba2e3c5b88b27071630dc131904882c34e3c35380331896011c4fa8bd302761fa4503867702c228fc64f4161989627d45e9813b0fd200cc02386a7140e19dc54f816116e203540698a3c953f1bec1e183b7078a328c64e8cab091a15441c94a3f81ba036c51ecc5d06c30d3c60a4161989627d45e9813b0fd200cc02386a7140e19dc2fd86070c0214bc2f981611946447c1b08c9d147a422a0b0cc4b13ea2f4c09d87e90066011c3538a070cee044430285f302c228fc24384d72136120a51fc0f7027604b451ec2f119120d1451e8c5c940f2f4c2978531073e28e4503864719560e9c64e839d090e1d3a503c39f0bf6181c300852f0be6328c1d2911f140d28e651c8c9e947b03641a38c1494730ebc8ab8647194528d62ec86cc93eb312c1a88c5d044a011c019864319561b6c4fa867701b2201a4fac143100f0d4c60a47e984521b363218caa8423121c29785310916124c65193231939083602382290ced06865c7805d20ce421408a405f975e3da4625852f00be45ac1058c3705ce243a02fc05f029220f202fc05f04222f4a02fc04d041a00ec07e8f330d9a017c113804703421fa44038b8f019a20f61aa8c14900f02340cf8b7101a630523f4c04d007603f47998081044e011c40392d9011a030c0cf8bf516e21fa460a81851eb1201e6448209008e16542cf8b8f055a201c3f49012834301342968533036e06840d68b8f1f6a30545fa80cd164e20f2366c05f041a00ec11380470b3a167c296853305de0bac5e98c89009a03f479986cd036e06b404d8c15171e2fd4593814913ea20f68ce91592025017e113852d0a5e0e7c41e8bd305de3d8c41e8bd300be016c6559157074e327420a8b8f143702fc84b869093eb03340db8b8e841b)))) (q (q (ReplayFast.packedGroup 6 0x14c460e83bd0fef13641c08b650fd30f848354485871202e42ca859d086a10b2234c44908d1068e302852d0a6217cc1c28381077e11fa090c0070242068c5f28485184a14b4298914f03162e82242c0b90b2a16742428c248347048405c80070b2a167441e81a3090b443c242842c89e3062c0c68b5e890b443c01f85950b3a1814303852d0a5e014477e90df1f6a10bc23b84a7021d06a6296853100f601e4039815f245e22b41c041a3817216542ce852d0a6227d421683bd01de0e040d1815f1185068e5ff80b90b3a16544fa842d077a03bc21981a3035212140f9859f0c0e0c6c289860509e200fc04387f700fe08846598b7919922f7401880cb23b20e943f447f78a5a1fdc0b3884510922174426860f21751fde8c89107009e019c296852f0fed12162cf8607063618142ce84f1007e17ec300852d0a5e17cc9b58fbb00ce013c8839191090a2ffc0b387f791421fdc44b889d0ad240d24fac59f0b3a026c01f85fb0c0a181c300852f0a6617cc0288efd1f6a04d475f936b1f7520f605c80070b2a167429784d9107a277e77e8513085d230e03d8079245e22b630285f306f211fc0ab91c9023d20f62ce800709b21e762ca8f188e7b0bb48bd44d98a5a14c41de9370824302e400385950b3a048426c873d0f3a023c907842e900f3354659849317b91e7605c80070b2a1674297879d032e10cc77e848717722de45ee88058e9e020c06586ab0d263e5a3cec0b9000e16542ce910f085d14ee307853a8f0f43c43c3848909162f523c3ccb109262f6a39ec4d90172001c2ca859d0a7e10ba392c52d0a62023c1fd900b23dd1b960268105107914fe8878c2489b3001c29f910f09b11b8e05c86cf8b2a167421646cb8a5a14bc7b1453f8172001c2ca859d0a5e10b4285c5131df912fe302852d0a6217cc1e0937d23e9048600380ff024211dc25f84d901fe048423b8cd489b3067461244bf800e03fc090847726d602e42fd85950b3a18142978501184a10cc0cb84af1df90e2e2ca842e824348bc03d81208027012c810400780261444003436188e613fa17ed029226108461fa84fe834303f4799415da51202c202ed1d30859001e02e81f30026001c32086430342328c63b8c15029a05741a683550346327c6448c5d17a60ebc176823101ba01143c38f02800f001c5d78211000e2ebc2fd859f0c0e17cc324938f06923b9c8708c4b096632245fa8bd305770c2417889168343004c280852f0c82190c6518c77029a057464f83af01b6146c3d0879d203625c47e3873d1ec1017602e81a10bf617cc3248007175e08460978ca48343001c5d781591dc22fd40c38806833704fc17788c305fe1b3c372405da1da4d6c88385950b3a14b429786410c86328c63b814d02ba327c1d7805d18ba3d8c1dd8355182a10b40038baf25b2061c5fa405d993e004c11880dd03362e3c0d0805d0092108c64e41a1a23245620cdcc9f01ba08c42ca859d0172010c02e9159163210b202ec007175e3c0c85b805d189505760a690ed220e004c0038baf007614b429783c508223b541b08579193a317420c823d048601241d28b8f189645640678f0300bb0bbc0ae4013994a329c0038baf00ba004c07f91cb1946145c8688c148027004c2fd86050c0e17cc951819b16e20fd427e419b8c0e17cc2fd86052546001c5d7812f013a2fd402e8013194e001c5d785fb0c0a167c2c68ca30a2e0aec60a81a1095e0d5462e8281031a09a446c405d994e004c02e8ca30576001c5d785fb0c0a181c2f9819b09b24a8c9218b71057a08445c742bd80964b6215dc4870912017c64e4211994e476c392850a8337017430285fb194e004c27d819b095610545c788ad000e2ebc01d84af01fa3ccc040848708c6328c27e83f516e2032c9068717097d066e651852d00be32742448959163e2c8c27e83f5065e270c09681f10a7d04b62cf858d0505017e297853126a501760038baf0bf6181430385f300b9004e0098c9f194e001c5d785fb0c0a181c2f98515194601768e592a3025d004e0038baf025a305464f85fb0c0a017c5fa925f01fe472c2318ca3075e004c0cd8bd3095e44d4442883d25b201745b8419b800e2ebc01d85950b3a01348ca842e80bf001c5d78c9f194e00ec2fd86050c0e17cc0b292a3025e328c0cd805f0e2a3dec352821117a6013407e81a11e660234040923b171d084607d82110255068601d804d01fa067c7da419b800e2ebc0a0815da1c22f4a097c47309f504b60038baf025a04f40a58bd3230a328a096cca7193e036c0038baf03b21adc35d86a50e2e017c6519063000e2ebc07a80fd17a60844892405f993e329c0038baf075e131c108801301fa2f4a009cca7000e2ebc01d85950b3a08445e9804d26c63cca003c12f18ee051402f8007025a31740cd8b71007206840ae8c15227e03640478ca52486327c0098ca70a320aec64481d921f21aec79986e3020a0bec1768bd28027017c003815d227e066c5b88c15194a490c0968c5d01b204bc63b81a1028a138c0d78bd301ee004c08c846309f50aee0968c5d02ba305406c812f18ee017c003913f028a06b40da81d917a6329c35b80f704221a94892415d869a066c5b88039025a04442ca86050b3e181c29785330a620aec027815d043e0aa4046819f20950aee0968c5d025e31dc1a68c890342) (q (ReplayFast.packedGroup 6 0x2e604a800709b202e435fc0db197902e600380b909b232f444e81a307c202548bb885d20aa446c35f489d81720bf617e80948ab32ffc0c18bb885fb06445dc40b9800e13642ca859d01720af487781a180a210b205cc2fd000e136442e9055012a446c44e912b2272049487084630ab202e40d08c068173001c26c9055012a02e47c4871709922f6c61e8045006a08bc33d4559812a44e482a911b000e336c0c381a18a5e2ff45f48bc1006a08bc0228559090e123477e8bf681fb061c5ff40bb809a068205cc00709b2025401f85330a62334405c814b009a03f405d489d90ba19e205dc02f011a02ea05cc095000e14bc5f180b91f22121c77e42fd800e136442e9055012a446c302852d0a6617cc03d8079027248bc231847f21c2080c17e40bb81762e7217eccdb199230fc17e8bdc90bb14b4298800707820e041f091f508c6025426c911b0a5e33240a5885d1dfa121c65e8897875e10ec7b684c090bb32cc66483a5009202540a580070782136488d9119187e00d4426822121b92136296852f0af120f606c80d316d51e763ce86771eee02945bc47e9a72e32c41d98cb68f3b052c09e8bda8f0f01240238c4c8e6f052c354c14918fd074e01a803116cd02ee04a80bb03a512fe06d918c835300cc01a8ba482a316542ce81bd085102e66038cc517c64a1c668919b196d02766238a4918e502560038095013a02e425f80e1009600fc29785330a6206a40a8936b077e0d5403f83530d5200bc29f80c3043e092a33cc5f30bf6192225fc095013a12fc003453f8b3e14b42c68533040a1b8c14040b9813a025405c8007172e12fe8898150890b0bb481f409d800e02e404a809d07821b2c5c48643171614b42b385950b3e0d345c682a926ba2e1c14482eb140a14ec4ff409d800e0f0429685310702025401f859d0b1a027425f848522261b8c2024485800e025404e85950b3a069c2428428897f038402583c10d9614b4298838123ea16742cf858d02ae11dc75184052366090c13e409d812a001c1e086cb0a5a14c432191f50ace17ec2ca86050b3e163429785f3221e136420a8579083208f41218641095609fc23f819f057a1e1c04e9375097e2cac55f927b056228941a682a4897f167c303832b064a12cc527409d938a14ec4e340958172001c5c1809507821b2c321853f000e02e45c1809d0a5a02541e0852f0af2303c6068231183a03745d08145006614c429691f508c60f041c0804b007e16742c68533047a090c6058c0921e6011c25f8c2122261014046802f01ea046434f86a11eae468c70082ef26de2f1225fc047181a03745d08033096e0ebc25f87e90e6d0276298852d012a1e748fa40958a7e30b441e8c09045e00d460e83b1012a4dac610809d181a037433c925521c22f1233cc2bd17ca1a1c612852d0a6211dc8a7838516ca0f8404280a6813b025460e852d0a62027406b8b65229e309204ec83d18121b6c60580e3012a4dac6108c2d183a0ec41178035009600fc2998531013a2d94046802f01ea03f45e28141215e0bc41778c110692303a04ecc0b008e30b460e83b1181208bc01a852d0a62217433c86d106a2303c426809d181630b4117859d0a5a1634202847721be3b3c9c9906d178921769b58c21029a05046078bc5048a3bcc42e83791d9d21762968531109b0e143cec477184902566168c1d07622e843ce8b6501ae213404a8145028e303c98a8c20812b20f460486db1816011c616822f006a00fc29685310cee3ddc34d809517ca47dc42e9072812b1b6c605804b0a6614c404a9195005e2f1407a90af05e206c4608484d983a1e745b280d7174230b41d8883d181208bc01a804b007e167c2c68c0d23124dec13f87dd109a46545e2813b1e49217623183e1070921365b28b9f11c121266088c090db6302c07a8ba10b3e181c5e282f121520c4c34c86c105d2412408a832314811e763ce91d2907b309489585fb0be6444c32447f784923bca3f4c52d0a66098c9a6937a8dc714cc298804b011a00bc354c6050c0e067c0cc810e890b17ec302852f1dfa067c25741518bf617cc90f4121827641a205cc121000e05442428c190d5214b429883b50702437c2978efd017216542ce842f094e2f14371879d87f63092371c3e108c616742c68b65080a486423b868725f62e82354c52d0a6230641da87f6890b001c2968531090a0ef426c838107c21aa48358b728d530ef42978efd245e136405c89f5032e133488f4485800e02e42ca859d085a16542ce852f13bd05460908007090a20f437181510b3a0e243ce415182a214b42988695877a1fa41c0415189b202e45bf835516d61a540a8469d82764a4234ac3890b2a16740ce843282a3033c1de922f08c6136401f8b6302a22d8482c86910d3a1aa4424415196c6021c11980cf074e03bc02180b9009a2c5c0a88fb501ea03f45af9175028a2db4774824116d22d9c14581e1017a083c36886948dc70e241e0884d0196033c37184d90d962daa426c52d0a620f041c083e107122134343869124321b8c26c86cb16d602fc143828b26ba2da2426c52d0a620f041c083e10712010c05c85950b3a41ac426842c9093420c07d8b5f234e2122426c4d90d3a14c429691f508c60f0429785791fa208841218b6d16ce00d4922884516be21269b58b76908b0e94925483d8a5a) (ReplayFast.packedGroup 6 0x26c1f080951972036c296853300f601f41bc907522ee450433b818f1eee02a4131820104d630f204dc095000e029c8878ccd1972036c2968531070a118c23b91772282429c11d8bdb035e464a030c095000e029c88780031972036c33c90550a5a14c48a783fb22ee45041c2838108c601dc1da82a7047641c48c94003800e029c887809504fe0254001851b0cf2001c053910f20aa02e4153814b0a5a14c406180330cee01847bb869b0e061c6c2bc838508c6026c2624579800e029c88780b9012a146c65683e107f62dd40c780a5001a004485184b90719030e04a80030a3619e400380a7221e415405c82a702960be42968531228211dc8a78159070a030c1c98b7507c2017633b8f770911000e33c8007014e443c82a80b9012a14b4298800307c20e142bc805d054e052c23182f907263dc202ec0a7000e443c82a80b900060f842ca859d00b915e6003910f012a12fc8e991528007029c003910f20aa19e405c800289930254260c18f03b5000e153809502960be4003910f007e14b4298800308c648bc1c2806900f60fec8a983930cee01847bb870b087632b45ba848901862fe40c780a524323b645c9848d232a2f5a244c18523c50e4e01a803111410a9e9c78786800702540a58007221e000c153809b08761c2438b84c8813702540a58007221e00fc2ce859f0a5a14c46568049091212346608bd7035e2fe411d8bb3229e02ec42e809a8477060c11d42a7800e443c04a827f819212fc8a9808d23dd000e0a584c10e2a1be400180db01b212fc6568c6107261b6c9ca400389821c6444b8003195902e600380a7221e0254296852f0a620ed477e90df0702121c231847707c20fec05c915304fd02e605380070a5a14c41da838107f6437c23b910f012a333428d914101722dd213fc14b0982225c38d8b75176600c40c787a100c108ee07c917481872ecc83a8bf881730254003852d0a5e3bf486f84a708c6429c5eb40a7812a001c30285f3017222741de922f08fe030c5bc818517fe3b9c05380c3012a08ec0e786050be6001c44e83bd245e11fc01881851992336c6408bff057a2e5c021808323421a448ec423b818618142f98007113a0ef4917847f08c6025411d803101a606146648bff02960af47738b971902010c0538cdb076608d47b840a7812a030c30285f3000e22741de922f08fe06145ff82bd172e020c7738c8101a614b4298838107c21b2c85b911918d231546188c3f0516099c97680a6847702e45bc40c381722de404a80b9113a001c1de80c30d9620f485b823b029614b4298838107c214bc2bc8221048609fc28b8c6918aa30fc66a804704ce104476383a5196509fe2cf858d04fe14bc34182a712e11a0e6228c2f04ce2372153c031012a20f40a5852d0a62001c1de838107c248bc23180471ee20e9434190ff0b2a167c20a82a711e51a0e62f8c3904ce076c0e9c6850151030e04a823b029614b42988007113a0ef41c083e10c0a17cc917847f017214bc29987ad107a22b410d822116f231a4061911f1dfa1fa4891879d057a1a52061c095017222742968531000e0ef41c0823b0be622b45bc852f1dba074c299821b0442087c3d6883d02960f84302922f08fe00fc05d80810186029439b8682915b1eb405c8b79228e025405c883d0476052c2968531000e22741de838107c218142f9922f08fe00fc2978533006222b488f8efd0fd21e1c33b8ec71eee098c0529219010202144618f3301fe08149bc48c380962e5a3d6cf6901721eb45bc8f69012a08ec0a5852d0a62001c44e83bd07020f8430285f3245e11fc297803101a622b488f8efd0fd21e1c33b8f77014a48640428b97057a2ffa456c09501a600c40a58007007e02ec04080a51eee336c62a83b304191a0e3418f8a8f5b14b4299822104063e723cec0310a5a3b1c33d826304ce1a1c77891e317d11cde296852f00861e9c3d68b9d0ad21eca341c3b30d062e7234ac0310a5a19ec763868704c6099c90c8ef117091a0e29685310d2a001a11dc52d0a62001c44e83bd07020f8430285f3245e11fc05c809516ee034c3ce86831ef608ec3658c650e6e2e5406990b718a60a2c8334737913a001c1de823b0c0a17cc917847f0a5a14c41c083e101722ddc04a80d30f3a3ddc35c804b01ca22b409c87370493092475148ad9dee025211dc6050be6001c44e83bd245e11fc296853107020f8405c8b77012a034c3ce8f77115a00c4668823b0fd2314c89c820c8f3b029490c8085172a0af45fe423b913a02e45bb88ad0fd233446588049012a034c018852d0a62001c1de838107c218142f9922f08fe08ec5ca82bd0db62ff46328085046643843ce423b81a600c4297853324321a1c10d822104761cdc84848ad8a5a14c400383bd07020f8420a906b172922766648095197a036c003852d0a62163405c859d080a0e041da839f070a118c0d1911b0296227426087190e2e1aec45688c316f232cc018818500922ffc7ab8ee7046a3202461c0db03b522b6003852d0a6216342ce840507020f0466d489d812a32f4003852d0a62163405c859d080a0e041da83c1073e01f403d838508c6068c66d889d046a320429785332256086c7ce48a196ce44ac5b6489d890e22842968533113a080c0e948a1a39e448a44ec14b01b6446c7b8485d891a12245eb81b91981))) (q (q (ReplayFast.packedGroup 6 0x181495186db0396015c00183650b3e070c18d81f3017602e45d88c4d18724e340c1811b0d8e1a7c061411b85d207e205cc04b0072023479980f5000e1b6c299852d164e014c02b805b00060d941ac80b9174e4db40c1811b0d321be4597838c82371b6c299852d164e30bc0258039011a3ccc07a80c385d2045205cc00306b214bc2a8838f12721bec05c8c3506720cdc50040b9800600dc296852f03c214dc3348169166902a630385f30bf6181495180070db6014c00180370b3e14b42978c571882300c5ef8cb519be07841ac85370aa20e3c59a86fb036e19a418d816915e1029e1e286ca8137023402580391e6603d48ae8060812b481c0954061824e015c02d8003083210544038cb302560d64903400781b2036c230883d18c202348ae8c688007001c04a80a70006030c41e4003812a02a40a180070006444c9b581a100c2440c0e84061800e000c98284630152025426c809b0dca0584850869f00c2046c3479113077e4dbc659804902aa01340a18033007e32f41d192611eae2e5c11093608137001c26c80b9012a02a40a18033014e000c889809b0d3e32f46348bdd0a32011466a849d19660e8c0d18f56813702a40038003260a118c8898bdd0136420a0d1c52d0a6608841158203187d068605c80950152050c01980a7000e000c889936b0a5a14cc35c86bd0236440c03084d90dca32f45ee8519008a335424e8cb307463d5c1108203187e08ac634411b800e000c98284630152025434d90a122264dac0d183e10342420c08d81610dca2f720b0c0070006444c5ff411b800e000c8898b788173025405481430066029c003800322264dac0d183e1260a118c05c84d9107a440c08d81a903aa1ae435d81a116d605845b941d5812a001c001936b222602e426c9103014e20f4054814303b506a60038003260a14bc2668efc82370254003800326d6444c05c84d92206029c41e80a9028606a40ea91d7012a001c001936b2226440c053883d0152050c0d183e1260a118c34d81a102362db4173911916cd075604a800700064dac88980b909b2440c053883d0152050c0d183e1260a118c5bf81a123ad06a60018647040106867bb869b2472029205cc1a90402075405381a1017208d41198c5a83430ec40d040b9841a02e4003800301524c1423191b9012908360d480b90b1a001c001911326d6068c2ce8405012a02a40a18033014e0f840308cbd0dca0ec4634913b17ba08cc21f80451ed5080600380032226336a0eac645000506a632080028173029c04a80db01b23182053c0b9000e000c889936b03460f849828463012a02a45bc80d3014e32cc0ea81a917fd029e0038003222602e45bc858d26d6068c2ce8405014e0f8420a906b172d075604a80070006444c05c8b7901a60efc9b581a30d96336c05481430066029c1f083a703aa2e5c90c86871eee4244106823518aa4e3c64041d5800e000c88983bf01721b2c66d8b7901524c142318095007e012c36d919518aa43d45ee41a9a1421a24244418f9ed22da205cc0e9000e136400183bf007e02e498a818f0cad068600381d50005063e2ce8595034102e604a80a90286001c001936b0a6614b459381a9014e4c14231911322ca046c34f80b9031e080428c8c3f19023354116849d196601241d18f568403001c00184d903ab444c65e418f800e030e26c800322261afc04a40b9800e000c98284630152029c04a81430a6614b4593936b22ca046c34d86b903a902a6003800326d6444c5dc40a7800e000c889936b05f9026e0c8809480c3001c001911326d6156404a4003800e000c1e0852f0a5a3d8c0038003078214b42978fd100c2025400380a7221e14b4298800307820e041fd915323ea0f8423b85670a5e026c65c8bb716ee31fc6298c650066063c11880470152333405c83a30a1632c2054c96f0a7625d204dc007014e000c1e080950a5a14c41c083fb23ea11dc8a48007014e443c0018567012a14b404d853b12de02a4061409b800e029c887809512ea026c061c51b18c102a604a8007014e443c296853100060f041c083fb22a60f848fa87a712de1e94666851b18f62dd411880b90976144c4ad409b812a001c053910f0a5a14c400183c107020fec8a983e123ea1eec3db8975199a146c63d8b75046202e425d851312c1018685b8003800619e4895938f1f39000e33c8007014e443c82a80950a5a14c40018cb900c211dc8a7815916ee41d45fe92131d9e2f6a030c003013632c40308095000e029c8878cb901b63344296853122ee2edc01990910d7602a4231838507f613245bb40a980062edc04a91770cf2026c1538007014e443c65c80db20aa08ec5fe80a90e4a2dda054c003012a001c053910f22ee2edc65c80db013600cc6688cb121221aec03084c08137018404a8007014e443c0018cb901b619e417c90550a5a14c41da90df070211dc1f083fb22ee2edc21d8b770726063c38487a10cf501860018007014e443c82a80950a5a14bc666806116ee026c77e90df094e118c23b8bdb214e450204dc67905f201841c9800316ee025400380a7221e32e406d9055054e026c1f080b9245e02a45fe921309122f6c343867b1d9e45da05cc007014e443c04a846308ee45dc8a08677031e3ddc052800d22e902a600380a7221e4154001806116ee19e417c8393054e) (ReplayFast.packedGroup 6 0x2aa204fd3770e82290419388fe802b001c04a8be501f6003c04f800717ca003c296853300262e0c0678087181a2c9c0538c091ed2030c001800718320d646168053006e302c0f08014812b001c00780b9012a307205cc00f000e015c296853302a10186007800700ae14b42998061017230740a8c0d101ba2e0c6068013057a2c9c0d888488173003c0308007012b490c6124061801e001c00183650a5a14cc04a80b900262e0c0678c0d164e029c9c280a700c2030e20881c081730254003800f013f008c8ae8c24812b001c5f2800f0192000c302859f0c0e14b42998c1d01a203745c18c0d011a1b6c0098b271816043c60484b3012a118c1b78c2d015230441788309156102564a7874126ee291a030c52d0a5e14cc5a581bf04324e4a009c0390a6614c4009400f80c2035404a80c3223e017c05c8c5f179a0354632848d00060d640658b89013e0af40078bec813f035400183650c0a17cc240935f1292027c37840b98172030a08dcc5905de321a061c0c300c1025603080950187035c0038c1d01aa0d546304095800602e403080d501962e2420a8c5f06b22f3404a815f0786016c2fd8605083212d463684d70926118c1c686f10df6027c34d8c69210611cc5d440b986aa025204dc00306ca14dc9b688af05de2f2204ac06101aa032c0038b83181a106420a8007014e1b6c9c98c2d18322f1400183650bf61814296852f185212d42498b2522d6449a030c06116e6001c5b2809b16ba033c04a409b800e2d9420a80b880c32d840308b5f01ee026c249800301170d64045409b800e2d945be809b034e2d7204dcb7d00c22d8404d800716ca033c5b58b5f00ae06745b184f120d20ba48b58b66813703445ba80cf16d6029c5bf8b7d000e2d945af80f700060d6402b805b090e12342488b7702be0f0c26b8463033a2d8c278808721061a8c34c869f0d621bcc0b6836d0a6a3a7a030cb61000e2d94064800306ca16742c6815700c2121c2468b7701362d740688b750786135c23984070889026e0038b65013602e65ba80dd012b0d545b5406180c22dd406e8b6b000e0d545b24061800e2d94001835916c2015c02d806116ba033c5b580a716fe02545be819d16c603ec09586ab0dfe0e442a8818e812b0e242ca859d0a0210ca030c00306b22d8415e8b63001f03ec045400780b6000c06980cd000e003c8a98b5d014e1b6c5bf8b69082a2dcc1ac855100c22d8404a8b6301f6026c1c884312249026e20a8b73092610645be4095800610545b98359057a10645af8b7d092648143a7406181a6003c0039153014e2dfc0668b5d0db62da420a8b730aa20254025919500c10256001852d0a5e00f404a88b480c3003c0698007019a2d7436d8b6922a6029c5bf841516e615442cf86070a5e2d8c25989390612018204ac53716cd005600a8703071d01860db8b6e801f001c06d8057000614b42998039164e003c25f8c3b0096023436d8f33189e03d40308537198a026c0618bf9017202ec0db80951766323435082e90dce1d7c8ad81b918f6191c66640c38a6614b45938c3b21de2ecc8248263249102e606d800f17ae001c00185330a5a2c9c61d80610a6e331425f86db189e012c01c808d1e660324302859f0c0e2fe4259810f030e02a415d8c8c8153091c01c85fb0c0a14bc2988151037a47cc772815b095d026e06d800f0a66001c2968b27187612fc36d8c4f009600e40468f3301ea015c36086c70d3e02545eb90a901360bbc646834518f5025601c80a880c3036c29980070a5a2c9c0078c3b097e1b6c627804b0072023479980f500ae018464680950d821b1c34f809b17ae02a637280bb22aa030c5d9409b80ae0bc4854409583c201640fb826321a901860038345001e036c00384bf0db6313c299852d164e30ec02b80590a5e31ec1718a9303f21b0c37082fb22b6082c646829d13d9003e00180cd001e01845c88359000e029c5ce85330a5a2c9c5c285370072016c06485950b3a10cc04a804d01360f0c24f815508c601fc1b682390dde2e1c37c838e813700e40078533000e14b459380cd170a018404a86e51722000c0538b9d0a6e167c303852f01364e3c5c384b3071e154437d89390d8607e418e92528137001c0538678812b03345c88003000e029c5ce85370bf618142968b81012a0f0c5ca84b1091a2c7c0e7895a812b03345c08003000e029c5ce85370a5a14bc04a8b95223e123459285511ed22e1a04ac0cd1702000c29b800700b20324296852f1ed22e1c1c785510e0222dc368865720da2e2a045c05700b60252030c0cd001e0edc84d8b96801f003c921804b0dca00e40468f3301ea01845ee408980060d949c6855126d9003e04d804b0072023479980f5000e1b6c05385330a5a2c9c029805700b6016400180370a4e106420a80a9017232dc5f18c59180e310c5ad8359017606dc0f08bbf1936060c0f986590cb6046c08a86990d3e1be435886670d8e0e340458089001e07e424785090b1214e40b7830d0d01046e5df85330a5a2c9c1748c42817314cc003852d164e026c20a80b90db6000c2cf86070a5e2fac5f48bc117ee0e3c0f081b70aa21c0418d8bf112721b440f98339041d02e6046809b023606dc05c411ba2ba2f7205cc0c70a66001c2968b27014e023402580391e6603d404d8419082a02a430385f30bf6)) (q (ReplayFast.packedGroup 6 0x33bc68583a1008a1a720fbc0b9007a00fc43c861b10fe153c2e087cd0656203a05cc0b903ee08047fc8838840308047fc88b08403076c01f803b233e0aec13687710eee19c47fc861d05c2080445142e1807e00ec8cf888f1e7e113426e87b902ca059c7a9885884db076c01f803b233e09b415dc5071ff2223a136c1db0c4a1d0c153826c84ff0cac40f424d8c1e3eba0fbc0b91ff221fa05cc1db0ec23a940fb882b0c4a02e43a1887c817321dc28080b90a0e21cc1ec84591d6e05ec99c884110f60cdc7a341f783b609fc312824d007e00ec8cf87611d4a01ac03882a70b92197428082971f7e07da153c81f06521ec214fc1db00da01ac00d806f00e200641ce829f0a024c7c14bc29711061414440429f83b6189439786611ec20ccc427825d24b90a762298a14852f141c284889284ff00fc01d919f0ec23a9413f81da8403114c1008f98849b00fc01d919f0ec23a940ed824d04ff20b441a8275a04e20c2136c0530fb509360ed86250c3a00fc01d919f0ed619c43b385290c9a014c3e787c3059e185c3a98447089a12043e887d300aa12dc100851c848b01b4035806f00e2210a10cc32d0ef1083e2e49332841b14349ab8eb6840310d481841f9886e40f20fbc445206107d61e7840683b71efc411832d119d07562948f7e835316a42d985ad254a22e20d1c4370ac1068601d803f0bde17f4241418f8c363ffa0b6cfad1c1905a60a48d8a82a3159c2a6887881870d0428081d7003249742d292c9088a3c4202ac0550f9d02e643a850510ed027e433850510c901563f085070fa5014e160927e800b011c0218dbd1b5a34cc0298055017233ec0a8809f0b7e3bc40b08da71b92030c6d782670fba1f5c00285371b820fc46dc40c381c64ae204fc0431a6636f404f80c31b9200140b440c38186054405c8cfb00aa014c0218d33008e36b411e85410a8636e46d383e30f96099c6d780e3059505a60a880b919f61f7443680a10f65030e0a880b919f6011c6d68dbd1de205846d38dc9000a22ec436853701864bfc6dc4151817233ec02980471b5a36f42e185c102c237240a883b701863704002886c82a3014c2e085c3008634cc6de92ff1b72027c6de80471b5a014c2e081611b92170c05c8cfb000a0f8c43640b980a6010c69980471b5a36f420a8dc102a2170c13c85c11b4e05846e48005017222ea0b0c23d077641da0a8c043236634ca061c3b7076a37041f18db880ab010c69980471b5a0a64029859300aa3b74061827b01be02343ad40c3808e36b402a8edd1b4e010c69982991b5e030c13391b319f5030e02a87d90fc6011c0248556817314dc6dc80a9876a4bfa02acdbd008e36b42ad8dc9008634cc1508db7053236bc02a85d9013f10546e04055906e232c19b8f1b10a5014e0218d33008e36b46de8be117be014c8d481e900aa085a002c0050bb236ba02acdbd008e36b402a855b1b922f840218d3300a60e6c5ef91a9049a10546e082391b5e17643ff888d106e18ac4658043008e0cec2e882931e12199202acdbd008e36b40298be1008634cc5ef930b2351014e0218d33008e36b46de8be117be0a7c8d4400982e60b6c9334005808e36b40218d3317be2f846de8005052a46a2002c0471b5a010c69982990472038c165800506a236ca002c27719f6010c6998263000a014c02a80090d8a1a1c051819306aa3692004cdbd00122f845ef8263015246a4136809e8153098c13a809f9b4e0b8c0fa409da16a41bc8d24061827a44b202bcf7903a1004e02b89311276004c49c863f0a020182009c60d120224fc30e892f0c3624dc49e893b0026172485c87690e7e1a342d985f30be218847a485691e6e16dc79688d505124a4a030c93d127e186c49b861d125e42e43b08ea51ea2245a02bc93f126a24ec81387710cde187430d893d125e42e449b40158c4a245a009c64d125a0da414b8f171f5e159c2b4876712721bdc81989310c46112423482e12029003e0038013178a003c5eb80dd06aa2f32007c00f0bf6181430385f3002a490c1fa84fd0a224a8a00acbdd0027003c00980150d920fd48d98061013d00560098015001e00e400183650c0a17cc05c80c30786057c0a8848300ae3d7c02dc01f023d015e0018365017217cc30281510906118c00a80c302be004c266805f00ae03d408f40578152004c00a805700b60324001859f0b1a14bc320834d02c209f48d683591dba0f841b586ef0d4a04a48b3809c82c332dc645873d18f1054600a80c302be004c1e180b90bf6181426b8355013e10540d384b4818702a400985fb0be6030c05386488187005405c800306ca17cc302847b001e027c2c6859f04fa00e489b853e8173004c007860524860fd483084fc81530d4c00a409f98d2033c5cb409580721b8a009c01300c30d5400a40138026005400780390dc60252009c015001e004c89b858d0b3a000c1b280c921a2008c05983ff016211cc1aa85fb0b3e16342f9827d22321922009c015001e0184009834f012b45a45c480d118c101868958015001e03242cf8023069e1d6a00ac00f000e032400183650bf61674302859f0c0e14b42c6853300c202545f28015183a034406e8b83181a012c04686db0026474c5938c0b021e0ffc60484b321d6308404f8245129e3bcc231836f185a02a41dd8c11183212c418482f1091a) (ReplayFast.packedGroup 6 0x176018805c80231a4c37f8f9700220e320edc6c9016609dc04841a38b26163c2c6858b077a0dfa0d0c4510c5e1ce20c7c0c70bae0d0c7e94151802e175c318839b0aca4c1c1ed82151e963edc09a84b4825718dc31e810a8173187423f407187864272037c28d051638da036cd471a860a246a8406b804e00ac0c04055828204fc7384039830a00e2029c141025500fe1a48ffa807b128c83e802b073900ee176917c807300c406991c48033162c2cd8282802f076c00c882100aa005c0358039007a01bc01f805500a6054400c803b007a35e41728e0f069220e419d8e1080ab00644638151055e068a029c01700d600e401e806f00a60abc01fc2cb2502006446381510ba200e401f8055116222f403885ab0e8e177c21a843710de170c20140538032231c0a881a3031e006446381510ba222c402980710e8e01b445e861b007a00fc952854d0b5213b2038c01903420542036c5ab10fe22c4036803f00e217742b385690a6e2304819888f09ae12e472a40538032231c0a885d1007600e401f919f0c3a223c81387750e1e02e445e85ab00a6177c21a843710de100427a87b91146062476140b9807a00fc23c92a50ace16a405c418f8032063c174882083470ac493f87de83434cd441c418f803200ec01c8821108e0b8c3ef8cf106a249fa0a8c019002e2002029c5ab007600fc2ee85371b0500660d0801902a2063c029801703461fb497487ea834706840fb418f8c1a1844307818f10f106860a881a1048a08643e141a1807200f412b90cc82a300640d0815103460ccc19d882b105208043e28ed316a613844174201865620220d1c1a30c26014c961832d0f11054600b81510ff1068600c8053002e07dc3f787f10fda3f5c3b08ea5034107de00c805303ee21044138611264d07de19c832700321e5402985c90c223d0c3c441a38032014c404880f0c224b0a0d0d34f0fd5054602985c9003206842d6803d007e1dd43b8870f0cde3c3443084371f5e09342ed860d02a1068600c8053002e409c0d087ef0fe61fac3128553256a1fd20d0c0530032172432f85ad007200f4414882b04ea3f5c3b4870f0bbe0abc158827b0f89006600b81a304021d8475280190fde197c414401984021d847528017003206843fc4019803213d413682010ec23a94029801703ee1fd4282874284db08043b08ea500a6409c32f882d007600fc8cf42018346014c01e8f151ff2184c4068a29102d068e0d180530b9209b48138017007600fc8cf820084db10dc2d68017007a00fc3ba87710e1e19bc2ed85df049a159c157847924fe1fec15887d483471e7c19688128343197c4184019803200ec01f847d096e014c30e919f0906114c14b81a11fba220c0d1888083431ddc7918671218a224a00cc03b007e0064433861d233e120c431845310ca42ec309880c803300ec01f80190a023efc8cf82968033187401f8039080210d401e8a2900a616b401d919f00324bc42b381a080331d243a3866f1d4a3fe400c41a1807e00ec2418453233e014c01c8401079e101c2e1858b007a28a40d0847d04da09fc3078569053e15742088e2284ff01ac00b806f059600f43fd87d505623852136c06b00a6005c03782cb007209b413f87fb0faa0ac4687427f80a600e401f860f0ad214dc14f8d1708221572136c053007600fc136860f0ad214dc14f855d082209fc6c8429f9152222485d889a84ff01ac00b806f059600fc72b864504ce39ac17387c284db09ac3ea42018fe6197c4164053903e184c0298faf0ec23a9400b87fd0cbe20d20fbc017007600fc311919f0fe5014e13f886b103e1f6c2e1832110a2095c8b84017802e080402987d281870b3c0ea409f8e86006e36a8f14802f027c0ed81f70036005c44f8fe50c4a20d204fc1db03ee005c78687611d4a1da438785ad0b92006c13680c30ace176c21b809f1ea209d2061c1f70036005c231826d09ee076c78687611d4a409c0618f61053e22047548862853f01ac03884450a2640cc74a843710d1030e00d81db00da01ac037807101860a5a136c1db03ee005c78687690e1e16b42e4801b08c600e401f83cf0682031c13684350bbe0abc87484fb080d09b61e781db03ee005c78687611d4a3c4428085131ea209b213ac831086e20a2136c2751059080612281f68037006c0fb80531eea08047a9878e840305ec3c7401b83ee006c0bd8f5283ef014c42387de83531dd438792f0831f00f401f85bf0a9d02e62e485dc80ab00f401f818e80370cbc0298f750f8d006645c8fdd110d005e05c81f7002e187401f803b233e076c01e8833107220b423c8a290ace20a441a81a90b9209d43ba870f0bb610dc418401780da005c01f803b03ee467c09b861d0172076c035801b007a01bc0388055117a11e42a785670ada231c2c585930b52170400c839d0b921f7c1008859067a0a94157826c840317249a7877506461c3c10085dc80ab07dc30e80b9054e0adc02a80530fa901560ed85c90c3a00fc01d919f007a11e4514854f0ada17043e787c926661f44229829f00aa1f4c3bb84370ce23e6215bc03d007e22e42a785c10fb50a9e15385bb00da005c01f803b03ee467c09b80b903b6006c01e80710b920cac197881708f215b42b3839d040209b62ee87471d4a0a7a100c03b007200f401f82b5056e09941348d0919f2))))) (q (q (q (ReplayFast.packedGroup 6 0xc840b7430b8ca6180c2fc865515d228b45618b390616405a36fc6df03322fec0cf81a5191e1684788830919861f645ec86530c061954559873905e20bb496b8c51201a31f23ecc6530caa14143ec8aab0676283a3ecc337067227ea36fc5a10b2e10ba361c58d0b3a100a356cc2b0a2a308a336c0d70cda3dec8ed454b8456386a112c54b0d5a08cc1128e328d5b152c71382291c95152e1138235046238ba249cde9044e37da05ec1d11efa02f21fdc1af0955022e06480b305de0bb406680db01b20fd40458e351c9a353c14cc299054308e410b408b819202cc1fa82ef019a036c06c82a10116351477f8d408543318c77f8c508117032405983fb07ea02c42e182ef01b6036400381b1037a022c7298dd11c520a8483f82171c2608f42a58e5d0a6e061c171890c811709bc77f8dcd1c8238ec07d91a91c7a124c0454129845a0bb457386df0dc21a9436191790251037e06f91b304aa1d6a17dca4f14f60ce44f3403b82760bb401d86ad05f51f5e80c802e8fab392473785d91cf11f4e44589ee8fa3064c67546318c6212c23e7c33f21a51f3619e90d306fe1a0c22d41519e363fbc0a8818f05863aaa3e5c18b031a33b22bdc28b0af51f2628289568f8f0d941f24581889614142c090228f8b190424047c386e600ba3dfc1330e6d1eee09983b88f730ef422247b78f260c943de47b389da0dfa3d8c43f1e4d1eb612987ab8a5a17042d347a7a03a197a265c451099612023d2c3bd2139160e138854583ca07fa1e0c0fb075e160a1aec5f70c1211ea0a3c147029605346b8429b83c60a6c02783c10a8a3bc4969843f06b91e7e07b91248f3b057c26b47958186137a3c7c07925991e2625c90270a0e3b123bcc5d7262d1a7630a861912191a5634a869c8ec724644a3833712591bfe3ab86ff13951d7e4ac850912c91d765118509144d1d5e3ab85050a0e27023abc9cf0a0627223a8c6250c42188c55d474186762a9a2dec4370b790cd619a833915691a7634e89b88e732b942818aea8e6f07740b140e381c601fa380c10b0e011c9631790e10a264c6a38ac3cf0ba610b2384c2cf0c4a408a0f3c1e704091c0e085860b0e033f8c0c046ff8a12270a37dc6fb0a0a141c53946fb94fa142453a46f995222a1c2818a7a8cd319a468181951ae519a60c886688ddf0cec47546e5863a0c8c48a86e3866e23fa36dc26b0a6e137a31fc63f14811b4603b807d05951b36317931a8d8b164c2c58afc8d3b263c19d89ac8d2b1a5434e46c18d822bbc563833514651b063608a1106762ab2360c339066e27f235fc1671d850bce31282f28d6301f403c84d68d3b26c419a89988d2b0ce419b898c898b05ec2624693886e411226fc69313ad06161e385af086e061426f4693934a0cb446f468f8c1611ec1b280028d17144426446898ad216da342c39906c51a0e16d81730629173e2e792ae8d0321c44668437116519a66b9819319e5199e0bb802e863305ec18c4665867a49b2331c07b200919862d784372605006e00d90268cb70b440ea46598a0e141458d46578b9a172451b438384aa48ca1afc3c106be0e0a31fd301066e0cec4f04245848a1d5a306c0f722fd17f60a083a5091a131a2c1c141098e3e4c02941858a42061494b45818b06160495e43ed8b2216641f6809123d916d68f283e30d1515662ac85051fc1162628285590cc2198c39190368b0b170483d457b844a286a23ac15b08ea479a2bcc3392075158631285590e461414326844b09b6160c2c286650ea21dc22acc5050eee1564330455b8c5a0be4182830305e608242b2855f055a0a9407183b88ab314143bb86630ac214143bb8559265a2a6c31685c52532188c312855a8ac314143bb932d0ba21894501455b82a22af22acc5cd26a1154606081df038d15360ef81dd00fd150677e842c8a7f0ac493c453b87a20d8a29cc2ef00c114d62df86550b4e3c9c130928d005d149e0188035006e00cc6bf8cef07f635ea286c37d24d1142e68c8d0d0aa2348227bc8bf0f560cb440d44f181b20182277c0d5044a3e2c36640bb8282051c6b54017802e02ea276c0171189138600b938289b3005c90a43df802e0f7a1bac01706e9132600b90c2898b005c3b144c1802e3b2225fc0170eb9129e00b9230893f005c76a4491802e43ea247c0170fc9122600b8ebe8907005c827447f802e3ee223cc0171f6d0b1600b82c488d3005c7af4461802e3b7a18cc0170631116e00b8f4a887f005c79c443b802e3cc21edc0171e650ee600b8ee4805f005c017407f802e01fa1d3c5d107090e8e30292e300050e7600b83c31ec90e4e3278fec848b0bc4122406181f601821c8c04910890e3e9c580028337089c0cd43858c463ca21c0c5050af50c36307830c8223044400141518a2605421bfc6551eb90dbe1e2884c86db141c7f9426d81f209b21a7c3a123f100f61dc803c868b116c965434388b63aea141c451050500160228004861f16ac277430d8c96405217ec0e724810446088918685c300dc7ea42bb865e0ade1958914854f16d47d7429f802e0df422b8f311e7202b420341138c32044a14bc451099a02e2144cd071c0e0f8c6ff428380a20134266862f096109fe028804d10a909d678686d5204d02760f0809c84db062c8bf42458512089484b4219806603641874201802e3b5a0fbc01723bd) (q (ReplayFast.packedGroup 6 0x35622bdc2ef0af51be60ad9074834b01140d2422f8df21cf4707822f1c951f2e3e887cb19fa35b2417c31f065a2ac2416c00317622eac0a482e08fe737f460787f3174120ae0c98cfe9053341c0c68dca83a7074c77b4827921625d41908934904b38346f885d91c0d01be037806c893b12743674823879e498a410c0ad015e488a33ec1490cf9207e13782770b4d206e2c6859f0501205e91180b2902738340c88d9a901f164480848078b164aea351c43b100d065635181951aed1a8e0c9819119ed06560ca8d0682771a8c09d480d82b63f22202c5c3080920268ea81c68a5314a42958b4c900f187c9a4802e8a93187c2a4480193f210dc4fe427984f2485a3ffcf1d04951ff6017843b06c51fee1858efb21411fe60aa91d48feb11a41ab47f3828a45d23f6c7ed05ca0b8c6be47f18b5a16c497747ef82923d523f6ce1905d236223f5c033006e00c467a46fba3e2420437d41a58092069209dc13b1aca04fc6b846f98e7a1be2359c033006a00c467746ad8d5a1aca1d1c5f307451fa617682f11c611f9617682f11bcd1f8e17680608fc3164c99d47df810e059a3eec10f07b51f6e02c80db019a352c6a78d3f1a5e348c174803a8fb314c47cf479fa1ae4bf478046df808a1b7a373c0450dcd18fe06c863e88e311c431f46a382861a8a238c0dd08e11cf6119822b0462089470e40bd81063bdc05e86b90562444237cc2250df1079e0f382050df714cc30542258442439411246f9845a08d470b426584ca137a180c22d05ce0c02379c23105ca0c02376c0350a6e0eb437646e78092011c6d446df808e010c69546b39c3608bc73b46ad845a08d471246a7808a1a9a11cc04f047201fa1fdc3fb09611a9e0218d288b4700cc8a84169828e05a209dc145028604ec6d040e38096038a065c5a31a6e032c68040d78d4e1ab406b80d119c51ab668280cb1a711a9e06980db019a339a351c149027a359a34cce630a32396231fcded20ae35122d1c0d3019a3392222c5c925e21d4479041f583ea11122c7c58f0b4210122a3c23106030514775830088e3033c69c436b80a20ed403f430b8286074211dce970a363a6a0d2c0431a59060e06780d519c505be95586b682cf3e5c7bd8c48825f04f40a58d688043008403f411981d6111208bc64909aa133409b408b8b82002e30d8546800b195432980050016307c61586ad184e13ec23184731746022c5e3813b01ee04bc08b85050e9e1a9c34d8b550231045e09780050016307c61386ad0ca613ec2398ba301162f1c07b813b08c61d3c353869b022e0464266832d163504be00580050ca630ac32a84870a0e140c0b38120811700140058c2b0ca61954045812f090e141c28181678e720c9c59e412f811600140058c2b183e309c356865309f611c460b84fd07c2118c2d085970caa04bc28286f11836128c39c842f02ce06ac5f3412f800a002c60f86ad0ca616842cb812f23ba2c72097c0050016307c61386ad0ca613ec2388c1709fa0f8423185a10b2e19543788c1b09462b742178f11036e288419c8c12811700140058c1f0d5a30ac32985a10b2e048404591dd12ad022e3298005001630ac0908c1f0d5a16842cb850523ba258a005c653025e050c00585170a32069465d84fb09fa118c23883e11942022c5fd818301f242843518699195e1a94090879f17b2128c4ab850512c50486283850312d9022e0058519034a145c65d865309f611c465084fd0b42163c20183e108c604bc32a808f030200a407a810517b2191463e816f032201140a180330d46420c81f8caf0d3e022c1778f5718a20eb48fe8cc6801704bc32985a10b1e330c28d8ccf19b213ec27e84711952100c66183a907c2118c06d86530caa0484320864519c2321411a800b180a0414945400b8286428411d869f00161bcc1b5412197c203dc661846301b60c2c6028be10b42165c21781b102423262185c143030645cc850412f8ca60c2c6618bbd0a36333c0978cd88617194c28b8519034a32ec0978bb485531bec37c41a58a3232fa0b7c2350c82331a070c5f90be21922002c16f0dbe03846678355069a0d4c6428c6f046203741d785a10b2e10bc642814d193219540cc819f180a00145f0830905da2094781416f869a038436f85a10b2e1454649842f1e2206640cf816e81c316842cb80e1033e10ba070c0e117c20d3464c812101ea03dc5de86f519b104863228c850c821cf467040e1824216842cb8429085e3c448e88051033206940cf864506aa0aa4239815f096e05bc63a8bf301c22eb2154cc9502df1f64185412182421b7c2d08597055214542d1815f02dd168e32984fb19950aa632984fb19b105be8e884d681c30b9413681450d421b9c1808221046201fc070816f18cd03866358c950b46165c2c7865500fe46c4070828105522dec134869482df194c2d0858f09f613f4238900e824316847fa85970c0617e42178f11033e06940cc816f095e121c32986550c7e2f445f98c9516aa13ec2398bad0316048231fc5a11fea165c2178f11033e06940cc816f06170c2c1848bc30c7e2b44193892a8c7f0bb41a98bee861719545aa863e82df180c2fc84af096e072c32a816f1932147c60287291d4a3d84184893882df180c2fc84af090e194c28287d917a22fcc64a830b02de04bc5d6416f8e9e062c35381210d66) (ReplayFast.packedGroup 6 0x3ac15683df888208021eece0b032236620d1d2e103520d24773898d060a47541ec84350ca614441ee83df09d6071c1a886370c8621bc12a860901ca105420d855d0f56103c100900d236a16a42e181a3073e07bc37382ad03e2269447085070d3a15a44ae49a5913e1fac7318e0b1d3a04bc98e450b8a163a0a4cdc351132b18dc31e88650c1523964d3893a835306a447246e58dca2404195893c9293235419b88d28707252411d42158c46189448e41a987060f640d483570a220f741ef84eb092a48dc06385d7042a2c822d8c92712760cdc4c341a9870649cc1ec843502ca0ccc19f81b5068213ac7de84950ace266c9cd81a9132a15b422285ad0b62238a4cdd133032906a69cd899510a206a428388d992c224c419288d8932b249c47c92251275262e15b89888e6f2a6c4bc8985208e261a1c1c38311c904a67038dbf1c3e04a473643838e6e0d5c160898b0a2246ac4ca83df0c1215b476d8382932b125404584eb07a61e924c5c73706ae194c4c583d30b8614442758fbf092a0d7c1e28f63080e09bc776498f96aa29741938aa4905f20bc520498b86ae0b248df849523551cde39b81b50a311cf682985d90e7a38fa319c6390c66182a4a4d053108b20942ec884490df29644888985064224ea39bc1b503620f7c1a587371192252239bc1b507be09540d683d310de170c275828104fa125489980eb04860f1439b807e92930f7c12a8ed3086a198c156930f261241d413d8281032a12540f885a90ace46d44c580bd11c21a762e485070a7a1a744a4498d88a602e20d4c1a92659262e4c2931312f10ab6075907084b71d4432e421584b6085415648c1a0a6262c13488c11a0d262e68e826920a237ba11dc23b1c19258e42888548a173a0428b8dfa89ef00c428584f692b71844307861314d5255e368909c90f321e40c98e08928f06446cb48e58a22146246bd33111ad23865aa891491bf0cbc4cd48cf864a0cac48048cd836a0d5a465ce811cfa146c6fd48c791f64b5450c48c59b46380c2468e088cb7194432d48c38b923b0a45ed079237d21be75081b51f7d015643780551b45146646188bd0a2e146474848c39c12382c28a8e069183146c68d48bf84aa00ba45ece950a363a62435c8bb1bbe35744358dc29177052c28d8ddd0fbe356243ccd1d24ca377a32cc659165a140c43c48b995be2bba376c0030dda0b8461c48b78b3e181c27084b2831337646c781891a2922d66ad8e5b1cde39042bd8dc0916337a42bd8d3a915f02b43e148ad943a0cd456b48a9958a2d143d38a3091470cfc0e1454b8462152a450cdcb1bee35dc6f2809d1bd112166fb8d77090a368a44fc89f1be20354683489f81b2034c687489d80060eb41d08cb6913716742488f2e91331b0464b4897800600dc0078bdd008a04fc07d8fc29127012c028842a856f0adc472488f8c4a3f944b442ab85da0aaa446cd6320d63482423c0e52359172e8d9922b039100463a780110d55168684686bc8a7f05cc4234169828605a224ec5b10a7d0fb624e822e825f050c09743d78b420fb20fec57703f90d161eb83448523172c14844a78066400202ec0d300b9078632a84a6833737a40cd81e11bc9222e49c856915e522260e3926b020a00ba443c04900863552420c0d901b639622cbc049108107a62cb85a10865079620781e903ca092a251c5130856128c0e448838c4a23fa440c28d0573033c05f8f870571201669d8d771b462014683487f8196343c6a380831be10e2e7ca887e845f16741c54225844a08ba43fc51308550c2e18581d10292363243ed1c704950bae17682eb1b551f966bb8da31bee03dc3f2917a90f734ec8358d0690f3196459e4757819a03646a3453d931614f237fc6ff0eae274a43bce1b1cd239d473b853710ed05b6705816d10ed219e433882490ef22645978b371685218e73f8e851ca11f264318ddc8ebf35bc8b68cf682431d7c4bb812112c51d7e3af81210f9121d66c285d91b3521ce6f081871c1520ce4198d77030e35ba419c191106521c66c38d9d0bb23652437c149027a36c205ec0cb1ac2398c68f8e751c16052405e47ef85da1fba436c2ad031e4192435c13d0fbd21a60c38c00805b435c016820490cf219c0c38ddc90cf061c4314865a38e0b740f6827c90c7374c2ec8de28a831c542a04861a4920652171cd8d05c635fa42ecd5120d6344a400c6c1086e200450e8337141107f60fe858490b303bc8d648558b921d44429c9950bbd21462d585b109bd00868e382dd04960082427c683023d15061e790930a821002426c0ff0301212623490d489e7114c279454f83f6153a0c1caed063e2a3a065c183019515261d1861f021615240fd86a2908f05dc16c802e908b06446c9483783d2085a048d09901223fdc12a87fc830703640c1463f81e60802238c5c305010a2e31f8470833737c46d18d3b1bd237dc145819a8ae7090c7ef40838106059a037c57300fd01b6037806d106e393a421c1871a691c7608f91c3004602c441e410d879e1c72016c02d021920ae09f857a905320a40c3882a908301146dd43ff8b1a16741ff483d8b1a167420347c3887e1f0c3fe47d7a1a61a0c3eb48399c0e064c68d4837851e38aa41ac4e309f91ede3db877a8fbb181c30287dc9067062c6e54831949610dc52947d180d2019426b473d8516))) (q (q (ReplayFast.packedGroup 6 0xbc472140838a36052c6df82451c7d01de6e184f11bbd00ce02a886b1b96381c7048da31bee34ec1d782310af641646f4869120fe495401a8de4801b1d5c0e886b71ef61a94019816720b200346ef8ddb234e367a019cd351aba34c46aa80fb234d006601f8019035e146401981ab035e161403b90d9032901de0908e0b1d3235840a580d3010500ce082808f24e60ab40c0920f04ae19543e781ad0356423c18988890c12104c29d4019807e00cc07f80190a3200c404b83e100ee142c77385850146064c70586592682071c1e7841b065e060479386fe814701540908dc71c1639d406987ef03a608b411382631c46435c7234097807e00cc00c8519006205b403bc58501fe0d241a581b10b4209a419f8181010201dc0c98e0b1c12368c32c848b064e2b7c5724077913e048405e80a31c1639d436b82be806303fc0479273055a060419f8ffb08c244ca00cc03301fe059401f81b5036604a404b88cb00320f3c84990a50802163c2a0840506b6486c1da91c100ee11bc0bb8ee725360d5c0b7909f10da069434a8fa506460cbc2e48ae91d862b8a00cc03f006604a407f81b3012e035c0da88cb02ca058c1a8805502de20e400c88790a360ebc6838da30d4e37dc01882ed1e0608b42498de503c6130a00cc0ff03664b840d487cf02ee1b647fd845b226617dc94d835d1ece480c00c842c8353069421b83351001069692c8327155e285c19d8afa82df01541558c271c0e341c43d8e091a761a9c6fb83af00620a2433682350535058e7738356812f00fc0198129036a14040b28ee702da0d5c0b1802502ee025c899843502de0abc43784c31f1e172451488510bbe1d243a38f3f0cde3a943a190270bd2178426e8f15163505be41190cd058e0df4101416381fe058a052c4e903a21ae47bb8167014a33a20b6cee706ae198c0f59074825303fc047812902c701dc899412981fe19ac83840cb882e49cc79382ac80ef06d40c087cf0db211843e18373062610443f04033807e00cc03b81950b0a04846e38e0b1d32366409e8ef70d6e1ae4352869b0e9e12e484140778066146401f82ad07d649cc1f980eb07ee01dc0b683dd0dce145c0e385a9184e46ba03bc349069601dc1ee8659067e02ee19382fe80ef04842074033836a06cc03b83e10066065443d92a70a3602ec39b906b1a3502ee0ca83e110f613a409781d10d764a9c2088443088216a41ec81a502c6127c03f888d044208fc1d986b30cf500ce03b83cf036606d406588cb0066492413980e906a2098c9708821058e01540b1855f06d63a8c094839f0e2a08ec10e87e50a361b9c1854033836a01dc06588cb07c206cc8298357051606a4019832f06522a843218382806705bc05d8737051a02fc34886971ef61c2c35b81d11c0e35dc6d183af087a00cc15a925483530d5c82988cb0e72151a065d273088216a41a8855e80ef06cc0da8077032a032c46581a906a223042a341a98556201470484b90909032e01f8077032a06cc0da85010822105c37080cb01e20d440b18957237e07ac94d8fef131606a447240cb82ca00fc1ab86370c860c0c2ae8fcf201a01b423580ca8dc3104420b843500ee06540da85010dc203c43d291bf055e0d4424a80e12536022c8178ffb236a21bc47085ab10a91b869708417082206540d981b504f60d5c31b86430aba41fc03688fd11f223b447888fb0ea2154a03bc1b3036a4994156907104c6232c03b82c90abe414c37087398dce1cdc14682b90466190c40947379ab2146c69d46e7928e3822370c1b524ca41c415682c904c606cc2a346d98f9e1a0c017455f86ae058c23442ff95be1ce20b6c50b0a3211042d4835100aa058c03f8239093e123c110823f10ee05b417582ff0dc21a6c2af85171b3218346e3469da1ae151492e467388fa425430e83790c92091c03f45a987b20d5a2d0ce631cbe145c6f845859a3e347428b8d06853708b4249823b053637920b7ce091aba04bc0e8828d02dd032e2c280cb1a0e09a46f840cb8196052c09e8dc28197032c43f81d10d6e3dec05f826919d116164c98991132e26647cd89930d2a416c4cb4335915a0cd43a042ab80aa035c0e886b71ef6161428d8dbf1ab20aac73645859a3a476c6ae430b8fb6146c1858e711b86168471041298fda04a22afce711b2e18346e145479196414c1ab828b0c8608ec1198547110234ea2a3c233025e074433986bd051a1b648a28d5883a7034c0e944eb9eb213a606980cd19d1103e7318e991cea366474683df85ca11942a3438786723c3a0f5c61d0f4a127c4fb41a98346235c308801b11b1068e49e8913063a238a0bec2330bb21f244128dbf1b263a4409780450766086201fc03f1d8104ae2d88736807f06a401f851906a20d24321830320a63b9c11d812b108a06cc43789db205a434c10b806d14760cb44f8412b807e06a41a488cb02560c640be898a825700fc28c84e90ca606a418c8643047618dc31e860b02560d241a8851910de471c16e899b036648fc2c281eb21d246d439e855f0ad223da01fc1a9007e49cc1c3831903450f6622183de870f3b9c0ca41a3807e06a428883492736142c0bec6e5129100fe0d483d9034600fc274817d1dce02e201fc4eb0c1200fa0bec17d02fe0f64274841708223c2c793838706c600bc1a490d2834706a40d18ee7032a) (ReplayFast.packedGroup 6 0x49f2082c5f30c0a4dcc00140fd80060d9436140e59bee35dc1738de481b317cc30386050d1d034612081fe819b1eb412990fc805b435c01691bd1f8102fe2d68b06810f29bc25c8a788063036c0668d568023000400888b7012100460008cc9184a052c003911b0a2e335420c8b9700222ffc07e87de802300046648c250a2e335488d8419172e017c65980030756001c1b281b5035e2f742468011177243bc41e816c8003000401880871df2048404bc32d0551021e18c80968063025c043800100623d4c4398977124211ac19d833f1d0500c604b8087000202fc06c80ff007e44cc12b8fbf0f9e10fc068808f006222bc017835b1041036666b8cd302ca36641ee897512ee2564485803f0c46184c16f8257067e4a7c4b2844d0bda1d2a05fce0b007e0364770807320e2347c05f819308d625cc4ba897712b225044858921067616bc3118af681b300fc6cc83dd12ea242c17282e91cea388c120833f21a63a0c10180a50b821992069c43b200e00ba068c5c31eb6417a060d2290d0902fe32a833d05823fbc1ab827b101e201c3d690f6817b1d7451940bb92ea25dc4ac8965255a252a051c08f1099021e00080a3017a00647a9833f017646cc0dc8087105225dc479833b124102ee0df90d9106602ea05ec0a31da2025a051c0a3000200fe01f80bb80aa25d201fc03f065a0cbc4d140a3836606bc0008165036a40b404b865506321f3c3418177005e116c05180bb014b029405e833b006625da05ec9e311e502ee7408dfb1b6a3544066814b03b21adc35d8f7b0e2e476c05f85fd1a2639ec2108399103e087c03640a592420cb452240a396662c8c5a48ac514620cec1d34097800202464138183104e0c9c1968a52810f10640de84231cfa375c7408db51cf612341e040838b82153a03ec97511ba0c9449a407795da2d245a38ac50b921d5202cc977124222ac47987a712e100d601a8b4880ab242c029c32b11b900fe4e8897506522a3a01acb47168a22a42b48b4080670cb454840198066006419589b480672a3c5298325134500664e8831d15d9003613c80eb00661b22000c03f00320034000803506a2436441981211bc2382c73a8d9902d203e4172826d23d21a8402c8284806b00040068019007e146401a834902a643640e2883301ca105409081f71d1e16846f08e0b1d32366474e8049074a052c1198218806b0d5c0db90d9106604842d08de11c16358404380d902d2059a000c00d003206e402a800106a243640298833006a372c7038df71aee021c068908704d900d606680771176021c6ef4001801a06e420881bb00aa103420b888700320d4403e83e10882020c7678833012200d442e92a710f6052c27481d1014a1af4000809704c6028c3c78f530dc9028e078849f00fe223411083b31ead025e0e886b90d363ddc0e9875f19fe09b4688403581e200d2048c8331732309c6008c8317760334172932a80fb01541a8800d037210440dd840d082e221c0788435055e140400c866303d642743dc91bf1d9e01f41cf929b092a03844198315205e076c3f581370052086c048895724ba164c782812b12c6262a048c26325a62284356816909d5020e07883510c3a4364339847d212a02e403c83f106fa192430185a7052a102203bc0cd02ce22ec0a48e7080ab00340dd835700aa01dc0a9863d0c6e42ca02ac019001a06ec1ab90d902a606e420888870c7a18dc32190b318d633746138c0119962eec11983b302960862029c7371ab9003600c800d00a60d2c0e14053801a006402981bf0832109c20f8077010620a4006801900a606fc213841f083201dc04188cb25f201548528405062e1b9434a4083903e46ca03bcc27012e32fa02ac00d007e006402981bf08320d44465842708464be428091d300aa01dc3e78ed1062a11ac14c85ff1316174419d856504b6247c4948f23123101de3b184370b61015668d8e6d1bba381c6df80d30fc5014e1a5800c806b207c019cff7211d003600c800d0386003400c803f069216844518341006621cc05d8658806701540908de11c163a646e38e7501b203ec29c81d11c8e1adc35e907f0d4a388c89284bb2119003600c800d06ae06fc20c80c1018a108c20f88cb006620cc414809102b2213c40b8dcb118a0924184886715c100ce00c800d06ae06fc20c80c1018a107c82988cb084e108c97c80332446190c100823b06f20dc44a787d702fa16c2019c59720a6474c46086370c8608042ae839f201a13dc03b80831b96368c6f48d07028213ba006c019037a0d04006905305160d24019805500a641fc2a580911b96381c7048d3b1bca416401a8f7b0d4e495a048c1871bbe146c6ee405380a6368c4588df680a702f4421400d837a0064208805310520d240064053882e10342088341037a0064051844106920fcc029800d01220412029cdcb1c12368c4628e031bfe03ec1a7843100a50416434908f10861d5c4198055024a01e441b80bd830e37546cf8dd30af6373a048c0eb0c3a0242006c055001a372c7048df71a7637c44628e030462033c82c879707221a42051c417081a10441a081bd00320d2407580b30046009436480550cc604648df807d01c2085c13c819b023e20cc006409187e60fdc23d860308ae0242030c0db00c1025e28d8cca80ef382404b80768107210404140979b86)) (q (ReplayFast.packedGroup 6 0x15d41bd41db867e02ca0dec1bd131d074e57d8b5906422a8a0dec00d1da6078c7d8865503e60cfc9708ed11ff6434c0b281770bee0b342ff860903ce074c0ed8503037a445439087231e6a1bdc3b5872903d6000425b8641101a14747d586810a9107ae0f58aa514e23c3455141eb865a044c58941e78bfe174c94c8fdb073214fa0f1c00d1da63ec412b865503e613ec27e85c31e8a3bb419f8ed11ff61a0c0b28177059a02dc0e981bd03b72cb41968a7a837b14a422681bd0a061374390875303b62a941868a9883b70cb430b8b5083a72cf41968a86816f3fec30485ff21a619542e182570c3a40947d5837d0c82190c2408fcb21a201941ab87c304e6104c94240b5816a1ad405b41bf939a271c99989bc837b189c3158aca83770cfc78d818f05863aac7e641a9963a06a451041b98f2a26a20dbc26123d506be196832f133d06a632f8ab8834b2a9419489dc83070cbc19689a082fb29e419489c681a742f488280d282df2c141968a6082d715dc7514167863e0c8c4d441638ba618b4148415382a642ca087c339021d04ae5068af2821f0cdc5014109863e2a1206cc5c3053d033e1938a4c81970cb41938a5081770c9c41740538b7e1432019c3cd079605aa016c5d324e90036006812b0065003600689751216014c0068959006605ec4b280bb02ca170c4bb802d1d8502ee00689751216184c4ac8941006605ec0908f8512c900ce413800d801a00ca04bc511016500b6016803f879e1eca006c0cb007e00340488097168e2c349568ed31661025e04885c91da604ac9aa8096801b003401f40b986fa28a47d58543219e1a72059c17b218e1322006c0910caa003419f8ffb0bfe181c304800101220cfc7fd86090bee3b440b280b304ae003427e80b9012e02ec065cb23065a29d205dc02d1d85025e04b8b328173170c160902d0502066485e8ee306ad000605c91c300ca077400040b39da60242049c5fb01b101de2b387a680d706fc20c81c2806b1954406400d801a058a016c5c9145d0036006895912e600b40bd896512ee17249aa402d904e0036019809300ee1be4766800d005a48ac0ca402d80ee01ac048802d0fa213840bb81730caa024c37c8ecd036a0594280800d04ae4b84869819508b6032c8388f2706ea170c77685c5006a096c38f8097865a29f2049c02d23f601de03b8183168d01de03b803380662d2203bc02d0a02059403580770b92135426980930c46059432e80971d862cca04bc32f0e3e225423489ca812700b400681b50c8a0d5a03ec37d091d01de2e48b15164616b433a406b8a2200b202cc5791d660e1a016c02d067e0242016c641005900f640481c4805b00b4006926b007a0f0c84e83cf00b205540e392a908361e3c04888b71e4d016601e83c3005a4274078800d24d60e7426b8239047e3efc02c806b03864d040e38173082a1f0c12f82d903dd01ae006926b116e1954858813680b349ac16284690d8201f402c81c32682172c0c080ff0cd101668ea813721b2008c035403d805a00349358091099200f40aa84d502b6071c95484fb0f1e3fec86985ff053246ec02c81950175016627d827704e641ec02c8035012e0f7201ec0910caa00b40068077038607147688137018e1b440848107063642242cd85a5007a10a203bc00d24d6024401687f902e64aa42a880770d62135c26c82cb077e3fec86986090a7e116c1b1407789a611a401f406b88d201f405887ca80bf135426982c4805b19141ab800d86a60032015cfbf20e202cc04984f2801b0d341aa802d078603bc91a83cf0f3a059c0068f1b005606640b9817700be01ac2098f4502be136402886550c3a190431a90d31f5610ec01781e702fa182a035c3c3246a0f3c0b2879d1f7e10cc2e290d30f8622144598ec3112900ae32a83c30f3a18740af90c7116e01ac0e490b3026e17fc316802b06364c8c923406ba6963b441e180ef246a1e740cf80c5082a46cc3e1843b05b6043c18d847308ea164c0fa400d805a0f0c0779235079e059c3ce8fbf02be00340cc806b034a01da05ecd531cce39446db8e390133033c4154077878648d41e7805f0f3a3efc0b2861d0c6a05bc20986c100ee326400c85c3013101de45c8121017a0944193807682df0f3c21981e902160604047816e834b4ac47658b2104261362052c28d051e38b2006c02d0786057c0778167218e01fc1109235079e1e7430e8635001a072402f80a5216632646378b9b00320a3413182b880bf165402f8432814b3efc45c8121034a18d430e90b2801b00b40af864101de0f0c0b390c700fe48d41e7879d1f7e031c20a841b253a029444c800d0d823262006cfab001a1b0402c8f4f1bb1029694e88b9014a04820d2c3271f0502967d5832700690036006908f2616092a016c641005a059c04880a502c5066e19d8384814b0664215889302ee05cc869845b005e3c44217839906b6162c0058355006a01640528183865a2a32016c1671126024434190d308b63c44345812106aa18d4016819902ee10ac217802f07320d6c2c5800b05520cb401a402d91261a0c869845b1e22077c0af87d71da20c5c18a85930b364744214879d00fe00b40bec3990ffd05be4038018814b432c3ea886310e200fc172902d014a2a3a0b6c45b0ff9059e0ce8163812204ae768803e8253194c2c8859907a6) (ReplayFast.packedGroup 6 0x4bc97391250d4a1adc0ec905302fb211452c416f800218bc047833f0f9e05bc7fd860907f60144244416f8f9e0004317808f2456018c24441038c5e17d430d863907f6437c08141699dce4d140514167894212620b1c34b24d611a20b0cd3b1bd2368c6fb80991be103964128a588077368c0728df71aee00ec6fd41478382105425641459b4a37cc6fc8deb013234f2084c1c7038a04d494541038206058c74983ad1d0d040e1d78166819705a40a3814481172abc0878ace80df105425a4059821a000431784fd09f61144266861d017642f4081837907de016400084cd020a1b3409981350c3a0a0c228862f0f9606b40d580cb0cd2042438182c5000a1b0202cc4fb09fa0004086862f08a202ec081837d06e6133430e90bd03420e243668133026a0a0c0ef835306aa0d340cb819f022e1f5c2b38161163201bc151827b131e01640c4904d0122022c2828a8080b31a54197805881530d6c054914d03fa23241b580ab005d04c60478130828b37d40a281491ae9059e1d483b11d15058e1d583b31d1104c698c8483026a0602095c4d1099e01fa005c56d001501be2b8806e821b144c00041098c7e0d5a081d19f09f5033e4a781252086440408140cb899a114431783fb02ee0782060c08f0626060205dd0e121d612ba05cc1250246410c09840a187aa169c043c255091100262838693204d000600080c101960024050808714ee0cb45954087810e06f4043832d037d021e00692e1010e14142e485c30caa095c19f8ed11dda0c4c3e7868302ca05dc3a8825b1e3a07bc3ba81a91122289455f8b290e7e05f427d408794e62c6c47a819b0ec1002606580010182021c4ed800d01761724004810911861afc0b28f5302ce296a004c00d204e1dcc37b85c901760d04311864d065a044c086844d0d7e002456d861d019e02e4579400986820f3c3d986c5001104364e688a502de002627680088177276c0f590270ee219bc3ba85c9067e02ec086810911863f640b285870afe4d2c029812b065e3fe426f412b8e7e26a44f98a47152e0ac419d924d02c62a72086c4fb0212230c0b2818d03164b0418b8833036e33da084c183150902ee81387730dee188c326832d02261f3c0848053021a113419480ba821b0ca44e64109865226fa05dc1b9135d02de7d588ef0219021e06080cb0002003405b886f001a4b8405b8087021202ec52d8a8525ba230a05dd0270ee219bc1938ff913ca29547f88fab1272159c3d380ba8213003481387750e7e1dcc2e492e1016e021c311864d065a042422686bf030a286449c8ab1249a04ac7d341859fe22bcc067c0c3156102de97085c30caa095c19f8ed11dda1a0c0b281770cae02dc7618a83065a2cea05bc6230a0e19542e182571dda195c32e87710cde1dd439f83cf1ff6181c77787cf043e230c0678a43150a27a4540833b249a3c341058a7f1c6e02dc53340cf9186188c283865d0ee61bdc3ba873f02260cb40678a2d16722b0c452817d84164ca43e140cf9d862c2a065c0cb0142032c76980cf065a064a067c1bf14f1032e065851103b607aa065c00d018214440008fbf1da64b84043c087118e0cb480140878a0e188c2e8865d0ee61dc43bb86f70dd219bc33880cb14b2033c5378a5b010e147c0c38191070e179c82040cf9e1a033a065c6230a0e174432e87730dee0c7c089832d15b502860d7817c80b3022c0e6400180b203040068001019621bc0c292e1014106160c28a7314f2297c17d8380830b06140dfc31f15c5061647a87690ec21dac3838f350ce206fc282876d030a2b4a0dfc32115b9032e0008059001a032c060416f86462ba2065c86f204e1dc479f866f02de006c47a85e501960c9c96d8a4a82df409c3b88f3f0b92042435f873515a904260848ae880030164060800102de276c00680a1835e1fc42e48b1b138e2c0428283c7014216f421b83e70bd21c120b7c00100b203044ed85c902de06fc542933314c906fe2e4818326660cbc4ce416f8b920cb419481be80030c1c02c84fd01820004970833f1da23fec0b282d903ce087c3a881a903de29dc3e9816e83df0cb41548a730e3e1d0a0d4cabf16523d34512419b9d4a06a2000c65500b2003427e80c125c20cfc7688ffb02ca17fc303860905b2079c10f865700023b0c4f48a431e9a2a02000c5070c4600040b78b3b1476066c566416f9d5e184c5818a2b054e2b02000c50709fa409c461816f0eee10dc3388789065a147458584b70001016602c92f502f607ae0458167039b26a41918a5a82cf0c9c46f408b865a059c19489b680b3030400692f502f64b840458059037b29e40c9c327149d016697a817b02ca188c283819313e6296c7c080588327141c52c8327204e006c52588310eea1ddc30787070e1e19c452a8a130a4217042b381930f8e002a045c0c125ea05ec970816501160cb45718a25244a2afa045d2e1001a4bd40bd81650c46141c19681bd0b92409c3ba87770e0e1b4c3878671063e231c56a885710b610dc2d78a1325e6148428e856704660acc0e68193097619ec1f383e50d22161c1e48365105e3e5c045833b0526222c016c209005906f657c8a3b05a20162060c1bd034900261a085d7079e1f3c7a980091e36063c7e6837f02ee0b0c304853f1d560e643bc87c301824a720d2c1a505760cb44d541e38c36)))) (q (q (q (ReplayFast.packedGroup 6 0xe3c425414b914e040a068c53301a103760038c1d01ba30320a3cc21178a17f460c41419812088c605413f827a000400180370cee3dc47bb8cb923ca2dda081c13b0002000c01b8f5720361c6461081311f1903ce0798c31045630ca024c1030d523082021c04900862e4209ec00307520eac65c413ba2ee460a098c00306ca445a097c5230e523a9412d4129a3e61b3a091c36f00f23b82087c003006e0eac0819038821b30245b286db1859039600180372072052c07240fb801e000c297853119922ffc61f8c8117ba0eac116908d01f61aac44b91a7090e47cc659410987ea0fa2081c14d0296303a079cc3118b503a62ce85330a6205fc25f40e582822f12070c047008a2f2a069c0d3181e04fc5e240d3827a05245e740cb900e09ec4078f0b040503162fb90e321ed030613887ab1e0102ee03a8079224102e621d806e80b3170c2218059218102a627d81052159028e2a28f1f040d02861cd8630811f199c3eb408b83a6022c19d81d3021e285a043d37f062501ce22883b7077a12ac2f784ca80df0df430f848080b311dc942403b824a048c03991fe80631fa41758db0805f18bc87086cd017100a63128eae8043114425840018052000475c800100523adc0178355005e0d4c0ef81dd032e00a40bd81750002143c22c86530c5e09fc25784b5113618ec267864102ce439c010402f806200a40bd80010a1e09fc01784cf09a200ea017c031000200a428784590c5e02ec13f835102f61efc255802f077600ee23481ea805f000401484590c5e143c25580bb00620d443df802f02f6139c324861d1d4e13fc0f585c302c611042014031805205ec0ba802f0002143c317827f113600c431d86450c821334947835709fe06c487391c7049604ac22180f280630004014850f04fe226c317817b02ea116432984af035a0d5c86491c7018100be0148001005e039c0188f2f0b3a04a2018c02f0052000428784590ca605d40bd92bf032e48b41fe83550c5e09fc25784b5113618ec4328166805f0004014850f08b218bc13f802f23a646cc75a81b1035612bc26784d10c8a1fd2017c0290002143c13f889b0c5e00bc31d928f098a00ec7978eb50382164409492c7026a00c201dc0010052143c13f802f098a05d444d862f0c764a3c26784d10c8a00ec26684ff06960ff4072403b82f221241ab402f805200042878ead000200a422c862f0a1e12bc0998135095602ec0178fbf233e02a4963403181d22192017c00100521164317850f095e05e409984ab04fe13fc018802f21a900c61fe800100521164317850f095e06b40bd800100521164317850f095e04d413f889b0ca607ac4ca8356805f0e542344029805e00a40008725226d00be086805900020a5c317802903ba077c1a98355069a032c863806f039203143ee80310c8204ac017808f03d6105442c85c3096a180c0f28478805f1f3c341802e80630314000862f24a200c42578489082a107432487cf00762c6440b80c080df00a41a680cb218e0d541a981df000218bc09a819f01a601bc267863b0c82128c095907d093648d40f483cf0866165430590e710f901be0008029069a032c0cf80d3218e016414b835503be0774317806f03d210ac2559247107e1814910803b237e0f140fa807f211e090c91f81ea80df0004014834d0196067c06990c706aa0d4c0ef81dd0c5e0e5403792350816104c0508b1903d6170c1ea808704f90286000862f0cf203840f585c3014101be014834d01960004252819f01a604d402c83550c5e028c117885f00de182c072c86503d5034e86387d7062e0e5c92340cb80b20004014834d06aa0d4c0ef81dd0c5e06640cb80cb096e18ec320903301a64c64072843500520d341aa81cb00b202440f58a59131e1494970872b043e19bc03689e5118d0396117842b00de1c040b340d380021f3c0dd817302ee087c036802f10060cb43f3402f805e11e492d40cb800218bc9288031095e0144324860908ba2c6423f928b018309ec0f540a38c72023e52c87c9031621d46c9406f800a024201dc16b06bd00c62f785f5095d00a60008029006200ec39d90e10a26051a01dc03100b220ca018c00100760004289800100b200a40ca92730c5e0ab41f9816525c20d14018833f06960d240d681b126324acc10f829702c206449738d851b0249bc04c8d24806349cc93580312516042409a845d00dd00c629f8ffa805301640008029006220cc870834b26b100c6014805900020d2c01890cb10c20b1c26884cf01c60e2a018c059000200c40ca803ba1c204bc899403180520d2c1a88059000203a4924808f20e209bc13b8273058e0b0401d8031226603fc051861d0f9e034a018c62f00760fec3df83b90c9241c4293862f00760fec2f885f3235200c201dc60908ba0302018c0cb052e121c2fb863902060c4c356928b263203d409a821700761b7c97391250d561abc7ab871b039e131c018402980b20004014819521c220a47739133119a1b32014c05900020394419873b00020164072883321c200a4097c5130d9900a609192cf0052008c317848881cb0164000848702d204bc320864510260d5c19f81b5035a06c494580e502760a2c07a92e7224a1a9435b81d902fa1a62097c0010c5e0164243816902de4a2c00f80f5026a04c40da81b306ae0a2c32180e51026) (ReplayFast.packedGroup 6 0x5c000800306ca16542ce86010a5a14bc29985f3003219048ab82250076081406090eb00d600e44c2897f12f20d5c4ad85b306663d240f9403980060d9400b864122ae037400091890072458c02380448077000c1b280190be6005c320822522ae163406e80430b3e09f401d916500d500ee01d80fc80d70004001803722161e0c643867d1859010e021806b074614b4299808b002e010c320808d8b3e163413e800306ca14b46348cdb187e493c132408b840a080c05d881a810b02d41d1406b8086021400b864100d501d664082e5177101ae1e1852d235a046403a876f040e01aa042c0170c82010c024c0010091010e00b8085078614b42998043040a426c40d404380060d9400b86410be6191427f8473044a14bc298919f2646118c04280170c8a4594320889d078600040018037235a211c08c80c90086043433e80230b462eaa042c01706c2005c320800306ca037432280010a5a14bc29985310be6089427f919f2646021410182370f0e000c1b291570102457c022c003006e0112042c0170c82191400091650103240c488890b221610dc662406b800614b466d8c3f0db62de202ec00307420ea46564049a27a000c296895112f20da44a1404580463d6201ccc7b18b617646434023828605245d540198c8a005e00c801700d619e4000800306ca1674300858d0046024c83a92cf00f243bc1b7840301d1008e00c806b0cf2005c091806b0032005c15e80ff0cf2159c024800100060d942ce852d0b1a44bc20180d7106a13fc8a18463011a2504040805c8033005c035867900060d942cf858d00324464011911d06de0f140538075239a07d2011c06b0cf244648b285670002167c2c68023086a029c084827d020a000c1b2852d0a5e243448789051222234430a935f271221442e382670a79008e00b80192286138c08284fa803301ac33c8001223245944854017800201ac33c801700320dbc11e82430046000c1b2858d00ea0f140fa80790c02024c0ae806b0cf200641b78243002e00040018cc9190230fc5dc84650601008e300809304c632045ff80fb187e3154767809d1771006600b86010126000400183650221005e03586790b3e181c2c680190966005c0538109050201ac33c80a7086a159c000852d0a5e4384472911f10a20d5c199844503e5005e2cf86070966006403586790002000c1b2859d0a5a163429980450d960eec04580170806052c011934d0696324401c8c1d17ca4ddc1f18309149500e600183650b3a1634201919301a200e4184826b045a44a44d940238296000c09e82630046308460e8be51832460404283590d0e16d437e84b923c1008e131814b000e05347bb86b90092074200bc08b00d619e42f985fb008a1b2c1dd935b21da091c00c80010c0214b42998b27019e438408f8463001e448c0118f690162005c610814118322f14246810e802f034400b822d0446311a00bc049002d022e035808b008902364b7931312e9022e33c82af0ace0004296852f12de25c44b985ab0b8e177499e8974807304f48c9803921c2022a00bc13d000600dc8e2808b002e053c04680ab0772010c7ac4081845a44a202ec0010f421e8c09f808107b5011609e80dd003201ac33c911901e60174297853121c202446108bc5008a03e423180e5090e12348f98c1881f317cc2fd8601019d0246870813d0002000c01b91c501172f5c28d8bda80bb0064001803700d6012400087a11eae1c6429786790a62438402e8c21028e484424391f280bb000c01b901a803301ac02486790002000c1b2859f0a5a163429781052232459400c836f014e042411088bd04fa0f8404588d1121a24143c1937906ce01749c44019812201ac33c8607223245942cf84b3020a000407c834b003232440818be502620c245264103800e056207cc06b0cf20abc88c9165020a159c024800104c6040c045813d000600dc00391412326034407c81150d3e1a6c3638161045a463a0b0d33f0ced040e296852f15122a2c5348a8d151e185441d4091827a01ac33c911922ca0374079809102c220540814091820a30845d08be5026202420b0c0dd000205668a0932b232500662cf860709660062048c811094d022e0828131221101ae04581591dc20244045834921c201aa096c12d003102460458ee70121043609680030a5a0432048c09117ca44ac000800306ca167c303852d0c864e14259893706120d24608411187fe03a688e813a8123190c2cf8607096644ac00080030a5a02448a580d10a6e46d2068cc3d0a3630ea045c6430116000c1b285fb0c0a180429685f319b603a430381050002167c2968349129a0c4c06840e984821bea068c38f2369022e0458643185a30845d080010221022e1a8808b01d2490c2cf858d0502181c32180d1020a00042cf852d23f60d241898091236a465c1c7894c81d30004074864319922ee40888cda81ab001c60680d516c903a6082808b042200042cf860709fe12cc8c587b707b1022e045911d0116000c1b283ff020a000409d408b820a022c07491fb228503a608280010f4647ec27d80e90121022e1a8808a829b000c8b6918117f1052e8cc8b648277000c29692b71295022e09e813b0002000c01b85950b3e181c29680dd0c864e3c1a4912b228e12cc152814b1922022c8c491412296464c7ac87fb0612)) (q (ReplayFast.packedGroup 6 0x40cc4c04103920e24c41908960806f1a0c01b402b920e2584015891d1ea24d3c280812103b624c207fc45705b6011a07ec00112a103ee000896881eb0ddc1a24049879e381402440cf819e407a019c03309b5035607a80d481f30004090406380c60542047c063011d00de03180368173018c05c40f580c604aa079c0630a99017e031805e81df018c0b6407d80c601f2076c063063103a603188ae8023018c00840e580c61a8a042c06301090206031808080eb018c03a40d980c60362070c0630739037e03187f681bb018c26040d780c6127a06ac0630911034e031843e80ff018c03f40698402018e000806280cf172442940659d8a1972031c7bd0f821ed42e485ad00c6059403280d30f2605ec33a879a80cb1f0428087a30a0a141c3cd827f0f31018e032806300ce01a406a8ed10f020cac3bd40d58f26034e190878481a318a42e740cf8c8240ca064c001124d03061cd85628177186494140b5a102022202bc05722f902ae0008090815300044c340a7849e0ac414840a38c4a4baa04ecc7121b6192201cc1eb0071026e000894a80c312e4030409582ca4bd2049c62f0c3a114402340618e4619c438991150a3e14740308f3a812323e447e88eb11ce23ec78a87611d4a4d3c474408f84b222fa01cc039034502360208917067223a2001c0030145022e0018152806b000c01a4089800618ca042c0030f99020600187b080f3000c1eb4075800614d2039c00325a501c600184e480d7000c7a2405d800640aa02dc00305f9016600191c280a3000c085404f800646a2026c0031de9012e00187648093000c2d340478006182a022c5ad25e1010e2d685b91285010619b86ee8077178478a4039919e235419088d0806f434c047402b8daa23d2011c0af00b1007e1e18072803b3c8c7cd8742803317542ad40178c3a045a007c02501bd001e1a683128007005c0038019001e018c00e806900060d942cf858d06aa008c0fa81f10eb5005e007804b07da005a00cc017001e0144027801f009a001c296852f0dea19143208fa922ca206440e880b0112046c4ec4017801e001c1a991070cf1003e00b80070056057c00780ef078601fc25b8019086a072c000859d0c0a14bc90e864106aa07cc01b823712fa195c01c84cd024a336c6408bb905ca442a01cc00d024204ba01bc00700560d543208019011900ae300801901261634003800f01de000400183650b3e33241a98c810cf20dbc05383c5048601e40fa8c6904fa05741ef8bb88033001c00c800f0786167c296853306aa216484d8471040a003c00380190786426c1aa859f10b211c40f988b7096e005c21a81cb000214b409690eb0a4a4594396886f22161c3c42892f08033005c007867906de090c11e8007014e042421a81cb000214bc45b897d025a07cc01b865709f604143928121208a096a007c00706aa0064015858d000e00042cf86070c82003c26983a3069a0c4c01c8281227a239201cc00306ca0ffc05d92008057001c1aa801921d600640f98007069a190432284b700060d942ce858d0056100c04a83ec8057001c0e5800100060d942ca859d0c0214b4297853309fe13f4040919f22ca081406680ed1036195c015800d0a023ff412d4019802e006433c8cbd1992000c1b283ff0c02024c00380010276145401c8cd48033001c1aa8007002e19e400183650b2a16742cf86010b1a0d349ad8019080600dc05480392232167c2c6827d21c2172a01cc52f0a62069c2898128806f18142489060803313f427f849125ed005e1a98006801f000c1b283ff0091001e00080070032005c3208039009e0114028889d000600dc020804d001e034c33b869b0076019402d403b80a2013c026852d0a5e45ac8b2880b1032207404d89d9190e18345df4039802e00ec0ad8007008601c41ce83e10442001c8b580170c82006482190e101a600e2021c047007643840214047800e011c001836507fe00ec00b815b22d6190400c800100ba134c234808480bb000c1b29157006e3b3c0078c2517ba1ab48e24047802e43ac01d4045808a08d41148c46808b321c1138c588087001c00c8f6901c245ac00b86411f3a034c007810d0002000c01b836522ae3d6201dc019000e45ac8b282af000207cc296852f121a243c489910b122217349924023800216542cf852d0a5e3ecc3d487bd0f161ebc3be860f0e4e1ed2003c01900060d940218023107a0f8400b80010b2a1674300852d0a5e14cc29885f30c820894003912f0076081410180c122c2438423184cd001e034c170932318f22fdc5ea8c4d0a72306201dc02300060d94021883d000e005c0ad83ff01d616342fd859f0c0209f438e4039801e000c297853108c613341709323196e448c37640078046309401183a3002e000c1b280190be61904112800700ea00ea011c01721d6010c01c83f50b3e163414080170c8214cc2968205021a000c1b280190be6089406a83e1000214bc298916500460114231919f05c24c8c8858cb6808b0064299859f0b1a010c01c83f5050214b4102916500060d942f980170c82089406a803b8002000c296806b121a0d9c482403980860f8400b800100060d94296852f0a6614c42f980dd01fa00e42318473233e4c8c02e80190c8208940359165040a3ea43cf88af0f0e03d43f9930d105900e602180fd01ba) (ReplayFast.packedGroup 6 0x432981c3007e022a050c65308be1f62021c04305c5027600088d2811b10e42b585da80fb13d403e4061a04e1ddc22686230b92141430c870900c101e631086890e661d0a039c64d1d4a402433f40578286015a036c4fd002e13ea034c5f90126004202dc5130341014e3b387731fd1012e38686f71d4a1d9c7f440478002000a021c2e505d2386a003c04301ce095c003804b239a0d4c1a68ffb0c124a6c02382430aea03ca025c34d062d001e12b80070086039c12b804b0c8e01a41a383bf16a603148e6404b8096010c76882d905b6039c12b8311257e06648e68081205a3c1c029404b8bee010c32a85ff00960b6c073825700f20cfc94f8ed1000206640cb84fb239a016c8168463099a3c1c04880f9017a02946938d490de63532021c1db0086095c23884fc8087010c13d8a0b1e02203c4038655069a2d4c039819900a701b405540478486195405a4043a68a095c505827b21ee0d24189403f9d6e0594287800303b600fc19983410122010c3098321127e245c961893a8087262449e9225125100fe0b2850f03b600fc4c4893d1252489408d8038807f143c0ed8b570006184c28781db0ca600fc7df80930d9a010c08382dd21ce3c4c0f687611d4a0c8448b893b00a642fa01fc0030c26143c0ed862f08b2194c01f8171064205d4009804705ba439c0f6893b2586014e92e808c807f143c0ed8001122e0004019c32100050066085930f002f005c15b8989002f00cc00b80550032014c00f89d5007e137a029c01f00aa006400b80330b7600fc28286250006184c04f8978807f1414312860f1ff2295c051809f0ec201047528f611536075c4af4033803213d4075401789ea247c02a80190a0a005c0878655003e248c3078ff914ae1d8448e8ea501263d8416c92b31249005e00b891700aa141400c803f003e0fe449189270c1e027c3108215124a1144266919f21c2028200cc017127a029c12e88e309ea25ac02a809d0b121dcc36e87750d1a195430e8985067a000c4948625059e00cc4b08093099a0b64029897b0b6e1a242b3898100324c82053c8e309ea25ac02a809d0b121dd404885d1016e25847ec857f12521b4c06389810c5a174c0538984818f4a544c240b7802e238c04e893d09ea25ac02a85890eea1cfc346865507c2118c243809312520b64001805312f63ac42db85670de20344082409d802e24f4471805509ea25ac2828655130a24a431280411ea21dd43b980030d1a0b3c019802b01260b64029897b0d124b7a019c64d089a0754084897a803b01044944017860e00e2001c09d003a13ec01980911226000c4808915013a242402a8505002e241c226801d0c463f9c3b08ff909fa04244864033922a027448480550a0a005c483844d0c463f9c3b085d11fb23e841e3877512061cfc4898ff9121a3fc47d5890f0ace3e9c47f4003922a027448480550a0a005c483844d003a188c7f387610066240c48984fb1ff224347f88fab121e000c012856725c21554048820b11fd00ce04e890900aa245400b8907089a14147b987230eee1cbc47f40178a26005a00fcff10049005e05b801d013a005c48780cf08a213ea00bc91511fe189409a812700aa02744848505003a3d843ba87730e7e1b7400f838909521d3408b856712020b4c19b82f505f2005c27d401f922a027448480550a0a3d843b986dd11fe1894093801d003e0b4c19b82f70342082c27c8091079e4c1a00fc915013a242402a85051ec21dc479f87730dba23fc09990e1024e00743bf8783120200cc98380c71e36063c1e7842b01e213e400f82388067189428280910082082c17b85eb05ae0b540198558822f3d843ba873f0aae0344104818f012102de04e801d0d9a13ea00ec913122a0274484891100aa14142e485ad003a240c01d870f022e18443078905016e243208bc09d121224542828118813b045c987890500aa027448841179226244402a809d120a13d448181170ee21ba43378faf0bce114c48a92f7142a05944808039070e046e9708090822f015448a9027120e083448781171e8d0276489891504ea027448341199106027a03ec3d300fa13547e241178666025c08c409d91fe244c04e86112586244204ec09d03ae045a04ec11911fe06ec020400382321954199861d0006241c049862f099a0b6447f809d031e0102001c911012e242448786210a121d0c3b8866f003a240c32a85cd1ff23b0c486816516a6000a08cc6e31201045e02088fe822b06944c540ff87a227aa066c65501fd01ce03980cc81a7193c2c0407581a601d2088c4d309aa01fa087c91712520c944694089922e23fc1908928806300c471b80311b6a0bbc732408781a64a82012cfab0112187c1be80030c061f12001c0870112009427a85bf0c3e0df48678a29079e014c00185c5233e13540378001088e03e40878165215600e2043c0890b7e187c1be90cf1f5628a405892852366160c946919f23e610ac5148fab0ae6021c01c410f9316096c3b88f3f09ba042e4b580eb91b60cac48440b1878a110c03f4089804a022432a8038811328a47d5857308da022204cce451abe371473080991ce500962df837d079e101c79e80eb01620094934405592ea042c02a410da1c20a5a085c97512e625dc485861312424b0c970804080771da43ba803b0e8504262df803e820b))) (q (q (ReplayFast.packedGroup 6 0x1bac16786fd12d6141400b8f510b8203043b9808513021b7404880410f4e082c2b082f30ace254c17c800f0125005e001897b0c2e00644c489290c4a0b3c2e4864d090e14140698f5112a61dd43b984510e7e1c3c061808d089e0e34067932f1301004e02a8003022a172400988e3007e25ac2828017130240cc2b3856d12f624a430b830f0eea3d4200bc055001200fc4b58505000614ac3108f6100f21dcc4bd8929059e0e4c19f803701ea254a009c11500aa000c1958613002600fc46d401380e2189404e400b8006184c02a801b00550026000800b0a260034000800b0072011c5ab800500120c842e4802f007e25ac02a85050026254c22586190e120222009c4510d9a068414b84cd0c3a467c09a84fd007a0d6c019400f899a4a6a006c00d001e004c04d8b11001e007c56c8ab7004a141400b865f00c6287a00bc00f002e0cfc8698683004a1dc438f8f230cde059457f8ff9062e0c54587859b0bee01d200fc00f002e0c9c4a84013801a00044c3800100061334009800108a200b400b4013804a005c2dc85b30042004c013801f0a0a21bc7688025002e059401480c8805b184c02a8025002e141478987611d4a3d8480f8a9a8027005c00989d4801b02a4006803b004a005c85d8613008d007e0078b111612007c5a74027801e009c5364025801e03f4012829d01f50096016802501f5009e531801f1529008600b85b3017e007c59f4013803e26ea007c017004218440548027089212e4283836d0c46004c0258feb00a63af438880db092e03dc0078031032247a2018c2cf0226015a007c0530c9601cc3a98761001d009e01d8025015200044938017111e0082012c50f03b621ba011c0411e9100860008054803f0f3c011802114523eac121837d0b7e3fc40f1801f03f6009426a806f0172180c22b8259015a0124043803102ee00b2012c07f016202bc9424023804228a47d5824306fa16fc30f8463004a43847f8807d003e07ec011811101be01fc09c8157023a009c942827304e203a401681fb0b7e0f8432a8075009e108476e80f90516051404c87591169009e00f8a291f56090c011802500fe04740fd802106fa187c013802d00ea104c0bb80ee804f007c5148fab0486008c088808307ea009403f811d03f60f3c010837d004e00c6209841b244e03ba013c06b00590096010837d1f5628a42df807b078a15bc9428025023e3b840808271096600b2010c86f0caa11441be861f0c5e467c0498059005e033487082d90e8a108403a401780022612002c00506a20114010800b08a2009c00b861d099a4c8423d837906fa407c7b140278042002c1a8800506aa015430e84cd007e4c8427e92c500b90086002834b06aa00dc0188027068613f430e8051099a04347b38020804f0134002802700be0242013c005008a0d2c86980370d0600c4026802706a20a1c3c7806d0c7618d401a80e51ede010a026c031008a0d5402640438006047c021404d80da0042022c351000a0d2c1aa82c705921874088804521a600dc34180311ff611542ff929b009a004427e808101fe0dcc1dc8421084a12040a781c6809b009c06a4045800a0b1c16481110c3a0d4400584510c5e4c84289805b0f7612ba002c351000900c61a58096800b0d2c00284fb007e025c005400586960014005868301da0114030800b0696434c09b82a100620132022c00500160114001834b21a60b04261804280c3001400580ed0696434c1aa82a1009a00440aa8030809b246c48e8929123e4ab4495404586964b02002c055000a01843df804d047e0112030c513005d01360028355009a01762898518809b1efc31780f101ae01fc24a83b70a2612aa002c4d1008a08fc0708004808b000c0928042800b144c26784d10c5e0d2c1aa838b000a038c026823f0086000a01dc00112bd00ce0478470800f0cfc1aa8007033a2d4a016c0010017002c08140198b5a16ac4bd400b91c2000c0168929001226149a7877305a6188c01c8651003202449128165001600cc4b58ea112a6112405d865b130225ec2e992768067002400c8091005a24a44c2934f0ee6188c226865b12f6015403089531fe23eac03b8980801700240168929003202449128985012a002a016c033001100669708038802b127494a87310ace00b44c040138c22012c233400f8bc615f2005c945041e25aa004c055127e24ec49e8015126e006449c8621001224cc005855300d100262e4893d0b5a028c009807d125a002408184cd0c5e003c48085670c260282004c93d086e17242d687910f1a141c004803b00ca019c38784bd0976011411992e48033005449b85c90146004c7f8862d0ada24b481984370206141c311933300ca24cc25b800e802b24f430780151266006449c820d0036040a00cc0151266194c49e80a3011615a4034801900ba02443d389168017028c49e89331276005449b85bf06fa002c49c86210006184c0384015927a14143078015013d028e49780a3020624f4308801b1275028e00a892f127a3f9401f8932814307e47d740838c3e0df404180d908f5022e2b486611e560932038c505013d01a6000892c801f003c32440518bfe18d4034403d89f642f427e400f8a220c141a883530692194c31b863d0c8a000405980a10116014406e8179007e00f401c801100e2471c007827a8117) (ReplayFast.packedGroup 2 0x4401e80ca801f0cfc004400380aa002400180131da61f3c00785ad0c264b8404892b3002e25b448f802312cd005e00188f50ec23a943b3861300320b3c32f89830a5618a41c9801712a9006649589250c4201c200bc7611d4a1da439f865f130603441c4805a801f00241318655060e000c4c483311252)) (q (ReplayFast.packedGroup 1 0x258402a90270eea1b4c387800f000a3c6a007c8e30122007400a8928800f002412b8003001e434c5a98ffb0bee1824022929f000e0d5c3228ee70606) (ReplayFast.packedGroup 0 0x800d0012000c00381150016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26904 : (runProg 6 (evenMask 217) (s26904,get4 s26904 0) p26904).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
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
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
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
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 46] [60] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 51] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h30 h46 h64 h78 h79 h90 h91 h96 h103 h124 h128
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u127 := (R u128 (R u124 (R u96 Z3297 96) 124) 128)
  have u126 := (R u128 (R u124 (R u96 Z3303 96) 124) 128)
  have u120 := (R u128 (R u124 (R u96 Z3308 96) 124) 128)
  have u112 := (R u128 (R u124 (R u96 Z3309 96) 124) 128)
  have good : Claims4 f s26904 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4246 u126 126),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z913,(R Z5217 u91 91),Z913,Z913⟩,⟨Z1972,(R Z6280 u46 46),Z1972,Z1972⟩,⟨(R u121 Z2939 121),Z7466,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z175,Z4590,Z175,Z175⟩,⟨(R Z1126 u94 94),(R Z5392 u90 90),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2186,(R Z6518 u46 46),Z2186,Z2186⟩,⟨Z3359,(R Z7787 u46 46),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4785 u78 78) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1420 u32 32) u60 60),(R Z5678 u126 126),(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨Z2401,Z6781,Z2401,Z2401⟩,Z3649⟩,⟨⟨(R Z650 u78 78),(R (R Z4896 u78 78) u126 126),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1761,Z6034,Z1761,Z1761⟩,⟨(R u53 Z2726 53),(R Z7103 u46 46),(R u53 Z2726 53),(R u53 Z2726 53)⟩,(R (R Z3986 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4306 u90 90) u126 126),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z970,Z5277,Z970,Z970⟩,⟨(R u103 Z2020 103),Z6330,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u57 Z3010 57),(R Z7557 u46 46),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z248,(R Z4636 u120 120),Z248,Z248⟩,⟨Z1172,(R (R (R Z5413 u90 90) u120 120) u126 126),Z1172,Z1172⟩,⟨Z2223,Z6608,Z2223,Z2223⟩,Z3418⟩,⟨⟨(R Z490 u90 90),(R (R (R Z4806 u78 78) u91 91) u112 112),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u30 Z1507 30),(R (R Z5798 u112 112) u120 120),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6879 u46 46),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3737⟩,⟨⟨(R u79 Z737 79),(R Z5080 u90 90),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u4 Z1822 4),Z6110,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2749 117),Z7191,(R u117 Z2749 117),(R u117 Z2749 117)⟩,(R (R Z4023 u78 78) u112 112)⟩⟩,⟨⟨⟨Z88,Z4382,Z88,Z88⟩,⟨(R u68 Z1010 68),(R (R Z5313 u90 90) u91 91),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u103 Z2057 103),Z6390,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u128 (R u124 Z3095 124) 128),Z7620,(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨(R u103 (R u79 Z316 79) 103),(R Z4702 u126 126),(R u103 (R u79 Z316 79) 103),(R u103 (R u79 Z316 79) 103)⟩,⟨(R u96 Z1210 96),(R (R Z5484 u91 91) u120 120),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2264,Z6662,Z2264,Z2264⟩,Z3488⟩,⟨⟨(R u4 Z555 4),(R (R Z4842 u78 78) u112 112),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 (R u79 Z1587 79) 96),(R (R Z5841 u112 112) u126 126),(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨Z2598,Z6965,Z2598,Z2598⟩,Z3792⟩,⟨⟨(R u79 Z753 79),Z5157,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u68 Z1860 68),Z6170,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2786 117),Z7280,(R u117 Z2786 117),(R u117 Z2786 117)⟩,(R (R Z4048 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4474,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 Z1069 117),(R Z5355 u90 90),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u121 Z2128 121),Z6470,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3234 u64 64),Z7679,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4764 u78 78) u120 120),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1296,(R Z5555 u120 120),Z1296,Z1296⟩,⟨(R Z2320 u46 46),Z6704,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3582⟩,⟨⟨(R u68 Z592 68),(R (R Z4874 u78 78) u126 126),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u65 Z1700 65),Z5962,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2662,(R Z7031 u46 46),Z2662,Z2662⟩,Z3873⟩,⟨⟨(R u1 Z814 1),(R Z5194 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1924,Z6224,Z1924,Z1924⟩,⟨(R u57 Z2914 57),(R Z7392 u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩,(R Z4186 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4254 u90 90) u91 91),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z917,Z5223,Z917,Z917⟩,⟨Z1976,Z6294,Z1976,Z1976⟩,⟨(R u121 Z2944 121),(R Z7479 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u1 Z192 1),Z4602,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1134,(R (R Z5397 u90 90) u112 112),Z1134,Z1134⟩,⟨Z2194,Z6570,Z2194,Z2194⟩,⟨Z3376,Z7806,Z3376,Z3376⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4791 u78 78) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u30 Z1450 30),(R (R Z5704 u120 120) u127 127),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2413,Z6798,Z2413,Z2413⟩,Z3691⟩,⟨⟨Z657,(R (R (R Z4903 u78 78) u126 126) u127 127),Z657,Z657⟩,⟨Z1765,Z6054,Z1765,Z1765⟩,⟨(R u53 Z2736 53),Z7122,(R u53 Z2736 53),(R u53 Z2736 53)⟩,(R (R Z3990 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4322 u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z980 4),Z5286,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u103 Z2024 103),Z6338,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u57 Z3014 57),Z7572,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z254,(R Z4654 u112 112),Z254,Z254⟩,⟨Z1179,(R Z5422 u91 91),Z1179,Z1179⟩,⟨Z2235,Z6620,Z2235,Z2235⟩,Z3425⟩,⟨⟨(R Z514 u15 15),(R (R (R Z4811 u78 78) u91 91) u126 126),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u30 Z1517 30),(R Z5809 u126 126),(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6902,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3758⟩,⟨⟨(R u79 Z741 79),(R (R Z5086 u90 90) u126 126),(R u79 Z741 79),(R u79 Z741 79)⟩,⟨(R u4 Z1831 4),Z6122,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2753,Z7220,Z2753,Z2753⟩,(R Z4028 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4396 u112 112),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1016 68),(R (R (R Z5326 u90 90) u91 91) u127 127),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u57 Z2086 57),Z6414,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u124 Z3102 124),Z7640,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z334,(R (R Z4718 u120 120) u127 127),Z334,Z334⟩,⟨(R u96 Z1222 96),(R (R Z5498 u91 91) u127 127),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R Z2268 u60 60),(R Z6674 u46 46),(R Z2268 u60 60),(R Z2268 u60 60)⟩,Z3495⟩,⟨⟨(R u4 Z563 4),(R Z4859 u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u128 (R u96 Z1639 96) 128),(R (R (R Z5852 u112 112) u126 126) u127 127),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2608,Z6979,Z2608,Z2608⟩,Z3827⟩,⟨⟨(R u79 Z757 79),(R Z5164 u127 127),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u53 Z1881 53),Z6178,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u53 Z2808 53),Z7290,(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z4142⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4494,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u30 Z1090 30),(R (R Z5375 u90 90) u112 112),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R Z2161 u46 46),(R Z6478 u46 46),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3319,(R Z7708 u46 46),Z3319,Z3319⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4769 u78 78) u91 91),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u30 Z1305 30),(R Z5564 u126 126),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2334,(R Z6727 u46 46),Z2334,Z2334⟩,Z3591⟩,⟨⟨Z619,(R (R Z4879 u78 78) u120 120),Z619,Z619⟩,⟨Z1729,Z5978,Z1729,Z1729⟩,⟨Z2667,Z7048,Z2667,Z2667⟩,Z3877⟩,⟨⟨(R u65 Z849 65),(R Z5200 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1950 u46 46),Z6238,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u57 Z2921 57),(R Z7419 u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩,(R Z4193 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4275 u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z941,(R Z5228 u112 112),Z941,Z941⟩,⟨(R u103 Z2008 103),Z6314,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u57 Z2952 57),Z7503,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4616 u126 126),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1151,(R (R (R Z5402 u90 90) u112 112) u127 127),Z1151,Z1151⟩,⟨Z2204,Z6582,Z2204,Z2204⟩,⟨Z3385,(R Z7833 u46 46),Z3385,Z3385⟩⟩,⟨⟨Z440,(R (R (R Z4795 u78 78) u90 90) u120 120),Z440,Z440⟩,⟨Z1485,(R (R Z5785 u120 120) u127 127),Z1485,Z1485⟩,⟨(R u103 (R u79 Z2442 79) 103),(R Z6835 u46 46),(R u103 (R u79 Z2442 79) 103),(R u103 (R u79 Z2442 79) 103)⟩,Z3719⟩,⟨⟨(R u30 Z664 30),Z5061,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1789,Z6074,Z1789,Z1789⟩,⟨(R u117 Z2740 117),Z7149,(R u117 Z2740 117),(R u117 Z2740 117)⟩,(R Z3995 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4342 u91 91) u112 112),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z987 4),(R (R Z5296 u112 112) u126 126),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u103 Z2028 103),Z6354,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u121 Z3039 121),(R Z7584 u46 46),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z275 u78 78),(R (R Z4666 u112 112) u126 126),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1186,(R (R Z5429 u91 91) u126 126),Z1186,Z1186⟩,⟨Z2239,Z6634,Z2239,Z2239⟩,Z3441⟩,⟨⟨Z523,(R Z4817 u78 78),Z523,Z523⟩,⟨(R (R u30 Z1524 30) u32 32),(R (R Z5819 u112 112) u120 120),(R (R u30 Z1524 30) u32 32),(R (R u30 Z1524 30) u32 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6913 u46 46),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3763⟩,⟨⟨(R u79 Z745 79),(R (R Z5101 u91 91) u127 127),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u4 Z1837 4),Z6142,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2757 53),(R Z7244 u46 46),(R u53 Z2757 53),(R u53 Z2757 53)⟩,(R (R Z4034 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4406 u120 120),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1038 53),(R Z5332 u90 90),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u121 Z2112 121),Z6428,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7657,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4752 u78 78) u90 90),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u57 Z1242 57),(R (R (R Z5508 u91 91) u126 126) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u124 Z2278 124),Z6682,(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3505⟩,⟨⟨(R u68 Z577 68),(R (R Z4864 u78 78) u120 120),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R (R Z5862 u126 126) u127 127),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2623,(R Z7005 u46 46),Z2623,Z2623⟩,Z3835⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R (R Z5176 u112 112) u126 126),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u117 Z1903 117),Z6200,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2821 53),Z7337,(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z4158⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4512 u127 127),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1108,(R (R Z5381 u90 90) u127 127),Z1108,Z1108⟩,⟨Z2173,Z6486,Z2173,Z2173⟩,⟨Z3337,(R Z7723 u46 46),Z3337,Z3337⟩⟩,⟨⟨(R u68 Z379 68),(R Z4776 u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1358,Z5572,Z1358,Z1358⟩,⟨Z2346,Z6737,Z2346,Z2346⟩,Z3633⟩,⟨⟨(R Z623 u15 15),(R (R Z4884 u78 78) u112 112),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨Z1739,Z5998,Z1739,Z1739⟩,⟨(R u124 Z2700 124),Z7071,(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3882⟩,⟨⟨Z864,(R (R Z5204 u90 90) u120 120),Z864,Z864⟩,⟨Z1962,Z6258,Z1962,Z1962⟩,⟨(R u121 Z2931 121),(R Z7430 u46 46),(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z4214⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4292 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z966,(R Z5233 u126 126),Z966,Z966⟩,⟨(R u103 Z2012 103),Z6322,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u57 Z2956 57),Z7516,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u65 Z219 65),Z4628,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1161,(R (R Z5407 u90 90) u127 127),Z1161,Z1161⟩,⟨Z2217,Z6592,Z2217,Z2217⟩,⟨Z3412,(R Z7843 u46 46),Z3412,Z3412⟩⟩,⟨⟨Z464,(R (R Z4801 u78 78) u91 91),Z464,Z464⟩,⟨(R Z1498 u94 94),(R Z5792 u120 120),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2463,(R Z6865 u46 46),Z2463,Z2463⟩,Z3729⟩,⟨⟨(R u79 Z733 79),(R Z5072 u127 127),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u103 Z1803 103),(R Z6088 u46 46),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u117 Z2744 117),(R Z7167 u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩,(R Z4016 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4362 u91 91) u126 126),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1002 68),(R Z5306 u127 127),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2047,Z6374,Z2047,Z2047⟩,⟨(R u128 (R u124 Z3089 124) 128),Z7602,(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨Z281,(R Z4678 u120 120),Z281,Z281⟩,⟨(R Z1203 u32 32),(R Z5473 u91 91),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2243,Z6654,Z2243,Z2243⟩,Z3470⟩,⟨⟨Z546,(R Z4821 u78 78),Z546,Z546⟩,⟨Z1568,(R Z5830 u126 126),Z1568,Z1568⟩,⟨Z2580,Z6940,Z2580,Z2580⟩,Z3780⟩,⟨⟨(R u79 Z749 79),(R Z5114 u127 127),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u68 Z1853 68),(R Z6154 u46 46),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2761 53),Z7269,(R u53 Z2761 53),(R u53 Z2761 53)⟩,(R (R Z4042 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4414 u126 126),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 Z1059 117),(R (R Z5336 u90 90) u120 120),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u121 Z2121 121),Z6442,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3230,(R Z7674 u46 46),Z3230,Z3230⟩⟩,⟨⟨(R u4 Z351 4),(R Z4759 u78 78),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1279 121),(R Z5547 u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2295,(R Z6692 u46 46),Z2295,Z2295⟩,Z3548⟩,⟨⟨(R u68 Z586 68),(R (R Z4869 u78 78) u112 112),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u1 Z1663 1),(R (R (R Z5871 u120 120) u126 126) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2646,(R Z7023 u46 46),Z2646,Z2646⟩,Z3854⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z5186 u127 127),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z6212,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨Z2878,Z7367,Z2878,Z2878⟩,Z4171⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4566,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1121,(R (R Z5388 u90 90) u126 126),Z1121,Z1121⟩,⟨Z2182,Z6506,Z2182,Z2182⟩,⟨Z3352,Z7730,Z3352,Z3352⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4780 u78 78) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1394,(R (R Z5582 u120 120) u126 126),Z1394,Z1394⟩,⟨(R (R Z2396 u78 78) u112 112),Z6750,(R (R Z2396 u78 78) u112 112),(R (R Z2396 u78 78) u112 112)⟩,Z3642⟩,⟨⟨(R u79 Z640 79),(R (R Z4890 u78 78) u120 120),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1749,(R Z6014 u46 46),Z1749,Z1749⟩,⟨(R Z2715 u120 120),Z7083,(R Z2715 u120 120),(R Z2715 u120 120)⟩,(R Z3978 u78 78)⟩,⟨⟨Z888,(R Z5210 u91 91),Z888,Z888⟩,⟨Z1967,Z6270,Z1967,Z1967⟩,⟨(R u121 Z2935 121),Z7441,(R u121 Z2935 121),(R u121 Z2935 121)⟩,(R Z4226 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4248 u126 126),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z914 u90 90),(R (R Z5218 u91 91) u120 120),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1973,Z6282,Z1973,Z1973⟩,⟨(R u121 Z2940 121),(R Z7470 u46 46),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4594 u112 112),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1127 u94 94),(R (R Z5393 u90 90) u120 120),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2187,(R Z6520 u46 46),Z2187,Z2187⟩,⟨Z3372,(R Z7791 u46 46),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4787 u78 78) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u124 (R u96 Z1438 96) 124),(R Z5683 u120 120),(R u124 (R u96 Z1438 96) 124),(R u124 (R u96 Z1438 96) 124)⟩,⟨Z2402,Z6784,Z2402,Z2402⟩,Z3651⟩,⟨⟨Z653,(R (R Z4897 u78 78) u127 127),Z653,Z653⟩,⟨Z1762,Z6042,Z1762,Z1762⟩,⟨(R u53 Z2728 53),Z7110,(R u53 Z2728 53),(R u53 Z2728 53)⟩,(R (R Z3987 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4310 u90 90) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z973 4),(R Z5278 u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u103 Z2021 103),Z6332,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u57 Z3011 57),(R Z7561 u46 46),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z249,(R Z4642 u126 126),Z249,Z249⟩,⟨Z1176,(R (R (R Z5414 u90 90) u120 120) u127 127),Z1176,Z1176⟩,⟨Z2224,Z6610,Z2224,Z2224⟩,Z3420⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R Z4807 u78 78) u91 91),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R u30 Z1508 30),(R (R Z5800 u112 112) u126 126),(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨(R Z2479 u64 64),Z6895,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3739⟩,⟨⟨(R u79 Z738 79),(R (R Z5081 u90 90) u112 112),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R u4 Z1825 4),Z6112,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2750 117),(R Z7198 u46 46),(R u117 Z2750 117),(R u117 Z2750 117)⟩,(R (R Z4024 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4384,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1012 68),(R (R Z5319 u90 90) u91 91),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u103 Z2060 103),Z6394,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u128 (R u124 Z3096 124) 128),(R Z7623 u46 46),(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨(R u79 Z321 79),(R Z4706 u127 127),(R u79 Z321 79),(R u79 Z321 79)⟩,⟨(R u96 Z1213 96),(R (R Z5486 u91 91) u126 126),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R Z2265 u60 60),Z6664,(R Z2265 u60 60),(R Z2265 u60 60)⟩,Z3489⟩,⟨⟨(R u4 Z557 4),(R (R Z4845 u78 78) u120 120),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u79 Z1593 79),(R (R Z5842 u112 112) u127 127),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2599,(R Z6967 u46 46),Z2599,Z2599⟩,Z3806⟩,⟨⟨(R u79 Z754 79),(R Z5158 u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u68 Z1862 68),Z6172,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2789 117),(R Z7283 u46 46),(R u117 Z2789 117),(R u117 Z2789 117)⟩,(R Z4126 u90 90)⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4478,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1076,(R (R Z5359 u90 90) u120 120),Z1076,Z1076⟩,⟨Z2136,Z6472,Z2136,Z2136⟩,⟨(R Z3235 u64 64),(R Z7682 u46 46),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4766 u78 78) u126 126),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u30 Z1299 30),(R Z5557 u126 126),(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨Z2325,Z6716,Z2325,Z2325⟩,Z3583⟩,⟨⟨Z595,(R (R Z4875 u78 78) u127 127),Z595,Z595⟩,⟨Z1706,Z5966,Z1706,Z1706⟩,⟨Z2663,(R Z7032 u46 46),Z2663,Z2663⟩,Z3874⟩,⟨⟨(R u65 Z840 65),(R Z5196 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1937,Z6226,Z1937,Z1937⟩,⟨(R u57 Z2916 57),(R Z7393 u46 46),(R u57 Z2916 57),(R u57 Z2916 57)⟩,(R Z4187 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4256 u90 90) u91 91),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z935,Z5225,Z935,Z935⟩,⟨(R u103 Z2004 103),Z6298,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u121 Z2945 121),(R Z7483 u46 46),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u1 Z193 1),(R Z4606 u120 120),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1135,(R (R Z5398 u90 90) u112 112),Z1135,Z1135⟩,⟨Z2196,Z6574,Z2196,Z2196⟩,⟨Z3380,Z7810,Z3380,Z3380⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4792 u78 78) u90 90) u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u30 Z1453 30),(R Z5766 u126 126),(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨(R (R Z2423 u15 15) u39 39),Z6799,(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩,Z3696⟩,⟨⟨(R u30 Z658 30),(R Z5057 u90 90),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨Z1773,Z6058,Z1773,Z1773⟩,⟨(R u117 Z2737 117),Z7123,(R u117 Z2737 117),(R u117 Z2737 117)⟩,(R (R Z3992 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4330 u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z982 4),(R Z5288 u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u103 Z2025 103),Z6340,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u57 Z3015 57),(R Z7574 u46 46),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z257,(R Z4655 u112 112),Z257,Z257⟩,⟨Z1180,(R Z5423 u91 91),Z1180,Z1180⟩,⟨Z2236,Z6622,Z2236,Z2236⟩,Z3427⟩,⟨⟨(R Z515 u15 15),(R (R (R Z4812 u78 78) u91 91) u127 127),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u30 Z1518 30),(R (R Z5812 u120 120) u126 126),(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6904,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3759⟩,⟨⟨(R u79 Z742 79),(R (R Z5087 u90 90) u127 127),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u4 Z1833 4),Z6126,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2754 53),(R Z7223 u46 46),(R u53 Z2754 53),(R u53 Z2754 53)⟩,(R Z4029 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4399,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1018,(R Z5328 u90 90),Z1018,Z1018⟩,⟨(R u57 Z2089 57),Z6418,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7641,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4719 u120 120) u127 127),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1231 u120 120),(R (R Z5502 u91 91) u127 127),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2270,(R Z6676 u46 46),Z2270,Z2270⟩,Z3498⟩,⟨⟨(R u4 Z564 4),(R (R Z4861 u78 78) u112 112),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z5855 u126 126),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2609,Z6986,Z2609,Z2609⟩,Z3829⟩,⟨⟨Z758,(R Z5165 u112 112),Z758,Z758⟩,⟨(R u53 Z1888 53),Z6182,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2810 53),(R Z7303 u46 46),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z4143⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4498 u120 120),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u30 Z1093 30),(R Z5376 u90 90),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2164,(R Z6480 u46 46),Z2164,Z2164⟩,⟨Z3323,Z7709,Z3323,Z3323⟩⟩,⟨⟨(R u68 Z373 68),(R Z4770 u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1346,(R Z5565 u127 127),Z1346,Z1346⟩,⟨Z2342,Z6732,Z2342,Z2342⟩,Z3601⟩,⟨⟨(R Z620 u15 15),(R (R Z4881 u78 78) u126 126),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1734,Z5982,Z1734,Z1734⟩,⟨Z2678,(R Z7049 u46 46),Z2678,Z2678⟩,Z3878⟩,⟨⟨(R u65 Z851 65),(R (R Z5201 u90 90) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1954,Z6242,Z1954,Z1954⟩,⟨(R u57 Z2928 57),Z7420,(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R Z4194 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4286 u90 90) u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z950,Z5229,Z950,Z950⟩,⟨(R u103 Z2009 103),Z6316,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u57 Z2953 57),Z7506,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4622 u112 112),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1155,(R Z5403 u90 90),Z1155,Z1155⟩,⟨Z2207,Z6584,Z2207,Z2207⟩,⟨Z3386,Z7835,Z3386,Z3386⟩⟩,⟨⟨Z459,(R (R (R Z4797 u78 78) u90 90) u126 126),Z459,Z459⟩,⟨(R Z1495 u94 94),(R (R Z5788 u126 126) u127 127),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u103 (R u79 Z2445 79) 103),(R Z6852 u46 46),(R u103 (R u79 Z2445 79) 103),(R u103 (R u79 Z2445 79) 103)⟩,Z3722⟩,⟨⟨(R u30 Z666 30),Z5065,(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R Z1790 u39 39),Z6078,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u117 Z2741 117),(R Z7159 u46 46),(R u117 Z2741 117),(R u117 Z2741 117)⟩,(R Z3996 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4346 u91 91),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z989 4),(R (R Z5297 u112 112) u127 127),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u103 Z2029 103),Z6358,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u128 (R u124 Z3083 124) 128),Z7586,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨(R Z276 u78 78),(R (R Z4672 u112 112) u127 127),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1192,(R (R Z5430 u91 91) u127 127),Z1192,Z1192⟩,⟨Z2240,(R Z6638 u46 46),Z2240,Z2240⟩,Z3443⟩,⟨⟨(R u79 Z526 79),(R Z4818 u78 78),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1553,(R (R Z5821 u112 112) u126 126),Z1553,Z1553⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6914,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3775⟩,⟨⟨(R u79 Z746 79),Z5103,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u4 Z1838 4),Z6146,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2758 53),Z7245,(R u53 Z2758 53),(R u53 Z2758 53)⟩,(R (R Z4035 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4407 u120 120),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u117 Z1053 117),(R (R Z5333 u90 90) u112 112),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u121 Z2115 121),Z6430,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7661,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4753 u78 78) u91 91),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u57 Z1248 57),Z5523,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u124 Z2282 124),(R Z6689 u46 46),(R u124 Z2282 124),(R u124 Z2282 124)⟩,Z3540⟩,⟨⟨(R u68 Z580 68),(R (R Z4866 u78 78) u126 126),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R (R Z5864 u120 120) u126 126),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2634,Z7006,Z2634,Z2634⟩,Z3837⟩,⟨⟨(R Z780 u15 15),(R (R Z5177 u112 112) u127 127),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u117 Z1905 117),Z6202,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z7339 u46 46),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩,(R Z4162 u112 112)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4554,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1114,(R Z5382 u90 90),Z1114,Z1114⟩,⟨Z2175,Z6498,Z2175,Z2175⟩,⟨Z3339,Z7724,Z3339,Z3339⟩⟩,⟨⟨Z384,(R (R Z4777 u78 78) u112 112),Z384,Z384⟩,⟨Z1363,(R Z5575 u126 126),Z1363,Z1363⟩,⟨Z2347,Z6739,Z2347,Z2347⟩,Z3637⟩,⟨⟨(R u79 Z637 79),(R (R (R Z4885 u78 78) u112 112) u120 120),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1743,Z6002,Z1743,Z1743⟩,⟨(R u124 Z2701 124),Z7073,(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3883⟩,⟨⟨Z882,(R (R Z5206 u90 90) u126 126),Z882,Z882⟩,⟨Z1963,Z6260,Z1963,Z1963⟩,⟨(R u121 Z2932 121),Z7431,(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z4218⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4293 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z967 u91 91),(R Z5234 u127 127),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u103 Z2013 103),Z6324,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z7518 u46 46),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨Z225,Z4630,Z225,Z225⟩,⟨Z1162,(R (R Z5408 u90 90) u120 120),Z1162,Z1162⟩,⟨Z2219,Z6594,Z2219,Z2219⟩,⟨Z3413,(R Z7844 u46 46),Z3413,Z3413⟩⟩,⟨⟨Z466,(R (R Z4803 u78 78) u91 91),Z466,Z466⟩,⟨Z1499,(R Z5794 u126 126),Z1499,Z1499⟩,⟨Z2472,(R Z6870 u46 46),Z2472,Z2472⟩,Z3732⟩,⟨⟨(R u79 Z734 79),(R Z5074 u90 90),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u103 Z1808 103),Z6092,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u117 Z2745 117),(R Z7168 u46 46),(R u117 Z2745 117),(R u117 Z2745 117)⟩,(R Z4020 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4366 u91 91) u127 127),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1004 68),(R (R Z5308 u120 120) u126 126),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z2052 u39 39),Z6378,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u128 (R u124 Z3090 124) 128),Z7606,(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),(R Z4679 u120 120),(R (R Z303 u15 15) u39 39),(R (R Z303 u15 15) u39 39)⟩,⟨Z1205,(R Z5476 u91 91),Z1205,Z1205⟩,⟨Z2247,Z6656,Z2247,Z2247⟩,Z3471⟩,⟨⟨(R u4 Z548 4),(R (R Z4822 u78 78) u120 120),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1571,(R (R Z5833 u120 120) u126 126),Z1571,Z1571⟩,⟨Z2581,(R Z6942 u46 46),Z2581,Z2581⟩,Z3786⟩,⟨⟨(R u79 Z750 79),(R Z5134 u120 120),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u68 Z1854 68),(R Z6156 u46 46),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2762 53),(R Z7274 u46 46),(R u53 Z2762 53),(R u53 Z2762 53)⟩,(R (R Z4043 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4415 u126 126),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1062 117),(R (R Z5338 u90 90) u126 126),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u121 Z2123 121),Z6450,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3231,Z7675,Z3231,Z3231⟩⟩,⟨⟨(R u4 Z352 4),(R Z4760 u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 Z1280 121),(R Z5549 u126 126),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2316 u46 46),(R Z6694 u46 46),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3550⟩,⟨⟨(R u68 Z587 68),(R Z4870 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u65 Z1689 65),Z5947,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2649,Z7024,Z2649,Z2649⟩,Z3861⟩,⟨⟨(R Z784 u32 32),(R (R Z5188 u120 120) u126 126),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z6214,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R Z2880 u64 64),(R Z7379 u46 46),(R Z2880 u64 64),(R Z2880 u64 64)⟩,(R Z4174 u120 120)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4570,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1123 u94 94),(R (R Z5389 u90 90) u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2183,Z6510,Z2183,Z2183⟩,⟨Z3353,(R Z7778 u46 46),Z3353,Z3353⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4782 u78 78) u126 126),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1415 u32 32),(R (R Z5583 u120 120) u127 127),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R (R (R Z2397 u78 78) u112 112) u126 126),Z6761,(R (R (R Z2397 u78 78) u112 112) u126 126),(R (R (R Z2397 u78 78) u112 112) u126 126)⟩,Z3644⟩,⟨⟨(R u79 Z641 79),(R (R Z4892 u78 78) u126 126),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1750,(R Z6016 u46 46),Z1750,Z1750⟩,⟨(R u53 Z2721 53),Z7087,(R u53 Z2721 53),(R u53 Z2721 53)⟩,(R Z3980 u78 78)⟩,⟨⟨Z897,(R Z5214 u91 91),Z897,Z897⟩,⟨Z1968,Z6272,Z1968,Z1968⟩,⟨(R u121 Z2936 121),(R Z7457 u46 46),(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z4230⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4250 u127 127),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z915 u90 90),(R (R Z5220 u91 91) u126 126),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1974,Z6284,Z1974,Z1974⟩,⟨(R u121 Z2942 121),Z7472,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4596 u112 112),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1128 u94 94),(R (R Z5395 u90 90) u126 126),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2188,Z6524,Z2188,Z2188⟩,⟨Z3373,Z7794,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4789 u78 78) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u124 (R u96 Z1439 96) 124),(R Z5685 u126 126),(R u124 (R u96 Z1439 96) 124),(R u124 (R u96 Z1439 96) 124)⟩,⟨Z2404,Z6787,Z2404,Z2404⟩,Z3671⟩,⟨⟨Z654,(R (R (R Z4899 u78 78) u120 120) u126 126),Z654,Z654⟩,⟨Z1763,Z6046,Z1763,Z1763⟩,⟨(R u53 Z2731 53),(R Z7114 u46 46),(R u53 Z2731 53),(R u53 Z2731 53)⟩,(R (R Z3988 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4313 u91 91),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z976 4),(R Z5283 u126 126),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u103 Z2022 103),(R Z6334 u46 46),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u57 Z3012 57),(R Z7562 u46 46),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z250,(R Z4644 u126 126),Z250,Z250⟩,⟨Z1177,(R (R (R Z5417 u90 90) u126 126) u127 127),Z1177,Z1177⟩,⟨Z2230,(R Z6614 u46 46),Z2230,Z2230⟩,Z3422⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R (R Z4808 u78 78) u91 91),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R u30 Z1509 30),Z5802,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6897 u46 46),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3754⟩,⟨⟨(R u79 Z739 79),(R Z5082 u90 90),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R u4 Z1827 4),Z6114,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2751 117),Z7199,(R u117 Z2751 117),(R u117 Z2751 117)⟩,(R Z4025 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4388,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1013 68),(R (R (R Z5320 u90 90) u91 91) u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R (R Z2082 u112 112) u120 120),Z6402,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u128 (R u124 Z3097 124) 128),Z7624,(R u128 (R u124 Z3097 124) 128),(R u128 (R u124 Z3097 124) 128)⟩⟩,⟨⟨(R u103 (R u79 Z322 79) 103),(R Z4708 u127 127),(R u103 (R u79 Z322 79) 103),(R u103 (R u79 Z322 79) 103)⟩,⟨(R u96 Z1216 96),(R (R (R Z5492 u91 91) u112 112) u126 126),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R Z2266 u60 60),Z6666,(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3491⟩,⟨⟨(R u4 Z560 4),(R (R Z4847 u78 78) u126 126),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 Z1637 96),(R (R Z5845 u112 112) u126 126),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2602,Z6976,Z2602,Z2602⟩,Z3823⟩,⟨⟨(R u79 Z755 79),Z5159,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u68 Z1863 68),Z6174,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2806,Z7284,Z2806,Z2806⟩,(R Z4130 u91 91)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4482,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u30 Z1087 30),(R (R Z5361 u90 90) u126 126),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2151,Z6474,Z2151,Z2151⟩,⟨Z3237,(R Z7701 u46 46),Z3237,Z3237⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4767 u78 78) u127 127),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u30 Z1300 30),(R Z5558 u127 127),(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨Z2328,Z6719,Z2328,Z2328⟩,Z3585⟩,⟨⟨Z599,(R (R Z4876 u78 78) u112 112),Z599,Z599⟩,⟨Z1712,Z5970,Z1712,Z1712⟩,⟨Z2665,Z7038,Z2665,Z2665⟩,Z3875⟩,⟨⟨(R u65 Z843 65),(R Z5198 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1946 u46 46),Z6234,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u57 Z2917 57),(R Z7407 u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R Z4190 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4266 u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z938,Z5226,Z938,Z938⟩,⟨(R u103 Z2005 103),Z6302,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨Z2946,(R Z7484 u46 46),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z202 65),(R Z4607 u120 120),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1137,(R (R (R Z5399 u90 90) u112 112) u120 120),Z1137,Z1137⟩,⟨Z2198,Z6578,Z2198,Z2198⟩,⟨Z3382,(R Z7812 u46 46),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4793 u78 78) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1459,(R (R Z5770 u112 112) u120 120),Z1459,Z1459⟩,⟨(R u103 Z2438 103),(R Z6814 u46 46),(R u103 Z2438 103),(R u103 Z2438 103)⟩,Z3707⟩,⟨⟨(R u30 Z660 30),(R Z5058 u91 91),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R Z1787 u39 39),Z6066,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u117 Z2738 117),(R Z7124 u46 46),(R u117 Z2738 117),(R u117 Z2738 117)⟩,(R Z3993 u78 78)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4334 u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z984 4),(R Z5290 u126 126),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u103 Z2026 103),Z6342,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u124 (R u121 Z3027 121) 124),Z7575,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨Z264,(R (R Z4658 u112 112) u120 120),Z264,Z264⟩,⟨Z1181,(R (R Z5424 u91 91) u112 112),Z1181,Z1181⟩,⟨Z2237,Z6630,Z2237,Z2237⟩,Z3428⟩,⟨⟨Z517,(R Z4814 u78 78),Z517,Z517⟩,⟨(R u30 Z1519 30),(R (R Z5816 u126 126) u127 127),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6910,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3761⟩,⟨⟨(R u79 Z743 79),(R Z5088 u91 91),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u4 Z1834 4),Z6136,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2755 53),Z7224,(R u53 Z2755 53),(R u53 Z2755 53)⟩,(R Z4031 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4400,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1023,(R Z5330 u90 90),Z1023,Z1023⟩,⟨(R u57 Z2095 57),Z6422,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7654,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4720 u120 120) u127 127),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1235,(R (R (R Z5504 u91 91) u120 120) u126 126),Z1235,Z1235⟩,⟨(R u124 Z2271 124),Z6678,(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3501⟩,⟨⟨(R u4 Z566 4),(R Z4862 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u128 (R u96 Z1642 96) 128),(R Z5856 u127 127),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2610,Z6989,Z2610,Z2610⟩,Z3830⟩,⟨⟨Z771,(R Z5170 u126 126),Z771,Z771⟩,⟨(R u53 Z1891 53),Z6186,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2817 53),Z7326,(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z4150⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4499 u120 120),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1103,(R (R Z5378 u90 90) u120 120),Z1103,Z1103⟩,⟨Z2169,Z6482,Z2169,Z2169⟩,⟨Z3327,(R Z7719 u46 46),Z3327,Z3327⟩⟩,⟨⟨(R u68 Z377 68),(R Z4772 u78 78),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1347,(R (R Z5570 u112 112) u126 126),Z1347,Z1347⟩,⟨Z2344,Z6733,Z2344,Z2344⟩,Z3613⟩,⟨⟨(R Z621 u15 15),(R (R Z4882 u78 78) u127 127),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1736,Z5986,Z1736,Z1736⟩,⟨(R u124 Z2694 124),Z7053,(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3880⟩,⟨⟨(R u65 Z854 65),(R Z5202 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1959,Z6246,Z1959,Z1959⟩,⟨(R u57 Z2929 57),Z7428,(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z4198⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4287 u90 90) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z956,Z5230,Z956,Z956⟩,⟨(R u103 Z2010 103),Z6318,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u57 Z2954 57),(R Z7508 u46 46),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4624 u112 112),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1156,(R (R Z5404 u90 90) u120 120),Z1156,Z1156⟩,⟨Z2210,(R Z6588 u46 46),Z2210,Z2210⟩,⟨Z3388,(R Z7837 u46 46),Z3388,Z3388⟩⟩,⟨⟨Z461,(R (R (R Z4798 u78 78) u90 90) u127 127),Z461,Z461⟩,⟨(R Z1496 u94 94),(R Z5789 u112 112),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2459,Z6853,Z2459,Z2459⟩,Z3725⟩,⟨⟨(R u30 Z669 30),Z5067,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u103 Z1796 103),Z6082,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u117 Z2742 117),Z7160,(R u117 Z2742 117),(R u117 Z2742 117)⟩,(R Z4010 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4354 u91 91) u120 120),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z990 4),(R Z5302 u127 127),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2030,Z6366,Z2030,Z2030⟩,⟨(R u128 (R u124 Z3084 124) 128),Z7599,(R u128 (R u124 Z3084 124) 128),(R u128 (R u124 Z3084 124) 128)⟩⟩,⟨⟨(R Z279 u78 78),Z4674,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1195,(R (R Z5453 u91 91) u127 127),Z1195,Z1195⟩,⟨Z2241,Z6642,Z2241,Z2241⟩,Z3446⟩,⟨⟨(R u79 Z532 79),(R (R Z4819 u78 78) u112 112),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1564,Z5823,Z1564,Z1564⟩,⟨Z2572,(R Z6928 u46 46),Z2572,Z2572⟩,Z3776⟩,⟨⟨(R u79 Z747 79),(R Z5108 u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u68 Z1848 68),Z6148,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2759 53),(R Z7261 u46 46),(R u53 Z2759 53),(R u53 Z2759 53)⟩,(R (R Z4036 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4408 u120 120),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u117 Z1056 117),(R Z5334 u90 90),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u121 Z2117 121),(R Z6434 u46 46),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7662,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4754 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u57 Z1250 57),(R Z5530 u126 126),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u124 Z2284 124),(R Z6690 u46 46),(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3543⟩,⟨⟨(R u68 Z581 68),(R (R Z4867 u78 78) u127 127),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R (R Z5865 u120 120) u127 127),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2635,(R Z7018 u46 46),Z2635,Z2635⟩,Z3839⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R Z5179 u120 120),(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨(R u117 Z1907 117),Z6206,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2845 117),(R Z7349 u46 46),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z4166⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4558,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1115,(R (R Z5383 u90 90) u112 112),Z1115,Z1115⟩,⟨Z2177,Z6500,Z2177,Z2177⟩,⟨Z3341,(R Z7727 u46 46),Z3341,Z3341⟩⟩,⟨⟨Z387,(R Z4778 u78 78),Z387,Z387⟩,⟨Z1364,(R Z5576 u127 127),Z1364,Z1364⟩,⟨Z2379,Z6740,Z2379,Z2379⟩,Z3639⟩,⟨⟨(R u79 Z638 79),(R (R (R Z4887 u78 78) u112 112) u126 126),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1744,Z6006,Z1744,Z1744⟩,⟨(R u124 Z2706 124),Z7077,(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3884⟩,⟨⟨Z885,(R (R Z5207 u90 90) u127 127),Z885,Z885⟩,⟨Z1965,Z6262,Z1965,Z1965⟩,⟨(R u121 Z2933 121),Z7439,(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z4222⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4296 u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z968 u91 91),(R Z5257 u127 127),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u103 Z2016 103),Z6326,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u124 (R u121 Z2975 121) 124),Z7520,(R u124 (R u121 Z2975 121) 124),(R u124 (R u121 Z2975 121) 124)⟩⟩,⟨⟨Z228,Z4632,Z228,Z228⟩,⟨Z1163,(R (R Z5410 u90 90) u126 126),Z1163,Z1163⟩,⟨Z2220,Z6602,Z2220,Z2220⟩,⟨Z3415,(R Z7849 u46 46),Z3415,Z3415⟩⟩,⟨⟨Z470,(R (R Z4804 u78 78) u91 91),Z470,Z470⟩,⟨(R u30 Z1505 30),(R Z5795 u127 127),(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6874 u46 46),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3733⟩,⟨⟨(R u79 Z735 79),(R Z5076 u90 90),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨Z1815,Z6094,Z1815,Z1815⟩,⟨(R u117 Z2747 117),Z7170,(R u117 Z2747 117),(R u117 Z2747 117)⟩,(R (R Z4021 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4368 u91 91) u127 127),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1006 68),(R (R Z5309 u120 120) u127 127),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z2053 u39 39),Z6382,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u128 (R u124 Z3091 124) 128),Z7612,(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨(R Z304 u39 39),(R Z4686 u126 126),(R Z304 u39 39),(R Z304 u39 39)⟩,⟨(R Z1207 u32 32),(R (R Z5477 u91 91) u120 120),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2249,(R Z6658 u46 46),Z2249,Z2249⟩,Z3472⟩,⟨⟨(R u4 Z551 4),(R (R Z4824 u78 78) u126 126),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 Z1581 96),(R (R Z5837 u126 126) u127 127),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2582,Z6943,Z2582,Z2582⟩,Z3787⟩,⟨⟨(R u79 Z751 79),(R Z5136 u126 126),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u68 Z1857 68),Z6160,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2763 53),Z7275,(R u53 Z2763 53),(R u53 Z2763 53)⟩,(R (R Z4044 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4416 u126 126),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u117 Z1064 117),(R (R Z5339 u90 90) u127 127),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u121 Z2125 121),Z6462,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z3232 u64 64),Z7676,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4761 u78 78) u112 112),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R (R Z1282 u90 90) u91 91),Z5551,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R Z2318 u46 46),(R Z6696 u46 46),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3575⟩,⟨⟨(R u68 Z589 68),(R Z4871 u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u65 Z1692 65),Z5954,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2660,(R Z7027 u46 46),Z2660,Z2660⟩,Z3866⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R (R Z5192 u126 126) u127 127),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u117 Z1914 117),(R Z6218 u46 46),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R Z2881 u64 64),(R Z7384 u46 46),(R Z2881 u64 64),(R Z2881 u64 64)⟩,(R Z4175 u120 120)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4574 u120 120),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1124 u94 94),(R (R Z5390 u90 90) u112 112),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2184,Z6512,Z2184,Z2184⟩,⟨Z3355,(R Z7783 u46 46),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4783 u78 78) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1418 u60 60),(R (R Z5586 u126 126) u127 127),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R (R (R Z2398 u78 78) u112 112) u126 126),Z6764,(R (R (R Z2398 u78 78) u112 112) u126 126),(R (R (R Z2398 u78 78) u112 112) u126 126)⟩,Z3645⟩,⟨⟨Z644,(R (R Z4893 u78 78) u127 127),Z644,Z644⟩,⟨Z1755,Z6018,Z1755,Z1755⟩,⟨(R u53 Z2722 53),Z7089,(R u53 Z2722 53),(R u53 Z2722 53)⟩,(R Z3984 u78 78)⟩,⟨⟨Z903,(R (R Z5215 u91 91) u112 112),Z903,Z903⟩,⟨Z1970,Z6274,Z1970,Z1970⟩,⟨(R u121 Z2937 121),Z7461,(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R Z4238 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4252 u127 127),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z916 u90 90),(R (R Z5221 u91 91) u127 127),(R Z916 u90 90),(R Z916 u90 90)⟩,⟨Z1975,Z6286,Z1975,Z1975⟩,⟨(R u121 Z2943 121),(R Z7475 u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u1 Z186 1),Z4598,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1129,(R (R Z5396 u90 90) u127 127),Z1129,Z1129⟩,⟨Z2189,Z6526,Z2189,Z2189⟩,⟨Z3375,Z7803,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4790 u78 78) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1447,(R (R Z5689 u112 112) u120 120),Z1447,Z1447⟩,⟨Z2407,(R Z6789 u46 46),Z2407,Z2407⟩,Z3675⟩,⟨⟨(R u30 Z655 30),(R (R (R Z4900 u78 78) u120 120) u127 127),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1764,Z6050,Z1764,Z1764⟩,⟨(R u53 Z2735 53),Z7115,(R u53 Z2735 53),(R u53 Z2735 53)⟩,(R (R Z3989 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4314 u91 91),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z978 4),(R Z5285 u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u103 Z2023 103),(R Z6336 u46 46),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u57 Z3013 57),Z7567,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z251,(R Z4651 u112 112),Z251,Z251⟩,⟨Z1178,(R Z5419 u91 91),Z1178,Z1178⟩,⟨Z2233,Z6618,Z2233,Z2233⟩,Z3424⟩,⟨⟨Z493,(R (R (R Z4809 u78 78) u91 91) u120 120),Z493,Z493⟩,⟨(R u30 Z1510 30),(R Z5806 u127 127),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨Z2507,Z6898,Z2507,Z2507⟩,Z3756⟩,⟨⟨(R u79 Z740 79),(R (R Z5084 u90 90) u120 120),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R u4 Z1828 4),Z6118,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2752 117),Z7212,(R u117 Z2752 117),(R u117 Z2752 117)⟩,(R Z4027 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4392,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1015 68),(R (R (R Z5325 u90 90) u91 91) u126 126),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2083,Z6406,Z2083,Z2083⟩,⟨(R u124 Z3098 124),(R Z7627 u46 46),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u103 (R u79 Z327 79) 103),(R (R Z4714 u120 120) u126 126),(R u103 (R u79 Z327 79) 103),(R u103 (R u79 Z327 79) 103)⟩,⟨(R u96 Z1219 96),(R (R (R Z5493 u91 91) u112 112) u127 127),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R Z2267 u60 60),Z6668,(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3493⟩,⟨⟨(R u4 Z561 4),(R (R Z4848 u78 78) u127 127),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 Z1638 96),(R (R (R Z5848 u112 112) u120 120) u126 126),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2607,(R Z6978 u46 46),Z2607,Z2607⟩,Z3826⟩,⟨⟨(R u79 Z756 79),(R Z5163 u126 126),(R u79 Z756 79),(R u79 Z756 79)⟩,⟨(R u53 Z1879 53),Z6176,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2807 53),(R Z7287 u46 46),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z4134⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4486 u112 112),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1088,(R Z5374 u90 90),Z1088,Z1088⟩,⟨(R Z2159 u46 46),Z6476,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3317,Z7702,Z3317,Z3317⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4768 u78 78) u90 90),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1302,(R Z5559 u112 112),Z1302,Z1302⟩,⟨Z2330,Z6725,Z2330,Z2330⟩,Z3586⟩,⟨⟨Z609,(R Z4878 u78 78),Z609,Z609⟩,⟨Z1726,Z5974,Z1726,Z1726⟩,⟨Z2666,Z7042,Z2666,Z2666⟩,Z3876⟩,⟨⟨(R u65 Z845 65),(R Z5199 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1948 u46 46),Z6236,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 Z2918 57),Z7412,(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R Z4192 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4274 u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z940,Z5227,Z940,Z940⟩,⟨(R u103 Z2007 103),Z6306,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u57 Z2951 57),Z7501,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4614 u126 126),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1146,(R (R (R Z5401 u90 90) u112 112) u126 126),Z1146,Z1146⟩,⟨Z2200,Z6580,Z2200,Z2200⟩,⟨Z3384,(R Z7827 u46 46),Z3384,Z3384⟩⟩,⟨⟨Z436,(R (R Z4794 u78 78) u90 90),Z436,Z436⟩,⟨Z1473,(R Z5775 u120 120),Z1473,Z1473⟩,⟨(R u79 Z2440 79),(R Z6825 u46 46),(R u79 Z2440 79),(R u79 Z2440 79)⟩,Z3710⟩,⟨⟨Z663,Z5059,Z663,Z663⟩,⟨(R Z1788 u39 39),Z6070,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u117 Z2739 117),Z7142,(R u117 Z2739 117),(R u117 Z2739 117)⟩,(R Z3994 u78 78)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4338 u91 91),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z986 4),(R (R Z5294 u112 112) u120 120),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u103 Z2027 103),Z6350,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u124 (R u121 Z3028 121) 124),Z7576,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨Z270,(R (R Z4659 u112 112) u120 120),Z270,Z270⟩,⟨Z1182,(R (R Z5427 u91 91) u120 120),Z1182,Z1182⟩,⟨Z2238,Z6632,Z2238,Z2238⟩,Z3430⟩,⟨⟨(R Z518 u15 15),(R Z4816 u78 78),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u30 Z1520 30),(R Z5817 u112 112),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6911,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3762⟩,⟨⟨(R u79 Z744 79),(R (R Z5100 u91 91) u126 126),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u4 Z1836 4),Z6138,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2756 53),Z7235,(R u53 Z2756 53),(R u53 Z2756 53)⟩,(R Z4032 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4402,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1027 53),(R Z5331 u90 90),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u57 Z2100 57),Z6426,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7656 u46 46),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4730 u126 126) u127 127),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u57 Z1239 57),(R (R (R Z5505 u91 91) u120 120) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u124 Z2276 124),Z6680,(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3503⟩,⟨⟨(R u68 Z574 68),(R Z4863 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 Z1649 96),(R (R Z5859 u120 120) u127 127),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2611,Z7003,Z2611,Z2611⟩,Z3833⟩,⟨⟨Z773,(R Z5171 u127 127),Z773,Z773⟩,⟨(R u117 (R u103 Z1900 103) 117),Z6190,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u53 Z2819 53),(R Z7328 u46 46),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z4154⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4506 u126 126),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1105,(R (R Z5380 u90 90) u126 126),Z1105,Z1105⟩,⟨Z2171,Z6484,Z2171,Z2171⟩,⟨Z3331,Z7720,Z3331,Z3331⟩⟩,⟨⟨(R u68 Z378 68),(R Z4775 u78 78),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1349,(R (R Z5571 u112 112) u127 127),Z1349,Z1349⟩,⟨Z2345,Z6734,Z2345,Z2345⟩,Z3632⟩,⟨⟨(R Z622 u15 15),(R (R Z4883 u78 78) u112 112),(R Z622 u15 15),(R Z622 u15 15)⟩,⟨Z1738,Z5994,Z1738,Z1738⟩,⟨Z2695,(R Z7064 u46 46),Z2695,Z2695⟩,Z3881⟩,⟨⟨Z859,(R Z5203 u90 90),Z859,Z859⟩,⟨Z1961,Z6252,Z1961,Z1961⟩,⟨(R u121 Z2930 121),Z7429,(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z4206⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4290 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z964 u91 91),(R Z5231 u120 120),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u103 Z2011 103),Z6320,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u57 Z2955 57),Z7510,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z218 65),Z4626,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1160,(R (R Z5406 u90 90) u126 126),Z1160,Z1160⟩,⟨Z2212,Z6590,Z2212,Z2212⟩,⟨Z3390,(R Z7838 u46 46),Z3390,Z3390⟩⟩,⟨⟨Z462,(R (R Z4799 u78 78) u91 91),Z462,Z462⟩,⟨(R Z1497 u94 94),Z5790,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2461,Z6860,Z2461,Z2461⟩,Z3727⟩,⟨⟨(R u79 Z732 79),(R Z5071 u126 126),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u103 Z1802 103),(R Z6086 u46 46),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u117 Z2743 117),(R Z7163 u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩,(R Z4013 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4355 u91 91) u120 120),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z999 68),(R Z5303 u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2044,Z6370,Z2044,Z2044⟩,⟨(R u128 (R u124 Z3085 124) 128),(R Z7601 u46 46),(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨(R Z280 u78 78),Z4676,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1198,(R (R Z5469 u91 91) u120 120),Z1198,Z1198⟩,⟨Z2242,Z6646,Z2242,Z2242⟩,Z3469⟩,⟨⟨(R Z543 u91 91),(R Z4820 u78 78),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1566,(R Z5827 u127 127),Z1566,Z1566⟩,⟨Z2576,Z6934,Z2576,Z2576⟩,Z3778⟩,⟨⟨(R u79 Z748 79),(R Z5113 u126 126),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u68 Z1851 68),Z6150,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2760 53),Z7262,(R u53 Z2760 53),(R u53 Z2760 53)⟩,(R (R Z4041 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4413 u126 126),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1058 117),(R Z5335 u90 90),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u121 Z2119 121),Z6438,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3179 u46 46) u64 64),Z7664,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4758 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u57 Z1251 57),(R Z5531 u127 127),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2290 u112 112),(R Z6691 u46 46),(R Z2290 u112 112),(R Z2290 u112 112)⟩,Z3546⟩,⟨⟨(R u68 Z583 68),(R Z4868 u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R (R Z5868 u126 126) u127 127),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2639,Z7022,Z2639,Z2639⟩,Z3840⟩,⟨⟨(R (R Z782 u15 15) u32 32),(R Z5181 u126 126),(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z6210,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u117 (R u103 Z2848 103) 117),(R Z7366 u46 46),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩,Z4167⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4562 u112 112),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1118,(R (R Z5386 u90 90) u120 120),Z1118,Z1118⟩,⟨Z2180,Z6502,Z2180,Z2180⟩,⟨Z3351,(R Z7728 u46 46),Z3351,Z3351⟩⟩,⟨⟨(R u1 Z389 1),(R Z4779 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1367,(R Z5579 u126 126),Z1367,Z1367⟩,⟨(R (R Z2395 u112 112) u126 126),(R Z6744 u46 46),(R (R Z2395 u112 112) u126 126),(R (R Z2395 u112 112) u126 126)⟩,Z3641⟩,⟨⟨(R u79 Z639 79),(R (R (R Z4888 u78 78) u112 112) u127 127),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1746,Z6010,Z1746,Z1746⟩,⟨(R u124 Z2707 124),(R Z7078 u46 46),(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3885⟩,⟨⟨Z887,(R Z5208 u91 91),Z887,Z887⟩,⟨Z1966,Z6266,Z1966,Z1966⟩,⟨(R u121 Z2934 121),(R Z7440 u46 46),(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z4224⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4298 u90 90) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z969 u91 91),(R Z5273 u120 120),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u103 Z2018 103),Z6328,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u121 Z2980 121),(R Z7553 u46 46),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z243,(R Z4634 u120 120),Z243,Z243⟩,⟨Z1167,(R (R Z5411 u90 90) u127 127),Z1167,Z1167⟩,⟨Z2222,Z6606,Z2222,Z2222⟩,Z3417⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z4805 u78 78) u91 91),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u30 Z1506 30),(R Z5796 u112 112),(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6878 u46 46),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3735⟩,⟨⟨(R u79 Z736 79),(R Z5079 u90 90),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1818,Z6106,Z1818,Z1818⟩,⟨(R u117 Z2748 117),(R Z7184 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩,(R (R Z4022 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4376,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1008 68),(R (R Z5312 u126 126) u127 127),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2056,(R Z6386 u46 46),Z2056,Z2056⟩,⟨(R u124 Z3092 124),(R Z7619 u46 46),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),(R Z4701 u126 126),(R (R Z306 u15 15) u39 39),(R (R Z306 u15 15) u39 39)⟩,⟨(R Z1208 u32 32),(R (R Z5479 u91 91) u126 126),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2263 u60 60),(R Z6660 u46 46),(R Z2263 u60 60),(R Z2263 u60 60)⟩,Z3475⟩,⟨⟨(R u4 Z554 4),(R (R Z4825 u78 78) u127 127),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 (R u79 Z1582 79) 96),(R (R Z5839 u112 112) u120 120),(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,⟨Z2585,Z6953,Z2585,Z2585⟩,Z3789⟩,⟨⟨(R u79 Z752 79),(R Z5155 u126 126),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u68 Z1859 68),Z6162,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2785 117),(R Z7279 u46 46),(R u117 Z2785 117),(R u117 Z2785 117)⟩,(R (R Z4046 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4420 u127 127),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u117 Z1067 117),(R Z5354 u90 90),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u121 Z2126 121),Z6466,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3233 u64 64),(R Z7678 u46 46),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4762 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u30 Z1294 30),(R Z5552 u112 112),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R Z2319 u46 46),Z6702,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3581⟩,⟨⟨(R u68 Z590 68),(R (R Z4872 u78 78) u120 120),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u65 Z1694 65),Z5958,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2661,Z7028,Z2661,Z2661⟩,Z3868⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R (R Z5193 u90 90) u91 91),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u117 Z1917 117),Z6222,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R Z2883 u64 64),(R Z7388 u46 46),(R Z2883 u64 64),(R Z2883 u64 64)⟩,(R Z4182 u126 126)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4582 u126 126),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1125,(R Z5391 u90 90),Z1125,Z1125⟩,⟨Z2185,Z6514,Z2185,Z2185⟩,⟨Z3357,Z7784,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4784 u78 78) u90 90) u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1419 u32 32) u60 60),(R Z5668 u120 120),(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨(R (R (R Z2400 u78 78) u112 112) u126 126),(R Z6775 u46 46),(R (R (R Z2400 u78 78) u112 112) u126 126),(R (R (R Z2400 u78 78) u112 112) u126 126)⟩,Z3647⟩,⟨⟨Z645,(R (R Z4894 u78 78) u120 120),Z645,Z645⟩,⟨Z1760,Z6022,Z1760,Z1760⟩,⟨(R u53 Z2724 53),(R Z7091 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩,(R (R Z3985 u78 78) u90 90)⟩,⟨⟨(R Z911 u90 90),(R Z5216 u91 91),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1971,(R Z6278 u46 46),Z1971,Z1971⟩,⟨(R u121 Z2938 121),(R Z7464 u46 46),(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R Z4239 u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26904 ok26904)
