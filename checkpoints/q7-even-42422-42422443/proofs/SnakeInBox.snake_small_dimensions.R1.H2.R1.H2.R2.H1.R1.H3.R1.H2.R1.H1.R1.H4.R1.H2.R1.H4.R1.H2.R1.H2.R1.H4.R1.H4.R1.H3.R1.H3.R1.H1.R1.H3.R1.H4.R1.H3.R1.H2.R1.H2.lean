import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1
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
private def s33553 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3178821) (lf 792724800056721446) (lf 155653)) (node (lf 3825606697) (lf 131948912345093) (lf 3825606697) (lf 3825606697)) (node (lf 8486466157489772093574) (lf 113256409186368) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1071986468854513834) (lf 1153018271025725452) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 1384601) (lf 3473785) (lf 1044939579771912254) (lf 1384601)) (node (lf 91277957943850287122169870) (lf 102261292744732) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100949364644900102929465358) (lf 9372063008604333998182) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 974965) (lf 1153011674090078222) (lf 974965) (lf 974965))) (node (node (lf 1204243) (lf 837764097616855084) (lf 1204243) (lf 1204243)) (node (lf 103916265447603) (lf 8855274919476792344620) (lf 103916265447603) (lf 103916265447603)) (node (lf 122609976533143) (lf 1044959918186889238) (lf 122609976533143) (lf 122609976533143)) (node (lf 141303956054201) (lf 846773496901402644) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 516123) (lf 112159246352448) (lf 516123) (lf 516123)) (node (lf 105015911276699) (lf 9298276001523035996206) (lf 105015911276699) (lf 105015911276699)) (node (lf 107598678076773038304280612) (lf 127558584074344) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3293453) (lf 882787996511272982) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1138823) (lf 3211601) (lf 8191183127821809025072) (lf 1138823)) (node (lf 3959808043) (lf 1144046255673950320) (lf 3959808043) (lf 3959808043)) (node (lf 15638012103) (lf 1080990361923141696) (lf 15638012103) (lf 15638012103)) (node (lf 16980484269) (lf 8191237151226128269324) (lf 16980484269) (lf 16980484269))) (node (node (lf 11476787339) (lf 3539327) (lf 999903577189875774) (lf 11476787339)) (node (lf 8781442908838841073806) (lf 963882476215304220) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8781650092566125297806) (lf 1022435872064864268) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2007157) (lf 855787292823371790) (lf 2007157) (lf 2007157))) (node (node (lf 10182836929063844724740) (lf 1135001673023848492) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12819308723) (lf 8855401020266358947884) (lf 12819308723) (lf 12819308723)) (node (lf 14564384969) (lf 1022418281489170468) (lf 14564384969) (lf 14564384969)) (node (lf 141304224719037) (lf 140750106034196) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 532509) (lf 136347495432197) (lf 532509) (lf 532509)) (node (lf 1564735) (lf 8486430114392524308532) (lf 1564735) (lf 1564735)) (node (lf 131407143297191) (lf 124808529150032) (lf 131407143297191) (lf 131407143297191)) (node (lf 3211553) (lf 747682206713167898) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1155205) (lf 3514795) (lf 1153025970023153712) (lf 1155205)) (node (lf 11068532859376786292772) (lf 1035922479140667420) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1663171) (lf 9298194953222417596492) (lf 1663171) (lf 1663171)) (node (lf 16175194287) (lf 7010429358823966933006) (lf 16175194287) (lf 16175194287))) (node (node (lf 918828891447050372) (lf 112159246352412) (lf 7969930297422576746566) (lf 918828891447050372)) (node (lf 91882494649641645491159056) (lf 1080981565829988380) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 16174948559) (lf 1022431474152505358) (lf 16174948559) (lf 16174948559)) (node (lf 8121147479) (lf 1153029266276384782) (lf 8121147479) (lf 8121147479))) (node (node (lf 204823) (lf 1135002771930857477) (lf 204823) (lf 204823)) (node (lf 1107989974287270054) (lf 8855274920576303972398) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1826911) (lf 1044959919260631078) (lf 1826911) (lf 1826911)) (node (lf 141304358953151) (lf 7231817313704694988822) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 55528894341157) (lf 1080976068271767557) (lf 55528894341157) (lf 55528894341157)) (node (lf 35738356228145) (lf 927843783054721082) (lf 35738356228145) (lf 35738356228145)) (node (lf 108807751456828358694338600) (lf 7305550241306580729868) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3506477) (lf 972862188082102298) (lf 3506477) (lf 3506477)))) (node (node (node (lf 598033) (lf 3457387) (lf 7674701319752812838968) (lf 598033)) (node (lf 130304812884109) (lf 1144009971319816220) (lf 130304812884109) (lf 130304812884109)) (node (lf 130305886822541) (lf 9150621006130030886998) (lf 130305886822541) (lf 130305886822541)) (node (lf 141303419363505) (lf 1153003977508569102) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 139279) (lf 136347495137285) (lf 1153049062854688862) (lf 139279)) (node (lf 3959840787) (lf 1135043453861691420) (lf 3959840787) (lf 3959840787)) (node (lf 16376332436) (lf 936830092997951508) (lf 16376332436) (lf 16376332436)) (node (lf 13872496543863466164312) (lf 846759203250028564) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1269787) (lf 1135006071070359604) (lf 1269787) (lf 1269787)) (node (lf 16711622837) (lf 9298086850338686091310) (lf 16711622837) (lf 16711622837)) (node (lf 17248805081) (lf 124807187726392) (lf 17248805081) (lf 17248805081)) (node (lf 17249018097) (lf 7010591492808599076886) (lf 17249018097) (lf 17249018097))) (node (node (lf 10847144907794660253702) (lf 1080977169327194190) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 13758931139) (lf 8855401027962940342330) (lf 13758931139) (lf 13758931139)) (node (lf 892971) (lf 7674521151578461880332) (lf 892971) (lf 892971)) (node (lf 3277113) (lf 936852087592583204) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 548871) (lf 3293509) (lf 7010591501604692099110) (lf 548871)) (node (lf 11879653543) (lf 136347495727111) (lf 11879653543) (lf 11879653543)) (node (lf 5436416071) (lf 1144027563506122816) (lf 5436416071) (lf 5436416071)) (node (lf 7584194637) (lf 855787292689154060) (lf 7584194637) (lf 7584194637))) (node (node (lf 1138699) (lf 3375485) (lf 1044943977818423366) (lf 1138699)) (node (lf 105015240155307) (lf 1135009369000722460) (lf 105015240155307) (lf 105015240155307)) (node (lf 122609573945543) (lf 1022398488668962828) (lf 122609573945543) (lf 122609573945543)) (node (lf 974931) (lf 1153012773601722382) (lf 974931) (lf 974931))) (node (node (lf 3422740499) (lf 918828890909671468) (lf 3422740499) (lf 3422740499)) (node (lf 103915996995733) (lf 963864884029161516) (lf 103915996995733) (lf 103915996995733)) (node (lf 1108007568621101206) (lf 1022413882771505178) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 9445854497302812229816) (lf 1153018271562596372) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 778263) (lf 117653516058629) (lf 778263) (lf 778263)) (node (lf 846779546229620890) (lf 8855274923874838855732) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1892455) (lf 1044959920871243838) (lf 1892455) (lf 1892455)) (node (lf 3195157) (lf 7969930271034297679894) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1204363) (lf 3342673) (lf 882808892869345328) (lf 1204363)) (node (lf 12550774955) (lf 1144050653854679160) (lf 12550774955) (lf 12550774955)) (node (lf 14564335817) (lf 1117024657037197376) (lf 14564335817) (lf 14564335817)) (node (lf 8523751535) (lf 1153030365653811212) (lf 8523751535) (lf 8523751535))) (node (node (lf 7453250302387237781643) (lf 131950455947269) (lf 1153049060707205182) (lf 7453250302387237781643)) (node (lf 1450033) (lf 1117004865827602460) (lf 1450033) (lf 1450033)) (node (lf 44535523155985) (lf 1022398488803180558) (lf 44535523155985) (lf 44535523155985)) (node (lf 8389566565) (lf 999902480899489806) (lf 8389566565) (lf 8389566565))) (node (node (lf 810731505810817156) (lf 837765197128482862) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12819308695) (lf 1144008871808630828) (lf 12819308695) (lf 12819308695)) (node (lf 1777817) (lf 1022431475628900388) (lf 1777817) (lf 1777817)) (node (lf 140754468896956) (lf 8560145015501272629268) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 1297071878934036496) (lf 138547391594560) (lf 1297071878934036496) (lf 1297071878934036496)) (node (lf 4362592303) (lf 1080962874132430900) (lf 4362592303) (lf 4362592303)) (node (lf 8781695141208057757862) (lf 1022439175700070488) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3178789) (lf 828747000005984282) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1105927) (lf 3457381) (lf 1153030368069730352) (lf 1105927)) (node (lf 97318390292645) (lf 1144008871808172060) (lf 97318390292645) (lf 97318390292645)) (node (lf 42336231399437) (lf 9150548944137946316878) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114718415) (lf 6124994650483552600078) (lf 17114718415) (lf 17114718415))) (node (node (lf 5301723147) (lf 117653515763719) (lf 8560262136579375169606) (lf 5301723147)) (node (lf 132503030849709) (lf 126450683117596) (lf 132503030849709) (lf 132503030849709)) (node (lf 16174948557) (lf 1044959917650018318) (lf 16174948557) (lf 16174948557)) (node (lf 17114800375) (lf 7969930266636251168782) (lf 17114800375) (lf 17114800375))) (node (node (lf 3825410069) (lf 98964972503092) (lf 3825410069) (lf 3825410069)) (node (lf 1107989973884518550) (lf 927837185984954414) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 8523604047) (lf 855780692867924016) (lf 8523604047) (lf 8523604047)) (node (lf 140203773386943) (lf 8191048005539336503318) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 95119098552483) (lf 1117004866834595916) (lf 95119098552483) (lf 95119098552483)) (node (lf 1441187619047669808) (lf 1080966172667019322) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 136905372803273) (lf 5682263784414951669772) (lf 136905372803273) (lf 136905372803273)) (node (lf 3457327) (lf 8560289133987883630618) (lf 3457327) (lf 3457327)))) (node (node (node (lf 79791760605869320014184452) (lf 3441009) (lf 1153025970560024632) (lf 79791760605869320014184452)) (node (lf 8707709976289488486540) (lf 927840484519739420) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1062963875027697804) (lf 9298276023513268551766) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 141303419347121) (lf 7010456380421731205134) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 3288473613) (lf 138546786828293) (lf 3288473613) (lf 3288473613)) (node (lf 12148170899) (lf 8855220876281263800364) (lf 12148170899) (lf 12148170899)) (node (lf 48934106587207) (lf 1044959918052671508) (lf 48934106587207) (lf 48934106587207)) (node (lf 141303956300009) (lf 6493947549655459119124) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 12550627467) (lf 918836583665713157) (lf 12550627467) (lf 12550627467)) (node (lf 136901614280857) (lf 9298122879135705120814) (lf 136901614280857) (lf 136901614280857)) (node (lf 17181688024) (lf 936849884207251512) (lf 17181688024) (lf 17181688024)) (node (lf 3547567) (lf 972880883672088598) (lf 3547567) (lf 3547567))) (node (node (lf 11745419427) (lf 1144027563976278094) (lf 11745419427) (lf 11745419427)) (node (lf 56630687899719) (lf 9298239979323086733370) (lf 56630687899719) (lf 56630687899719)) (node (lf 614443) (lf 846761401736445964) (lf 614443) (lf 614443)) (node (lf 3391803) (lf 855774095328395300) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 286739) (lf 3260743) (lf 936852087726800934) (lf 286739)) (node (lf 12416524453) (lf 139647037456484) (lf 12416524453) (lf 12416524453)) (node (lf 5973286981) (lf 1117010363385823296) (lf 5973286981) (lf 5973286981)) (node (lf 7315693613) (lf 103363489005580) (lf 7315693613) (lf 7315693613))) (node (node (lf 5033271307) (lf 3473789) (lf 140751985410136) (lf 5033271307)) (node (lf 131403519221927) (lf 117653516058652) (lf 131403519221927) (lf 131403519221927)) (node (lf 131405666967695) (lf 1022408384273760268) (lf 131405666967695) (lf 131405666967695)) (node (lf 111830139851395718072385586) (lf 7674638246268285353998) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10403111059) (lf 963864887183458348) (lf 10403111059) (lf 10403111059)) (node (lf 101716973625493) (lf 1116987273641459756) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526426882121) (lf 1022425977399590938) (lf 66526426882121) (lf 66526426882121)) (node (lf 1024123) (lf 828743701471100948) (lf 1024123) (lf 1024123))) (node (node (lf 1812127759) (lf 8926298176) (lf 1812127759) (lf 1812127759)) (node (lf 139100906021037) (lf 963869282075672628) (lf 139100906021037) (lf 139100906021037)) (node (lf 108203214782563847118798886) (lf 140752723673156) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3162391) (lf 1153040261929697302) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597587) (lf 3277145) (lf 103365904924720) (lf 1597587)) (node (lf 11745452171) (lf 783720896249823260) (lf 11745452171) (lf 11745452171)) (node (lf 5302231115) (lf 1144050653250650176) (lf 5302231115) (lf 5302231115)) (node (lf 7449927759) (lf 1153040261258608652) (lf 7449927759) (lf 7449927759))) (node (node (lf 81000833945388945089052676) (lf 95666571690012) (lf 8191291225207982391364) (lf 81000833945388945089052676)) (node (lf 62126769446959) (lf 113256409186332) (lf 62126769446959) (lf 62126769446959)) (node (lf 12396716465226540220488) (lf 1022408384407977998) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 2040053) (lf 7969849201842958352398) (lf 2040053) (lf 2040053))) (node (node (lf 10256777027746147745798) (lf 918829990555516974) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 16577405079) (lf 9298239971626505338924) (lf 16577405079) (lf 16577405079)) (node (lf 1818826) (lf 140752723410980) (lf 1818826) (lf 1818826)) (node (lf 69826975227999) (lf 936830092528189460) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 2886000675) (lf 139646432968711) (lf 2886000675) (lf 2886000675)) (node (lf 69823216705583) (lf 9150620987438333214772) (lf 69823216705583) (lf 69823216705583)) (node (lf 66527500755045) (lf 127558583386204) (lf 66527500755045) (lf 66527500755045)) (node (lf 3309861) (lf 7674701303260138422298) (lf 3309861) (lf 3309861)))) (node (node (node (lf 581639) (lf 3408231) (lf 1153040263674527792) (lf 581639)) (node (lf 103915460059277) (lf 918829986595848220) (lf 103915460059277) (lf 103915460059277)) (node (lf 51132727140365) (lf 9372026966613175435342) (lf 51132727140365) (lf 51132727140365)) (node (lf 62129454063665) (lf 7010438366023221690382) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 113811198697611) (lf 6711115783) (lf 1153049061244076102) (lf 113811198697611)) (node (lf 797232803100295312) (lf 139646433263644) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 16174948497) (lf 1022407285298987028) (lf 16174948497) (lf 16174948497)) (node (lf 17114783975) (lf 1153040261392826382) (lf 17114783975) (lf 17114783975))) (node (node (lf 5973155865) (lf 98964972798004) (lf 5973155865) (lf 5973155865)) (node (lf 66524279119913) (lf 1116988373153087534) (lf 66524279119913) (lf 66524279119913)) (node (lf 14967038159) (lf 1022431476434206768) (lf 14967038159) (lf 14967038159)) (node (lf 1148553160883421374) (lf 7010501420816051503126) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 774711505958748292) (lf 1144026464464650316) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 97322144410151951708749891) (lf 7600977394952135344186) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1080992019110232232) (lf 8191020978444014092300) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3309873) (lf 846773497975144484) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1646727) (lf 3359091) (lf 140749837140024) (lf 1646727)) (node (lf 26941189349415) (lf 1080962874132037660) (lf 26941189349415) (lf 26941189349415)) (node (lf 44535523139599) (lf 1135033558256894052) (lf 44535523139599) (lf 44535523139599)) (node (lf 132506789224625) (lf 693632414114856974) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5436219409) (lf 139646432673797) (lf 5436219409) (lf 5436219409)) (node (lf 12550824099) (lf 6862999537914772619308) (lf 12550824099) (lf 12550824099)) (node (lf 48934106488855) (lf 1022413882503069718) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905775456441) (lf 7674539170375017906196) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 6241361947) (lf 1080966172666970117) (lf 6241361947) (lf 6241361947)) (node (lf 11585104751532957909018) (lf 1116988373153382446) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 827491) (lf 1044959920468590648) (lf 827491) (lf 827491)) (node (lf 3227913) (lf 7305766419586253045782) (lf 3227913) (lf 3227913))) (node (node (lf 1384489) (lf 1035945570965700694) (lf 1384489) (lf 1384489)) (node (lf 98531217821732469624815622) (lf 963882476215304256) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941707) (lf 7305649320498383061004) (lf 1941707) (lf 1941707)) (node (lf 3350935) (lf 7674737337554715590692) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138821) (lf 3408207) (lf 8191291208715307974694) (lf 1138821)) (node (lf 15637881001) (lf 1144040758115811430) (lf 15637881001) (lf 15637881001)) (node (lf 7047159881) (lf 131948912345152) (lf 7047159881) (lf 7047159881)) (node (lf 16980517101) (lf 7674701295563557027852) (lf 16980517101) (lf 16980517101))) (node (node (lf 10403029131) (lf 3408255) (lf 140753059151976) (lf 10403029131)) (node (lf 105015105904783) (lf 136347495432220) (lf 105015105904783) (lf 105015105904783)) (node (lf 131406606491791) (lf 855760901658624012) (lf 131406606491791) (lf 131406606491791)) (node (lf 2023651) (lf 1153018271159943182) (lf 2023651) (lf 2023651))) (node (node (lf 1220629) (lf 1080958476085460997) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424759972) (lf 9150503889449974857772) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12691900403601495359512) (lf 1022439171539320858) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1711436586065756268) (lf 972880883537870868) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 6375858199) (lf 126452897726528) (lf 6375858199) (lf 6375858199)) (node (lf 138551150198964) (lf 1116991671687970868) (lf 138551150198964) (lf 138551150198964)) (node (lf 131407277777063) (lf 1022439174492110918) (lf 131407277777063) (lf 131407277777063)) (node (lf 3293463) (lf 8560289131788860375062) (lf 3293463) (lf 3293463)))) (node (node (node (lf 106501) (lf 3244381) (lf 7674701315354766327856) (lf 106501)) (node (lf 1417261) (lf 918828887084204060) (lf 1417261) (lf 1417261)) (node (lf 13758980235) (lf 1080976068271964236) (lf 13758980235) (lf 13758980235)) (node (lf 7449731119) (lf 1153049057351761932) (lf 7449731119) (lf 7449731119))) (node (node (lf 112711552868493) (lf 102263641554972) (lf 999906875724759108) (lf 112711552868493)) (node (lf 62126769446929) (lf 1135020364117164060) (lf 62126769446929) (lf 62126769446929)) (node (lf 12396716465226540187664) (lf 1022421578547707918) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2007221) (lf 1153025967741452302) (lf 2007221) (lf 2007221))) (node (node (lf 14429642899) (lf 1035923580733145134) (lf 14429642899) (lf 14429642899)) (node (lf 16577454247) (lf 810743594733699118) (lf 16577454247) (lf 16577454247)) (node (lf 14899822746) (lf 936839988602601510) (lf 14899822746) (lf 14899822746)) (node (lf 14093884496544365527102) (lf 6493947550754970746902) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 8338730055520019054755) (lf 963882479369502796) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 17114325179) (lf 9372026952319524274228) (lf 17114325179) (lf 17114325179)) (node (lf 66527500738633) (lf 5460875833932270125068) (lf 66527500738633) (lf 66527500738633)) (node (lf 3375405) (lf 882790195534528538) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1630343) (lf 3211625) (lf 855787295641944120) (lf 1630343)) (node (lf 103915728511117) (lf 1035923578652311580) (lf 103915728511117) (lf 103915728511117)) (node (lf 112713566560397) (lf 1035945568885309526) (lf 112713566560397) (lf 112713566560397)) (node (lf 13577312605488242360368) (lf 7969669057857863204878) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 927837190414786694) (lf 126452897726492) (lf 140751447752784) (lf 927837190414786694)) (node (lf 1080961228892078224) (lf 1144040757645852700) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 16443449493) (lf 124807187431444) (lf 16443449493) (lf 16443449493)) (node (lf 2023655) (lf 1153043559927758862) (lf 2023655) (lf 2023655))) (node (node (lf 12416393365) (lf 1080962875541815348) (lf 12416393365) (lf 12416393365)) (node (lf 11511308769138242289688) (lf 9371864819434403758126) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 17114587351) (lf 1044959919931719728) (lf 17114587351) (lf 17114587351)) (node (lf 17249067249) (lf 792716003963699222) (lf 17249067249) (lf 17249067249))) (node (node (lf 1368103) (lf 113256409186309) (lf 1368103) (lf 1368103)) (node (lf 1613893) (lf 9298077849736501100602) (lf 1613893) (lf 1613893)) (node (lf 909421) (lf 846759202713157644) (lf 909421) (lf 909421)) (node (lf 3473717) (lf 7010591500505180471332) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1646725) (lf 3375481) (lf 936853188714823742) (lf 1646725)) (node (lf 34637904994319) (lf 102258876825628) (lf 34637904994319) (lf 34637904994319)) (node (lf 52232104534087) (lf 1144050653250650212) (lf 52232104534087) (lf 52232104534087)) (node (lf 8892402629997261095088) (lf 6493992582353198022670) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 11879456909) (lf 783720902088310828) (lf 11879456909) (lf 11879456909)) (node (lf 64325255864341) (lf 9297969755648862617644) (lf 64325255864341) (lf 64325255864341)) (node (lf 122610110881943) (lf 1022425977131155478) (lf 122610110881943) (lf 122610110881943)) (node (lf 136905641238745) (lf 846766899831537684) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 6241361933) (lf 1135009369605242938) (lf 6241361933) (lf 6241361933)) (node (lf 105016045559979) (lf 9298194936729743179822) (lf 105016045559979) (lf 105016045559979)) (node (lf 1859779) (lf 124807858847814) (lf 1859779) (lf 1859779)) (node (lf 3178765) (lf 8191210135125922136086) (lf 3178765) (lf 3178765))) (node (node (lf 7046766631) (lf 1135024762163740677) (lf 7046766631) (lf 7046766631)) (node (lf 127008023109831) (lf 1117004865827602496) (lf 127008023109831) (lf 127008023109831)) (node (lf 1958059) (lf 846773496364531724) (lf 1958059) (lf 1958059)) (node (lf 3473729) (lf 1044925280483508260) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 548869) (lf 3195205) (lf 8560081975002093977638) (lf 548869)) (node (lf 7046832169) (lf 131950321729636) (lf 7046832169) (lf 7046832169)) (node (lf 8486466157489704943750) (lf 1080977167783411776) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1941613) (lf 846777894411108364) (lf 1941613) (lf 1941613))) (node (node (lf 1646745) (lf 3539321) (lf 140750240579646) (lf 1646745)) (node (lf 91277957943850287122137102) (lf 1035930175722176540) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100949364644899552838074382) (lf 9372081023002843512934) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 958547) (lf 7305658328797149446158) (lf 958547) (lf 958547))) (node (node (lf 1543675923) (lf 837764097751072812) (lf 1543675923) (lf 1543675923)) (node (lf 101716973740197) (lf 9371783753541599313964) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804116066455) (lf 140752723296278) (lf 135804116066455) (lf 135804116066455)) (node (lf 136904835801273) (lf 7010555462912068419604) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 778267) (lf 113254932676613) (lf 778267) (lf 778267)) (node (lf 105015911211163) (lf 9372062977818008420398) (lf 105015911211163) (lf 105015911211163)) (node (lf 107598382910851810972958756) (lf 17181728956) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3326221) (lf 7674737329858134196246) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1204359) (lf 3244369) (lf 8560118009296671146032) (lf 1204359)) (node (lf 3959775267) (lf 1135043453861691397) (lf 3959775267) (lf 3959775267)) (node (lf 14027399365) (lf 1117019159478976576) (lf 14027399365) (lf 14027399365)) (node (lf 15906480301) (lf 1153029266142167052) (lf 15906480301) (lf 15906480301))) (node (node (lf 13624270987) (lf 113258757996549) (lf 1044939574134669374) (lf 13624270987)) (node (lf 8781505959783715651726) (lf 112156897542172) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8781650092566125265038) (lf 124803965747212) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8389599349) (lf 936852086116188174) (lf 8389599349) (lf 8389599349))) (node (node (lf 10182836931263069331460) (lf 1144008872278605868) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 12416606375) (lf 9298122878036193493036) (lf 12416606375) (lf 12416606375)) (node (lf 16711885015) (lf 124807187562532) (lf 16711885015) (lf 16711885015)) (node (lf 141304224653501) (lf 7969849205141493235732) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 532505) (lf 136348368306240) (lf 532505) (lf 532505)) (node (lf 35738356244527) (lf 9298086853637220974644) (lf 35738356244527) (lf 35738356244527)) (node (lf 135805189808295) (lf 1044959922079203408) (lf 135805189808295) (lf 135805189808295)) (node (lf 3244321) (lf 846773497304055834) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1220741) (lf 3375461) (lf 7674728336952530599984) (lf 1220741)) (node (lf 11068532859376786292748) (lf 1080958476085461020) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1663115) (lf 9372026965513663807564) (lf 1663115) (lf 1663115)) (node (lf 17114718439) (lf 666610816350584846) (lf 17114718439) (lf 17114718439))) (node (node (lf 918828891648401540) (lf 113254932381701) (lf 936857580318883910) (lf 918828891648401540)) (node (lf 91882494649641645356941328) (lf 1117010363385823260) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 132505178595473) (lf 1022435872199081998) (lf 132505178595473) (lf 132505178595473)) (node (lf 8523800679) (lf 891790797719519246) (lf 8523800679) (lf 8523800679))) (node (node (lf 3825410071) (lf 1135002772535476270) (lf 3825410071) (lf 3825410071)) (node (lf 1107989974287270038) (lf 9297996778346138517550) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 69825364418639) (lf 140752723427366) (lf 69825364418639) (lf 69825364418639)) (node (lf 141304358887647) (lf 7305604289999667413014) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 88253503491431971867082756) (lf 1080976069681348684) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4362592313) (lf 963872580610555962) (lf 4362592313) (lf 4362592313)) (node (lf 136905372803303) (lf 7674485122781442850828) (lf 136905372803303) (lf 136905372803303)) (node (lf 3522861) (lf 999883785980575770) (lf 3522861) (lf 3522861)))) (node (node (node (lf 335897) (lf 3285391) (lf 855785090444673080) (lf 335897)) (node (lf 6936768500368374268044) (lf 837768490630152220) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1062963875027697860) (lf 9298194958719975735382) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 132507191877809) (lf 6493947546356924235790) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3288473615) (lf 136348368306204) (lf 3288473615) (lf 3288473615)) (node (lf 1482931) (lf 1144050653250650140) (lf 1482931) (lf 1482931)) (node (lf 134154915709076) (lf 1022431474555158548) (lf 134154915709076) (lf 134154915709076)) (node (lf 13872496543863466164280) (lf 7010438369321756573716) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 3959660571) (lf 1144013270325116980) (lf 3959660571) (lf 3959660571)) (node (lf 16711622825) (lf 9371873826633658515502) (lf 16711622825) (lf 16711622825)) (node (lf 17248805073) (lf 1022421581366280248) (lf 17248805073) (lf 17248805073)) (node (lf 1157564759124410608) (lf 7969822184643240591382) (lf 1157564759124410608) (lf 1157564759124410608))) (node (node (lf 11342766243) (lf 1117005966212005966) (lf 11342766243) (lf 11342766243)) (node (lf 13758963909) (lf 9298122885732774887482) (lf 13758963909) (lf 13758963909)) (node (lf 909411) (lf 675616916093714444) (lf 909411) (lf 909411)) (node (lf 3309881) (lf 972880884611612708) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 155659) (lf 3342661) (lf 8560118003799113007142) (lf 155659)) (node (lf 12416524455) (lf 138546787418117) (lf 12416524455) (lf 12416524455)) (node (lf 5973286983) (lf 117654455763008) (lf 5973286983) (lf 5973286983)) (node (lf 7584194605) (lf 891816089708183564) (lf 7584194605) (lf 7584194605))) (node (node (lf 1006739467) (lf 3391869) (lf 140750777450566) (lf 1006739467)) (node (lf 97318524510351) (lf 1144016568389681180) (lf 97318524510351) (lf 97318524510351)) (node (lf 131405666967751) (lf 1022399588180606988) (lf 131405666967751) (lf 131405666967751)) (node (lf 974899) (lf 6789194530728616263694) (lf 974899) (lf 974899))) (node (node (lf 10134659219) (lf 918828891043889196) (lf 10134659219) (lf 10134659219)) (node (lf 99517816152213) (lf 94564711399468) (lf 99517816152213) (lf 99517816152213)) (node (lf 1108004270018969750) (lf 1022418280818081818) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 9187586568371679461560) (lf 846777894947979284) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 516111) (lf 117656670355520) (lf 516111) (lf 516111)) (node (lf 855786745484361882) (lf 9297996781644673400884) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 57731273252903) (lf 140752723623998) (lf 57731273252903) (lf 57731273252903)) (node (lf 3227925) (lf 936831192039817238) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1335435) (lf 3178841) (lf 891816092124102704) (lf 1335435)) (node (lf 11611234443) (lf 1144052852273938437) (lf 11611234443) (lf 11611234443)) (node (lf 15638077641) (lf 1135039055815114816) (lf 15638077641) (lf 15638077641)) (node (lf 7584211023) (lf 8191291194421656813580) (lf 7584211023) (lf 7584211023))) (node (node (lf 1155085) (lf 138547525812229) (lf 7674737355146901635140) (lf 1155085)) (node (lf 26941189365801) (lf 1135019264605519900) (lf 26941189365801) (lf 26941189365801)) (node (lf 62127843434569) (lf 1022399588314824718) (lf 62127843434569) (lf 62127843434569)) (node (lf 8389566517) (lf 1044938477173276686) (lf 8389566517) (lf 8389566517))) (node (node (lf 1237015) (lf 95661806960645) (lf 1237015) (lf 1237015)) (node (lf 16577454265) (lf 8855473077860397006892) (lf 16577454265) (lf 16577454265)) (node (lf 16711885001) (lf 1022435873675477028) (lf 16711885001) (lf 16711885001)) (node (lf 140754468831420) (lf 1153025968144105492) (lf 140754468831420) (lf 140754468831420))) (node (node (lf 1335331) (lf 138547525812288) (lf 1335331) (lf 1335331)) (node (lf 69823350956079) (lf 1116991671688265780) (lf 69823350956079) (lf 69823350956079)) (node (lf 9076870067985174806694) (lf 1044959922616074328) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3195173) (lf 855787293628678170) (lf 3195173) (lf 3195173)))) (node (node (node (lf 122887) (lf 3506533) (lf 936845485690978352) (lf 122887)) (node (lf 103915728511147) (lf 810743593928343580) (lf 103915728511147) (lf 103915728511147)) (node (lf 51132458688525) (lf 1080977167783592014) (lf 51132458688525) (lf 51132458688525)) (node (lf 17114718383) (lf 6493929531958414721038) (lf 17114718383) (lf 17114718383))) (node (node (lf 5301985295) (lf 117656804573212) (lf 1153040265150922822) (lf 5301985295)) (node (lf 132503030849681) (lf 131948912345116) (lf 132503030849681) (lf 132503030849681)) (node (lf 14027432081) (lf 140752723230734) (lf 14027432081) (lf 14027432081)) (node (lf 16712130791) (lf 936826793993306126) (lf 16712130791) (lf 16712130791))) (node (node (lf 5972893717) (lf 918833288956182580) (lf 5972893717) (lf 5972893717)) (node (lf 1515577) (lf 963865983540789294) (lf 1515577) (lf 1515577)) (node (lf 1827031) (lf 1022421580829409328) (lf 1827031) (lf 1827031)) (node (lf 1153061708850118878) (lf 8559982887014198624278) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 99517413499043) (lf 1135019264605519877) (lf 99517413499043) (lf 99517413499043)) (node (lf 1597507) (lf 1116994970222854202) (lf 1597507) (lf 1597507)) (node (lf 136905372803241) (lf 846758103201513484) (lf 136905372803241) (lf 136905372803241)) (node (lf 3211569) (lf 1153049058291286042) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1187975) (lf 3457393) (lf 7674728341350577111096) (lf 1187975)) (node (lf 8707709974640019669132) (lf 963869282075574300) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1062962225558880396) (lf 9372062999808240975958) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507057660081) (lf 7231817309306648477710) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5435957261) (lf 138547391594524) (lf 5435957261) (lf 5435957261)) (node (lf 1532083) (lf 9150368781461153497132) (lf 1532083) (lf 1532083)) (node (lf 48934106587159) (lf 140752723279892) (lf 48934106587159) (lf 48934106587159)) (node (lf 141303956299993) (lf 6789095454835348815892) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 102264984453258) (lf 918836583665713159) (lf 102264984453258) (lf 102264984453258)) (node (lf 1116994424494424216) (lf 9371909855430677545006) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 17181688016) (lf 1022431476971077688) (lf 17181688016) (lf 17181688016)) (node (lf 3383707) (lf 103364160094230) (lf 3383707) (lf 3383707))) (node (node (lf 15503515811) (lf 1144027564110495822) (lf 15503515811) (lf 15503515811)) (node (lf 56630687948871) (lf 9372026955618059157562) (lf 56630687948871) (lf 56630687948871)) (node (lf 109412288176133264657432618) (lf 693631314603229196) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3440955) (lf 8191210142822503530532) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 548883) (lf 3342663) (lf 140750106181670) (lf 548883)) (node (lf 15637749925) (lf 1117019159478976517) (lf 15637749925) (lf 15637749925)) (node (lf 7047028805) (lf 1135024762163740736) (lf 7047028805) (lf 7047028805)) (node (lf 8389501005) (lf 999902480765272076) (lf 8389501005) (lf 8389501005))) (node (node (lf 1812062219) (lf 3539325) (lf 127555966140508) (lf 1812062219)) (node (lf 105015240155279) (lf 6711410716) (lf 105015240155279) (lf 105015240155279)) (node (lf 122609439695047) (lf 1022413881831981068) (lf 122609439695047) (lf 122609439695047)) (node (lf 2023669) (lf 792711605917188110) (lf 2023669) (lf 2023669))) (node (node (lf 12013723795) (lf 94564711235589) (lf 12013723795) (lf 12013723795)) (node (lf 134702591025317) (lf 1135001672419377196) (lf 134702591025317) (lf 134702591025317)) (node (lf 66526426882073) (lf 1022431474957811738) (lf 66526426882073) (lf 66526426882073)) (node (lf 1040507) (lf 8560117993903508357140) (lf 1040507) (lf 1040507))) (node (node (lf 4228079639) (lf 9060515904) (lf 4228079639) (lf 4228079639)) (node (lf 139100905971885) (lf 98962757910580) (lf 139100905971885) (lf 139100905971885)) (node (lf 108202919607636519910162470) (lf 1022431477910601798) (lf 108202919607636519910162470) (lf 108202919607636519910162470)) (node (lf 3211543) (lf 999881586957320214) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597603) (lf 3293529) (lf 999902483181191216) (lf 1597603)) (node (lf 12550758563) (lf 810742494416699420) (lf 12550758563) (lf 12550758563)) (node (lf 13893214411) (lf 1144052852273938496) (lf 13893214411) (lf 13893214411)) (node (lf 7449927727) (lf 999876089399181324) (lf 7449927727) (lf 7449927727))) (node (node (lf 81000834017446539126980612) (lf 98959536390149) (lf 8560226106682844512324) (lf 81000834017446539126980612)) (node (lf 62126769446957) (lf 1035941170838618140) (lf 62126769446957) (lf 62126769446957)) (node (lf 12396576851988690042896) (lf 1022413881966198798) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16712114357) (lf 855762000700489742) (lf 16712114357) (lf 16712114357))) (node (node (lf 10268893331) (lf 927837189676056622) (lf 10268893331) (lf 10268893331)) (node (lf 12819259543) (lf 9372026947921477763116) (lf 12819259543) (lf 12819259543)) (node (lf 1818778) (lf 1022413883576811558) (lf 1818778) (lf 1818778)) (node (lf 14093884496544902529118) (lf 999880487445692436) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 3422871587) (lf 139647037456448) (lf 3422871587) (lf 3422871587)) (node (lf 8523341883) (lf 9371981916323250487348) (lf 8523341883) (lf 8523341883)) (node (lf 66528037642343) (lf 17181728860) (lf 66528037642343) (lf 66528037642343)) (node (lf 3162407) (lf 855768597770256410) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1171591) (lf 3424615) (lf 140749300269104) (lf 1171591)) (node (lf 103915728511141) (lf 927837185984806940) (lf 103915728511141) (lf 103915728511141)) (node (lf 51132458639373) (lf 9298276019115222040654) (lf 51132458639373) (lf 51132458639373)) (node (lf 13577312605488510992464) (lf 7231799294908138962958) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 783705509597364358) (lf 9060515868) (lf 972891874896052304) (lf 783705509597364358)) (node (lf 1080961229026328744) (lf 1080990361923141660) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 8855378520966094717072) (lf 1022408384810631188) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 17114783959) (lf 999877188910809102) (lf 17114783959) (lf 17114783959))) (node (node (lf 10268893333) (lf 98962757812231) (lf 10268893333) (lf 10268893333)) (node (lf 66524816023593) (lf 1135002771931004974) (lf 66524816023593) (lf 66524816023593)) (node (lf 17114587351) (lf 1022435874480783408) (lf 17114587351) (lf 17114587351)) (node (lf 141304359002361) (lf 7674584207470803320854) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 810740302977712260) (lf 1144026464598868044) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 13356277955) (lf 918836585276473402) (lf 13356277955) (lf 13356277955)) (node (lf 1117020816129196200) (lf 1153002877862707212) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3375413) (lf 7010555471708161441828) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1187973) (lf 3424627) (lf 1153049060304551992) (lf 1187973)) (node (lf 26941189349391) (lf 1116991671687872540) (lf 26941189349391) (lf 26941189349391)) (node (lf 52232238784583) (lf 1144040757645852772) (lf 52232238784583) (lf 52232238784583)) (node (lf 141303419117745) (lf 8191048001141289992206) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 9731956877) (lf 139646903238684) (lf 9731956877) (lf 9731956877)) (node (lf 12550824083) (lf 810742495222071340) (lf 12550824083) (lf 12550824083)) (node (lf 47834326425623) (lf 1022418280549646358) (lf 47834326425623) (lf 47834326425623)) (node (lf 141303956283625) (lf 693635712649740308) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 15944730714125) (lf 1080966174076698682) (lf 15944730714125) (lf 15944730714125)) (node (lf 11585104751532957843482) (lf 1144009971320258606) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 843875) (lf 140752723574840) (lf 843875) (lf 843875)) (node (lf 3260681) (lf 7674701301061115166742) (lf 3260681) (lf 3260681))) (node (node (lf 2751782949) (lf 1035945571099918422) (lf 2751782949) (lf 2751782949)) (node (lf 118211393167559) (lf 112156897542208) (lf 118211393167559) (lf 118211393167559)) (node (lf 1941675) (lf 7969732107153134878732) (lf 1941675) (lf 1941675)) (node (lf 3375425) (lf 891802892347424804) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1204357) (lf 3440975) (lf 846777896827027504) (lf 1204357)) (node (lf 3154485291) (lf 1144040758250029158) (lf 3154485291) (lf 3154485291)) (node (lf 13490512069) (lf 136347495727168) (lf 13490512069) (lf 13490512069)) (node (lf 16175177933) (lf 855760901188861964) (lf 16175177933) (lf 16175177933))) (node (node (lf 11476770955) (lf 3441023) (lf 936853182272372798) (lf 11476770955)) (node (lf 105015105872015) (lf 138546787123228) (lf 105015105872015) (lf 105015105872015)) (node (lf 8781650092566125297862) (lf 1022421578413490188) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2023603) (lf 846777894545326094) (lf 2023603) (lf 2023603))) (node (node (lf 29139004497941) (lf 1080958477495304236) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002857885867424759956) (lf 9298077842039919706156) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1549304248486395928) (lf 1044959918455324698) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 1711436586065756252) (lf 103364025876500) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 10551960982613441822734) (lf 131948912050181) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 138551150198956) (lf 1135006070465888308) (lf 138551150198956) (lf 138551150198956)) (node (lf 135805324288199) (lf 1044959921408114758) (lf 135805324288199) (lf 135805324288199)) (node (lf 3162395) (lf 1153043560464629782) (lf 3162395) (lf 3162395)))) (node (node (node (lf 172037) (lf 3277149) (lf 855780692398161968) (lf 172037)) (node (lf 26941055082509) (lf 927836086473162780) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893198019) (lf 1117004865827799116) (lf 13893198019) (lf 13893198019)) (node (lf 16175194343) (lf 5534689832924518449166) (lf 16175194343) (lf 16175194343))) (node (node (lf 774698310208405636) (lf 4295196677) (lf 140750642446404) (lf 774698310208405636)) (node (lf 91880723694654925561987088) (lf 1144027563506122780) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 12396716465226405969936) (lf 1022424877082640398) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 2023543) (lf 7305793436785970806798) (lf 2023543) (lf 2023543))) (node (node (lf 963853893275631750) (lf 1035923580867362862) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 16577454231) (lf 9297969756748374245422) (lf 16577454231) (lf 16577454231)) (node (lf 68725718491165) (lf 1022431475763118118) (lf 68725718491165) (lf 68725718491165)) (node (lf 115457101795695841518534718) (lf 6789095455934860443670) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1351717) (lf 112156897542149) (lf 1351717) (lf 1351717)) (node (lf 140200551866543) (lf 9372062981116543303732) (lf 140200551866543) (lf 140200551866543)) (node (lf 66527500738601) (lf 5682236762817187397644) (lf 66527500738601) (lf 66527500738601)) (node (lf 3391789) (lf 891797394789285914) (lf 3391789) (lf 3391789)))) (node (node (node (lf 335879) (lf 3260777) (lf 936852088934760504) (lf 335879)) (node (lf 130304812916909) (lf 1080959575597105180) (lf 130304812916909) (lf 130304812916909)) (node (lf 130306155323589) (lf 1080981565830103126) (lf 130306155323589) (lf 130306155323589)) (node (lf 13577312604388730732592) (lf 675618015605342222) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 927837190347636870) (lf 131950321729564) (lf 1153043564356943952) (lf 927837190347636870)) (node (lf 1466419) (lf 1117024657037197340) (lf 1466419) (lf 1466419)) (node (lf 16443285653) (lf 1022421578950361108) (lf 16443285653) (lf 16443285653)) (node (lf 2023639) (lf 1153049057485979662) (lf 2023639) (lf 2023639))) (node (node (lf 14563877013) (lf 1116991672560844852) (lf 14563877013) (lf 14563877013)) (node (lf 94300641436780481642561560) (lf 7896134300734210031662) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 17114587343) (lf 140749300326448) (lf 17114587343) (lf 17114587343)) (node (lf 141304224751857) (lf 8191147084731138834454) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 10846892702916925472774) (lf 113258623959118) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 55530505183301) (lf 9371864826031473524794) (lf 55530505183301) (lf 55530505183301)) (node (lf 893027) (lf 7010438364923710062604) (lf 893027) (lf 893027)) (node (lf 3522869) (lf 828752497564123172) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1253521) (lf 3408249) (lf 972881985733853246) (lf 1253521)) (node (lf 34637770711055) (lf 918836583665713180) (lf 34637770711055) (lf 34637770711055)) (node (lf 52232104501263) (lf 1144052852273938532) (lf 52232104501263) (lf 52232104501263)) (node (lf 9445818464107209818288) (lf 846766899428884494) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 14026940557) (lf 810742494416699397) (lf 14026940557) (lf 14026940557)) (node (lf 11363716797751741530148) (lf 9371756731943835041836) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 135804250415303) (lf 1022431474689376278) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905641238713) (lf 8560027921910960783380) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 51129237020685) (lf 1144016568860000314) (lf 51129237020685) (lf 51129237020685)) (node (lf 105016045559963) (lf 9371981913024715604014) (lf 105016045559963) (lf 105016045559963)) (node (lf 1859747) (lf 124808529936464) (lf 1859747) (lf 1859747)) (node (lf 3195149) (lf 8560145016600784257046) (lf 3195149) (lf 3195149))) (node (node (lf 3288670245) (lf 1135024762768031830) (lf 3288670245) (lf 3288670245)) (node (lf 7896134315035445444742) (lf 1135019264605519936) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1859787) (lf 7010555458514021908492) (lf 1859787) (lf 1859787)) (node (lf 3522881) (lf 6789194543922755797030) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 90119) (lf 3227973) (lf 1153018272770555942) (lf 90119)) (node (lf 7046897705) (lf 136347495727109) (lf 7046897705) (lf 7046897705)) (node (lf 1646665) (lf 1117005965339246656) (lf 1646665) (lf 1646665)) (node (lf 7584194661) (lf 828739303424589836) (lf 7584194661) (lf 7584194661))) (node (node (lf 1646761) (lf 3187075) (lf 140750643232836) (lf 1646761)) (node (lf 91277957943849737030778894) (lf 1080966172666970140) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 114912858300615) (lf 9372081032898448162936) (lf 114912858300615) (lf 114912858300615)) (node (lf 958515) (lf 7674593210272011567118) (lf 958515) (lf 958515))) (node (node (lf 1812111379) (lf 94566925991980) (lf 1812111379) (lf 1812111379)) (node (lf 101716973740181) (lf 918828887084367916) (lf 101716973740181) (lf 101716973740181)) (node (lf 1108007568621101254) (lf 1022407285701640218) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 9445854497302812360920) (lf 7674638249566820237332) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 188431) (lf 113258623778880) (lf 188431) (lf 188431)) (node (lf 855787295844221098) (lf 9372080992216517935150) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 107598678058756990325784612) (lf 936853182742134846) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3162383) (lf 891795195766030358) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1335431) (lf 3260753) (lf 1153022671488221232) (lf 1335431)) (node (lf 11745468587) (lf 1135043454465704056) (lf 11745468587) (lf 11745468587)) (node (lf 14564270277) (lf 1135033558256894016) (lf 14564270277) (lf 14564270277)) (node (lf 1957999) (lf 7674737324360576057356) (lf 1957999) (lf 1957999))) (node (node (lf 11476885643) (lf 9060515845) (lf 140750239793214) (lf 11476885643)) (node (lf 8781505959783715618958) (lf 1035940071326973980) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1712209) (lf 1044959917515800588) (lf 1712209) (lf 1712209)) (node (lf 8121131109) (lf 972880883135217678) (lf 8121131109) (lf 8121131109))) (node (node (lf 12147925139) (lf 1144008872412823596) (lf 12147925139) (lf 12147925139)) (node (lf 12416606359) (lf 9371909854331165917228) (lf 12416606359) (lf 12416606359)) (node (lf 1777865) (lf 1022425978070679588) (lf 1777865) (lf 1777865)) (node (lf 140754468897004) (lf 855765299235373076) (lf 140754468897004) (lf 140754468897004))) (node (node (lf 532497) (lf 136348502523968) (lf 532497) (lf 532497)) (node (lf 4362592315) (lf 9298122882434240004148) (lf 4362592315) (lf 4362592315)) (node (lf 9076870068535266394310) (lf 140752723771472) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3277089) (lf 792718202986954778) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1351813) (lf 3391845) (lf 882802290162434096) (lf 1351813)) (node (lf 11068532857727317475340) (lf 1116987273641295900) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1679437) (lf 9298276018015710412876) (lf 1679437) (lf 1679437)) (node (lf 16040911055) (lf 1153002877996924942) (lf 16040911055) (lf 16040911055))) (node (node (lf 1171471) (lf 113258757996572) (lf 8560226107782356140102) (lf 1171471)) (node (lf 97318524526761) (lf 1135024762163740700) (lf 97318524526761) (lf 97318524526761)) (node (lf 14027432137) (lf 124804099964942) (lf 14027432137) (lf 14027432137)) (node (lf 8523800663) (lf 8560181040999756775438) (lf 8523800663) (lf 8523800663))) (node (node (lf 5972893719) (lf 1144009971790233646) (lf 5972893719) (lf 5972893719)) (node (lf 1107986675349635222) (lf 9371783754641110941742) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 6376054863) (lf 1022418282294476848) (lf 6376054863) (lf 6376054863)) (node (lf 141304358887615) (lf 7674539171474529533974) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 88255274378863047984037892) (lf 1080976069815566412) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362592305) (lf 102261292793914) (lf 4362592305) (lf 4362592305)) (node (lf 132506789404841) (lf 639588119074684940) (lf 132506789404841) (lf 132506789404841)) (node (lf 3359023) (lf 1044919782925369370) (lf 3359023) (lf 3359023)))) (node (node (node (lf 598041) (lf 3375473) (lf 8191210153817619808312) (lf 598041)) (node (lf 8707709976289488486564) (lf 98960341893148) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 936861435992506508) (lf 9371981935014948159574) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 141303419347177) (lf 6789095451536813932558) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 5435957263) (lf 136347495137287) (lf 5435957263) (lf 5435957263)) (node (lf 12550840499) (lf 1144052852273938460) (lf 12550840499) (lf 12550840499)) (node (lf 16376168596) (lf 1022435872601735188) (lf 16376168596) (lf 16376168596)) (node (lf 13872496543863466033208) (lf 7969669061156398088212) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10404224881745549475850) (lf 1144013270459334708) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 16711622809) (lf 8855401021365870575662) (lf 16711622809) (lf 16711622809)) (node (lf 17248755921) (lf 1022424879901212728) (lf 17248755921) (lf 17248755921)) (node (lf 3162371) (lf 855787293360242710) (lf 3162371) (lf 3162371))) (node (node (lf 11745435815) (lf 1135020364117164037) (lf 11745435815) (lf 11745435815)) (node (lf 918844288368394372) (lf 1080966172667314234) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 909355) (lf 1153003977374351372) (lf 909355) (lf 909355)) (node (lf 3326265) (lf 140750106165284) (lf 3326265) (lf 3326265))))) (node (node (node (node (lf 286731) (lf 3162439) (lf 1153022670817132582) (lf 286731)) (node (lf 15637749927) (lf 138547391594596) (lf 15637749927) (lf 15637749927)) (node (lf 7047028807) (lf 1035945568885194816) (lf 7047028807) (lf 7047028807)) (node (lf 8389501029) (lf 936852085981970444) (lf 8389501029) (lf 8389501029))) (node (node (lf 1812045835) (lf 3416479) (lf 114361826508880) (lf 1812045835)) (node (lf 105015240155303) (lf 112155286831132) (lf 105015240155303) (lf 105015240155303)) (node (lf 114912858267791) (lf 1022401787203895308) (lf 114912858267791) (lf 114912858267791)) (node (lf 811059) (lf 846773496498749454) (lf 811059) (lf 811059))) (node (node (lf 10403094675) (lf 927836086473162757) (lf 10403094675) (lf 10403094675)) (node (lf 103916265447589) (lf 1035922479140831276) (lf 103916265447589) (lf 103916265447589)) (node (lf 1108007568553853078) (lf 124807187480602) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9445854497302006923448) (lf 7010591491709087449108) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 778255) (lf 117656804573248) (lf 778255) (lf 778255)) (node (lf 103916399665325) (lf 918833285130879028) (lf 103916399665325) (lf 103916399665325)) (node (lf 61029808136231) (lf 1022431477776384068) (lf 61029808136231) (lf 61029808136231)) (node (lf 3277077) (lf 8191291199919214952470) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597579) (lf 3211609) (lf 936852088397889584) (lf 1597579)) (node (lf 11745452195) (lf 1144052852743716988) (lf 11745452195) (lf 11745452195)) (node (lf 15638143177) (lf 1144046255204073536) (lf 15638143177) (lf 15638143177)) (node (lf 7584210991) (lf 8560226075896518934540) (lf 7584210991) (lf 7584210991))) (node (node (lf 42334217805837) (lf 94567060045852) (lf 8191246189211708604484) (lf 42334217805837)) (node (lf 35737416622125) (lf 1144026463994478620) (lf 35737416622125) (lf 35737416622125)) (node (lf 62127843434513) (lf 1022401787338113038) (lf 62127843434513) (lf 62127843434513)) (node (lf 7852564533) (lf 140750105985038) (lf 7852564533) (lf 7852564533))) (node (node (lf 5838675991) (lf 95666437619758) (lf 5838675991) (lf 5838675991)) (node (lf 12416508055) (lf 9298194935630231552044) (lf 12416508055) (lf 12416508055)) (node (lf 16711884953) (lf 124805576359972) (lf 16711884953) (lf 16711884953)) (node (lf 139104597409980) (lf 7674728321559367811092) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 2617548835) (lf 139646432968709) (lf 2617548835) (lf 2617548835)) (node (lf 8523358271) (lf 1144013269855141940) (lf 8523358271) (lf 8523358271)) (node (lf 1908841) (lf 140752723837016) (lf 1908841) (lf 1908841)) (node (lf 3227941) (lf 103364428529690) (lf 3227941) (lf 3227941)))) (node (node (node (lf 188423) (lf 3539301) (lf 8560226095687728234544) (lf 188423)) (node (lf 97318390292621) (lf 837765192095219740) (lf 97318390292621) (lf 97318390292621)) (node (lf 51132727140421) (lf 1144027563506303054) (lf 51132727140421) (lf 51132727140421)) (node (lf 16040714415) (lf 6789077437138304417806) (lf 16040714415) (lf 16040714415))) (node (node (lf 81605370723237347941498886) (lf 6711115781) (lf 999907975236386886) (lf 81605370723237347941498886)) (node (lf 132503030833321) (lf 136347495727132) (lf 132503030833321) (lf 132503030833321)) (node (lf 132505178579089) (lf 1022399588717477908) (lf 132505178579089) (lf 132505178579089)) (node (lf 16712130775) (lf 1153035863346249742) (lf 16712130775) (lf 16712130775))) (node (node (lf 466969) (lf 927840488210939956) (lf 466969) (lf 466969)) (node (lf 35737953542185) (lf 95664223027246) (lf 35737953542185) (lf 35737953542185)) (node (lf 1827023) (lf 1022424879364341808) (lf 1827023) (lf 1827023)) (node (lf 1153061708850118846) (lf 1153006177068728342) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 99517413531813) (lf 1135019265209892940) (lf 99517413531813) (lf 99517413531813)) (node (lf 4765294659) (lf 1135009369000771642) (lf 4765294659) (lf 4765294659)) (node (lf 1117024664621465800) (lf 7010429357724455305228) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3244337) (lf 7674593222366639472676) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1253511) (lf 3482023) (lf 1153029269094957112) (lf 1253511)) (node (lf 8707709976289488437388) (lf 98962757812252) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1062963875027648652) (lf 1080990361923141732) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 141303419314385) (lf 7305604285601620901902) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 401425) (lf 138546786828295) (lf 401425) (lf 401425)) (node (lf 1466531) (lf 9297942734051098345516) (lf 1466531) (lf 1466531)) (node (lf 52232775721031) (lf 1022401787874983958) (lf 52232775721031) (lf 52232775721031)) (node (lf 141303956299961) (lf 846761402273316884) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1946378261) (lf 963872583764852794) (lf 1946378261) (lf 1946378261)) (node (lf 1531963) (lf 1035923578652753966) (lf 1531963) (lf 1531963)) (node (lf 140752388292816) (lf 1022435875017654328) (lf 140752388292816) (lf 140752388292816)) (node (lf 3178761) (lf 999902481436360726) (lf 3178761) (lf 3178761))) (node (node (lf 15503581351) (lf 117654455762949) (lf 15503581351) (lf 15503581351)) (node (lf 98530627489893313900199942) (lf 9298276008120105762874) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1958125) (lf 1153006176397639692) (lf 1958125) (lf 1958125)) (node (lf 3473723) (lf 8560145024297365651492) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 548899) (lf 3457357) (lf 855775194840023078) (lf 548899)) (node (lf 12416589993) (lf 1117019160351539302) (lf 12416589993) (lf 12416589993)) (node (lf 5973352521) (lf 1144031961552699456) (lf 5973352521) (lf 5973352521)) (node (lf 8389500973) (lf 1044938477039058956) (lf 8389500973) (lf 8389500973))) (node (node (lf 5033385995) (lf 3359103) (lf 17181409372) (lf 5033385995)) (node (lf 131404458762415) (lf 126450682822684) (lf 131404458762415) (lf 131404458762415)) (node (lf 122609439694991) (lf 1022418279878557708) (lf 122609439694991) (lf 122609439694991)) (node (lf 2007267) (lf 8191147080333092323342) (lf 2007267) (lf 2007267))) (node (node (lf 12013756563) (lf 94566926286892) (lf 12013756563) (lf 12013756563)) (node (lf 103915996881045) (lf 1144008871808335916) (lf 103915996881045) (lf 103915996881045)) (node (lf 1549287205854838808) (lf 1022435873004388378) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 1007675) (lf 855787293226024980) (lf 1007675) (lf 1007675))) (node (node (lf 4228046863) (lf 126450682822661) (lf 4228046863) (lf 4228046863)) (node (lf 103916332548268) (lf 1035926877187342388) (lf 103916332548268) (lf 103916332548268)) (node (lf 108203214782563297027211302) (lf 1022435875957178438) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3227927) (lf 1044917583902113814) (lf 3227927) (lf 3227927)))) (node (node (node (lf 7158066364012550996100) (lf 3342681) (lf 1044938479454978096) (lf 7158066364012550996100)) (node (lf 12550758539) (lf 837764092583575580) (lf 12550758539) (lf 12550758539)) (node (lf 13758980291) (lf 9371873843126332932172) (lf 13758980291) (lf 13758980291)) (node (lf 8523735119) (lf 140746884349964) (lf 8523735119) (lf 8523735119))) (node (node (lf 81000834017453136398098436) (lf 98964972404764) (lf 1153035866970128452) (lf 81000834017453136398098436)) (node (lf 62125695672337) (lf 1080977167783411740) (lf 62125695672337) (lf 62125695672337)) (node (lf 101553901283135817486237712) (lf 1022418280012775438) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2072821) (lf 8191210130727875624974) (lf 2072821) (lf 2072821))) (node (node (lf 118207768879251) (lf 963865986695086126) (lf 118207768879251) (lf 118207768879251)) (node (lf 12013854871) (lf 9372062976718496792620) (lf 12013854871) (lf 12013854871)) (node (lf 14899822746) (lf 1022418281623388198) (lf 14899822746) (lf 14899822746)) (node (lf 14093884496544902529086) (lf 140747421220884) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 11208532131) (lf 927853682350473292) (lf 11208532131) (lf 11208532131)) (node (lf 8523341871) (lf 9150666023434607001652) (lf 8523341871) (lf 8523341871)) (node (lf 66527500754985) (lf 1044959923018727518) (lf 66527500754985) (lf 66527500754985)) (node (lf 3227943) (lf 8191210137324945391642) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1237127) (lf 3457383) (lf 1153043562209460272) (lf 1237127)) (node (lf 97318390243469) (lf 963865983540641820) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827885064449117683724) (lf 9372062995410194464846) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 13577312605488510992432) (lf 7305586271203111387150) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 927820697673220230) (lf 126450682527749) (lf 8560262142076933308496) (lf 927820697673220230)) (node (lf 1080961229026328720) (lf 1117019159478976540) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 16443449541) (lf 1022413882368851988) (lf 16443449541) (lf 16443449541)) (node (lf 2089207) (lf 1044913185855602702) (lf 2089207) (lf 2089207))) (node (node (lf 12416393367) (lf 1035926879268028468) (lf 12416393367) (lf 12416393367)) (node (lf 11511056563710483300376) (lf 1144009971319963694) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 17114587343) (lf 124806381666352) (lf 17114587343) (lf 17114587343)) (node (lf 17249067261) (lf 846773497035620374) (lf 17249067261) (lf 17249067261))) (node (node (lf 810742502000967812) (lf 963883578881130574) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 13624729795) (lf 8855355991966666555450) (lf 13624729795) (lf 13624729795)) (node (lf 9150666052579047833768) (lf 5682272791614206427148) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3391797) (lf 8560081973902582349860) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1253509) (lf 3539315) (lf 882809993186279486) (lf 1253509)) (node (lf 34637904994343) (lf 1135006070465789980) (lf 34637904994343) (lf 34637904994343)) (node (lf 44535523106831) (lf 1144046255204073572) (lf 44535523106831) (lf 44535523106831)) (node (lf 9445818464107210014928) (lf 8559982882616152113166) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 11879456911) (lf 139646432673799) (lf 11879456911) (lf 11879456911)) (node (lf 1482805) (lf 8486313016404165951532) (lf 1482805) (lf 1482805)) (node (lf 52232641372183) (lf 124807187447830) (lf 52232641372183) (lf 52232641372183)) (node (lf 141303956283609) (lf 1153006176934510612) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1946329101) (lf 1116994971095728186) (lf 1946329101) (lf 1946329101)) (node (lf 94905178124557991190806554) (lf 8855473078959908634670) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 811075) (lf 124807321976894) (lf 811075) (lf 811075)) (node (lf 3293449) (lf 7969849206241004863510) (lf 3293449) (lf 3293449))) (node (node (lf 3288670247) (lf 1080981567239487574) (lf 3288670247) (lf 3288670247)) (node (lf 127007486189767) (lf 1035940071326974016) (lf 127007486189767) (lf 127007486189767)) (node (lf 1958115) (lf 738667310877016076) (lf 1958115) (lf 1958115)) (node (lf 3408193) (lf 1153030367264423972) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1335429) (lf 3457359) (lf 7010591507102250238000) (lf 1335429)) (node (lf 3959791659) (lf 1135039055815114757) (lf 3959791659) (lf 3959791659)) (node (lf 14027399367) (lf 138546787418176) (lf 14027399367) (lf 14027399367)) (node (lf 16175177901) (lf 8191210129628363997196) (lf 16175177901) (lf 16175177901))) (node (node (lf 13624254603) (lf 3473791) (lf 1153035866567475262) (lf 13624254603)) (node (lf 7010555477762724118670) (lf 139646432968732) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8191291231262545068174) (lf 1022425976460066828) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1859763) (lf 7010591488410552565774) (lf 1859763) (lf 1859763))) (node (node (lf 83417800140907063963435012) (lf 1116987274514333740) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9002839869819446395028) (lf 9371864818334892130348) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1777879) (lf 1022408385884373028) (lf 1777879) (lf 1777879)) (node (lf 1711436586065690716) (lf 999902481302142996) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 237593) (lf 131950321729600) (lf 237593) (lf 237593)) (node (lf 1135011022429913260) (lf 1144013269854847028) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 135805324288167) (lf 140752723689542) (lf 135805324288167) (lf 135805324288167)) (node (lf 3490079) (lf 1153049058022850582) (lf 3490079) (lf 3490079)))) (node (node (node (lf 303109) (lf 3342685) (lf 8191210149419573297200) (lf 303109)) (node (lf 59926403915789) (lf 963864884028997660) (lf 59926403915789) (lf 59926403915789)) (node (lf 1695947) (lf 8855473095452583051340) (lf 1695947) (lf 1695947)) (node (lf 17114734831) (lf 5682263785514463297550) (lf 17114734831) (lf 17114734831))) (node (node (lf 918813498284261508) (lf 9060220956) (lf 1153043563551637572) (lf 918813498284261508)) (node (lf 91882494582086001678942224) (lf 117654455762972) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14027448525) (lf 1022425976594284558) (lf 14027448525) (lf 14027448525)) (node (lf 8523817079) (lf 7674728318260832927758) (lf 8523817079) (lf 8523817079))) (node (node (lf 1253401) (lf 1080959577006932014) (lf 1253401) (lf 1253401)) (node (lf 16577257623) (lf 9371756733043346669614) (lf 16577257623) (lf 16577257623)) (node (lf 191321264979996) (lf 1022435873809694758) (lf 191321264979996) (lf 191321264979996)) (node (lf 141304358953199) (lf 846761402407534614) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 55528357404707) (lf 112159112331340) (lf 55528357404707) (lf 55528357404707)) (node (lf 17114325167) (lf 9372080995515052818484) (lf 17114325167) (lf 17114325167)) (node (lf 66528037642313) (lf 6493893502061884063756) (lf 66528037642313) (lf 66528037642313)) (node (lf 3440941) (lf 936833391063072794) (lf 3440941) (lf 3440941)))) (node (node (node (lf 204817) (lf 3359083) (lf 103366441795640) (lf 204817)) (node (lf 130304007577741) (lf 1116988373152940060) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724033677) (lf 1117010363385938006) (lf 114912724033677) (lf 114912724033677)) (node (lf 141303419363561) (lf 8191029986742780477454) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1187857) (lf 131948911755271) (lf 1153049061915164752) (lf 1187857)) (node (lf 3959857203) (lf 1135039055815114780) (lf 3959857203) (lf 3959857203)) (node (lf 16376332484) (lf 1022424877485293588) (lf 16376332484) (lf 16376332484)) (node (lf 2039929) (lf 5682272796012252938260) (lf 2039929) (lf 2039929))) (node (node (lf 14564139161) (lf 1116991671687872519) (lf 14564139161) (lf 14564139161)) (node (lf 12416622761) (lf 8486430111093989425198) (lf 12416622761) (lf 12416622761)) (node (lf 140202699579599) (lf 140752723509296) (lf 140202699579599) (lf 140202699579599)) (node (lf 17249050873) (lf 1153018271696814102) (lf 17249050873) (lf 17249050873))) (node (node (lf 88859811084653856798556166) (lf 1035941172919189582) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 11953832472922519257092) (lf 8855364999165921312826) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1007725) (lf 7231799293808627335180) (lf 1007725) (lf 1007725)) (node (lf 3178809) (lf 1153022670682914852) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1384593) (lf 3424633) (lf 104466221858878) (lf 1384593)) (node (lf 91276186993368266130636814) (lf 927843783054671900) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 100949364644900102929465414) (lf 9372026979807314968678) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9445818464106941382832) (lf 7010501416418004992014) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 14027202705) (lf 810742494416699399) (lf 14027202705) (lf 14027202705)) (node (lf 11363716797751741530132) (lf 7600896322462261133356) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 119311441649815) (lf 1022435872735952918) (lf 119311441649815) (lf 119311441649815)) (node (lf 141303956185305) (lf 1153011674492731412) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 221207) (lf 112155286831109) (lf 221207) (lf 221207)) (node (lf 103916399648923) (lf 9298239972726016966702) (lf 103916399648923) (lf 103916399648923)) (node (lf 57731139018789) (lf 124809066807384) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244301) (lf 1153025968278323222) (lf 3244301) (lf 3244301))) (node (node (lf 3825541157) (lf 126452763508836) (lf 3825541157) (lf 3825541157)) (node (lf 8486430125394151096454) (lf 1144026463994478656) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1859755) (lf 7674638245168773726220) (lf 1859755) (lf 1859755)) (node (lf 3547567) (lf 846773498109362214) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 155655) (lf 3260741) (lf 846777896155938854) (lf 155655)) (node (lf 11342766245) (lf 136348368306276) (lf 11342766245) (lf 11342766245)) (node (lf 4899528773) (lf 1135020364117164096) (lf 4899528773) (lf 4899528773)) (node (lf 8389533805) (lf 1153022669072302092) (lf 8389533805) (lf 8389533805))) (node (node (lf 7379454317793767374980) (lf 3219847) (lf 108864268369990) (lf 7379454317793767374980)) (node (lf 97318524510375) (lf 1116994970222805020) (lf 97318524510375) (lf 97318524510375)) (node (lf 114912858300559) (lf 1022395190134030348) (lf 114912858300559) (lf 114912858300559)) (node (lf 974947) (lf 747675609643401230) (lf 974947) (lf 974947))) (node (node (lf 1812127763) (lf 918828887084204037) (lf 1812127763) (lf 1812127763)) (node (lf 103915996995749) (lf 927836086473326636) (lf 103915996995749) (lf 103915996995749)) (node (lf 999917878962077846) (lf 1022408385213284378) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 9445854497302812360888) (lf 792714904452071444) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 516119) (lf 113258757996608) (lf 516119) (lf 516119)) (node (lf 855787295844221082) (lf 7527109350565335220276) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 107598678076771388835266596) (lf 1022435875420307518) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3178773) (lf 1153030366324899862) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597575) (lf 3293521) (lf 855787295105073200) (lf 1597575)) (node (lf 11611234467) (lf 1144050653720461432) (lf 11611234467) (lf 11611234467)) (node (lf 15638012101) (lf 1144040757645852736) (lf 15638012101) (lf 15638012101)) (node (lf 7584211047) (lf 891789698207891468) (lf 7584211047) (lf 7584211047))) (node (node (lf 13624369291) (lf 126452897726469) (lf 1153043563148984382) (lf 13624369291)) (node (lf 8781505959233624260750) (lf 1080976068271767580) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62127843434573) (lf 140752723214348) (lf 62127843434573) (lf 62127843434573)) (node (lf 8121131061) (lf 103363623223310) (lf 8121131061) (lf 8121131061))) (node (node (lf 12147957909) (lf 810743599364210734) (lf 12147957909) (lf 12147957909)) (node (lf 12819308711) (lf 1080958476085919788) (lf 12819308711) (lf 12819308711)) (node (lf 2040025) (lf 936838889090973732) (lf 2040025) (lf 2040025)) (node (lf 1153060609204256956) (lf 8191210134026410508308) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 4362313745) (lf 138546787123205) (lf 4362313745) (lf 4362313745)) (node (lf 69823350956091) (lf 1035926877187637300) (lf 69823350956091) (lf 69823350956091)) (node (lf 9076870068535266394278) (lf 124809066020952) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3326241) (lf 1153018271965249562) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1613957) (lf 3424613) (lf 1153029268558086192) (lf 1613957)) (node (lf 11068532859376786243596) (lf 1135001672419213340) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 44535388921869) (lf 8855401038958056620110) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040911023) (lf 5682272792713718054926) (lf 16040911023) (lf 16040911023))) (node (node (lf 5301739535) (lf 117653515763717) (lf 1153035867104346182) (lf 5301739535)) (node (lf 97318524526737) (lf 1144031961552699420) (lf 97318524526737) (lf 97318524526737)) (node (lf 132505178579145) (lf 1022439170734014478) (lf 132505178579145) (lf 132505178579145)) (node (lf 7986798679) (lf 1153030365788028942) (lf 7986798679) (lf 7986798679))) (node (node (lf 204821) (lf 1144009971924451374) (lf 204821) (lf 204821)) (node (lf 1107989974287171734) (lf 918829986595995694) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 8523604055) (lf 124807187660848) (lf 8523604055) (lf 8523604055)) (node (lf 141304358756543) (lf 693636812161368086) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 88255274414891845003001860) (lf 1117004866700378188) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4362543153) (lf 1035930175722225722) (lf 4362543153) (lf 4362543153)) (node (lf 136904835915977) (lf 1152999579327774732) (lf 136904835915977) (lf 136904835915977)) (node (lf 3408175) (lf 140747823874074) (lf 3408175) (lf 3408175)))) (node (node (node (lf 598057) (lf 3408241) (lf 8560145035292481929272) (lf 598057)) (node (lf 8707655931444491223180) (lf 918833285130780700) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707800064226900869260) (lf 9372026971011221946454) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 141303419347153) (lf 846761401870663694) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 139277) (lf 136348502523932) (lf 139277) (lf 139277)) (node (lf 12148170915) (lf 6641611587432091074604) (lf 12148170915) (lf 12148170915)) (node (lf 1761367) (lf 124804502618132) (lf 1761367) (lf 1761367)) (node (lf 13872496542763149099064) (lf 675621314140225556) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 12550627475) (lf 102263507386426) (lf 12550627475) (lf 12550627475)) (node (lf 136901614280873) (lf 9150548926545760272430) (lf 136901614280873) (lf 136901614280873)) (node (lf 14899937488) (lf 1022425979412856888) (lf 14899937488) (lf 14899937488)) (node (lf 3416479) (lf 936852086653059094) (lf 3416479) (lf 3416479))) (node (node (lf 15503532199) (lf 1135020364721520718) (lf 15503532199) (lf 15503532199)) (node (lf 1630279) (lf 1144016568390025274) (lf 1630279) (lf 1630279)) (node (lf 811051) (lf 6493947545257412608012) (lf 811051) (lf 811051)) (node (lf 3359035) (lf 7674701308757696561188) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 548875) (lf 3227975) (lf 855787294433984550) (lf 548875)) (node (lf 11879653541) (lf 139646903238756) (lf 11879653541) (lf 11879653541)) (node (lf 5436416069) (lf 1080981565829988416) (lf 5436416069) (lf 5436416069)) (node (lf 7315693645) (lf 972880883000999948) (lf 7315693645) (lf 7315693645))) (node (node (lf 2885787659) (lf 3441021) (lf 140751448539216) (lf 2885787659)) (node (lf 97318524477583) (lf 113254932676636) (lf 97318524477583) (lf 97318524477583)) (node (lf 122609573945487) (lf 1022407284762116108) (lf 122609573945487) (lf 122609573945487)) (node (lf 679987) (lf 7010555459613533536270) (lf 679987) (lf 679987))) (node (node (lf 12013707411) (lf 927836090164428844) (lf 12013707411) (lf 12013707411)) (node (lf 103916265447573) (lf 1080958476085624876) (lf 103916265447573) (lf 103916265447573)) (node (lf 1777753) (lf 1022424877887946778) (lf 1777753) (lf 1777753)) (node (lf 9445854496202495295672) (lf 7969822183543728963604) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 778303) (lf 6711410693) (lf 778303) (lf 778303)) (node (lf 139100906021045) (lf 927840484519837748) (lf 139100906021045) (lf 139100906021045)) (node (lf 108203214782563847118798918) (lf 1044959921273897028) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3293461) (lf 1153035863883120662) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1335443) (lf 3227993) (lf 972880885416919088) (lf 1335443)) (node (lf 12550791339) (lf 1144052852877934716) (lf 12550791339) (lf 12550791339)) (node (lf 1663051) (lf 1135043453861691456) (lf 1663051) (lf 1663051)) (node (lf 8523735143) (lf 1153035863212032012) (lf 8523735143) (lf 8523735143))) (node (node (lf 80999653353768227677749252) (lf 95666437472284) (lf 7969930296323065118788) (lf 80999653353768227677749252)) (node (lf 62125695688749) (lf 963883575726948380) (lf 62125695688749) (lf 62125695688749)) (node (lf 62127843418185) (lf 1022407284896333838) (lf 62127843418185) (lf 62127843418185)) (node (lf 16980582645) (lf 7674701296663068655630) (lf 16980582645) (lf 16980582645))) (node (node (lf 5838659603) (lf 918829990421299246) (lf 5838659603) (lf 5838659603)) (node (lf 16577405095) (lf 9371981911925203976236) (lf 16577405095) (lf 16577405095)) (node (lf 14966939803) (lf 1044959919126413348) (lf 14966939803) (lf 14966939803)) (node (lf 2089087) (lf 891794096254402580) (lf 2089087) (lf 2089087))) (node (node (lf 3422855203) (lf 139646903238720) (lf 3422855203) (lf 3422855203)) (node (lf 4228341807) (lf 8855473082258443518004) (lf 4228341807) (lf 4228341807)) (node (lf 62129454243941) (lf 124809468690524) (lf 62129454243941) (lf 62129454243941)) (node (lf 3260709) (lf 140750106083354) (lf 3260709) (lf 3260709)))) (node (node (node (lf 319495) (lf 3359079) (lf 1153035865627951152) (lf 319495)) (node (lf 95119232770189) (lf 95661806960668) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388872717) (lf 9371981930616901648462) (lf 44535388872717) (lf 44535388872717)) (node (lf 1974385) (lf 846759202847375374) (lf 1974385) (lf 1974385))) (node (node (lf 96216999387275) (lf 8926298140) (lf 1153043563685855302) (lf 96216999387275)) (node (lf 132503030833297) (lf 138546787418140) (lf 132503030833297) (lf 132503030833297)) (node (lf 16174948553) (lf 1022401787740766228) (lf 16174948553) (lf 16174948553)) (node (lf 2040055) (lf 972855591012335630) (lf 2040055) (lf 2040055))) (node (node (lf 729113) (lf 963869285229969460) (lf 729113) (lf 729113)) (node (lf 66524816023605) (lf 1080959575597252654) (lf 66524816023605) (lf 66524816023605)) (node (lf 2089183) (lf 1022425978875985968) (lf 2089183) (lf 2089183)) (node (lf 1153061708849987774) (lf 846766899965755414) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 6641602578041397330052) (lf 1135019265344110668) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5033730115) (lf 1144016568389730362) (lf 5033730115) (lf 5033730115)) (node (lf 1117024664621465768) (lf 666609716838957068) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3260721) (lf 6789194542823244169252) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1384583) (lf 3506545) (lf 1044936275599786040) (lf 1384583)) (node (lf 1433647) (lf 1035926877187244060) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 1117019159478976612) (lf 1695823) (lf 1695823)) (node (lf 141303419314353) (lf 7674539167076483022862) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 663569) (lf 138547525812252) (lf 663569) (lf 663569)) (node (lf 1466515) (lf 9371729710346070769708) (lf 1466515) (lf 1466515)) (node (lf 52232775720983) (lf 1022407285433204758) (lf 52232775720983) (lf 52232775720983)) (node (lf 136905775456473) (lf 7010456383720266088468) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1946378253) (lf 102263507681338) (lf 1946378253) (lf 1946378253)) (node (lf 11585104751532957909034) (lf 1080959575597547566) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 17181638864) (lf 124806918537272) (lf 17181638864) (lf 17181638864)) (node (lf 3211529) (lf 140750106050582) (lf 3211529) (lf 3211529))) (node (node (lf 8486285992611741450374) (lf 117656670470230) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 98531217785703672605851654) (lf 927853678659469376) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941731) (lf 846766899294666764) (lf 1941731) (lf 1941731)) (node (lf 3522875) (lf 7674728330355460833316) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490125) (lf 7674728331454972461094) (lf 77978150488493595035746308)) (node (lf 15637815465) (lf 1135033558861054054) (lf 15637815465) (lf 15637815465)) (node (lf 7047094345) (lf 126450683117632) (lf 7047094345) (lf 7047094345)) (node (lf 7315497005) (lf 140750105968652) (lf 7315497005) (lf 7315497005))) (node (node (lf 9597722763) (lf 3383707) (lf 140752388063326) (lf 9597722763)) (node (lf 131403519221903) (lf 131948912050204) (lf 131403519221903) (lf 131403519221903)) (node (lf 122609439662223) (lf 124807187365900) (lf 122609439662223) (lf 122609439662223)) (node (lf 2007219) (lf 8560081961807954444302) (lf 2007219) (lf 2007219))) (node (node (lf 801725406134829203) (lf 1035922481221517356) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 134702322458773) (lf 8855355984270085161004) (lf 134702322458773) (lf 134702322458773)) (node (lf 12691900403601495359512) (lf 124804905271322) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2072701) (lf 936852086518841364) (lf 2072701) (lf 2072701))) (node (node (lf 6375530511) (lf 126452763508800) (lf 6375530511) (lf 6375530511)) (node (lf 1135011022429913260) (lf 1080962874132135988) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 131407277777095) (lf 124807858061382) (lf 131407277777095) (lf 131407277777095)) (node (lf 3277079) (lf 140747555438614) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1089541) (lf 3195229) (lf 140750106263600) (lf 1089541)) (node (lf 6862972516324592599178) (lf 94562295316508) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1679563) (lf 1035940071327170636) (lf 1679563) (lf 1679563)) (node (lf 8523735087) (lf 1153043559793541132) (lf 8523735087) (lf 8523735087))) (node (node (lf 95117487743115) (lf 98965106622492) (lf 8560262135479863541828) (lf 95117487743115)) (node (lf 62126769446953) (lf 1117005965339246620) (lf 62126769446953) (lf 62126769446953)) (node (lf 12396716465226540220432) (lf 124807187382286) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16980549813) (lf 8560145012202737745934) (lf 16980549813) (lf 16980549813))) (node (node (lf 14429659287) (lf 95666437914670) (lf 14429659287) (lf 14429659287)) (node (lf 12819161239) (lf 9372080991117006307372) (lf 12819161239) (lf 12819161239)) (node (lf 1654938) (lf 1022425978204897318) (lf 1654938) (lf 1654938)) (node (lf 14093884496544902398014) (lf 1153043560330412052) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 11476983971) (lf 927853682484691020) (lf 11476983971) (lf 11476983971)) (node (lf 12819325103) (lf 9298239976024551850036) (lf 12819325103) (lf 12819325103)) (node (lf 66528037642341) (lf 140753059471464) (lf 66528037642341) (lf 66528037642341)) (node (lf 3309863) (lf 1153025968546758682) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1368199) (lf 3506535) (lf 1153049059767681072) (lf 1368199)) (node (lf 130304007577765) (lf 95664222879772) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724082829) (lf 9372081009808703979598) (lf 114912724082829) (lf 114912724082829)) (node (lf 13577312605488510795824) (lf 7674521152677973508110) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 7600842263877932630150) (lf 126450682527751) (lf 999913472794525776) (lf 7600842263877932630150)) (node (lf 1080961229026295952) (lf 1135033558256893980) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14564237461) (lf 1022418280415428628) (lf 14564237461) (lf 14564237461)) (node (lf 16577781975) (lf 140747018567694) (lf 16577781975) (lf 16577781975))) (node (node (lf 14563877015) (lf 1080962874132037637) (lf 14563877015) (lf 14563877015)) (node (lf 11511308765289616048152) (lf 9298077843139431333934) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 14967038159) (lf 1022439173015715888) (lf 14967038159) (lf 14967038159)) (node (lf 17249067257) (lf 7010555464011580047382) (lf 17249067257) (lf 17249067257))) (node (node (lf 810742502202318980) (lf 963883579015348302) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1017924579749298371) (lf 9150503897146556252218) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 1117024664621220008) (lf 6051207673089068548108) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3424565) (lf 1153018272636338212) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1384581) (lf 3252619) (lf 891817192441036862) (lf 1384581)) (node (lf 26941189316623) (lf 1144013269854748700) (lf 26941189316623) (lf 26941189316623)) (node (lf 52232238784527) (lf 1135043453861691492) (lf 52232238784527) (lf 52232238784527)) (node (lf 9445818464107210014896) (lf 1153006176531857422) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 14026940559) (lf 139647037456412) (lf 14026940559) (lf 14026940559)) (node (lf 31339638464533) (lf 8855247897879028072492) (lf 31339638464533) (lf 31339638464533)) (node (lf 122610110881991) (lf 1022424877619511318) (lf 122610110881991) (lf 122610110881991)) (node (lf 141303956283577) (lf 6789140490831622602772) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 6241361941) (lf 1135009369000722437) (lf 6241361941) (lf 6241361941)) (node (lf 105016045559987) (lf 9150620984139798331438) (lf 105016045559987) (lf 105016045559987)) (node (lf 1892579) (lf 124807724630084) (lf 1892579) (lf 1892579)) (node (lf 3326217) (lf 855766398747000854) (lf 3326217) (lf 3326217))) (node (node (lf 3825541159) (lf 1117010364258517078) (lf 3825541159) (lf 3825541159)) (node (lf 127007486173379) (lf 1080976068271767616) (lf 127007486173379) (lf 127007486173379)) (node (lf 1958091) (lf 1153011673955860492) (lf 1958091) (lf 1958091)) (node (lf 3440961) (lf 8191291207615796346916) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1597573) (lf 3490127) (lf 7674674293757002055728) (lf 1597573)) (node (lf 3154468899) (lf 1135039056419192944) (lf 3154468899) (lf 3154468899)) (node (lf 14564270279) (lf 139646433263680) (lf 14564270279) (lf 14564270279)) (node (lf 16980484301) (lf 8560145011103226118156) (lf 16980484301) (lf 16980484301))) (node (node (lf 10403045515) (lf 3506559) (lf 972881979291402302) (lf 10403045515)) (node (lf 8781505959783715651750) (lf 927853678659469340) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8781587041621250719886) (lf 1022431474018287628) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 135256306630834) (lf 1153022669206519822) (lf 135256306630834) (lf 135256306630834))) (node (node (lf 10182728842672787832836) (lf 1135001672419213317) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9002857884217955877012) (lf 9371873825534146887724) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16711885015) (lf 1022413883442593828) (lf 16711885015) (lf 16711885015)) (node (lf 14020088513050675347548) (lf 1044938477575929876) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 237585) (lf 131948912050183) (lf 237585) (lf 237585)) (node (lf 138551150149804) (lf 9298077846437966217268) (lf 138551150149804) (lf 138551150149804)) (node (lf 128108608413863) (lf 1022435876628267088) (lf 128108608413863) (lf 128108608413863)) (node (lf 3178785) (lf 738675007458410522) (lf 3178785) (lf 3178785)))) (node (node (node (lf 565253) (lf 3318163) (lf 8560145030894435418160) (lf 565253)) (node (lf 11068262641749675245580) (lf 94564711235612) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 13893197963) (lf 9150621000632472748108) (lf 13893197963) (lf 13893197963)) (node (lf 16175194319) (lf 846758103335731214) (lf 16175194319) (lf 16175194319))) (node (node (lf 7527046280383705464964) (lf 112159112134684) (lf 1153049061109858372) (lf 7527046280383705464964)) (node (lf 91882494649641645491191824) (lf 1035945568885194780) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 132505178595533) (lf 936826794463068174) (lf 132505178595533) (lf 132505178595533)) (node (lf 8121147495) (lf 8191237152325639897102) (lf 8121147495) (lf 8121147495))) (node (node (lf 1677910037) (lf 1116988374025961518) (lf 1677910037) (lf 1677910037)) (node (lf 855785096216887446) (lf 837765192497971246) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1567320846287601692) (lf 124805710577702) (lf 1567320846287601692) (lf 1567320846287601692)) (node (lf 141304358953183) (lf 7010456384819777716246) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 55528894308389) (lf 1035940073541779532) (lf 55528894308389) (lf 55528894308389)) (node (lf 139650796044462) (lf 918836583665762362) (lf 139650796044462) (lf 139650796044462)) (node (lf 66528037642281) (lf 7010402336126691033100) (lf 66528037642281) (lf 66528037642281)) (node (lf 3457325) (lf 8191291202118238208026) (lf 3457325) (lf 3457325)))) (node (node (node (lf 335889) (lf 3391851) (lf 140750106329144) (lf 335889)) (node (lf 103915460010125) (lf 1135002771930857500) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306155323533) (lf 8855473100950141190230) (lf 130306155323533) (lf 130306155323533)) (node (lf 141303419363537) (lf 8559964868217642598414) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1140973581) (lf 131950455947292) (lf 140753058463836) (lf 1140973581)) (node (lf 3959840803) (lf 1144046255204073500) (lf 3959840803) (lf 3959840803)) (node (lf 14497120404) (lf 1022425976996937748) (lf 14497120404) (lf 14497120404)) (node (lf 66527500640313) (lf 6789077440436839301140) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 972878684850667668) (lf 1135006070465789957) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12416622745) (lf 8855364992568851546158) (lf 12416622745) (lf 12416622745)) (node (lf 14967054545) (lf 140749300523056) (lf 14967054545) (lf 14967054545)) (node (lf 17249050865) (lf 846777895082197014) (lf 17249050865) (lf 17249050865))) (node (node (lf 10847144904496058220550) (lf 1080977169192976462) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 11953940559313576148996) (lf 9298086856935755857978) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 893003) (lf 7305586270103599759372) (lf 893003) (lf 893003)) (node (lf 3227961) (lf 855787294299766820) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1646737) (lf 3449251) (lf 999903583498125374) (lf 1646737)) (node (lf 91277957943850287122169894) (lf 963872580610506780) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100949364581849158054887438) (lf 9298276032309361573990) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 9445818463007429755056) (lf 7674584203072756809742) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 936845489248256140) (lf 837764092583575557) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 11363716796102272647188) (lf 7896044227642150830124) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 135804653068487) (lf 124804636835862) (lf 135804653068487) (lf 135804653068487)) (node (lf 141303956185273) (lf 846767999343181844) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 221199) (lf 112159112134720) (lf 221199) (lf 221199)) (node (lf 103916399583387) (lf 9372026949020989390894) (lf 103916399583387) (lf 103916399583387)) (node (lf 107598678076773038304280644) (lf 15235252316) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3260685) (lf 7674728322658879438870) (lf 3260685) (lf 3260685))) (node (node (lf 7046766629) (lf 126452897726564) (lf 7046766629) (lf 7046766629)) (node (lf 8486466154191170060422) (lf 963883575726948416) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1663147) (lf 792710506405560332) (lf 1663147) (lf 1663147)) (node (lf 3457347) (lf 7674638259462424887334) (lf 3457347) (lf 3457347)))))))
set_option maxRecDepth 524288 in
private def p33553 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x211c43f87bca4ff258493ac6b324e949961569264a4fb17e433d527b8d9e1a7a93cc7c90fd949de1cc826a86430c8434f52758086011417192748f8b225c3e2527586c20c72939c1c11a4549c60f98d40a47f48fc034526f80d248fc05a526d8c8208bc1db82a6a4d701cc03b82d0a4d3010402286770bf2099a839c63b0b4d3f768398fdd0afa41b2933d1230fe5499610d827ea4c7149c38248538d9e1c1240dc85310fe206a930c2eb0681497e28f8504a4bb21b4424525b8a4e138a92cc62f0b1d1dc643b877100d1495e25c9223a44601a2915c0692456070a92ad1690689494e354860d0ae20c740dd85810e324946423887f111d20be43b882f0a35493e0aa8086a49b0a340f7524b90561e464428790a4930d940435243a486047c923c82d0f13221c3c452458862115291ad2350351490e208851aa48301a4057923f8ef61dba91ec7a303511f363ef87cc87d30fa48b8523b89a2021a91cc05500ae0d22439c87f10e61a423eac88d0fa948de43b882e8f0b22143c25235905e21dc3d1523390421dee443877aa4630e841a0522f80aa015c1a2522d88521c12915c7ab0edd48a628d877380d21dcc4185227861e0e62912c0690976488e3b888771045488616780868f5b21dc3d6521f941e2844043521d81ee021a876d0ed0791486e0ae8086a4330b2432082a2a42f0d241a0811102aa04ea90ac1fb038546c630a871ca32f192c8d8485d8da2190c3a64223843a088c0e145578aae14c22f5c5eb0ca6465c42e48198c56129c2f5881908f9207e420881ea42703f404347ef8ffa1fba42ac86d10a948462a78530a41f0ab4140520d8a9614c2905c8950fce1cd638987350d160dba904c54f2411426e0c5909aa41317c42985207a2462222902c65505520a7a901c7270d2e0e12900d1a10c01461e2b99186a3ff17c429b51fd8d8618bc39951fb81ea03528fcc1871bc547de2fd8536a3eb0fac2c751f38d2e0bc426e83e1006947c630c91ef8ebe45f2777c17102ee3bba8f6c5cf23d708541b551e98a020d228f3c4bf093d47962198462a3c7109c04351e185d60e228d2d1db071214dc17882f323491e6e442879aa3bf1dcc03451dd8716476e2ff853690bf1e8c3efc8770fbd206642f888d1031476641987e3907e1f8a8ebc6d50e9547562cf85d28ed71dac3dc51d38c521cca430c8610bd5474631e874aa39f187421e843ea39b1b4c3a551cb8e221b1439b4b998bfe14c2445ca7303422e623b3c767111547262538656a38f08bc30051c58c4243a239cc7130e71470e11a8169071147061fc90e4a37f18d439c51bd886e14c28ddc63f229d0b5635a84e085a70b5403e82d2a3730ee487151b787721d4221fc63f0c0110ee21f843b006946d68c691b38e261b0c31787348b2b15cc2ca51b187761d328d7c3bd0e9946b62bb857b03dd46ae3b5885d0bd546a62f58889112e21728d2c4432349469e0538167234b110401a4435887210d401a51a3a316226a8d0c5790af600d28cfc6c50a861cca40ac86d10291cae30f872aa33b19548cdc88b111a219a7ecc20503fe3f628ccd0eb10c9465e44b8864a32b188c8a751938c5246463898734a31f0acc32b518da2f222528c1c7130436460a8c5c87f10a5462610d82af04fd43d687a85eaa30f0fac2ca518581f20b5a8c1c3ab055a1cec8ba827ea3031564298517f8bee14c2399c7130e6545f635a8724a2f705741b55179912e22228bbc7130e7645d414147c990da1f22142c71304420ec4142873b22eb1f24436889ca2e7036c06c802900f604ea8b8c35922df01a43f0877390c61dca8b6c2ef0d3d45ae1e983fca2d3011410381b503a502ee02082590175459e3c488870f414596087869ea2c70b941c251618db604ea8afc2e30685457602182e305de04a2872c6d921c9122e20e848b09a5456e0218159010d16862bb85a10c0145660da81d0a2af084c2e951558d720c6a8a9c05907aa10cc1fd51518412081c132449389260f541fd514f845218028a6c0570416021a8a5c10d025145260b58383228f14bc3005145821a05640945143a25e02f48a0c2250c4644fe21b860089ff13fc34f513d80b21084043513b8aee1b4434f513984be44ba89bc10d062204a289ad12f017a188c132513386f605aa898c42b0dfe19b42ea512f808202ea3d5c8870f552036442880ca25b10ac043512b91121dac3f3887106de179c34845db8bb61784348836f10e621fc3f551298a4e15a2893c54d221d449622083fca247225c3f351218a8214c288fd0751c12113c83c51038c2e440a87ec5710d5a184487e511d85ca0c7a88dc6db0d3d446621b8536a22f1c4c1d981630ff708741b947698ed21fea88ac2eb0d3d444e0e68086a223155c887c43d0a61443635586150e31442e1758384a20b1c4c88547e98e2644143b5888921f61fa43b3889922171cdc39c86810bb21c6287dc3710d0a43ea884c899220f22343f451058e261f9c44a83710d161cda881c0ad0489440616e836ea1ff0bac1178384a1fb07042c350fb86e6178438c50f9887a14e287bc7130c6e086c39a85eb113243d6446885ea1e71a8c3098718a1e31a9c1a786e4a1df0ab431b83ab07921cd4876c7f321d7225c44a50e98d6a1cb2873c1610a6d43962bb864703da16aa871c6d50ea1173e03d808105b117362e680850b9d) (ReplayFast.packedGroup 6 0x44de31c9136a64b16b42d353238d561c6a990c0cb0c720a023bbc77711114c7e2ff8268a40305a40b3838324014c763a0869ea6370f9426f531987c2137298bc38d04d14c563e682c2a627058c1b8531185ca0c6a987c38f0e590bce88c816905e54c36172869e896b488c25a530b875a1cda984c0a101b54c1e1149162a60b026c897530383960992980c3f909354bfe29885f122f94bf636886430e954bee30a8718a5f3442439b52f78ffa208a97ac5ad07ce1692979d18d0e314bc607b82a2a5df0f4c1fd52ed8e32481c1b852eb81963a7a974c6430da24b9e2d585a5041a175a118c17d1ef9033e11880cf05454b961f284dca5c7459418281288a43020c87c83f30a42141428392e18222458296fc3dd101601a296ecb7d093d4b6e4208878a5b30f8c26e52d786960c6296ac09f01a54b4e358852b0e114b463b3887aa59f08642e852cd8d4a16c437152cb83f21dc2964c15902514b1e16e8370a583027c06d52bfa2ca04a2959c7750fa20b02937c7ff07b9496609887910ed9494e04f91faa49b027c06a5217822205aa90ac5270e1947d607b80d8a3e7187c39251b18c9215543a55189830e39828c1c6af0e0d45de10b85d0a2e71dd43e882c2a28703d406c51378436211a24ec5f7093904be1e983fe825b04b409780170ed90bce17991f29f9701447e55135807249ba880c71124a52066218881896fb014c5be50fba472485a877c63722ed225e02091428bbb010489a45db8bba176a446c71121f5221e38990ee910b1b1c8fa487f8c6e460a142c637050921f60bb92b290ef1c5488048758ae64962438c0572499088e01e82228ff71c543fd486d807a4852435c7112361218e316918890c301548b9485b82b244da427c0992265164e2b9859286e71c541b9457f8ae215fa08ec03b0239163e2b9858e838b00f40e241c7807a071a0e1c03d03850f7601f83dc87bf00fc1ef40b3807202ca057c039015d02c601c80b0816b00e405a4131809a04c2090c03b0241033602580cc83bb013c0ee41df809e077a0edc04f03b5048e01d812283c3013c0f0411f8076047a1f7c05107dd0fc602883f087db01441f647378e261cda2c8c5730b211eee44687ba908b22344224777912e1dda420c897109d201e43188068f5f218c3d7477f90c61dfa412c86310b51f3e43187ce9023218c412480f90c62042402c87710091ed643b87b48f2b21dc3ca478b90ee1e2a3fec877101d1f6e3fe87da8f871ff43e148179082205a3cec8410f39211e436886087a321b41e8483f90da21aa41ec87f10f91f5e43f87d6906f21fc42347f18fe220f2405c7f1101520d63f8883490531fc441448138fe2204a3e8c83f0fa11ede41f87b68f6320fc3d84803910e20da3ffc8871005005e44280168f6722143d9469190ea1a423bbc8710d210f463ff83d080d31ddc03447758eea01a23b7c76f00d11db63b68068a37f1c4c8df436f8e2a0dba1bac71506e90dc638a83708e3f1c4438f471d8e221c72879c71121e51cee389873a8b0315c42c045858ae216122c1c5710b05161e2b88586a24b016489252ab80a64afa261c61d098547ee02991faa0e715dc839529f8c364aaa90cc61b253d443e11292188ab7156c887516180aa458205dc0f9017545ae02c916aa33f18d48cf449380b2124a8acc20722b145160219144a297010c8a55131843244c20f7c05703dd0ffe02c83fe8807016420143fd80b20ff21fdc05907f5100602c840083a301140e840c18082030205ec041017906e62bd81b887af15e41eb4129808604a206bc05301ad036e02980da8b5715dc2d5413b80aa04ea06cc05301b1034e02980d281ab014c06a40bf808202fa061c041018516a62bb85a88b4f15dc2d345a58aee16920e7c045039d075e02281d683a701140e941d5808a07521f2c04707c94436388910ca50f014c96051ad8c3a4a1a3b2c0572359005e3b280169f97102492b4b7d81a60284051860096633b6c0bf8fca95db2cc45768b53055e2c4a576c2b105662bb2598cc2b16fa0ab459852c587fe15e434f40a98bfa02a2921c14b007e490a054c5fb01524682961d05f078e40da960c0f7090e4afa892c48522494afe05180d4a57b014c02b82a0a53315dc0f69298a57718440e08240a57315ec2fe81d304cd130e16784c2a56f1b0c3628c62a55f0d9495752b58d9a1ac428f87088e1f1b34284470d8e1a1a4c3874e1b9c3605d479252b382da05d46f552b182ae055438452af86c6021a799cc2507d6304a6e8cf3302ee05e46e84f339e6605d471952ad8d9e172c1b18706a55718fc25f867a898718fc261867aa55343ac42151798d5208841d886370fcf1c448bc476b8ed61f9a44ac897112a46ca953c6a90c1a1c663888718a54b15dc94c52a38452099a950c3ad23691efe43687be9fcb3f9479082f720bd4a7e0208047099211b294ec043008e139294dc63f0982128a38dc7110e3544061109100a533170c36590728497092c30052978b86482e31d8676a2f31c648bc920a903b21b440e529587560e9c49451d18a9e4742949c043008e496e358925aa523224c3b483c8a36b1c448da8718a51f1b3c175928d8d621a7a942c1c125094a2e16e82fa90930bec3ecc84910da1f62944c39b063d4a1e02080450592089413352858d5a15c430882ad04361604941c2412503)) (q (ReplayFast.packedGroup 6 0x2212a33c63d26a9519641f942ca88b1b44a225463a5f6466ca1654618b1e1b841f3850f0a09513ea278a610772513c530945f8a9e5176871854f22fd516e4208888a8b3224441f8652a89f449ca2754578a9a22bc45890f902ce468488d43f987f21b5c2825453a3fa467c52c945314a948f63b8923ca8ab1b3c88a544f8fb6297c303944f14a61524a2a8a590d8647f444e889b24ba20f4a2c945709b95166a11850f0a4e29742d986e0a8af515c2d78a56a8af0f64a11857f14ad515636c944f0aee4452a29c5772235513ea27854928a3449c529544f8fb6297c303862928465124a26d2f30e65512e2db86e0a8931af43588a5ca88f187c874544587724f52a21c6b1223551061ec857ea87f152c299543d90a21d9c38c543b8c1a295aa1cc6b9063150de2d78627285950ae10782d0a853152c8de533b8fb6297a3e5c77b0f951f6e35a87da946303f416847f7a32217941b747db8fb6297499d87550ebe29845278a5b28561cb4a148a4d071e0e4452587f7146150d63719433907a21a23fbc2b3069e1af4a1987f7075a0f22a19c34f284620f4a1986e2a85318a435e83a7232250a4a19c5b714ad09061598240a8630d3c9455429913620f444e883f284650b43718a31069e50a2a15c6290c061884a158a3114ae2934159821d0b6e0e9c39a88650ca950be1d0910aa85b182c1598654a85718a435e94230be6180c31087231462295c15985b70caa21a4432883721d616048c881c10742458c52554298726292a99dd33b14b618648be541d8c7a473299dc72923e6294430487db22fa18845188a572676293438a821d14ba295c2db8571146218243278a4f05a650a415985cd20a6507432a88670f7643d42258242a67729742db9423071e4cec5258869038220dc2c054299462193c52782d30566415aa13d37f23215076314941ca84b155497e541d94c218aca0e92fca677293c15986550c4a18a49aa8a608e97153c3a5527b8426075a3edc75d0a4e45f42f786030c4228c452b933b1496070426e8a5728460f642c384e1109a04643ed82ff05b649eaa11c6a114ae1aa435286ad14be297452585270eba4ceaa10c42707c9507e3679182a83b1554529541b8c520e9c9cc541987d6467c2a1889d103a11f2933d2670791505e36a93baa82b08741b754138eaa45f29fbc6290d7a16dc9fb9190a3cb12f48f25411886e503e22083e4a5af227444d925d107a160437181bb25ad4ff69fe889ca81b1b34a05c54b0a0950264228866a80f4e4444d54058b6e1604a0086e2a80716dc2bf5401908a21ea9ffc26d04d2072c1158034a7fb20fc32a53fba1d61cca9fcd1990e654fde8cc8652a7eb172c94980868ddf1be4377869ea7e7044c34f53d7812e03cc89780bd273a034c219864d27ad4fc60a981290d7245848ae869ea7df191c14f446d82ae13f409d446588da17c423253ed85e208cc1c441dd8b1607729f5c0ef104612cc237939ca7d31ecc0ed826f01a5116e22d83e4a7cf166c27d83fea7cb05d405a53e382ea047a9f0c6ff06d54f7e082816d023d48d6033806300be48d428a44a3879a0f7224ec49d09454f56321875090171dd43e882bc8f070f744058782a6d702049b547ad8f5a1ed40d693d4a7bb0b5c10a82170e194f6e34984e0a7b317b42fb8468a7af188c99b53d5838a16bc0ef519d8c0e46729e9c40d0ee14f4630393cf8d561c629e6c6d90c8e07b42d353cb907e1fe29e4c5f10bfe09929e3c6210d6e1cb222fc45708be18021a3c1fd007a01340a191de867f0d1c34d833ea78b052c08184f1026101760d6805d00be1edc3f187b103be0d5c2d881c6a787135434f47958f2a04c29e0c1150d3d4efe32286d90b4d4ef6081811ea7770b8c34f53b9861604a218bc213005e459418b81d2a76f047400580aea76b166c2e953b386620c9434f53b1866a1a7a9d7c10502e6047a9d6c3d307c94eae244850107f54ea604c80bca74f1ec43c753a58f0e1ecc0ef53a38f2204c29d0c2ef00694e7e04580cc8f371e6c3bc539d812e03cc06a4735a1d6448c39a539b8d3a1a641a253998e2a1a1c42387ed113a1cd2343c6870d1a4e5e8c89395a2120dba9c9c20f03a546768ce871ea3c7011c8f14813a3be01a43cb88130262004c1f65391907a1b8a9c7d2510afd4e36345836e896f0564187836a896312c403084b6a7171b642d553898c6e08843f35387882a368a9c2c6c32366468c43a538384420a02097c41b025d4e06966937f907a226a9bec1ad03854dee12a81d0a6f30a4c07a82d0a2370bac88d53778d2e0e229b4c2eb26d14dd6367928ca6e7191430053718c6e1cea9b7c6a30e354db63bf878ca6d701ec16b5369876e08bc1c55367a496145a9b2c6bd0e6d4d8e3578704a6c318841c88726a6bf07b41a4523381d612ec91980b2a6bb184c38e535b822204ea9acc3a926af086c99053558daa0ee43a6535387662f229a8c6b926771b3c99d534f8d7a4cc29a6c6b90d3d4d2e0dd8580a693191436b83f90b494d1e0e086ad0b014d161da8736a6870ed49a0c6370e714cfe35b8726a67b16b42c051af8daa192c8d7533b86c21c2299cc22504d14cde1128600a66b183430a8b26a6671b24931443b88761802998c71f265f463439b532d8196120a980c64526014cae364874ea65318dc5ba53278d561c7a25ac4170969) (ReplayFast.packedGroup 6 0x52148a2949300820264a45805502224682a45cccd290f05dc67f5485a90a345c67f816d28d2339aa42c17702e2333ca348cec98c3365c0b88d1098bf102c028814f28fa05e40bb8171191a520c6678d0529c200f40ff80ed0ee531662bb8c5918c216dc62f5483a92e010c67453f78c0a4fda4cfc577133d492e2bb8da71b5652144cf4ce58282051c67e946919c947be2fd853085f3492c28a41a78c4247bc0d3839305f235ca5dac5af18450be62bb875d1ade17346b882f9133f528ca5e88958b6616dc56442f982f205dc0b88c9519ae533468541a78726188411c82f9040a069c0a688950dbe2ed4a4e94d929a6097c12c948319a23354672803d078e159467184170ca2267ca63548382ee5344a448d2d1aaa159417b8da10ca22e5a5dac6950ebe1c9244ac8950ebe535244ac1a705f2536c1c98621176a0f1ca41875d112a524c12c8cd502ee5222a41c6990d2a1c1c6758d5d112a09640ba8ca6976b45f43ae949e868f16bc5da41a7872651a417c82050c420534a6c875d0ebe2254a6f948b293e0f1c0d394e1290e0d1c01c817919fe369c026841924510d1ea7094691942322c649841904a6323c1a39482a9c30964a668d08a917053410294d30dbe097c12c94cd29163452a66d14b00da513aa45c1190bf615dc2bc85610aca056c292851d22965334a4583ff1a0a346468980dd1a2200f423986511f95537ea34817102fa33fa44ad49d29450be6a6d8db729b60e4c3af8755112a0be2a6ec17d1a352256a3488951a0151a60a99468912b010c0be8d1b2296043403691a1013e061466442f99b621a6434e85770af633a40bb94dd05f2529417b916903a6083ca468a93152a2a7454b86050b020d0442183a1112953762bb8a6514e229bc5368a77078e0f0c31391b30c0a4ff2a6dc57729b21d743af85cca9b318848be54d78aee08642e9808306d551f62bd947ca9ab1a543108724a9a7521ca68817919421b7c64a54d19ade1b7c6d347d3a2461f4a6b2cd6b1aca113c64a54cf8d2a1372a66c4d70252118ca65c029017953266858d0505ee333aa4ec577297a52742d9834f1529531e0769172a98b01440268cf8a9870554a60c6990aee15e4285850909120ff2a5fc42d0ba552f62bb94bb95a616c456554b98af652de10981d2a96b084c13354b3891e4e72a58c2cf0cf54ae6039807d01f603f495c54af8aee4b3c8bb8d5ca95b15dc2bc84f707fd52ae07d867a916b22d445b8086a953108c1f2522f8d321a7491754a78a6e513e021944ea94b34bc67482f71ae1528e2bb94a1959a2b6c2d78ad4a93f15dc2e68c231532268c60d8c290b5e525aa4ec57714e229bc2d78a6ca93722648838370a93315dc038806f0ba1525e6d8817102ee515c68d8ce900da452aa4ac5d1084e1372a49d491194605d4673549182ee05e4644548f8bf6439aa46cd71078e3562a45ccd522963422a44cd6f078e3552a43d487194605d40b78ce714be345aa43c17902e205dc6468a5f191152160b881771a2a451467254579b6205c4a2b54839062146aa40c17519d151fe0ae8087042a0844133522d8d321a54215922ca8fb08440e94d5d9ae60f1c6ae547b859219daa36c69509c1515e68d8db102ee05e46748ca5289f04349d8c09923414d9e2bb92d3810602042e851d58c521af48c84a09884247524aec36b0dba4d9c0984335809a0cd473047738ee614524a9d2f70965168e17b81291c890cd60278e891996014476383350b464ec40288ec7009e3a2419a859f1db6168ca278ccb0d2e0cb48b48e9f1d02257476893c309b23b04a2b8e44866b513c0278e8900a23b1c02a8ccb067a0cd41968e9f12a613f428192b51da245a49698e8112ba3b6a4a9ce9f009e3a240288ec7025e3b0450486b122d23a049698edb12ba15f4768895309b251b2969c20d28f528260288ec7025e3a7c0278e89258a107c21092d31da245a476d8ec114123a02a3dc4210ba525763588a090dbe3b044ae84db28db0bdc7225469821604a2a27c6b9009e3a24665944ea3ab08348ea4a098dbe15f4504545785ee15f44a95453887a1282281c5030d3d513e19e93b0a2c345849d854499c8a0bdc74f543d836a073aa1dc6b523e5500e07c912ea6030bac36c8342a36f0bc4119838485e7446400f82e50d2e0bcc1f084e514bf056c8a546f98d4a500a376c6ed0dee1a7a2b6c66b0cc61802290ca4f267615b453083ad0a422954362854728d61cda33ec4370a6915b6a36944f14b618f48dc4521a36e29843ed8a5f28da513c52d944914a61304527852114a2184c21e9469260229641d691b28a431f6c52f943b0fb6297ca11943d2892294ca36944f14b618fc260843309360f9c8db8a6128f62964290876114ba1af443a85b114ad1486a278a5b2892294c260863f28da43e421e81692602128429080d301ea01f433e94570ada1be42e95449a36e29843ed8a5f0a9251ac31a945328921ccaa3dc433097e4c029fdd3fb10f146dea36944f14b618f436991b6a8f30b949a64a31a54a4a5ca3b820914614d863579360a8ef18ec2e18674a67b06ec99e54758aee1b5c9a6546da8da152c52a54738d9e0d0a33fc67f0bda19f2a38c75928cd51b6a36854f0a9a298431a8a52a8df186c2648674a8db1f6c52f85410a9e2984362873328d750eca34c8990ece508c38c48858ae6))) (q (q (ReplayFast.packedGroup 6 0x1b74aaa81931fa23c040338101023e1e3c3f18317205e1c0c37e92c320360bdc1ad4317862e143c270414b8a06052c18bc6f3206d052e780955505de37e4a9b902f02960c5c080811f0f1a019c018916d01ce538ca8994f3081640b4814902b07f6175c25f83e4862f019c080840508560c5ca71516d89ce55540808f012a6e40bc0a5811f0f0e1e448b6952d026a04c47aa516d8202052c08f878d05de019c01880dd2a2653cc81690290bae1a6e26683e48a073c041988df901ce140a2cdc48d01a9140eaaa81011e020bbc03380311a8e538c20282f92a26102c816902b22da351c34d859b07fe0ff428184ff091a3d5481981971d190f6e222840507b60f9481442ef809a0bbc7aa55559e0209b60bb903084c7098c2f9826ca78b04440b68fa28663052c17c42ef80620144027902b1ffa04e4210859f07fd064e0c98f550046006c19882ef205a10ac099808685df0cc417781931eaa04447d18f01276b03bc0b6814700ce040401494e300a2012c0c1902b1d1a555481943319e02064c7aa81111f4605b40a382ef00ce0404018807f01ba538c028804b030640ac74690330a0253ea177cd4705de0cc20c9cd4703260cc6198902a8ddf554c7464331884200bc0e982e90d72455434f86f127690c5e075902c862711bc063955a85df102c203902f05de40a20c9cf0103260be6a9b902e85df10b40178d4703a60ba49e186ef0db2174a0c9c13f020200bc9e287930f12074c17a812080cf019c80d8205206a07f47e881f71ffa0cc47aa8d4705de043418b8fa30672064c81342ef80ce0bbc174915485df00bc033901b03fa3f440f881d280cf351c1898fd103e63ff419782ef03fe40d4033869f0df62822033d53720560cc47aa806700c6040481784f105f204c2aabc1732aa10c4e1988f5500c6040401883130db20cbc36d8ffd03f240d4a9b902f2aae40ac27881310f261e24aae82f506220484780555d83e200bc0e9555788420ffa189c1f1005e351c1895555892e0352198c1f11a8e555c80d832d06625552aabd55703ee07f47fe91691fa1555e085955702264552aabd55703e2351c19686d92aab3ff4aaa81f31fa1555eaab903503f20814aaccffd065a406aaabc2f502163c04033806303e204040148d472ab24fcc35995570ba5556e06a8e8caab3042c089869306620c6aaabc07f084210ac213902b205a40a4090878d100e128c222844f017a37e2aaac02f06270c4c0e95553830a05fc7aa81111f45554604680b08abb1b4c2ae950caa9f10241f6554da7e604eaaa5c15d229955266fc94b31d19551e23784b2aa8b107c1fd5537aa6e40cc2b09036aa871e840d45541a7ae3a32a9fc09701e602f2a9ec10b02750c861958320aa7746f49d455378a3a54ce0c181892a6d1ffe3bd87ff2a6554e626c93b2aa6f3d54a878fa2aa6b08641b5553388a605e41ee800f016154c604c85dcaa5f01449e9552d8036008c043552b80320084043431386260c0c34f53b78ef64eda3c1c0130016114c3c180b0aa53114c0585527904620843c5877b023a002c058552582521ac48b2552380a20f3496f55218432174aa8fc6450b4d547618792c8a7bf051c9ef551b861e451204dc09b013a1802a8cc4f92a1d545e01d81a90f421e8c3c495158ee2001c08f543d840e50f2a71c03b29c5544e01d814b082a538aa58c61d2961544635a8728aa1f055c9ad449181e644ba243c48709221802a86c6490ea1542e1d18876a78f1a8c38c4735874e087439a429787264f1a145c28b052e1802400c40500fe200425184450179091e08282f7023902ce11d80b2847f08fc2f08246aa13055c27c813aaa0f06b4027876f0eea1eac3db87e30386076c1568354aa0b013c206858b0eea540e3db81deaa03052ca7fc11f248e1452a7ec495255553ee24b83faa9f307bc01580d2838f07cc0d681c6901f147c35884e28007203c8ef800307d953de20d849725dd53d637b836aa25b03f489654f3807e10448ef4d75878635d2a78c26504d603e405e54ef89e23402a76c84510a153ae6a383c71ac14f9607393e4a9d3027c8d052718bfa49c2a6dd4db1ac1539e0708cc0a4e309ac5d88268987f0d84a3e4ba18b162e825d5c5b3182d2ea62d78c3e974f15dc5d38bab0b662ea26c6cd8d1b1e103c6d14d1d9a3a49c469754e58cde1732a71d1df0f1a047aa70c0f3012e034aa6fc045008209aa9c9c08d015d2ec62bd9392868f0d1c5d854db99b20bdc6914d1d83fe07e468e4d8d882e104c6c6522b835a48aaa68d4d10edd535607380ef193d534e3b8876f0efa4ede3c493b6a9a31e2409154cd954a16c455141a78c421a540d3872ca97b03d414982d6a95b325c0ba8cd8a947008403580bca93f0c44a3e549d8d2a138aa42c04f2907012c6585381812e035a925d39d054131866308d5903ea3502630c20303f234ca62cc41f2959069e0d394d90ac247ba0d3c621034e45f22abc07d00f60daa0d3c1a7072617ec2bb85790eba316462f83ff0aae0ff262fc083010a0daa62cc393034e1d743af875523de15042a594d724960d2c2bb948518c213c462c8ac3157e2af456386bf270247f262cd4d724965214278946d023212dc8a294830416317c62c858b1a7d522e3288d5498c3365c6cd899f18c205dc8a28cdea90b535c34a9485133e3404a3484e0a90b) (ReplayFast.packedGroup 6 0x1372962c0592589206630488189027054440952438c0e490a8b6c60722d9071e35e81c68fff039c3ff53e782164fc2343c6352831178e2f18686a48f106492353b782924eda9f1c42327cd091e0a48246816703a405943db88820f6a672c14f19c94cce0a393e283bb07e40ee52cd8d7e4b322bac75726650f462ba83d0aab703e4aad556784265552ab2c48f23e9116e215845a8ddf0e3c377553d82a654f29bec1f326f94ae62f792b88df3181437c52718bde49c2442c63111094eae20e93aaa73f037c9cf537b841e4dea99ac607266921d6361887490e30824438485b8086216a526c521149940be3ae902e8923025c248433580960cd29c0c0f327014f5636893d4a5df106c9775125883a44928b5c41b22d545660229158aac70ac4933556185624a449e842e98772442a173c2e905cd50c63539430a4cf0e8c933950aa6730b2499c555fa2460dba99fc393267d55762ec85e1272d47a687281ed23d1486e10a921aaab7083c12a82d8aab3085c2eb555781f6030aaaac4270ba5554e26d869eaa9f493432692d490271b7c1ac431380a213c4001c813000600041895549809a05143b841c583f215f40d681c4aa8303dc247924caa6f05443b855338c3a19e2923c151248d002601f88050ee200241ee54ff81f2079aa65c0f525a94ede17b8122a4f71dfc41d406580ca1e249db823924f60bd409153b78ef6084c0328061080a4edc05a82f5088a074c01983e4a7e717b42fc8264a7cf011c07d845d010e009c1f253c58f9e1e92896c21722594ef605380a50c011bd607d86f485cf0b9c01a53b5806607429d7c539274b059c01a53a3869e4a9c96892cca4870acc97d91e3a336195a8b6c2b10ca940be35791f2a05315e42bb86990a0a3ff620e83fc854b137c26e86b922950a7615285f90539201e31682808ddf458c35b85f30e59140e1da80cb1c8106460c8846287e74d6c29b43db805a00c40b5853685f31a5c1a141e7813244ba0efc61b042e19c48f18462838f1a8ca2641918c4644bc232414b8c761692090c1c11fa1039609f93bc80cf140409d401585f206440728f55038e005481584ed2066052c028810b1e02040403383f303be538a00ac1c70062048400a808509ce0ffc0f38015010a00c40e384e707fe1b6409a4121806203947aa8015010a071c27383ff0b12052c0858f0100ce0404106821304323ff47e8901b035a0bdc9d28120838f0fcca9b902f0322052c0728f5502163c0408094fe8323064481a841905f1064601880e51eaa044c0c8902d00c2052c0858f0102223e8c00a807d00ce0404014820d042608647fe8fd120360bdca9b902f02421e343bf87af26fa071c11c83db2aae10446fc902908ba02fa1f9c0e51eaa042c9e28f00829703947aa810b0295039637780e505f104d61fd951f07fd03961f984e7009a00540428067006213c4277902b20660fec07294fb08de1224746902d082a04d47d1810d1e0200ec3b8877d104604347808503002920060458800826b0fcc277903309e240ac0188015010a139ca7d81349003037c05846ef828a0be228bc4732a9d140e81885031bf211440bd808b0161140e03e880727510fce0268067020200c40a0817d1f4604540868f010076140c81680ef03224962189c797026109b60d681da8327117c05e4015802a042c7aa810d02fa3e8a0c8c405082e102481a902b1a8e103c20a9029205e13549f3869e826b06447464015826a1bbc0888fa3002a40d40c9902f0832052c7808067020205b413690292486538c36f804f2ab109b60888fa302da1064033810129c60144025818320563a34819850129ed077e07780e101ce55248164135826a40ac06e86ef002a40d40c9902f0832052c78081010046006c0ef8087278a055480d86df01de03840738517205a3a346fc84ed296640ca0efc1df026a40ac06e86ef02223e8c00a9035032640bc20c814b1e0200a42119029079a09b46fc8801101a0fcc18983ec87e700a4780814b032640bc00a903508321bbc0888fa3026a40ac1e6826d1bf213b481994b301c23a32136c0dd01be4ebc746878701aa2034237848f07da13b481941df9a8e077c816413581ba1bbc014916d026a54b420e83f3205a035413652478dbe146a8b6c0dd0dde04447d18015206a064c81784191e0200c49da80e1205a3a34504c41d091a0fea377c015206a064c817841902963c04033810100623d54026955529c6282427384ef09e240cc81580e58dde107481680eb01ca37e474684972739282608f93a30f0d201e22284b28a2f047c92385168deb117405e41df81d6077a377c3fb091253ec816826d81ca3a320c9c1932056107c01886f507f609b437746f589fa13dc177cf55031240ca136c497206606247aa84fd2a65064e0a58015206a3c04033810100a21034177902d085209b437a8f5502ae064ca9646f585de40b4281c0290312554c8198e8d0663123c07b80d4862f1bd437593f285df01440338015206a10340a58f0101de040413694e283bf0394aa08df883270374a71414b86623c0200acf01028e0be40c9814b2aaa3c040338101023e1e1c3c687b3100e0bbc22283172052104425183dd205600542108a090ba63ff42c481de85df3c04aaa82ef0296532c033810101ba03eca89902c862f0404177806708ba40b407795128327)) (q (ReplayFast.packedGroup 6 0x3ad2b4fc22905a15a76aae92f2ad37058c9765699a5823b5ab4bc36f240e1c7aa04c5b728110bee3eb82faad2b181c38f5693808e01042355691805e05aa97ac4310ca64bd423e568faa7e099ab46d39d2a8211a2b45c2212cf15a262ac9616abab10c4aea56878b66163ab42c6bd23a559062bb85cd1b6d4a0630282af268e4a0495d47d98db2590217fc7d905fd5a0e1da9190a93718d40b183b30a92526c39d5397876218dc1109396a5f30ecc88b854725f15a069de816aacff448c421567d8d260d12b3dc18d1d4159e631c8431235559de2fc8268aceb18741335673888214e2ac3d5852b0e14c2b38d0eb22461fdab37c6350a921ccab36c61d04d1165631785948eef0b743bb93ceacd70ebca9153a185da4e828e6c3a70fd146068c085f72399027606095a1013a14dab34c7350f7159961a786bd110d43d630b9664860f0c1c34f468d8d1a43d2b33c04500860c7ab32c63508624e62b31c6b727754d661d5965e85c33d5c0c28e8e85bf0ab49ac401785c20b7c00b87a90385598631f84bf0cf11a463898690acbf18dc8c848738c52181c97947ef8c8245022f3c7eb0bcd1a462f1869110e61fbc2f3c89b0fed178e2f385e2a38f19048e355718c8255c23a7c5590e9d59763259140acb73cd40ba8e34aac30d3cab051cd8ab24732b21d643071559661bf8600abc3186c25f95e096570e44ab94b27964e16c45954849869e2122b2bc6430b494cde31081a7266d595615895c0a867189c2d986bf2865589e1d1886710ca441c3e29626aca70ac4b295563869e558ab29c62d0cad5946ad281e9234d593e117864105924af48d683b726d20a7c0b4816703d246848d39570ac9b06d4133564b8992592630d9647886e11a2afbc61525f60ab410d95f71121576e10d82ad2bb559162fd869eac8708a41cf56418c8a1692b1fc2e70d3d1a362f3868d06dd58f62d686b28e1f148c38746b38d9e1acc1b0870aac7706845245639a47e2002b1bc4170ee158d659485af165d17a636585a4843f17a410f9419090558ce2188846ac63087415987fb02de568ab17c5ad279958b60b092c6ac5705843fd562980ae01642d55627856218b4b03962582fe4e0aae6c6272b99588e5539429158158861d49320ac3f438c52e561d836a0d12b0dc1b503dd586631385b30d7e1642b0bc6d30a0958561dc9306ac27041408e56118b661afc371560f87525582230c2eb08c10ba611482e8ac1b16b4385560b8c561952ac7c2ed2b1d14d621e854d0a6958269e0816aac0f0e8c1108372ac0b15cc3188846a86750cca1656038c5657d2326c64d087a1802b00c6c10dc557fe0f68340abfb1b640f68344abf74f34acc90e4abf30c9c151467d886e11ac231856301f6079c33e468b8d160bf2afbc7bf0485212630581c10b6e50142c0868b109157d62538652a8131be4a048652abe705b47d453258f9220fc13f865503b24c92902c6270b6e181496692db1102076441f9204abe3190c36885a6abdf1dc49f555ed8da254362aa950cabd717c42ff826aabd3153c87155e7808a010413150e38c960ef48714447888e195aaf2c02d006205aaaf1c4bd2bc310cc23455df874a0ea45a1513f8c3644faaeec6d720e53d6674981851eb1576e056861704855766040807b05a102fe07c80beabaf3c6c0ba8e10abab185c42355d3842a0b427b6d5d31eda063472755d38312061475455d184520b941c68388a60f0e3498351c98c564722ae7c18d1c9557362d9865498ff16dc63f446187720e2c2fc91b888b311642308600a80b1814a0255cb83422b42ae4c09b017953c6a78809904d5571e30285b70df2502432a55c581f2030a8f2c61f23c9570e1ec86f8ab5356a4774c1771dd1570631686549d4f3a9c0c28f6aa1ff0edc87f55bf885e180270dc069105212ca6e6ce1b02ee05e46e64ee982e23ba2ad4cf0702da3e925bfcb7f2b522ccaadec5b72b5d56ee10581eeab7303ec0f355b78c0a16bca1b9409268d56d64208864ab67152c29885fb22354b762fc85fd0bfe4b72ad8c15702754fbe0f693ee96ff0acc1568b7ea6bf1b649af55af8b6631caad6c0a7013211a2ad5c0fd05b156a61588aeeab4f0df429b55a5853e47ec15352db8d7e189c2d9859125b61b8aad1c60b048550cea1986e0a3970eb42a391caab430264060559fa85a56768d58864ab3716dc302925d0f7e20fc37c8243089e196aaccc2190842175aacbc61d0cf54c0e1139302ab2b08bc8b1559385624ff2ac8c5b722d9563e11681e9037156369538889224643ac354860d25da0dcc34585e52321562e30686a90b01562630882ad02de090a8b6c62d22d9561e2218034ab0b11042985195886e4652ac1c63f0a9a1282ac0c61d04520992abfc5b72afb501c8ea53fd8c5218148ea85b727f955ee0e094150fa71f4ca185579855a55de10d92ba8e9b1d5c364874caaeb191c9e681ed0b5a4812aafc8890bca557aab9c229221555c6112861d0c0155be87293cd2adb10841fd51bb8c3a10f48dd5435a86a19526f7c0ad1bdd480e3108229240555ae9bf91d4aad3086c157910d25761f0c44952f3a5e6464291dc4cf2475548e9e7920710ed4c4e16e9312a82b0b74a0a412d809a04b2a8bc1472a2d4fd62e493f480070134001431388160c4aa82c4072a4550660fc95048f5b08143d653f18d66) (q (ReplayFast.packedGroup 6 0x2bf42a2854923022bfc58187590da64834ac2963ea30315142a48aff23022c0abbbc5c90b96021abbac16b0056561a866d0d71da611d486650c788f6431a286c6db0a19479e31f805900a610cc8f3577388621a1ab7cc6352df15cc632186d12c515cb630386a32e624f1a93dd27b0a79483e10d920ead1318541d5965f055a086c44e88990f7e1d9c12181790e39502e357945497335cb4b4485411732502c2a486db0a1a449c298958513be58feb1f84848a1b015402c850c93c327844ef8034a8175a24b968b99224e151c2a48c4697335dcc6338b990d7256ca5ccd77318ce1504242c5330a6214745cc85f10bf61214a0584deaee71514628d12718a15cb6b448beb224e15245ee44858a3a50a4a34914b0ace141c03d8484a8171474a1f9429281e020c20d914b28161382b44d7730a8248245f4912717ba15145f0972d0862184cbba875715b61a8c28e968907ce1c64448881d031a159c87184a5168218e423f5775a5fa4492bb9c3b92ee54d368d0934caee71504a2e577185162df2bb7c0bd0186187404d448b878a420a242c41d0916134c2428600ad2717fc2f99692aedb1884396535f8402531a8f4c2eb03da4da49af91e906821dae0aa935a8507542c3b5957884fb0a0c2f2827c8fcf18dc3f353778c420e4411493770e5930a61d987e982c61fa256dcadb034230a2bb5c37b06855da636a874aaecf05d470457658d024642bb1c7d70bcd5d8620e83fead2f0b743559696aebf1b142a3873aaebb1a1438c51878d8e461ab1fc6b90bf6110cb1f5645ac8a14e2badc0f505ad567e305959ea35315c430691a9254d5d662bb85d2a72b0e9c3f3c7e72eb21a149ca5759a3221a043f357578c0e1c623fbc2dd0fed5d561d3938c90ef16ac2d383d52ad90bee16e88770d560beaba9c21303a15d4604d80baae9f3b840c28e3eae9b08ec7a84ea19d4206147b2569d9ede0614756555f9d3606147af511b8d6a446aa0bc1692341461e31891868d1f1ae4a0b4689813200d20e5c38d03951a0e34786890d060e9caaed55d2d3a557c38c574b8d720114021831cae2b45642d597150b4d072e35c82e52cce072aba4d2072da15d1e3dd8242ae8b16dc2d88c20ae87013c91557418b622212b9fc3bd2a195a2e2b8968b10ca57d20e5c1cb2ba157d631595f4ae7b18cc2c751378ae244da99cc61d26715a2e38a968aae7710dcb9b846b0996079aa30c6bf28c15ce630d84c92e6f10dc23141cb83964c1ab9ad0470afa3f5a8cec5b70c5a0abc8ce5733a79a2a0aab5c6bd2ad521d62d88874aad755aca2557318c521af4448888f111220fc41e90eb0caa1b8c1e091d4ad0718dcb4155f58b6e57d2b97c5b127094cbe35e83a7265d44de3089136ae5b2f54a148be0a8171a4ca05532fa65e4a9ab95c10d02d5217e0a681a910be0d52ac1c43d2b055ca60ec90faae4f188c23157258d7a5a149bf944aa14342840c58ed2a6830eac9a057238d8a2b0ab90d18d0e714e3639c87370bca4e328e8c75923a15c7e44e9342ae3b18749f9867a8f5f1ebc3f0571b8c521ce2affc5af110957eeafd95feae33581c90393c6ae2f190489f57158842084c2eb52018a9a514a0e5c383240253c40e591a6abff1a5c34995fe8b2b01440278594ae27186c8e35711a3be1f841aa570f8a9a46f2a03c6bd280e5a12b86c891107e45b2b85c54f0ea314c42fb875098ef16cc2d78c76ae13149c3588708ae0f027c90b422d883e0ffa0f4c1e9045a0a7ab82c2b123915c0e04f816a978f0f6426e4a83978e068454151bf875a15248df51258a9e14c428e9689224a159ab7dc6132df55c0676c81851f355bfe1a786a70dc5474e36291d2adfb1b3c38556fb8a761c72b7cc6bd0e655bde1d68a8aa45707cc91556f584b253faa1ec25328795bce3578724ade31094023805301ea486ab77c38f2bc95bb61c891c4a0d30f1483456eb8c36132433c56e980525b9e03d8128adcb02b458a568f8c820894164968f05415b7630d96dcadc7040ca7156e1a5a24a9aac1c4c12b05564e1d595929027081440942f3804e0bcab54c6c52d5116563618594adbf152c38753478c224d1a901c391240515d63588574a4131d54904495d828a257296bc6a525ad541e01e9506ab8701f42eb5401a4ba570a5bcd40125992da60a394e296c32da45bc83eb16c148262a792090e4a14c434985f70e95595e3689656adbb132433d56db894a11a2b6bc54f237947ce04196d68d6f1adc8f956d98eaa1d6461543f98a960fe2b6bc07b09a55b562db8ad09d63061475856d38eb2154aa0ecc1f0b6e30b22a9c55328395b46110836ea39318248e456cf8be243a2b66c2c92a6551ee30e864128f55b2e3148652ad93182458d55d58c6a57523e5c7cb05755b1e2bb864722815b16309860d1545510633c84630b5a510221dc63f08755ace35c84dd09c20f8cb5956c389c2139429283e4ac67184cb1956c187ca1392b5fc16122315af638a86370442211ab5dc6b70e510bee17d87eaad731be4a2583d90a1e1372a25c6a528955ade41e85e6ad6b086433f56b3824e021ab58c6a50c1e160299fc621267d1b5e28486d722d55abe32082a0ad5b45ac27156ab8b6622121fcc51d07f15aa631a85430e755a9e11282a0ad4b1b5c32385a68493092412b8600ad47132433f5357855e4d5ab50c0cb0a92) (ReplayFast.packedGroup 6 0x309c35f8c1f0d4a189c302979f0bea17f496d943503b20aa4157823b16aa329424882a0989b5e14bcf89ad136226cc4d78c1f01a251f45ce8c4d034e5e641b28d730dfe1c046978dab037e45bc918919d255e4ae49c38ee8a4631a6428583292efd467620d94cea2df5e7c6d5857722de366c09794cea2df30542788d0106524d6c6c490298302346a774c0dd029e525c91e4d73af0a5e7c6db80d10aee4b3c2159785189a069cbcc87030add31365ce947d2f3e307c2bb8b15038234bc2e686ff1a612f9e3f28b9c9433522c6d847e5838234ba0dec2b5187e34c41b085fb0bde15dc2bc85af0afa286c50c8bb31b22070421283e52c6a4abc95c80b908d103460de80d10fc92f1e6988d7305ee33aa3f2c5770b9a1a64b8447af841a1d92068c1bd01a215dc3ae85cc8f5b15dc03f807d0ba103462bb81bd0b9a1bf43d685ad0f5e1f9499a80d1178e307a068c5770b9a1bf434a80d109b920ce35487e38c4e518a068d3350af65d4c2bb85cd0dfa1b742d6922f2f0a1a642fd869d0bde15e434a8047084e0f9427085d103e208341a2810b23421f8c5bf977d012e0344a9e84690ac640a23f1cd531a8a347c6998151035a2f9c28d88330f6e1f8c0ed83572caa466c9e84be78aee10542058d511a9e2eb625e916a8fcb30cc0d08ae48f5f15dc0de85cd0dfa1eb491797850d3217f434e85ef0af615e434a8bad0f5e1f945168c33056231345c247e5af0a06f43d68bad0f5e15dc2e686fd0d2a181c5f38c1f09ba1aa42d687e497cf15dc0de85cd0dfa1eb491797850d3217f434e85ef0af615e434a82b117ce283c5b98c4d89c2137421385d104260834bbe8267068a025c085803497cf181c2d68bc78d2a5e2a5d6c5770b9a1bf42d6869518e6320c302978a8fcb0f642bf87bb906e223c95347af9a8a15dc2e686fd1aa6054411c86dd0b5a1a5431387bb18f6181432a886909ba20dc8c583d90afe160c34086ad03fa16441ab87af26f91eee3138d450aee173437e8d530b5a181c32a886910ce462c3b397570d02163c20581510aee173437e86dd0d2a4f4428d88330fc60d5c0f894948f5b15dc0de869522ee109c21684dc837b5e1434c8695037a1c1c2c9d641056b15dcb2141bdaf0a3ba43d6978d0aee1a54bce8c4d0f7656bc6b88d2f1b5606f46ac84dd07b252340a881fd007a181461389b1162a30c431382b5038250241aa841522dd06f615485772f0a5e743d6978d189a1eec34a81bd184e2eb461841bd85525e143d6978d2f3a31343dd85770d2a06f45978bad166906f6bce87ad05a609bc2bb97851dd25e3462687bb2b5e35c46d581511a5e07f40e081bd178e32041ab8627286e1f743f288690f6620d48c581db0a36102c2c94bc78aee5e14bce87ad2f1a1eecad782a9245e2f1c50c945715b12f1ebce97850f5a5e3434a8c4d0f762eb63138bc72b8d1eee34c869d0bde15dc34a8b2918f231cc60f919d0c4e35c4a16834f10d2219c5d6918b220e1eec396838f2c322b445f381d9246258c2626d79d0f5a3ba491797850bea17ec28785650ac25e84bcd84a1286646746268da31b6a11dc66454338bea17ec25085772b5e368c6da8cc908ee313c6048b1f18aa1a94a1957a18aee5e84ad78d711a5e368c6ac948d040203bc4d78b1528ae070442f57a1983e4674a4656358aee58d2bcfc577183e16bc613579daf0a1d74bc643e99ab201446b88577291a05340768c2707d23052bcdd79105a55e568a59368af1b5e5434c85770d2a1c1c6db9643a33a56be2db85af190146762bb95af18f11eb634c86952f1a069cbc287632f3235740d387632f0a36dc7749799233a590c9178043021646840448d731a6208e46c18259034a0f0c0d08ca71b1602bc19b877d0f5a350ab21c6990d3a15dc2bd8343273621c46ae519d8d3a1a5418e85771b6e34c46b98ceb05ee590a774d7850af63ba45d881d5034e46743b18d5d2f331d8c2bb8c1f184e16bcb2057978a461c2abcad19d0ec55e4634c869d05260a3c1a04ee98d2a3ba42f78d83233a5e42774cee92f2715ec1299481841e0742774c6990d2a5e4c38383151dd25e142bb857b2902074412f8db719d6329cb1f817b1b65520634c86950e0e1a7410381cd06820efc6ae977d183e30c454e84910b6e52046525793862a3ba434c869d0af646743b181a703a2456410783410ec6069c2bb83bf2efa1244a499391291a2a728cec6990d2a5e32774d7850d321a742bd86952f260e341c7831503a245641078341076e0dec774978d0ec53ba634c86950e0e357460f8c3118662d5458a8a9d0d4a46741578ee8af27360c34a86992f1a17bc34a97918e5a1d8abc7d14509c15e36293870aaf171aa438c978991224974bc3cbc70afd5e16616978383422b7abc0c42509c14cce0059332aeff36240c581811992346ca74c11129d1358e34c85770d2a17341068709085a17426a5cd63078e352abbec5f50bfa0794150474f8db60ee43a7528184364a02bbdc42b2eb15de688c84370c36118c23584cd03cd590e5dd8bad0b622ecab1fcae315a216c456c53638a464d8a9c8cad915c616cc56f4ded82e205e46f64dd382ee05e46e9521d885248728c0d391111d3bf630a93c6870f590c1c34df7873e43fa57fc0430082011477e81751bed2bf60bb8f0092070ab4159893c920315044808903224e))))) (q (q (q (ReplayFast.packedGroup 6 0x342668483c71a15359635f93a2989b1f24907419f833e4e6c34e869906862a740ea86951b160c7405481df245e28440688d6507362f3c1df8c4d02c60a6ca278ced1a330614656419fa91e2a740ea869d0d2a362c18e953d0a3a06740cf89af245e042c8d089ad136202a40ef8a110d3217d42fe85ef0aee15ec68c8267162a0e6c6c7837b013e0d04bbf82a31b2308340f74d8f9a0a342411d8c8c9a3354f42738579289e025c6848d0b1a2a32b41008773031a102c20a8d191a224eac6894d8b935e075405481df245e28442fe85ef173a0e641cf82671aca51a46c594c902224ec26c5ca9d02da05c46734d658d321a742bb857b06864e6c1bd83b703de0834690d4dd1a0131ce41b888f2219077e34e8695063253ac6c58c1e8153284406887bb189e075450880d10152096416681df071a51a46398b9d034229da639c5fb0bde5294338866f18e62a7469084691559348634c97092eb22b8c213834f1ac931cea4886950342307c619860d0d524c9c448925d0afe0f64271925b085a5d620efc0d10152075463940a98736313c0ea922f1422034434c869d0d2a34841cf831d01520dec1a082090ec902a6085926b2bb217f434e85790716077c05493792286021410b95e1194a36c41f294571b1e114c55641df8bf603e4ae2849103be346c0bf8cc89a434da46278111245e1a741cf974b282d1eee6c0866f1b0514ae6a28d21047632521f4c1fd0402347a0eaca1101a215ec1f48bb103a607548b494b9010a07c46a0804f1ab217d42f786790cee35c411c864f0af23604b75825f07ca15946528d8f1b5600e4208948d029a531a1f4c045245e034434c869d0af61a541f4831b0a56313c107810b03a2468416487650682470c1df452b87d206ec50894eb0f750fa6508857b2f260c541f497530a550fa618a979307d228446c8852ba91a14aa6c8c1cd062a15dc698c6952eb2559c2e5c42d09c50fa606886990d2a0fa43b087088a571a7434a8c1f220230ca1f4c3e9245e03442fa85ef0b9619e462781570a5634c22e5c045245e1a642fa85ef0af61a542e485cb2ea61bf4a58867b010e4ac462743e981a20fa4514c6990d2a1c2c336870887d3034450884290dba1a6434e85770d2a28a46b887070ce652346ac89ad0402147c1f492c51b3528a60dd86710cda35743ddcc1f18661eecac542c3840203b41614a1181a21a6434a85ad142228a43b087069b1717f42f7826529d62e746b9d2731629117622e83e49a871a542724d318af60114107922103a1340e2bb857909fa0ffa514ca291a06307a686c5610a61340e2bb8d02945315dc5148d03834258fa639c6990d3a0b2416682590eca31341a040b7a34217bc2bc93ff016e444a50dc0470d3715e4211869b255d28462d685ef01a217d450886770cf215e434a96eb099e15949724a119ae634345088577143603442d685ef0bea19d46c180fd042a1a54bc984b71a6215f46c880470846486c2704a1181a216b42f785f51a1a19d410a85770af631cc5088d9d0b16350c193832d03de0a3c6c58d03032a332a508ca11141e03f410a86990d3a15dc34a841d243e486ca6192c49a1b35cc0688d0d2b96307a686c57714363432514cc270b6230c250dca1b0b6228a2686c673042a17ec2f785790d2a3434a3685252d86486423480f9243534362bb84b72c7e35fc0b881791a1a513c64b4d7385520d2c6b9919d25263ba28f6c70109c5467634c869d136628448b7d239074243a694892a69dd303442d687610bea17bc33a922d01fa4aba6b9c5ad01a21a642fa85ef0aee1a5463d8a2f145a320c2d88c851ae619d433b92ad0e0e48b407e92489ae7034463d8577190616c43b08c84989f1a6434e85770af60d0c438939a989b17f42f7826705920efa61ac5fd0bde099c16482cd0ec92ef652481c115a12eee363859092bb00f40fe923c8b2736c42fa85fb0aee15e434a84dd1b1e147429285650ac20ffc6d18db50936366c226847318690ad6076885e837b189c3158c4e81a315dc06881bd0b9a4d9c967870304321bfc1b084050842109c34a84e328d204a40808dad1b3a340c278895c837b034415a8361189a0d2cbc286990aee1a54ae581bd0e0a1d742c985af1766320c9e8888f0fae2eecb078b7a97770d842bb85af17661ab41b2834b0d2a138408c82fd05ba5e5454145938d2a1a64ae581bd0e0a1d7430283610aee164c5d98c830d5a4f445dd8d81112245b492e8b7b0afe0f64271914526d2489a2c9c6270d2a1a64ae581bd0e0a1d7430283610b261954434883717762ef43569786977721a441b86950d525e1a2c9cc3f0d2a1a64ae581bd0e0a1d741b085fd0bde0aa415882b31ae62eec57d8593167935ce61f83610bfa17bc59b8b850b27164c1324bbb8d5a181434a978927a12dfe0798086837b1c040de8db68b271a541cc978f26d10ad6bc282b50b26283c508945715a1164e5dd86a52f0a31342c98763034e0ad4068834b0bea17f42f7857721d235cc8f68d5905662dfc5979205076e0e526b9c5ef21d2069c2fd85790d2a0c3c27096c30a1e15942b08469092250ca5ddd785189a164c3b181a7056a03442f7857718f2320459a95b721d20acc5dd8d5906ba0c3c57182d901f2524a626c0d106965e142bb857b2f3e31341b0835d0b9a5e6461881a703a234bc0d38b150aee) (ReplayFast.packedGroup 6 0x1ebe34c86951ac61c1a3d4c5b10b5e2b6a34dc17d02fe32aa33bc65523365d5a2e5c0430af615e404f810d00690e5e1cb8d928b9311bc8b545938b26106420b8d9e8b274e1c6d54467881a102c6d543979b46162c69d4363861a51f217dc2152b550b2e2f786950e49077ea95912e83ab10b410b975883a315eca4040d1869e499a054c0a923e20342054c5770d2a02a40ea821903be07442e9852b096e172a0e8c1d11866307c30689af136607540548a1101a217d42f7836106ca5ddc37f8b9d0596134433d42cb85520b3c1658b1516aa07049a3821b2505077e0e889af1366307c0ea80a901a2077c61f836106ca5ddc5ce82fb059e35ca17dc1d10152077c0ea86ff0e0626bc4d980d10bea17bc33d869b299d077e2bb80a90fca07560e88c3303aa07440548a11183e2c540ef947d17cd077e0e88577184e307c054834b03bd075650881d505f60e346c042fb83a22a744d78a11292d07560e880a9069615dc60f8c2703aa077e1b08c312dc24b320eaca11073236020e8c0a9069615dc0ef8c8303aa321463d8397259a220c3b480d106c628bc0e88a110bea15e423385c918be0becb7583e50b251726020834b0bea17bc1ae835f247619e415496f520520f22233c3630f510e5e1b18a111b6d0d8e0ea80a9043215dc3d741d583be28bc0e880a901a217d42f783630dfe075407c94aa86c702a41b0836506c6074450880d10bea17bc34a83971b020bec33c867727c647b21cbc0a906c20d941b181d1142203442fa85ef1b02547417d80290cf20e5c07d952c872f01fc26380bc83bf07440548a1101a2077c23383610b9224944a3839705f636024a3c4230852533a492c36302b203442fa85ef0d2a249433c867727c61c0426e492580820d2c15480f9233a4aba2e4c0a901a228440e881df08ce0d841b18159008215e434a85c90e0613749f183e5072e03e417d9777227a014c8f389eb1af635e423a8cb688cf15dc23387e584321ebe2e9852b085a533a233c5f50bde1a5423387af042a19e433b856509b9119e23387af896e3602233c5f50af2021410a96eb07c9077e0e880a901a217d42bc81df08ce14ac3d487e507ca1ebc10a96ea8fcb17d42f784230cf209641f195c48f5f02a40ef84670a560744020834b01a21a642fa869d0af21a541f284e12dd6057415480f9243645bc90f452b8aee0864aaa446783be074405480d10d2a0d8c1b0836527c60e5c17d87a90e0613821cbc5f50bde19e437f867a85f703e412c96f505f60e5a0efc1df0f52074405480d108ce03e412c96f52ba64da41cd44678bea17bc34a86770cf2159427141df8152077c381949c85f74da4ae941df8152086423341d1815215dc0e882fb0a560d740ef83111a6202a40e882fb0a56077c18687a994223602233c5770d2a172c2e941df8152074417d852b06ba28442bb81df0f5212dc6c085d32ef6109c2fd85ef08ce15dc6918c971aee35ec2278b1d0476351ca728d828f53077c0e882fb0a561a7434a928883bf02a40e882fb0a560d742fe85ef0aee1a54135830f03be03442fe85ef04ce0b240e882fb0a5602a461a823905ea28446978d411a3a4df40d687a90f66076c3d78329075236223d7c6990d3a0efc1a4452b815228442fe85ef28fa535c93b83971b010bee0e880a91422034461f836306c20d9417d852b04720e5c6c08d230b92075490f81c112c914ae0e880a906c217bc2fe8c3f01a2284417d927701520d8450880d1124a0e5c0ea8d8085f70d2c2fe85ef0f5e0bec133852a85f70b2c167839715de2ca459b8afb16060e8c110860d2d2e0bec64b817917791ebe11c852b872e360437f8d8283a302a450880d1189a14ac0e883611a4202a40688a11189a14ac0e887af059e58ea3d7c5f50bde13443b0867a83a301fc2fe85ef0aee155ca908ca503a258ec167931683a301f43b28d41069615ec11c81d11a5e08ec6ac8d8101ea0c3c6648ce902ea2b94568852104f643a2295cc4d01520d2c508857716f208e4ae987e50f5e0ab42958b728f5f15dc2bd8d59192608643d797530ba61084213842d0072039c6998d1f080a10ac6a78d4d1aa6013c0f98d51079a053c3b7844f24dd14ae3088b8516f614ac5c147e5815208e4ae98a1101a230fc1b083651a9625144a38b73167a5ddc3f24d4b81520d941b18a1101a20ab46a58d590b92487a6a5c0a906c228440689285055a25940ea8d589a4308e42fe869d073e0e248a294ad15a214849428a7696f302a42fe85ef16f2011403a892304d6099c1c6929323d52de6b1d80a9069628442fe85ef0aee34841b0838d04d606ec18894ad15ca2b4456c8ae316f2562a690c0a91a960ca450880d124e20dec69094d706ca5ddc0d088f69a9702a450880d10d3217f434e85ef24724c1ca3e8267186a08541a48155010e47ac2e4977e989b02a406885fd0bde43fc626963b05920e34a3e82669a1746b44914c4d847243fc054834b0aee0e7c1b095cb0c2206845728ad915c614ae9e392d12599077e6c585d283ab0d949fa419f8a825912054c1d50152077c2fe85ef1a16099c1cd819f2c7614ac1e18d4b06f60edc684817f0aee14ac1e38c9302de2b945688ad90a424a9c3198c4d1121342e05481d503be342c8fb4d8b884e172a685c041245e1a6434e857b0af21a54a278099063a00d41cc81112ed5)) (q (ReplayFast.packedGroup 6 0xa842d6857907ca11140fa8781100209dc3be8a57149a508c3da81db02fe06b40d881b303160dd4b3f85848f0315e42e5842307ca1a6434e820b143632d41a283c728d20bd442f420b8992526205bc5790b96021421183e5088a1a5427083970bea17f465080e710661df43c087df0fa2082c3388d530fca330c05b8057257a22c413b8d3c8fcb02142e5842304161a54270857907ca11141cb8ca101ce20cc3c087d10efa1f7c02980b7810a172c21186711aa61d9469e81f5072e328434a84e1008e1a6434e857b1436362c1a28d2b28d2042c0a997531ac602da3b2c4230aee1f941068a1b0b7728a42e8420b8d2a172c042842309c215e41f28445072e328407388330ef616ec01c8dab0416119c69e8765142120ce0588801011a330c6418d148ecb33946c5830f1af9082e0428397194216ec2338dab1b2a014407380390af2172c21183e5088a1a54270804700ae1d9466180f71906317c68a8d53011a080c058913d0efa51a410596b28ecb062c0c28d87066e33f2105c1f10416362ca9745bb8b9615dc8b58d610912330c0c68da88a7f17d42fe85770af6082c0f7914d064e03f49784085872e172c2fd85ef0aee15e423483e5084e16ec0428dab1b4e32842288179154a2a8c68f856f0b5e2aa43b08aa6810b16ec07785cb0af217bc1cb85fb08d20f9420d8427080a02140418cf7029e20d428a882d106248dc3bd880310221e8c29f8833114605e40b88c9d191a325c028914b062a1d92451cca31b2e00e40b780511a2e35fc8ef951b040a35ba419c81101de20cc451803908a2365c02891df040a07fc6b7949f1a59228e2bd8c9d00a222943b248338aee2a9455185af097514fe07785cb0af217bc2fd846907ca109c2028071008e15dca2b8db1194a06a47748aa5154602d429f8833097520d62dd85cb0af217bc1cb85fb08d20f9420d8427080a02140418cf709ce20d4a9e8bae906b17bc2fd84690d321a5441a820503fe228c453870b1ade05e42288d1f1551229ea4f8d1d1a4a13c41968cee9147323ca4f8c94906b17bc2fd8469114615ec41a80391b1222960e98315192d228e02894c51b2e3274451946902f21acc4724835829e03bc2fd876f0ef620d429b48a39b2e32740bc84511a3d20d664188a31b2e327441a8cbc9147139c278935b191633fc655883582f2363a2ddc5cb0af217bc1cb85fb08d20f9420d8427080a33dc6cf8c9f1b46364c0a7803901ce014441a85bb0ee520d610281ff1ad6527c69445bb89ce13c4a9e8cfa872f172c22e839701de03b46c18d510177025c05d8d7a872f1a541cb84e08b27164c68b816d19cd164e0b88177199d146e6d0817719c50e5e6b685cb08ba17d42fd91f719061a24a2780591a62528c24f8445072e33245d78d4b13ad0e5e02c868922de164c1cb851b0b7620a441a84bb1b3e364c67d84f10a2916ee02485bb0b6216d445280688b7701242bb89ff114e16ec034451b8aee16dc2d989fe872f0164344916f0b260e5c41488350a36367c6618d9508ea12ca1cbc5fb0bea016424f805700921a248b785930bde15dc691867918c201a445188a9114e40a41cb4d238d1245bc2bd937b2dea3474034803d1a4535b62e5842728da11742fd94a700de5264bac87610add286e2138577259e286c2954d2b8aee34ac11d8dad1ada0f1c16183590c9e1b742e64dad8aee44c46d642bb83524f1415d4cf3878e48f23b2cd89194a3284647814f0ec9033e07085770b96108ca60812f08ce45bca62845d1b12033c6528ca11916327464784f10ecb07fc3b940cf8b9611746c480e10af2108c1f28445008e17d42bd88010efa1dc40f88d1d0eca015c01a808701fa033c0c283e9064e33ca889c5770b96108ca60812f08ce53142bc83e5088a1a54270845d008e15eca4f8d892226014c07b8c83006a456c04481f1042a44f48cdc0ed01ce324a89ed16f2279119e2338d950832366a8b7c14f028233f289ec76f0ef602c4645817d1919444e6c494c51992330c6578c87195632f420c814f03fe039c880c4f10ee540a63288cb308ea353a69bc051009e34da774cda308a232926c7c4511001362e0a7814d1ad9362601e8039191d1d960f887651a39360e07794e69af31e842bb857b0ede06a468e892510e253aa67cc03b007a33425d7cdab29de366a5d3cd01081a33e21a3c577174e0d1c3d485b7175d35de37f852a9aeb17ec641853696ff014c02385fb0bde15e4212815d07ca2dfc2344d738432456a6b1c31529713586246916a868f15dc1a38ba69a9b1814a044d4b9b4611d46cd4bad8aee2eb2057c77f015d351e09f96e2994f19b465346718aee19c2687c40b2a6d19c6338917699ef15e434a978107c9337632785d09977183435491b488bb15e4211845c8d1301540888688986b1bf42e645cb8bf614c4a478d0f0b9632eca679519030a33da2e5c053186a33742e591f69a631a64690c05500b2142a68fc5772999321668184dc9907014c2e54c7b8aee15e4bb046898af615e4020868898bf08241478764989b023407480ae987f1e8c3ef814903fa0bdc1aa4c358232350a5f3c46f07d92ef6101952e96f30a4c96a4b3788a202d2594c2190e065dea508c04f03f21dba18dc69d0d2a5e4c18d8bb092cb07dc0ed494781c203b465949259aea3582441c991268e24123f2c20d2ef5) (q (ReplayFast.packedGroup 6 0x15dc5d38d611955164e04285cb0aee16ec6b085931a2116ee65e8c59198d164e2bb8d612a823662233c5cb010a10942f784d719ee17ec02e84690ce20d6c2228047194a045c4008d1b1992014caa094e907d336d40c48d0086cb01440a3803b0bde172c04284d719ee17ec02e846901fa0d6c2228425008e10340e88d470ede538c3c4800b024602c417a8c8b17620154647921b276e32520e8c5ef0b96021426b8cf70bf6017423480fd084a011c10281ff03f2074464a954b192107462e58085084a17bc26b8cf70bf60174234867106b6111440093e50472074468e8c5f195d045e07393df26da033a02ec3652dea03e42bd937b0b96117404284d7084a011c34e83e901de360c6718d291a26014c04b8c5f2de24f7c8d08d3b1ad61e3c08b82f702ae021c10b805d1b450fa61b296f50b96021426b83e9199e119c0bf8ca888cf15ec9bd85cb010a135c1f48cd108ba338c1b296f519f233dc2228425008e1a74029809718be5bc48d08cd319ae045c02781f3029a340c66f84092bdd0fa607c85cb010a0fa404b96f12f22034a1f4c3652dea03e42bd937b0b9611740428425008e0fa490d84670b2605fc676857b26f6172c04284d701f2011c212921b06ca5bd4a64845d1a261a7434a831d0bea17ec2bb81571a06021c24f82170412341c6888d1b08ea2e822c9c1470b9602142128cb5195a33046578cab03fa340c65e8051081202da233c12b08cd0fa602a83e908cf1a6c68c43e9995605fc676436581f2172c0428425008e0d94b78921b00aa33d40c28cb6872f10348ef43658b9611741b280ef1af50d962e5808506ca0d6c0a3857b26f6135ca6d81230f121e843c5845d084a15dc0d4892510e235ec1cb85ad0f7645da1cbcd810b96021426b8cf919ee111420b8a111af24faca4143658b96021426b8cd886b7172c04284d72926082cb7a8cd902ee35fa105c5cb010a135c2c941b381ea2de20a9c76f0ef6033a09cd3330161033e0b79550819b34dc19694c4816f05b408294e28167193c16c4085816e1a5427080cd0072039c0bc816f1b4e345c6bf814f1906546c6628d6f009602146d884190dbe08149144085816e05e434a85cb010a108c270816f1a2e320c662808b1afe546c6b780e70af20f9422286710eca358c6aa94891a7e0fa4696827704761f2c05940cd816e1a542e58085084613842bc83e5072e011c2bb857b1942328c0a78171191a325c641810d2a36321c64a804b01c204e433887651ac6033c6498c911b120fa4037808104ee0f1c01a914b01120bd40a986dd24520d6c20587dd193a1e148b5846f0199054e2bb8ca70b9904e664a8ca10d3215dc34a8ca50e16106436f82052452132450987a91409033e2bb85bb2eb102de34a85cb010a108c270857907ca0e5c02386990d3a15dc2bd81b30416033c265836510be039c05b813910e208248ad808702a60d0a09cc8351ab102de2e58047010a108c2bc83e50366228c06780b7029e0e5c2bb836510be00e42338d610fca04e42e4923e88cf0e5c04285790b96108c1f280b70366011c067836510be00e4451814f08ce34dc3bc87710efa04e2067c1b30d2a02142708055004601b49179113293e033a09cc1b3016e053c2bc85cb010a108c1f28445072e011c2bb836510be1e04058812f0112530409c91a091471a54270857b03e23474630949f03a6313c02a80fd2d651e0601c80b1100200346648cb1283232f23bcc1b3016e053c2bc85cb010a108c1f284450d2a13841cb80470af6014c07b836510be039c3c081f11a3a5acc0e943658d321a54451420b836602dc0a785790b96021421183e5088a1a542708397008e1a642bb80ed0ef2082c02980f71ac2119c1b28d370f02217c451d2af0e151e0664180390ee21db43be80b10112003404693e91a0d0d960d985770b9602141058d6108ce1a5421184e119061de407680b7029e15e41f28445072e011c1b2885f0f02014446888d711ca16c46cd4781807244d43b8823904761df48ac95511a09082e34a85cb010a108c27081b30ef203b405b814f0af20f942228397008e082c3f2836510be17243c0485f994a20d6264899e86cb1a6434a870b06ca14fa419c5ef2bc51f962bc842307ca15dc028804b11a2235c65e8cc90b5e45ac25f88dc8b9310642e48cc88f0300e43b891350efa08e411d880122b232ba3bcc20303f60804697949f1ae117262e5857708ce10648b58489031a36d2105c0ed055206cc05b814f0af2172c042842307ca11141cb8c61290a082c01c85c91a8232c420c96388b930e5c04285790b96108c1f280b70366082c01c948505523184076814f088a17246648419142244d43b6923d0ef60ab43d980b1001a076a2e4c0390aee200413b877d0ef21dc43c284670b924e7a105c5fd0bea0aa41508577194a321c648827714ae29642d784c914b506ce05b86950b96021421184e10af20f941cb80470d3217d42fe85770ce2466c3b28781054206cc6488c87192609dc458852102fe286c64684c9021a5dd42e685630e1106cea4285cb084619c42bc83e5088a15dc01c81b31a6632cc400820b0efa286c6a281f71a1e06346a78d57091245aa3c0c6951aea13823b2c0570ec906ce0a785790b96108c1f28445036632c4400820b0ef6286c3d08d3506eb0f1c0d441b38bfa17d42e584230ce2) (ReplayFast.packedGroup 6 0x18c22e919b2926045c0ee80cd0f421e8c0678c93177a3272066c5cb010a135c031845d2926002c8cd805d028e33dc22281a9019a1e2406780e5192604e464583c50652326a066c05d028e172c042806308ba002c8cd81dd022e16b401d8425008e07440ae853f18c203343b7840d0aca36720eec0630b96021426b8bad19ed074602e81470b96021426b806308ba524c005919b0352018c042800b0aca357209cc00b19260f1c64a41178b96021426b806308ba524c005919b00ba051c2bb8117027207443d081a91aba19b461a41d18b96021426b94930016466c02e814719ee11143c480cf0246325417a82f72972323a09cc1170b96021426b806308ba524c005919b00ba051c67b8445194a52340679542822f02140318b290aca36da067c77b0f1204e2031c00b0b96021426b8cf70bf617bc2348117019e07740318da31ab20d6c1008d7080c707740058063041608141018d4480c707742e58577082e10340e88d930f460164031916a8417082c0ee85f50bde002c08b85cb010a135c67b85fb08d201742bb95171aba0afc028804b0a3a1584097849b273a32f215fc20b00ba172c04281172a2e07742f784d719ee17ec23481470016111415f80b71a8e0d1c1b18d088417033c08b85ef0b96021426b8cf70bf611a402e81470076002c222820b0a3605dc34484171aaa286467f82030976013491141dd8bde002c06781170b96021426b8cf70bf611a402e8147007611142bb831b06ea0d6c20b81dd0a3a05dc0978a19019a48921adc05d1b620d6c0bb805108120d921bac00b010a172c2fa85fd0aee15ec0f88c6116fe57e40f7436580ba051c05b8d471a361a2468041dd83ba17d42f7800b019e19e44cf43638d1233c21adc5cb010a10946cd8c591a060fa21a3c03b082e194425d88230f16545218dc1dd010a17d42f7800b019e19e42e584d70a36267c6d142bf8b96021426b851b022e17bc67b85fb08d201740a380b71a8e344c3448cfa83bb149c04240cf810a172c06787030a55033e08b85ef0b96021426b8cf70bf611a402e8147007610942bb80cf0b9a1eb42e886fd0a3e1ebc0f88213295e04bc69b81dd057e082c0bb81e71ade34b469f8d9704720bdc204922a857f01740a381a92a2e1e842048789057d077602e8d6b1a5230fc0e840cf822e01740a3803b0016172c042842509ae17d42f785770c9e19ec37e95670ba601bc0f8820d019e45ac69b81dd0f161dc415f84090a3635ac9db8d28857f01746cb8d251ace05dc9db41dd822e01740a3800b0b96021426b8cf7088a1e8c41181d1097610246a78d971ace0f1c0bb81a883a3045c02e81470016172c04284d70a3635441ba8d6a822f002c07780ed1aa1033e02e81470016172c04284d719ee111423780cf0f46208c258851b1ad635441e380f381da06a2067c0850bf617d403185610935018e3c585ef0b96021426b8cf70bf611a402e8147084a011c2fa8577025e316468184e70942025c8d08101023e521c02e81470f2901762e580850aee017428e812e80bb002c2e5808509ae33540768cf7088a17ec2f78cdf00ba11a46718409019e12ec411806304161a2466c8ccd028203cc1e38cd719d635dc67482032a5e0d8c67c40f38b96021426b85ef19ee17ec66f805d08d2018c1058689199a0264222800b19aa03b46718409019e12ec41387d1030a32a407980d3092209bc11c82be80c7172c04284d719ee11140058cd501da337c02e8ce30812033c25d88290f4e209c3e885ef0bf611a408b81a900c605041608ccd04de1a24667817f29c232a208bc5cb010a135c66f805d001633542f785f5078e335c6758d770e0219e44cf8ce8819f002c2e5808509ae33542bb864f0ca233ac61a8ce880bb002c2e5808509ae33540768cf7088a15ec22e9493191201746748b2919ae05341e381a90f421dec05a823904765d4c668405d8b96021426b8cf7019e335c265805c819f103400585cb010a135c66a820308ba322401c949300a203b40a68cf280bb002c2e5808509ae335422e8c892926109402385fd0bde15dc0ae914d19a6162c02e8ca900a64874a3f821119a208ec520405d8b96021426b842502ba011c8a68cd30b163224a49800b19aa33dc22285f50bfa15dc062880104ee0a843be893b0f6a021c0ee8211035a3342005c5cb010a135c67b8425008e17ec2f7805d08d203f4338800b19d2045c66f80cf040a07e466b954b19a5033e00585cb010a135c0e88cd7029a017464480e7007210942f78cf70bf611a43388ce901fa0d6c2228051081a54bc91e877d078620040678cdb19522de466741d180ba172c04284d7001632240738039084a17bc67b85fb08d219c467480fd06b6111402396f1243632a402a804900b220046668cdf0efa05049e9400b8b96021421285ef09ae33dc2fd805d08d219c434e86950016039c0708ca5190e5bc418d831d192a323c17b84c90a4e0d1a005c35b00161df43c5814702460bd45d885ef0b96021426b8cf70bf6017423485650a52149c8f58bc6822f172c04285ef09ae33dc2fd805d175a11a2005c5cb010a135c67b805d0aee119c1b2800b193a20cc8b5400b88ce0d940e881470b96021421285ef09ae33dc2fd805d08d219c41ad8445008e045c40080b10112001400594e30b2606242dd80551a0646840888d108b77)))) (q (q (ReplayFast.packedGroup 6 0x1af4372405f85ca5d2c1a586b90e0600dc02086fd11f224dc45787810d524a9c056888f107a49d449f92cd0dc624e402f86d926191bf6172974b06961c0c37e8915119e221c05686812bed1bf61d5863705ca5d2c1a587030c261aa465d90e925e60ab4362891728ea24420cfc043008a1bf435c819f071a44720cfc6fd0e06184c01b819f125225bc4b3863707561aa497986bd24ea25d20cfc7030c2600dc0cf899122f224b20cfc6b90e06184c01b92950d061d3449b88af0f021aa4ac68cbb0a761a440b0893926620b6c36c819e8dfb1c0c30987790f0a1e3c9c4878f0f0a18dc3bc87030c261c6497988890d7a1b1436186fd12da27dc4f882eb0aee4dd237ed0eb0dfa268c0d088e28f1f1aa435589508f0b1de43818613006e249c3558937254e46d4444893921d6448c2bb8781232218d449987f7237624a23c0c0370086011c35e86c5127e203c49a4779806e0ed41d6892c8e0700dc2dd8765243224bc4a58703075625fa381c9bd0c1a1aac01b892f0c6e4a9c97988890d7a1b1487587030dfa26e23b2c5bb0086011c4ac8a030c1a1de43b286bd0d8a2b6c40789f48ef300dc49e83ab13391d963558037127a18dc979474d84421f9a381d219138d1bf637e86c32d051bf600c803700e6034c9a185490dfa560c4ee46fda54a170c3b096df0a460cb438645c18b2a1702373c6290ca9109630c84248d3b08bc1db93ee8d33011c8224695a08e113c70046718c5250b220ec41d13dd19b636585c30e0900de9498036897b1ac429387610e0907163148607289900de0e2929d097a1a542e48a0d03821ae411c80370082011447585bf873e37ba25ec66d0b7e4a7435c86a1006e071430b86bd0086011c38c888f111220f4875912709be0fa428784bd21e2253c8cf894c897b26148cf898a89430e9ca0a41c58b9216fc01b866d0e5e006c00c801d003e01dc03c84a1235a1d8c2eb84bd224e26144ed89e1038a279a25ec6bd088a01cc03c846f09a61a641f48671097a27bc2db89f48ce328342db8a1e897b150c94e86a10c6a184ca2644a18d7a248425086a3224e243c1f48635097a24422dfca070b7e172451245bf806e183c33686a907d227dc362912713c618d425ec543289900de0218041008e00dc33889c6806f19b434e89bd0e5e01d40398043008200dc00f804700ee01e426f846524320fa42b2855f097a175c50189ef07f6107471b90e11e6e42f4867814701ce16fca82469d8086010402386710cda1af434e850f0a3a1b9c43c88892896270c8d691f11212273488685bb12951b9e4dc866d21d6467c89389b48d3b010c02384de89630d2c258469b809a496234cc041008e38e485f844f21b91a5635c86b512c11a269b482eb238207b436c90fa8cdb57a433689d100860104023867189be11942af91bc8cdb1724af4866d2526289c51686a3144219c4b4a8891107e182450795f5224e27a2338c4451442289c0398041008e01dc03c9127141e175c4f484d30b6e129c85984531c5919b6af48641015219b433889d08cdb57a43368a0e8ce35a4c89f466dabd217245168d0b0086011c27286b912c607044798041008a14ec0568df48b9726a42e4c6b5253916ee02180470b271ae4272457b8d26139229fc64b077a1d32295c14d1e1d146e1cd83de89630b8cba544a18c1a185448a44678b665cb222ec57123561ee495d442ba5a21b9a212c75b2de5107690f854313b5106e36d83ed8d724eea1f4c043008e147426f43df8d720b8cb3343758eba4d8a1b2c05700a617fc2fb82a686c7151c2a489d686b7106c9d64347851e0824bad431b8ca2105c95942fb857e2d541d28b44857f0ecc1d68b3e856b136434f420b84020ad20eed34915050746349854f22fe1d2a0e2c5b72e5904e609c86b5151104e63588a8714f204e454086b914c61af41a786a127464a9c541888f111220f487586e326b216b49e68a4c82732a2c53c869323a22a0454286b914c60d3c36e8a8b0d4216dc30286b515124f1c448888f107e20f48b69611149a2a0c1de95fa819b033485884752159033623d8477215502ee011812880c7002c1ec8d4280c3002c1ec94ce80bf002c2bb804500c227f202ec05d01ce017c64b40618afa323a02fc05d01ce018c0708c8718be3244a6a80cd194a074464e858b001615dcbc98c8f0afa069460b405d80c603bc02e80bb1b0501762bd806301c215dc02e805f10e232e40308689030232b2030ccb9030e32aa02fc0e100ba077409c8cbd0016018c0668cc90af64dec657857d00c2017c06e86990aee1a54658858b04160afc63785c10e0a216433987ab05f608e40e242bf842a17d42fe86dd199619cc17d82d7034e0a9c1de87628417330c66486990aee1a543858cb50dbe31ba0eec0e100ba04e465e800b00c60334664857b26f632bc2be804101ba15dc21482bf041632c42c589ff03b90afe214800b01c2017409c8cbd079a018c0668cc90af64dec657857d0082018406e805502ae021c1048cb10b160afc40483de857f06b402f95028417015c0ee413980c6037463d841d0272122402c800b07b21a5464280410d3214240eed21b189d074624681398aee15e47fe41178526034a066c42b0ce102161e683ec80c7466c4a3805d80a6002c1ec85fb0d2a529c272400b80ba051c01d800b0b96021426b8cf7088a) (ReplayFast.packedGroup 6 0xdac36a844b132e019c9734553896211ac00d85c9006e26a449689670a37181cb3544b188d60a0c1588037034222ba235c237133a068446d445d9d3a09dc8044283846e0a0c4ce845d08d6006c1418037125a181c1d095230772259a235c6d52a1911762e58283846e1724141803700e601dc16b801b00ea0064069855507be0dac512834f20420634745428385060f7e364875723610a0e00d8037046e19241418adb127a0d3c93389730aaa46e2141c01b0d5600dc9e8888f112620f43b48283127e0d3cb0883c912720e84af6428380364f4444491232a16583c00d834f12ea090e36a83b92a19006e11b8959006e249c4a482b100e601dc16b805f12c6006403c80d30036449c4a680cb1d321d1c74a8545129e50a4121401b929200dc49383a9003201cc069823712b20ac403b82d700be258c03a801b1d1e032c4a6855d02763d5c0cb85552079090e4a584d3094e3a4211ec3992bcd08de11b805f12c61b5411b805f23a2258a033c0750036019a11bc07500ee4a4c1b5823d00be289c50785c900be28b44d7834f006e251411b92a71246222430e91232a1625ec22e82a9075243a211ec07700ea4a4c1b5823d048626441ef85ad0506259ca33866f0cca11744828c7311051176020804525450f7e22e83df12cd117636a863d00ea006c22589970b4a019e1dc91b905d6019c1a1444b806e007403b858903de112a1efc9910507183401b892d2a4600dc1d7892c84874a4c03b807506d608f4121828307be007401b81ef127e281c306844b12ea0e8ca91444b8daa0ee493043df806e24fc31e80790aee1b442d28a07254e224444487bf224655e4a85891d12ea18748a783b923720bac249850106850a0e949803700ee01d41b5823d048624fc02080450b5a281c94292a7123a222430e91232a1625d411494670cde099a121c6ab00ee01e41a78243254e223c41e82830b5a174c37186c1006e01cc00c87592da6509449a80d725d62752141c243069e011402387591fb9090e121834f0c7a0104023875928de41b470389bd08a641c2121c34f006e01cc00c807700f21d6449b85d3284a035c97589da847b172450692930b9228944d4834f006e250c03b807506d608dc490861d28e225e43ac823d24d20aa4933423da526172451289a9006e250ca3889792a161fac3ac85ad047a154c4fd423d907a1a9c1a79600846f00dc0228239055a07049358fce82c71c94310839481bf1814b4540cd84360704881408b819a3af475f84731d75017e2e48163011600dc039804500ee017c16b80df1fad017e02f808b143e08dc28d416380be022c50f851b02c608de15889a882c7037c02f808b143e146c01b807300860114023807702c626a416b83ab1e1249d44b082f707921fe4506883f0c0a5cd4373416380be28944d4805f0116287c28d95931419037e045872f25261d8a068c2dd272d022e2e4808b00be26a2045c0d10a36017c0b1808b0d7a037c4b084b1110d037e06f81a1119d037e28d83ab01a2022c35e9359113a15c430890f70c32086c15687bf047200dc93582430086037c2178041008e11ac45f844b08921a6206fc17502f23c1a045c1630a3603441d5821b00be08dc9ac889d11321efc88382830116281c4ad83df071e238c4ba95890ff5022e02f851b02c60eac0688637055a08dc9ac889d0f920a0c9078239006e49ac0218041008a011c3ad8fd71e12411c7008d5b110e08f406f808b029205d487b844901621df43c58122846f058c02f8237050749fc51242378d86058c0688239006e186411b875b146249d44aa42378c32058c28d83ab01a2086c11c8637006e006400e8a07142a256c30885770c760f7c1c78975046e56fc9cc416381a208e401b926b0a360ab41d5821b0c6e017c38980452cca058c36186fd0c321c0c5038a150c220a0c0e085770c7611744ba8fd11fa610bc1bc86008e07186411c803724d601143ad8a311fae07044fe46fd944a285c50692a52af207643dc87c524c9058e28d80d12cca08e401b926b00be221c9ac889d0f7e55e45068a070eb61bf446740d180be146c0b192930b92248451295e70c3a0aa4a6f89a907be08a44b080d112f116fe30c86af0b7d058e02f85c91242058c9498a2482c7187428d805f0082011435e816312f208a41c689a904ce25841d5935905520d3c87641638d7a146c02f83b10442597c44c910706e6058c47546fd80860f1c57f82f71e1116fe3ad87268a3700dc02f85c9128510763118041008a011caf5846a87d300dc0398041008a01dc311822905ae099a0cfc3b10e99017e94e86b100be010c023912709be0fa4287851b1112067c875841c8a371a84bab441d93ee467c4f1419f911243ac447883d00be1cbc03a807300ee01e435e96852896107202fc76500be067c38180370a36249c47c8937038200dc47c8717008201142df88ae8a37067c28d8915254e222487586fd1222467c893890e8dfb010c023880f123a1af4b41451b80be010c023851b12a2443444490eb2d061af43628a07101e27ba28dc21b0c6e1c0c389807500e601dc03c92a72352224492e851b015a112487e88b48a374a9c44887bf0e06086c31b8713235210c430982450382449c4a6405f833e017c38b851a80bf0b94ba5834b0d72010c023805f13221aa4953888f107a49d427189a30a1e)) (q (ReplayFast.packedGroup 6 0x1f760ac815b0e191f2e30d94408f771ae496b401785ba005a3dcc1fb2a0d1ed69de91488f5f17cc96e47ad8e2258ca3d5c7132ba91e9e1da96a08f2b1b1497c478f8d4e2122120c60b04811e2e35294048f0b1af4abe47818d7a55fa189c14506251de601f9504823b0c54a1e404582060472002c44f00121df40588005001e01123b2c6b922d11d363a690a703163b623a6c18f031a3ae238fc3c320bd1c7688a96088e071d9c88382dd279e17841b746fd871e43fa34cc01902d217dc21e96508d2b3e5c0c28ed68b9705fc72d45c9ad0a4aa437c451f80b2015428f86cd0a1512a60a7814d0dc9031e21884a9018e12022e2cddd08a23dfa2ddc18b030e39722c7c01904664e922bec2e326e9155624c84950c01154e1cd839f06fa0c7635c831c8963207c437447f8b8a482a235c0e702f202d20a9c03902a5112e01c80eb0ee9107637a84de87d306841a78122864728743108918863304bc200841f09b909e6088884e84eb1b3492f42738b1e206c23e42718d621382123c5432e4908f6315883f103a129c97a423784f209dc80a41c19d263a1c13a8eb2832f1ae41c6831882e70f1c83441218d9e12da06bd1670351022e1bd8111069101e6117829e80ef1d84b5140759d3609dc8034073803203f4896921b0e0d019e1a188710689017e00c8055249d011e0b98246808b00fc227840f25bd00662dd801880831efc448871c806f37540c28dba803b4f2c1e4401b8daa474200cc5c9006e01cc00c804500ee08dc00d806701ae007416b80411286287c4f389cd135201d41588a0d124207040658e788083007403c89bd003a01e411b89c312fe00dc49782b1008201cc03b82d700be011402385b72e6a1d5c4e34079808200dc0398077046e0b5c02f8045008e01d403c891b11f2241448a82b10b6e5cd43ab891c80f3010401b807300ee08dc16b805f008a011c03c893d125a24dc48185b72e6a1d5c49f4079803601e404595691321022e00d8079055e086c03393d1112255a43e4962113b501e603a803700e601dc11b82d700361724022899d1406240c1cf8120808308dc00e801b008201e44e1899d00ea246c9428a0280f3010400e801b0b9218b403c89a912fe1aac3038075120a0abc33b40798082007400d85c90086273403a8921250a283203ac03700e601dc11b82d70b920fa411e4043ae1a4f42020c037046e0074033801b0b92250c49e8933125e24b4355862b28c623e41f483990839007e74b903f04f6400a00ec067003a261400f8067006e0074499823713be17244f3805f00364f44448883f0eae278cac889da803f08dc01b80730082011c03b801f00860b5c34a404380ce007411b89df006e010c499401f80ce007411b89df006e24cc00f80438562261200fc073046e00dc03b82d700ce08dc0398079088a134c827401d806e08dc138893d094e18ac2e489430c2610c4039807900ce1114269805f0036007402280770116150400f847f1122207441f847d0ca60f9c2d6846b2cae07bc49c858b1f99007e11b805f0036010c022804700ee01e47f78f2d05ee41ac0cb801f00ea21742e8407580ea01dc9f0401f80be011c00d80451fde010c79682f720d6065c005806700ea007c03b8079216609ccb2b95f110ba0fec19194f509fd09ce01b801d003e011c03b807903de0ff449c90170b1642aa0cbc0470e8e42d2045c037046e09c449e84a700e601e4033844509a6017c00d80750086011402380770896022c9ea81971fde3cb417b906b06d61bfc19395f0832f09cc02f808b27aa00dc11b8271127a129c31585c91286184c039807900ce1114269801901ae006c022847f112220fc32985ad08d657c473f8337032e3d4a23fc613279d11ae01b846a84e700dc11b8271127a129c31585c91286184c00d86ab00e601e4033844509a601040228047216238ac23f8ff6811700dc11b8271127a129c31585c91286184c00d86ab00e601e4033844509a6006406b8041003a007c023807703de0ff449c808b096209cc23d8e2b2032114c2a94273806e08dc138893d094e18ac2e489430c26006c355807300f2019c22284d30032035c1398e850aa71c7c2c594588963172401b89430c261aac02080451c4a3fc423fc4530e3e224441f865308d715f449b444b806e08dc138893d094e01cc03c8067088a134c02f801f25fa0ff422590c721b5112e01b801900e6019c06b8ecc84e311ac0398079046e019c22284d3003200dc06b8045094e09c422580cb1cfd112e11b844b0b9200dc039804300ee0b5c4d482b11e09112e00d82370b9200dc039807705ee112c16b89a90562407a225c44b046e172401b807500e601dc16b89a906d60ac48278a0d0dfe15f4826444b846e172401b8073008e01dc16b89a90562410a138c60900361c4435582710e3109ce02080471d7a114c6e14271894e182431c843100e601e411b8067088a134c02f8019006e035c00d801d00ee2244444881d107e195c32985ad04e611fc65f83e72cf2595c13881ef1d0909ce25386090086011413c827304ee59e469c8d8519c2349c19382f71ad10a0e157957680cf019c02fc05f135e08dc510801b141e017c01b89450b9228b49e88891107e45b402180470b6e496c5134067850611ac03383df006e24fc15889a280cf154c25886490dba08dc03a807700f2) (q (ReplayFast.packedGroup 6 0x6147344939830205fc0be8e50926f05fc0be81831cb90a6614c9308926b24d449b8e35089a388a49bc44f08a242ea49ad0b51c5e114c86c49339b8e11d4714492f83fa08047eb4005881e0012496c3c720b524a61f0803487af0f5c01a4777843a1854bae836e8e571ae42bb86d9277501ce36580728abb0e4439543078d720c1a28cc647266d0ef62ff9210828b05142788518854f00eca69429fa76a5082045d0ff26d20bac11783bd0daa192c1a08349053e0a9c045815501ea157492647118e221dda493c6b9261d249635e930a9247110422188a692431f249ab491f9cc6061479c491d841a06e248dd31322125d7a48ccfe920c60bdc79249179e4a05b47d94915ab4203fa489c17d030a39c2488cfe71c3208ec81c490fa3fe45f2486c0f5010d242602a8057067d241e02b820d010d241670981751e39240e36585d091ff3d240c28e7291f73ca417b906691f31af4b7f48f39616068451f48ebaece3c52472c441088600d2383c6b906c21c1a471c20119e50dce11083b106e5236e16e836e91ab16bc9a348cf8d4a20dc41e85810dc606ec1a59438888f18a410e82b3074e1cd440f939910ca111a45fc647045e0edc0f6936904da569404f82a6915708749ca46178c2e463a40cc3a72322442496347eb8c5e18a4994430d861a073a0c9c2150422098a04dc0fb049e026c0c945738ae60fac40c4699a4122d5435e86990d6a22ac5a387eb10d220dc41e96b8915722ac9048b550d3250a430f8437237a2d2c2b1919f08c6500444e48aba4122d5434c92ff287615045a3968510af46643f54699a24e2d222aec55d02750d961179369076e0d9434c485182321382426c2e328710c6e101831a90970ec49b84845841e50e2039c6af0b864a5ca3b962923061c14214815d00e5210656a8ab71586470452e481f843a18a415996692b45205e0a8971082bf049c0af4685844218b41588607264a1fb444896d10d0a5d5a3e1c2072c350106309853b0082440a3e0c2af2b81160e01e803f0c1a22fa191c6b10a4e1d5c3648708847f00e401e82b3047d09161b3915a80ef0914358852700ee234401c912709ba45aca0685831176260c4c483eb0646266c3e0897d2dae26b44c785af11b91f06222853b094e389c861842301f6134a191c2450a4e1ac426e912722d6503403b85831312260c45d87170ec21cec4be853b11a20fac01c83228e7713242b745838a4e1ac426e912722d650342c1873b11a2233c2938271224e00e401e8a0113b21d841f587c11fea0c5484543238646389a3e0c52704e251a435884dd0f8215bc37a80990979160e29386b109ba449c8b5940d0b061cee46789ec8b0723442c185270d621374893916b007e002ca2a873a8f83379471884f11c511cee2938271281a54f409287c122321ef439d47c18a4e09c4a06953d024a1ac426e873b0f7a14dc22180bd00fe50423dec09902d51cee01f800b0e760c2c9ba473b807200f46f88df309e2375a2c1c5830b0f1d5c2a791288b07160c0d088b28b07181c35592a1034223c225ec4430a6d115636491d08647234401e803b09ce0fac0978ff31e5e421c12f8315073d091603b88cf140901de4688077048a26840d088e0848b09143ae902f23e245f431083231226241c25e884b102e1154893890c848b40bc8f88245133625f44c784bd1096205c22a9127130509168f885870c2e149c3ae86af007200f439d8a0122fa54442f88583109a1f0c122821d12e200fc00595a726e9160e01e803f21fa160c4ab85ad0e0a1c3418793da8e7700e401e82b3047e1ef43e08837102e12f422a912713b1161e8178039007a2704159823f0f7a26ec41b84bc80ef288c2938a23224e01da25ec60511a901de46889a700ee1cec3678a0b0b5e12f450e4455807200fc2188609094e115203bc8d1134e279439d88db141601dc4218841110a161c4fc40778ec21c34455803d007e160c2c2860f0c221ab44e5891f12be01dc1b382cf11511cee46889e50c6200fc005803d0b5a282c2c389f907d61514442885110ae211440f85830bbe18143078611090628744e5891f01961fbc4a045878c6200fc005803d0b0e28ac36183ad0a921cec44e925d0b0a1ab420d895e8b0f161cb698a1c91b7236c50e48dd910a468c8cf48db8b0e28ac1d6938507ce0faca0689f88b0f18c43ab91af26a225044af82b10196153c99583b912ee542c3f687c92bbe4e0a17fc03d007623ec48988ff0d5a0b7417f858691ab00f401f85af0b05234646a81a11329161e01e803f0d5a161a467c60d254e494401e803f117f1aa42c3401980324d32457c0192ee922a600c96b28877006421d48a780324e82452c0192b0d228e00c923a85cf0064173489380324eba443c0192435220e00c92ae90ef00648d248718032469a21ac019086900d600c8034810f0064043486f828a440242fc44f1bc52176816902b08ea3a3242cc37b073121268c391a32d5120d6b9097569067006421492129037062c8c44017807a005a067c0e7019d200638891a8890b152c24247f7807a5d0a3f5c6052be9163e30e968e814b02942c742bf876a0afa161c3c705851e062fb88768d131a943c04045827e01122cdc0f70b3502162038084832f0b940cb411781ea045a136c3b70d1107ce0f9826c8fcf1ae4988431f8d720c7a3f2c6b9296d) (ReplayFast.packedGroup 6 0x3bb20cbc55b032d10ae81881791bf10c062d78a4085df3aac23a9088832f10ac2b0819705de568429942ef85de15841804309861238440b78fac8e7f241c14d80fe860f05e470642ef85de13640ad914b0a66056c8a5873f23ee0c1a443d3cd08c90bbe177842b8ac246f2177c527032e15843aa839f121a0bbc2ab832921c603647b642ef832e158432788870ac20bbca87853285df158487181970eaa0e7c3a885611382193c29385650a1e24a44cd82ef12c22bb44e58651085524a6527839f151e2a4451b8545055e40ca486c56128b9229e4ec8e42912b17bc2fd8462910f438c1694435886a24a41eb465b86f60e6a13dc27b200117f615882af146d16861719154895f01344ab425b92263d1a125c25b04950f5643e8ef302de373a184c17902e237a2174c2b506120c1a10bc2171219099e6f181751dcd09861e38e02832f156c0cb4237846e07020cbc527032d097618a826684a356148de96c0832f15840cb420f849a097430041978c9e149444a819704a20f5426c820f273a098c17486d504c10ba62f785fd04d109860ad916527720ad2107c64f0b9a15940cb83d502b654f412884af229604344e8809904c208a48b1874113b5065e1ea815b09b2065c8ae913a832f193c1ea81970a4a083caac953d12c60f54a9e864f0a4a55640cb820f114e196a107c0f92a75065e32785252ab20f54a9e825105d225740ad8525229604342d0874113b60084a958887115e083c0cb49db82d614c42fd94788b434c1c2d08991804205aa174d53d00d60ba44aec95d12c7119432d495d8e7a229e0d0897a85d3043417488ae8e7b38540bc90928b434c1c45743d587aa14ca272c19101790f5612885a12a1e0f540318531237a258c9e493a90d261a5c35c84e524a915ee84981771e3d1396347855687ab1684292852900c6094432780f92ab6093412e899112ba4ea41ea873d2a1e1164272857b063e06e48f580668e7b03e49d480990aca17dc39e864b032246149e183e1114d168612885a113a314c44d0c5f1263d267e2f69676912b4ba4ac283fa8ea3575c0bb81791b95168629285290b42083c48682512a1e3db22d0c2512bd614c22c9c5b70b6630da128c56104a1119632788952941118620f840086fb4f0c232430782b64afa128c53304a2517431081a72dda1ad43a28741277a5822130c1250f7909461288261060347bc34742618a52452c299425180c60df4130830708c20c0403185250b26267c12844618aca0e642ab86d52372118417585f727524f0c23144d58c9e1732183c37d04be2754292837d00c60e6418384d504a21cf488a425184a211644d043d5abe2595c1ea85a0860f0e64230857b09ca018c18387508ef311343bc437d86fa14a44ed89dd13a1277e311846893bb1ae44b149d187320dac11491b9042227424edc37d00c614a434791ea93b305d40bb8dc493af028c06d49d585c60c724e8c5ed04cd0df6031868f06fa11841cc437d80c60df4272857b13a20c1e42c8307063927461be857b0ea10df603189d106fa1b549e149d180c61a3c1cc46998d322d324b1d1bd2b0a5b0a4b0c963056625824b1c963162106f631481bc939b3f4480d82f71e01272e15982b115cd23ee47d8fec938f3ccc60349c3a0b63c5c17b8fe082930524a7149c18c0e182cb6449bd8c0e51649e849bb98ee31fc63840b7828e02da4dcc051009e012c74149a7830e0614757495780a2255a4bdc9a71756306a4a7c0ed12f5196e32d817d03063e6232dcf4b03123f22257c9370cb6253c32884ae932b26540fe82051ff1139634b84e4934f16dc5da494f929e39d215dc3c7057512be4d3817d03063e32255c4af09562fba4cbc04d132d26d673581851e8126be0c68e469337266c82d49a99cae062c7b949a79f7e06247a2494b81da252a453c06f114d268e0be818703123ed215dc0ed057525ce0a3897293430f64005826104a2503c300437786ee1a7a4cfc73d2785257610b895c801f00fc3b8877d08a654a400792de933b07f41028fd493370f1c81643d587aa0fea4cbc04f009639224cacfdb03fe41ba4c8c0570412021a4c4c9891ebd262e4c58f1303fe3bda4c5c1fd040a3bea4c4c2f71e9d261674e81871c9925fe74c81851eb9257e0be8f5c9037206c75c81851ef924ee49d895e92e300eca68452b829e14aa4b7c0ef12dd196e32d874712e12436029890c927705fc0be8e3a927324e449d818b030e391a4bec417081243424bdc0e701de37f24bcc0e701de03846e147078d9e1c1a4bbc18503123a524bacecd030a3e3a4b9c14d02823b7a4b8c937123d25be0708ecc929703840778e9081af051c06b8122928b252c4a28e3a92db039c0708dbc8cb724e448f465995062f044428bc28bb3196c2ec86588cef181c351867692cf4a9c354938e92c70ac45754961855e2d424afce3d030a3b724aec5d52e62021a0d5c1ab03b5256e20490c892b306147a24957809639524aac103026121be026886e92a33e740c28eda929f06340c28f98929b05040a78ee4929706140c58ee29293061c72f4947830a062c7bd439780a20e5a18bc317027525160c38e4086171ae4185869e9287250c4a2820303ea402a4a2c9431ff607e4811494383ee08141009002928340340fa9024927f05344ae493d840a58da215c6a3069e10ac9e3493b9e7e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b643ec951f07ee07aa65bc6b124c5283e36c8a0e88d3132430d84689633184c582486b90d64dbc9ae8b18909318d41f5884904ee120a2f4c6470bd132d69bf90f08d331a645a84cb3940a297c50841638d6a1d740b14cb1a836195c055842f2db51c2611083b12731171e35c870887eb0fd42e387d8995f0ac4304863084f708841d1827a8dc31a8c370470986ce1c22656d6f9231a4dba383c5ad0e0d0dce1d8837299575aaca2d975688e30e9c41f87c904420ac4b2996bd08e2201a020c21b00811a161d18684995356d4ae64ca783b24e2a652c5af12cd214642882fc94170ec45054ca38d6a13721a4d5bb069132862db9346993f42447b784ef212d3276b1e965493b3191c11ec609047909ce1f5827282c7058c4ec44ed8d8a4a9c3068891111e513442a883d0b6213b443a46778b6619da276c4ed0dc11c46355871099370f644b34c97845e5a7a64ac6410592565a649c3912ed90dce1b996a89923385c0bc90949417597c1b9d10906e50bc65059094837308cc17881b8932346f44c8492385d651ca29cc5391246591217dc2fb2081323e2f885f7086e5722646c1f7040240120ffc20303fd25ee4bd8c192e8a2b6a645c211067d32261e99420990f08440e7409386220daa046c08d0126371a642c5f10bee19e25d5cbab213d320e1d983ad177d0a2614483be98ef166c0168a088df731dc4d18f49031e3cfa378c6fb0de21a7a63fc5f30bf219e2245c48b206d31ee63d818102fa3dca63dcfb1030e3d12130c2611bf131de0c0817d1ef131ce0bf817d1c9d31c60e481b898df429c0c38f9a98c34c6401a4c5f9d6a06147bc441d8132107215dc2010575316608688ae989f16dc3dd445f81f6117caab4c3b829a05047b1445fa60a117a61bd6cf0a6d30d688c809c978f187cb2342f98d260be2379c09f2e561d42374c6f30dd21a7a5dec0fb27512ed603f95c2976316cc5414baf881a4302423c091011e211a5d6c187031639625d5c18b1d9d2ea676a81851f29289e30a8a26974f1a8c9a742a18be60a825d0c6bd27f61b8a5bfd421295219e25bcc17920f92d1636796629157061476447778d621372266c61511550da688387670eed0d9e1b48366848b091496444c7899a131c0434b419ed206147524b37844e00d2598c10d2d012ca6354944c96173c9c83282f71fd510fe30e843e8fa71f4c9634aff8be217dc33d4aeb8d7a0e9c16e96b721e12b9e79d81851cc9295e52b8187030a3aca52bcf770316396a51fca3f030e05f47d94a3f9e8e06047bb4a31885a10a433f41eb83d600d2167c16b12710b3616682cf010d28b630d966094570e8cb68436786ce021a514ca29074e0ec45a74a2997920eac5a04a278c1a23ca512c02b2d210a5614a83be94474aac1454a0d814614e21bbc37707310a2614482950c010d0634b834093cb4bb458149af93ca3c2249bc9371cda06147a1493782fe05f472a48ff926e23fc0c489ae83ff07fc102894322d23f3a3c8d3e714091e1e506970081cb03943c3879112a903ae0bb8944800b03ac00248358c5220d2105c3c7041528860758b368a57051c29549678c1a259a0a2c40b028901ce30c80728f83182c3e044478c12111a50ec09f2e55033e0ba80ce941f0edc8f44955827e25524cec201133925360a3894c853f084c14f430d84220c321bac6cd06e918c6316932487030e0498e42738c6209ca0a9c0e702a501d61e38074863703c418d42e185c2062c0c38e4a93b75d346ed43af9fb207ec7f642fb93b6427215fc2fb057e0ebc1d48bce9293251c4a4487d874a5bda0b9c17310fa41024caca1d21ae38cc22790b89317262c0bb89948b27164c5074a1fa32646643734a1b94363ef250eca1d1c4211347154a1d88a2114c85849f5828e047a163c0ff13e90b1616382c5010d243650e890d1e352876486816d1f590c1e183908c94373e943288fc4943353fc3a848e591ca14da50bd3f90cad2856302860b11e50c0618088f28bbb00ac0db85dc925324a40c181891e8d284e07b92d4806f05e401b4a119bda38d40b78fc6941f2ea461d4991a75214ca457c991115d11ee23d90c2941b06340c48e60941705dc7904a078c42504a502cdd32cb5065e0cb8a038a9e14c42fb91d69403058c35a839893ff00c41f2416382c60e624fec60723c65d5a4b6c0ed12d925de4bb95cf1eb5099e6e889fd0312099a4fec18d031205dc71d447b88f63b2a4fdca8d13f3129c54749f7a4f24e0a4fad4b5010d27c675181851ecd27be173831e93db3d740c3904093d30a6c96049e781c2039c6e349e582ea38024f1c2f1006927864f08f3502e23bd22c5c58b20ad21f61e1902487ab21f41ea817102f237224f0c16d02ee3f1a4eecf9d1eba19447c7458ba00a162c82449db8ca242a24acc9db02fe25624edce6f02fa395a4ecc6af0e5127462328b3093830a4c8a142e989b20ba24dace011c721944717423184623edc0c38f4c846306041184495892a5dc24b1c17f1d71257e86c90530ca2437a4aec9b502fe05f4729491f923e39dc0c28f4c84f70ac4403425b84b609ea48fc17f02fa3982489c91f02fe05f472545cb92be3e9a13dcfbd02da3cc212dc17702e23bc211bc25b1226172a0e0c237038209ec81d49579e1205b47d349299f8605f47c9437d830e062c727406380c60df2486c17702e2) (ReplayFast.packedGroup 6 0x5832475c8eb0f522dd42db8b7691d72dc45b68b6e845708ac59b470d8c2a2c6237dc4d1099e1c322bcc6fb031e15e2441c88311d5336e30e8cda83bb16b42d981dc9ad7464cb2f8b4e9ad328dc4928a449acf43b48ea4d63a1fe2d3a6b0c39904ba0e6a6aed5e52ce50d66100931506b1220e2a3854917fd1c36441870c920b1ce48ea8549156d23ae60a854518110666475819912093566b728bfc9aaf03dc926400b8016451a2aac00b0aa91f3600587cc8497002c1254d558016596223dc00b08f5354e00592be8de3002c378428980160a22185c00b0615354600597168dd3002c3744b4580162d12107c00b041d117e005845e9a9f002c8e7443f801610fa1f6c00b07d91bb600586ec9a97002ca054d4780165a021bbc00b06ed0ba600582e89a8b002caa6479180161e4224ac00b09290c5e00583168137002c04d4459801611626a1c00b27cd350600597128493002c1244d3f80164eca38ec00b0e390ad600582b48837002c20d4d3d80165dba69dc00b2ea134e600595389a6f002c9ba4d358016446a21dc00b087534ce00591c68fdf002c3f74d3180164ef2697c00b228134b6005965c8c9b002c3264d2b801644fa694c00b2ae1349e00591ba9a4b002c8ca4d238016554a68fc00b28f1121e00584868517002c1454d1d8016549268dc00b27810c8600583208adb002c2b64d198016458268bc00b2229344e00593d68d1f002c3474b7d80162df2686c00b251933ae005916489ff002c27f4cdb8016453a44bc00b112d1ed600587b48c03002c300469f80161a7a668c6072d9532f6005944299531ccc8fe86c5157d312e3038613154d0e06005838096cf1904b6644ed8d4613b22bec00b0af906660cc8cd08a17002c36692b527660d6c2854b5d83163d82511d1bf156d28662a38a91237e2aba4f3c26d0a4116d6b278df686a71afc1a985b50dc5097630e82250592097499c45178e6e4d0c9b2851693470b8c1a2491b8c6a18bc5ae48958d7e16cc654973c90df1afc2f748058db651822bac00b27ce33e448f43238d621b242ba873f06451ff6005928e8e7f002c0ac92e30de11c260059479257d19ee03b92288ceb465c29045fba286002c07a8a228beb0dec40d45ef8c4e5a1a2c9c91f138208c22bcc6fb0306268c79f45778d7a5c8a28bc6c516cd128e43e83b314f111ce005945487d315242a38aae879b33ac70e42cb8c5218d455a42bb8c6e1c22146c637197902ae05589e683ff16b40ff401985ca0062116c28d0e7d08360a383e883ab102c43740a994322432030c14d057501761d9891a8017002c16585fb1a1a0182005c00b00c2157c8f7400b80c215dc2bc822d0bf614c402e81d50152002c03085611a2e17d42f7867500160f646c688951a2615dc6db8da50b26344c0058577089a346461c8c3d10461ea440284a31b3507560308d130bea17ec2f7857703aa1734686867a815301842bb857900ba083468d856b015208b628e822c815336bc2fd800b1b42103c2fa8d9709360f342398c4b0c9e1d6425c80a910461ff42a38516989736842398db11896344c28e81970ec5312e00583cd1a262b6c66d85b11895346e2b08db2841b002c6d0840f00ba344c01f85f50bde15dc0ea85cd085a19ec32787592a425d642b080a91ade07c41068daf029a34fc027854924ad346622684ba896f086425b4d17889a369205dc06d0175345610994389a27149c030430d84be0c32688d3510731269608887bc84ab0954a154993932626942d8899899af0b8c8af8cd7067d0ebe7ec83af133a408a687d64707c9335e36c961b0639131e2638ce49663335c81d47cd8bf217cc59842c184020b043e683549a1725742038936991b43640bc8e2e928332344a04d098316060473b4d0780fa155c68249d783a6098a2aac6010aaa275a573cae702fe05f4726434986920d0a682c33f260207ba681d0a3213e1b7c8314cfd914e062c6e64cdb88120fbc97b84b8914f336c4534cfb99fa33ea680c23712ba11344ac424b8cc2092a4a3c9471d6d33fe79e81851ccd33f60c381811e7933ee7b2817d1f5533e606d96e901b133de2e9867e99eb19fc31d85d299e74c6c21384de92b7105c20a895a99e31ad49724c3b829e30ea677c02b005e5b9c05e4ced8aee10f49b9480f821a1ef2372c6bd284e1b9213ac80f06b609d2675c1751e4d17762ee81ee99d308a49824ce79e1205dc8294ce58be649f2671cf03203a0bdc7e94ce18a160d6c26e41b7836e593266fc59f1b21336e0bc81771b71335e0bc8dfa991f17ec647496192c22b6a284c6930a113356310861f2b4111ee27d869e88ef11ec23984771d85104e66b8cd521aa104c8574cd7882a335a66cc03b007a3be266bc40f082e42da66ac411083242ca669c04d0096393a668cee102ea37622eec1b50bb9333e82e81771e152db62d985b716d93336b569616999710543b94cc99e320bdc7f1490980de01b41b58908998f2804a8840738eb618ec03944638db216b40a5443398120fac61341a78c7e10cc3ad85bf034e092c94f40c3818627820b6c16d1c85030e06096e9018510e697784630872454c03f912e998b33140bc81711bcd33167d2816f1bfd330e661817702e23baa661d5f31e2133060bb8f0c997f0f541bd8dcc997b0eacb2f917524c90ffe01983fe99731b1c3608c8083d7)) (q (ReplayFast.packedGroup 6 0x38041a59541209e01940c38d5f1ab60f2406787f88293546c81b413b83f20c9c80240cf88a2033c4fa88210f1a12cc25d877f0c562884058860b108d042e0158d1312fd0406015897f021600ac7ae818920aa25fc2e5813702024b0c4f6837b143a3c240819053204a55048278065013e11b40268a5d08a22da44a0834d13d2549caa341378072042e6898e00820300ac7ae818920aa25fc2e5809f08da29740d4879f101a4094aa0904f00ca013449f8fd70f46014c4f6923d127a07c44a09057036a0a6c4f4876503de337c23783390b12412468d83ef079600d2032c4150812103c8289049208e011e24b84f725dd00ae0159055031a060c0c78e991f4e4104088809f02d60dec81b402b80ca414401584e70a0241246a18f0900760404205805114ba011c3b9410181de039c070904f1c0252cc74c4047805604040239025128224bc3b281371a31011e0aa8d3f065a0c9435c900503f2415c37895348057040402a813b00f6011c827810b091e550406a802b11c9042e0329051008e413c0a4953d020204ec67381551e120cd474c80e10316410419b894102150526208840b208e41241e993aa8217409401d8a5d012f477c91e878d041a48a2023d53d1e1200ec080813b02aa01948288a5d01de1054023802d02160cd474c817f03163e9c82083371282025c13c92c319ce48f2085d051082a03bc0aa90252a7a3c2401d807b0102020c52e80d301aa11bc24b904921ca01440858337067a05cc0a48205125e415c3b284f30ba505260778f090076386c91e84452a7e26ba085d04900a243941379051082a40144a087751f961edc32781e125a6162a023c101027601ec02a8047208206040c58fa71d32027caa792d503d200d2023c06520a21054077810102760554812953d1e1200ec03d808100aa297419b90051282013c3ba877123be1edc3d1877d0f1a011c74c817f1f4e025c13c92c319ce22aa04bc0ef1e1200ec3b8877d1c0226bc6c79052808f3c2452e810b0056025c04f8e01135e3e9c9c980472c2608e47eb82f5039d042e069803504de06aa080c06520a22974014810b0222255c7d3817f03023a64820846d0292123c24b904f209210540288329067640940858f09020200bc1f694e303e2074c497414982223e9c0bf8e990052019406a80f70add019652e8a731542019482090252a32542427c8fa7006200a4080810b066e05fc7848957200a250474c804f08da05249ce80d52a8a380407b9049209e10240a9845120a505262478497209e4124204814888db037407780d5091e413a032ca7320822a840ab9055031a060c74c8fa702224b842368333066e0ad46898e0101ce3c244a09055031a3a640c18fa7013e409470089af00ca44cc9614065807641240288a5d035248f43d08c3f081a101c7eb905700ca411a550ca7306524102539c181031e3e9ca8c905494bb053c0a68141028e41448128f5d1a723c22455c8ab1a263a62455c0c5031625fc8208329204a05340d446fb91563e22157c21b055e18c231cc23706f63a9a285c6392659138e29187610ade148c366876109c6348437d44e38d9a148c52a87610d625c2428586b10d9a148c39f84e294b7015448f4a598d9e1d84b844a558ec2149c39d4a538a4e15ba12ac0f904a928ae1d883a31539254e291819689e74ac46a240858812113c4a9808484eb350c13a44e989e613a47c844eba19613ac7c349f7874627dc5154a5189022074b8f4241888e0902527c3a70bcd1f6630496028caf189c33b41eb8fb201640f542418c52182c10e881f05661fec12083c90cae07f420b814d02a5179e575850f05ba179c3eb86a7069e2142499c9331541293635186bd10e5292e62791d4926706845f848818db258a22f5c5710b6e17aa0e8c54f0a6607443edcc5909c11486a28893314c2153c44085210daa297499d94231496296cbab889110aa29542a296ab14b2190c11e91bd14a114865258a5b110224cc53081970fb62954290875707be294c2a2854f1a22425a525c93300362982499ca4f2676220452a946b2395220620d8a4f149a292c16e933b284612142a594292da614cc5288a6102c2184c1d392ec84a3198430040c391021ad4128872912660e3c392943b14e6188466a80c294e7220435a82510e5224cc1c78cb29267220435a82510e4a18842f8943b0a4a14a428e8531224e14dc04e83db2d86157caa2935b07ca287449a8c8d0d2a06840bc893317dd2206904851d0a4e35bc35a82510e4a18843018729287647c45b6888115862aa42a38adb0c522b345228a990e66111c15983ad113a2a1c50f87bf071e16b42328a73279a55e43ed488196da14742938d6f0d6a094439286210be21ca4a1d91f10a4a143c29891270a6e02742a0855f059605846b488810e660e3c44d889909460f6c41e910707ca2ddc49a9725154522066b48925113620f48788cb51ada29b44408a7096db14742938d6f0d6a09443928621287647c42878ae315be29245568ad1153a22062db82b328962db444085e528c935a654b8a992e4a2a4a65aca45146632d46b446e58d4e0d3c3724d71aad62a8a6b7c577158e1b045714d6d94ce43c45544b7795b62a1487887fb14e20a5c5214b71852e28f25b6d44b2b362202128c5610d6a14941288b378a6217c42998a5f021a249c4574b198d96) (q (ReplayFast.packedGroup 6 0x23bc029805508da0124473847708fe0e54167801f11de18840a88059077e089487288d90c9a23141f5851f119511fe0a8801f11de0e441db88ad117a01ac029805500de148416882ad122511de02488e705b3015c02a86cf06c2268a167c753123d012602a805311fe054402488f70e8e247a024c01f11de0b3c1c788b900aa014c47f8541117a05441d0804926ca247c44e889911421efc41f91070ed20a5c45680250ebe237a167c6dd117a01b4035805300aa01bc03888b506d60d3c573415182a2008c010805300aa0b3a0a8c01f11de05446a588e682a3007c47786ef0dba242200fc06b00460084029805500de007c47b847711be11fc45e83ad2e3622643b393d1116e054449c816b260e22b416c82b305c1054645e847711be11fc00f88f7075a5c6c44c876727a222dc38b80230042014c02a815102d6247c1718d370ec5054645e847711be12241bd848102a243fc4584489917a11dc46f847f003e23dc1d6971b11321d9c9e888b700d6014c02a806f2ba222b416c82b31225120623b801f0e2e1d8c45e88df08fe23dc1d6971b11321d9c9e888b70d7211ca23fc01f11ee151c2a488cb2222231223bc05900a611dc94d88c500aa23fc011802102d6007c47b847700ae014c02a926d0a420c5c23ec37b1ed911de2a0801f11ee014cac1854b118a232c23588d908ee472c45e447787d6007c47b8635113a207423b88e714aa1d84460843108fa12945294477913a2154ba088d288db01640298055126d11ae02c805705af18ec9c5401f8a9e007c46f875900a601543c3401f88d6239c351973111b21afc2d9806f0c9e01c42ea86270c0e01ac02b805300aa22f4236852105ae0ac40a88043286a007c3a088b70696268a236c46b11ce1a8cb9888d90b6622f43f188ad0c4e015c029864b2d4e0aa433b446b80ae008c010805300aa1d5c1ef846d117222f423588ad02a222c432596a702d6164a0a8c64f00d601bc13782b102a111b61ef88c50eae1b24029867501960002235c46b0e2e0db411c839b0042008c02980551eda05ac67d87472d3911ae47b84cd0c4a18bc44088d8880f18d426643ff8c2a067c29042758ab246f413a43f1a7b6137c1ad850487df04544f1816a87bb11dc866432d81960cb21e5c2ad14850d462fe852085cf1ae4173869e803b153c8bf97690a9e1d5c3ac9127237a0d4400e8c53188a2fb456d8609094e438c5c08397ac4e594a00ec54f06a246f48938759072e2e2c5f48bdf17b20d3c30484a721c62d0caef9653056200721cbc54f0a620d442998161237a449c3ac90e32bbe0e5c1a787d3258e06ec89187f307920aa4576839927910e5e5db8ba3173e2cecb13970486a3153c8de91270eae5b646178bfb179a301c8718b5301be307219ec63d1a550cce31b975e865b5c14258862b0862129c240427584ea1c3a192c5490c6a032c528431788de036c3d3430d8cc6267a13cc6290c160acc10e8735103e219465842418a0e142436b84dc841b053407688e283df320c5fe83a517b507a64d389a883c346bc29041d38402081432a417b92c63eda0bac2d30055055636d869e82a71af452741499aaa351a0a1c52d062d04c635e85e682135d2438c40bb8d6a1f6c29940ab968a0e52012c629074e0904a1640118d261372000cead00da01c4037806b0022077c11c802100023a7c02b8e8900aa398401180252a3a0c3412c8e451d0200ac0d680bb020e0bd4055836a820f01149d3886c8177000474f80232a3a39140bb8ed68023371c036801105ea01bc0008e9f06d6015401080ab8d9e1ac438e891e8023000474f802300223914964830f1d5900460088055116e1ae40008e9f0642206a008c17b1dad000602a8e6102aa054c0008e4512aa1e4c3c48045002205d46e3401182a6000472280551cc2055402b89551d121e643d8806d00d60084037807103be08e49be8e8122723ab2000c01102aa015c02a8e8903ee39840a180591d8e01ac0108335017a074c22280ab0f322024098800100261dd41ee8ec10dea25ba055c0bb00d60044036807100de077c11c815300ae3a243d8937d1d020c54756401180b23b1c6e381d30072054c0aa805700aa3a240fb8e61028601647638335015605243b697110022004c0838109101a1ecc1e383c307e239dc4b28ead1d7216341bd81a113ee22e20e9c40708163b0426b8ed082a7009403782f502a63a040e781d304be3ab20e9c06f05ea00940a98e81039e055402b80551d1207dc730814300b23b1c6e3803903a639144aa87971d5a094c01580e9072e52dc76d415385ea054a0e9c2f50175055602a8e6100b23b1c2788ed100ae3a240fb8143066a055476684091dae25bc0d58e4509ae1de476041ab820605dc5b4415580aa398402c8ec709ea3b64278855f1da1054e03680230b45054616b802a829307dc34d413b882a05443ba404f809e4b2a09bc15b25c20ccc15a410b8842337c2cf83fe820311fc20040cf8f460d44417408f89124bba032c6b91a7d00ae015897f00ca344c700817920a5019601585cb12fe04dc7ae818920aa55048278065013e11b402689ed14ba357c6ad8101019e414c91e810b035204ec70087a10f4a11443bd881108d602c425984bb0c160244047960b0c565672067c02b1eba172c4bf818920aa027c23681010216414c0a48f090206) (ReplayFast.packedGroup 6 0x18e630582b12c4e573223cc60b056218b432486430e8a1d0c5578abf1a9240f42d9889508f2567a319c68f14d510d656186290aee10d456285fd009250b453f88690dfa20f4b7f8a6a886b0acc3058efd112220fcae68abf2c5e5cb21ddcac3086a2b141dd8ac72e5a17f62d685b3279a2afa1ddc6a307764c1c53593d1069e223c41e9611157e283c9ea415189a61d740ba8a3c80331ae454885f505ca4c1c1c695d10742054444e91930d76346c8e1801882a317f454885f5157a18141c682e5107e0d8436790ff02a2327429045fd952217d455e8605260e0e841c682e50e5e2b0c6b78a4a8beb17d45628a7f074e0b8c5268d37158517d653f8a91052e28f422382791265179e54783eb152917565718ae515762b1c56f84c70ba71cac56c43cf953a2b9420d851d14ee2b44351834f254e259c44783d90fae20f426f96ff02321a2a1a9c24128d20fc2084d6ff25a243ca04ac61d0a5214942b282cd0cf1005e95388892246581c447883d1122497435483a30c1a042411086330b620d4c40089672b1602541e7801687270e4c2df45cb85920894b3a45c78992295467a96dc889721a43e041db83b61edc22545b9a6d205d22d1c38f05ca233a2cfc3ed14c5164e2d885b317c916362ac8b3e8b1746344924559834214820bac64f056605d229cc1970a5b1d5c2b4405382d2014a291d6ed0a3d078e0f18c708a3f1ad4a1d80c309c246f488c8563101e2f1a286ceef122d142654e8a6115162b8cab18a768a0f141c29042d581860b52283c2250c991416193884c89ef0eb49a940678d2e1a4cafe8066840f081c64544d9844e0bb4b0e826489a71d749b044b18a46159a024c629009106fe35286bd074e0b741a78aeb2af60344b3884b1029e1fcc43c81bf07925bfc07685b91015131e3518caa89630b741d3976325151276355861325e511fe2d6846ba79a1482234c7f100d110ee20a8419218910d61c890fe87df561429985310d3e029c00042f3a23205a4179800087bb0ac4015400180020fba173c00105cd08ae000822a87af000429c43798002171a1b3c001098d0d8e0008c60848b000412242d980020d9a166c00105990b1600082c4858f000447242b580020b1a0efc00113dd072e00083d6814b000421a408780020292038c001106501be0008d728033000400c406d8002072a035c00111510166000843a80af000445240558002228a029c001112500d60008876804f000443840238002456a010c0010069007e043800180b2007c036806b00460084013805300aa01c402b80010ac61584037816b046e077c49d81290d6a0a5c89783090e46343c26e41df82ee007a037c059000215842b18057004e01c40378bc719e101be036806b00de01c4b7681de80af0164011802100a6015402b8561056a05ac48f42b5803e0ad4a51807100da01ac03781df0c46016402b855f0ac20b6417884d72e6d0b6602c80570ac2014c02a85f500b2015c2b0847e856b016402b8561003e008c010805300aa247c40d91331921015e00082b500ae1d8c036802304e20b640944001804600840298055123e000440d816b030a0dec7b742d182ee24ea15ac54f00b3449c02c805700d601c48de84d30acd01668de91270046008402a805311fe05ac168807100ae01ac26982b5004202f41bc84d7166e143402c836313290de600f802100aa014c03580bd04cd0ad600f805500a6149c4e488ff004600840b58057138a01ac05e806d04ce13643848b370a1a449c35d89cf1266065c4db86070d4615144e9862b289901660298059093a007c51789eb0a760f720a8c2b522a9015e0a8853102a211a41bc84370a1a015a234c05900a64a6a0a8c15106f3008c1bc802102d6014c02a84598c72295a0a8c02306f200840b5806b0a5e014cac1854b00ae11a4674973908b218ec258846b13e61b0c0a8446b89621b140a8c01f00460de4010816b00d614bc2a080532b06152c282805708d233a4b9c84590c7618942588733113a21540d089991326054202bc01f09ee14ec0118379004205ac4db846b09ee007c29d8933004201ac05e805900ae014c4df83eb24da24c406581791b811416013807114aa149c35892e48963007c00d81a113650de6235801b09ee007c0298055046e14ec25883792232274a258d119137d0de627b801f00a60154258850506f20bac1c583a1046e14ec02b926d00da01ac01180210d86446405e8981126232fc0949689071a242a1bcc5050962014c02a83791271141625882eb003e01ac1c48ce9061112c6282801b09ee1c5c029805512720efc258839a8a0b006c00f806d00d6014c02a806f00e224e41df83090962077a27bd1f11356068400f44eb8c52285a13cc61f04f113a627484ea89e71af4aae44b1844a0b2432092bc89131a8c240c2b113f911fe0298a5a88ef248444e44758b66501a168c6d507720b42236c475030a3dc2168c2eb24710b3e35c8321109905462a6854b130e22144c640498e6a2194338401f8092054400f88ef0d5e1d743944151917a05441d0806b00a6015403788e7059e22e41db83b90a4223dc31b86bd232222743e4846d115a0b4415682df12ee1534462446d859e22e41758049003e23bc036805700aa01bc14b976d06d659f2167c36d0092007c4778023004205ac61b404982a2008c0109133003e)))) (q (q (ReplayFast.packedGroup 6 0x7b40d38ac3009216b443986a10a4e5bf2012c3ad0c525d7c02481a7004a0eb4314975f11321d9c44e88550f7e182c15986c50a8e13ac20b93d1254e0f2411f81a3034a08141ab87e1104a17048ef40259132441c44e883f0f921efc14183ad03da01242d681a7056608e44768ae1004a0a0454482df02861acc1cf8a75159e43fc13c41438472050ca8785b885bf0bac3678345124607641db88630a410a0e14183ad009216b415983c906961d74a0f4283834e07b42bb80491586151c2d6846508d60a1c43f8ab703b24efa13cc2830a4107b602482df0b12119402485ad05be16bc0f68375159d07b61d682df236622843b4804904f216b40d3860b05664a841e486a1069607b48888ab685bf0eb413c80490b5a069c159862907260e541d182df0aa20ec41e4834b096207b425286a124850ec631487f50fe61d9c875976525f50e8e02485ad034e09e41ba8392872b0e8c13c839514f90e8e0d380490b5a09e41c98629099a0dd416f4395834e01242d68279197a0e4e55b934915a90b7e55c934915ad09e613c8521050f46fc8ba82de84f309e402485ad279a0acc1d691bf113222843b3876906ea0a040f686a125f62b3c2d78ad685030d2c1e44279809216b49e681a715aa1b0c30582b30a9213ac2539429155107b636697968093182c15986e710ca43ac8df83ad03da182c15986e710ca43ac02491b3224e29f445f8ab284db058c557826d157d07b630582b30dce219487587c50c5214841d5821b2682063414041a783da09e42db86dd034d09ee9e68ad684f308e4327872f0dba1d8c0ba85b30b5a4f3456b83ad149907b630582b30d7a0eb450f41a7834e2a0422382791545069e35e860b056608e40d3834b069e29b4175838f0dde168442683a11a86456450f83450db211920d3c6bd0c160acc31481a714da1a9cb3294350a4216b444341a78d7a18a449386ef0c3e0e845519191113a20fc8e49127156102ee0d3875d0eaa1d7c1438adf017629243058ae3153a0d3c53b81ed15161bf456885210b6e168c22541ed8eaa1d743af80bb14922b8c56f8a9d15a20d3c53b841b158e182c15981ed155a174c31395cd2b8e21a41ec918b23ca5d0455d41ed8b6e15c410e8715069e29dc30582b30e562b6431395cd2b8e567c43384492e8d069e3aa875d0ebe2a7456f80bb14920acc305828704f6069c0f642878d7635bc1f6848484f71d743aa8ae30d4a2b4205dc6b515c62b7c54e91c5052e0e4405d41a795c62b7c0d38ad10b6e09eca1a41a7834e1cac53b41a795c62a2c56f8a9d05ea14240d396ff286a21ec2f2910710fa236a13dc62b0c5a279c55d41ed95c62b7c9c88ad90c4e50d205dca77069e1a9c0618a8b0a120b7405d8ad92c2221ec3ea885081770e5424293cd21ca108428c80c3092602ea0d3c5ad279a4e42057c78d001a02ba0a9cde5030a371a068c073158e034400d8ac081a303440398ac714fe054c56181a71522090c1d18a3c834f01cc319415380e62a440a98521158e065c32782b10c79054e29f8ac681a3192c039c163158207b43af8072815718dc2904073952202ac5618163158207b430c8a7f118e232403987270d722af40df8a6a80e701cc0f6816315820e5430c86b90e4902ae0398163158207b405585be80e7058c5608a7f03da054c31f8a91074e09ec03981a70eb60e4c55f8933098629ac36191b3157a34f4068889d0c1e1ab4290925d28f64cf42e5427b88de18642ae850683db09ec0f6816315821fbc53f8ac50a42067c3068abc84f7058c56081ed0c362b1453f8a3d0c2a0ffc3208a9107361334203862f155e2afc25f827b0b864a9433c82871a5509ee53f83a70bc61a0c56185770d464f1c3488711279a223c16d8a6b07622af20f6cac512662af43548a7f03da28f497d8889224643ac447821d04f61484309816315822a441cd83a7099a46d4250975506de2afc535873105b64a649e68ac3076316b446741ed926609ec2908abd0d52184c0b18ac114fe2a441d391b5254e2afc4489299279a07b492e8ac30b5a163c0dd96b084f7184c0cf8a7e82c710945358a7f02c614841dd8ac50c9e09ec55782dd0762088406896d10d761b0c2bb87ed157e40bc3228a91195e24ca1ddc1630a4229fc303819e82c710945358a7f07762b0c21a8163158910d654883a705ba181c3558479106a4bb487581610a6a28621ddc3bb14fe17f421a8a6b152217d635383a7069e1e1221ac3bb084b17d454843bb8dba2a441dd84351479054e5578153152210942bb864912662dc432ac3a7043a43d2324ca91074e18d48c88899220e0a5c21b8a3d2c5614da0a9c36d14d6054c561875b198d054e35a81531521157655785770aba0a5c535455d95224d6444c91072a16349c53f427b8c962b04324846f04de09ec1f48a91056200ac19682d30aba24ca324c75d15222b0cac98abc84f719245628a91019629fc13d87c7220e542c53585f50c9748245634649819629fc54884790f8a09ea036cd2500d918f63ab802b0c734f7407e856e88f322249538abc84872b1c1218a7f08f218ceaf48ac684872b14319876710ce223c41e86a30c0e08a4b0a83b9048629ac557834f0c56584455f95752c1e1482319c607278d11e629095630c650e8e36a852104420e8c38a864f04720b4c0ba84790c722afc34287551589) (ReplayFast.packedGroup 6 0x1b2c2f4873f2e110816363828104e507ae2b1852704e21b3c0b180df153a078457286b1011618ac09a8d0d19d607ac1f68a7725920ddc355892d13f9058e22281630a4e08120b1c1e1011604d41218163158a467cbb9889d15ae20fc365823d0c8e1484b828a9a848715240454163811604d4367824302c6347c53581511521090e29386b1233e227441f8cd10b5a08fe3858d0d04e205641828d52840b1b3413886b11a86338206fc0df12a6153c29641eb821e350c0f48c7b249a027c03d870902d5037e2a781e1011604d406f820515c21afc0f583e707d62b1428e9616840b04d404581e101be16241028a99047e4494561423f8a8a0cb4b0f42058b121cbc31586090b661afc35181eb2c060f9c1f58869107a1b8428782052486585c1218a3c840b449454841eb8c1216cc2f795b52c05037e06f944506ae2a541968545224a2afa06fc1eb06ae18ac06f8ad515ae122454a40df8da2190c9ea83a1040a0ac454c80df152508161108715086218ac30491c90c62219c3f6868c83d718ac5448a8714f257a435184810a4107860ba81430eaa54420bac14303d605d457191c503c107b60128a4483c329140128a9882eb050c0f5808b026a05d40f086b5047e009400c885704f1078635a976d047e00941d393f711e505d605d951082871ad405bc26d03d6022c09a80b7028648245714143886218ac30480250032291444e8899052e324c41f910711162a1cb82865305ba0e9c2d6837102c211ac56a8687287e2b0a05bc26d011610c431581350c1207b40ba80190576227444d852110aa20fc3eb91c90ca60adc15c85ad0b6616f40a181e1052e02dc9e68a6e816f1af4353834f05ba206405b82fc83c3006444e883f004a08145204175886218ac30480bb0e4a18840ba8a4911e6037c0f041758e2a05d410e85eb235e2b420f6c26d011604d413f80bb0e4a18841418a8b03da28d2141c0bb0e4a17b41c7828305be482456842df8f1e4d5453b42838e4a18842f69355149109fe3158609004a006444e883f2e0a47243298521055216b42d9827f146a1a74520427f99265cca13cca81192623ca136c135011607ac904823f953a152454c8a9d0d7a10c430496f909d6227411f883f2d9616b42d993cd152908fe1a8852119260aec53c41eb83d61d7452941eb8c9e11148f986af0a4e1d7422284e10e521ddc48794a92dde452a045c26d1572022c9048aba811709b455c808b156e08fc547408b81162aec0f5808b04da2ae45478abb052e09e4534408b84da2ae45478135050609fc1dc8b2b1476185c434918b0e5e0b7c04588bf03b2586455942df817605d213fca8f026a182453e827f072e148213fc26d15721cbc13f428384da2ae4314862d1576148413fc0bb235d09b613f8ab7151e0a0c16f8abb04da18b41abd0e30a4109b613f8ab704da04d413f8ab70c12194c43383238ece43ca16fc26d2e590a0e13f8ab70d4618242a0854f157618a435e944c84ff09fc55d8a8f02a20a0a13fc2df04fe1d5c4a992fd0d620c8c66642df8a7209fe2a7827f0a822aec8e988990ece4f44141c57d14d10a062d6885284ff152c5574135894e04d455d84a504fe065c2a7856684ff129c09a864f1576121436983ec84fb2a3c0a8d3d1231a006209ac135094e129455c8151156e09fc13e8aba84ff1d744a9856e84fb11142538ab902a22adc4fd823f8eba0094a6c8a3a82a3129c55c815114d208fc54782798d7a006444d883d2dfe09b62db8ab0847f129c2228abb13f6281c5348a3b0f1e2ac20a8c4a7157211140a880bb15764cfc51d89fb03db46bc0ba4151894e2ae4222815083d728ec0d38a8e82a30a5c51d81a713f504d6253813513f24f44534872b0afa2acc2338ab6826b129c444876721d604d45474019803214840a883ad0c5246cc8c886c501a222fc55f4151826a1d9c3148151075a4644340975682a30eb48df91b3003214840a88ab923822b5a0a8d1d52366139c00c88410c521ce42a086db026a441c357841b2b6644441eb8a7d2c5a29a200cc135220e006488881512a1646fc20d8a6882a3054400c911103d9054600c9111075604d43b38629120a46fc20d8d4b14d24f4455c4019a6b21b141d591d5026a1d9c01280d1158628f400c84d314d64f44562413583d6054413c813510ce1f1c31483ad23aa46cc8c886bb047e148415896530bb2178430285ad04fe0764a8f8ac8847f151c237826f04da32f442041eb84f204d44338629047e08141d681ea84f30eb4b8d423f8c1215048df823e82a304d4433862902a207b41d38739236615048df8ab3237a08143048a9e847f46f454f42058ca6594c23f41eda37e29f20a8d1110c521cbc0f641358c521cbc09a815103db034436284a323210546888815083d746cc8df8ab282a31cbc0a884a32e3505468df8541094a29f41d391d502a104d62528629075a46fc8ea873923664644baf85410d7604d4893815189622ada09ac8670f8e009451e8aaf04da2b0c55f8229087a19141fa8ced0a42514c24d86030562595406283f70b5a09f40ec8134828716549e688d68093149c359402583da18a439783ad004a1fcc1d890eb237e46cc8c8975f04da35bc0b18151158900961d681ed009216b41598283004a058c56283c90696050c34086c3106a2afc2a083e921f205a40b381ea8287)) (q (ReplayFast.packedGroup 6 0x61c7d9829b23ea3ef41e381fd01ce050402680392e2210547e0801305d100a61479142800700c402383d50612003c1878fa9062a3e7c0fe82f51a863d1c6f580031f7a00a47e082e900263e9407a8209051e1b64a7c401383fa039c0a0804d00720f1cb8881870812105c7d98fbb1f8a0a6c27d810a800700c402383d50612003c1878fa9062a3e7c0fe8d431e8e123c7e1848d1f7613d407b846f1bd6039c0a0802900063f04206815b00263f12018c04707aa0c24007830f1f520c547cf82f51bd6350c7a38141009a3e8402d8fc105d200c423780851f7a123c4944085810a103c26b8fb8810b07f4073803900d21fdc41480ad096500c60d68f4703fa039c0a0804d010a3ef40188409081e3eec7dc84fb25dd02162b28fc680b73d1c7d081fd1bd6039c0a0804d007200a402d8fbd01ee47d413781f30f661db420280d523ea00b405180a1011d016e0d681fd082a00c60ed87b904de450c7d240299bd6039c7a3846f06263eec24b8928801f011c6f580e706120f546a18f470072003c01680290146028496481291f52020c0ad8fc100b602140188d431e8e05040268cf9011e3ef466581d509ce0fec7dd408f809a07547dd8a0907fa139cb5285970ee61804208845b1f7102161ea80470612003c01492c91f52016c094815b1f82350c7a3808519f20a6c51f40859bd6039c01c803188de00c41898fbd091a3eea02dc1f703fa08047d08f9f023a3e92007c0471bd6039c1ea8d431e8e00e400792c902523ea403d815b01aa034c7e0805b03ee08047d0828f1f49016e0188fbd0b3607547dd40318282013420a81d50ee63eec27784971f85003e2998331011e15bc02380851f7214cc198808f1f820f540878deb01ce350c7a380390062125c7dd81d503e2348c51f832b001e3ea41008cc48063011c0428fb90a66023c7e083d5021e00c46f580e71a863d1c01c80d500b601fc26d81d5012e3eea042c0470a660cc47de808f1f8210541ea810f1bd6039c6a18f470072113c042856f019e016caa48822810b11bc24b8fbb09e2021202dc3d5021e011c8fd80d5198a016c1008fa8819f3ef47e08415097612cc327846f23f6035450d807f00fa1ba42eb408f811e14ca04bc4ff29f5011e1ea8d4302fa011a047c5611421016e3768556808f05bc6f14013885a241a007c92901ea28fc4e094fd05264de4a5e84970f5e10fa002c0cf00b6004c0028f6f001e03947904013808e42440028f6f001e3c84081813f009a139c64f84f12116047c3c680132a2653cc047908e8027011c84880051ede13c48458c9f2d3a05f40c384971f5e420c00992c080b7003c1784047819e00147b7800f1e420134b4e817d030e3ebc84181b30056425404b81ab000a3dbc0be8faf00b6423c0c490972d3a1024207908b008e421204bc1f50402404c193905e80b700147b7969d0312550484b401393820a6c009802a801f016c0028f6f02820134067909501ae385c64880e109ae157c8428935211e103c00787ff0f4220840d484b3097605f4b4e846f056e025c7d740e1800a3dbc2b780e12a8205f47d7408f811e4212070c0052d39035e0028d132d39025e929903680b7425c00281891edd001602d8097000a425c0c1950f1f5d033e073824d1c2d025e002851d0ad1016e002856880a31ae426e401383ea404a003d127151d001600380cf00a2422c00380e104fe417c0a680972122048c06b849729ee31dc9ce953d210a423c70b801300b6001206bc0512116025c8488123000e038413f83352a7a004a04bc051211654647d7841f000e05fca8482431d59014613f805101ae54647d7814f1e4200ec04b905f02fe0604a848ead210600bc014811306761a7c08b802b041a082c2068fe50fca426204bc0d72a32025a0a7c0072a79035e003953d2122102c028800701c209fc00980cf8ed6025e7d781810501004e79090910076417c0a7809720be053c0fb9013066e420c38f81a9019e035a003c0131a8613e4280908b01c209fc82f8f212122102c0a784e7000d004e6a18f2109f24244280908b0816053c273827f04f60ca48418515031654044158ead002620345f3939c85030ca4841427b84fe038427384f90a02422c02890910816350c70b8f21007642440a790952a021dcc91a878303e215bc194908504f6122a070c0ef01ce03848478e1729663ab213fcd4305e1048e20a81232756423a126c0ef01da038484790371d5a54fc248862308ae0934243828b2701048e205841121160f4c842400780761454a80882d106248dc00387890f46477c091834d035109ee21180fd00bd09e603d81e684e709cc0c4818d1bb6344c728427398be344c70e4243806253ea11ec58b1df9078676c92c1141a036a0b1c6290c56315a09ac351152d03ce16193c501e5037e41e88370d725ae2045c1e101be058c045862b026a182411e8ae515c22a6c00c889d107e194cb8285210b5a16cc13d423d847a058c12182731116054454c4273847a090c0b1808b026a106c56197730e562b52136c3231131090e11e808b0c5618242a481c6847b058c06f8ae303c2193c0458609040a580c4338767079e4f442ea8a76840b5b5457141eb8a921514563416382c61ac436783ee82c7037c0b18527011604d42a081eb04e21ddc2a592ef158e149c3588431153a0cb4290820515b2) (q (ReplayFast.packedGroup 6 0x68456f8a430caa2ad2069c0d312662c5c3ca8c4283a71a8c38a85db22564f1a0e6c51d032d04462a790e30daa069c3aa91270a660fbc45792c10d7204441cc8f6c839757a42c641b3883612120d6c60d1595069e36a83b92e15056e82c83c5203504de1728d43063904064c2818516b903f632086792a66456409040f78dfe54d2050c6b10dda1b3c374870a80e31974332860080df007c0378d1480ab0b9402a80a101ee198c33580710712002c2b440f781ee028407e92c281ef106c34782e52386028425284c109a2132405e8c91151e2a3454e8a912ee6069a050c5630cce106c07e87e72a7a3db494380f71a66028207ec4d1099e06aa038c2e501fa06b464b405585ca01c48aa815d063e084402a407182b60154172815b00e21ae409b85f30bfe08d411981010363049426b81ca820310a423d84c10aca040209bd0ff05ca0e245099163026e157c2b2878680e301c40d6c215108906ae1ae835f003d06a6689891e834f1cac54a419186560fb20c1c39b000905ee684817a82ff350c4f0417d859a565a0b7c6cb196d003e28e854b001e350c1f8410f8ec2043cb8441639a3e3574173414fad6a171a0a2cc2f0a762fe2096d585237a4c6a090c5ed0541047e8db89d6823b1194a5d8ada822f1874135411394b2149c087c76114aa15bc26884cf05b21ac427081591a3a09144ff801081cf0dec48f40c79d623dd2058cdbf030a376a043d1bd086e44642a0808711e6153c8939429149228ec51e80b114862954264964b23e22914a7f8a470d4a5be4513889d24ba21543e597410c762902058c087237a153c5249127147618d4a148a3d11e6150488c8437016228d40b480c7148a048c3658a4106022372063c6052d0a17242db9725113a0f64287883f054a194c03d84a5032102c604391bd0a9e2924479854106da0ecc28f8a470d5220d2043c0892ef20f8c1f0861b0c9e5b5c8de8541223210dc222912714aa1324a14964b23e25a3497795ad29fe079c4a5807d00f6171c9ad8561095e02c435c82e709c2043440780a51a82021c2908d2b0cba031c064810f01ce30ec1958121236d043e15582e106420ce44a140e78ede1dc440188230a7a12ec86190d303aa3e2a064c08f12b61bea063c8bb11c223a411e88f0816301ec03e894b00120e7c2ab81d72296557c61d8cd9139a270c664841511c5022688c8437237a022430f943b288e147c49382d51aaa158c8a5827927b1022606496d7021e50a489391bd0a82031c00285630ac21d8ca1491272232111436e82710eee04346a1880f25de5c0c0b589791d4e022429e8839107648dc3bf80b11c16383c0a28dd8818f0e742be80d11ade031c56f811d15b9031e35c81130e5611940de80e7018e2ae446e8ad681cf2b9457192a725a25ae2064d6d7021e50a489391bd0a82045c08f80e71ade0324572820515761aa431594631539032631480c88227210c41b90eb111e4a9c57281630e65039e08f911906fe05a40b382f3021e1ac4293812304e2044c96c83630d96546c07392152296174418a891c823f043c89391bd0a82111408f4117adae043c89391bd0a82111408b811fac462b7c56e86c5023b0b2c0634117821e00143b18113a37a1584893854102461ddc35d86cb07b206f40648ae5194a2b62064c0250191043e5688acb004a2a4a064ca9b018f1844594406b8d724c6435c806b04560494270406b8c46099413481cd017201aa004d127001229d40638a67011647c453840c7801229d40878a77019229c45328025018d032600491f114e9031e2918a32801300245359429001229ac2a5851d06a50026534810f14ee150c00480c714aa5ce4b259119237a222c1f0809914da5be408f8001113a1a7c42a811c818f043c53b8a690c6a299c30985430012031c0e3888a818f043c53b8a69233e227442a881d0862150c27386350e2622cc3b086b10a4e19b426e84e114de0c641ec946911ba5dcc1f59605230e13a41e880c70b5a25f42418f8703f206c4064812c801329a4538808b022e222c0878a7714ce50a4535919f11321d9c3519695113a20fc2a186070c6a14f453688390226091c2e493f70d12144c28884ad03a6002208bc10f14ee29c4534808b14ce50a4535919f113a215492e860722321ac408b852709ba29b413883d92bfe15fc08692c9163229ba09fc21f21dd048e1798d0c821f048c5388759021d048e893854f0116048a087c72f003629c42c3810f026b28040024123a37a299a08fca6d2dae29dc2a096f911321d9c35a92a714e9047636d86d914d65d0453741178d5229b2089c3ad14c9043e53b888b0daa4d541dc91af0cea190c537864f14ca033c15892030cae29d2085c36b23d6084413241039556022c56e40e78102020c48187dc81cb030c2b74037846e05c401b40e1ad760e3c1ed86b70d72030c26e94a90add02de89380b681af1cac56940cf85a6033c01540d395522a345538a39034e2ab2067c52106a20f2c09a40a38d720c842d040a181b218fc5be409ba02240b413b8ea2803b482400e4097997e1d42023c499008d014e0138052811f102c21d4085844e078a02dc5431091011e07a84948063026c22f4029a36e43fc68240138d260d02001cd130005003e28e82408007011c1ea8d431e8e37ac184800f05ea0c541878f9f1f5200c40018029198a) (ReplayFast.packedGroup 6 0x172055c0ab019a01743af80d303f10336055872100ba06bc1d686a7069e359c3c282b10b5a16cc09880cc835f076c02e413b91e6285435285b705fe0eb48ea93fd27ee55ac344889d11320ae415b834f24ba441c57888fd0b0204ec3d88223038606bc1b740ab8e42022402e875f19260eb405588f3023b475444d883d113a215492e86bd0d4a18142db93fd27ee55ac34484a92dfe160415482b9082a1ee44e5869d2c322bd2055c1a11485022635e875f011204740eb8a29043602ac10e91911132441c88b421d8c6e1fac31a8b5f07f21e545b240ab83ae02ac08e875f0112075c514805d0436148435e91911132441c3fd889d0f920ab4b12421b823a1d7c044805d03f3068454241d7823a022402e875f03ae449c0fc8bdd237e227442a841b17c21cac541875f0b2622120fcc08900ba1d7c06941d783f2047404486bd00ba1d7c1d681d72366226c44c883d220e5bfc250859283f30474044805d0ebe075c06983ad0d7a2a0c9e685ad2dfe21e487581f883af034c5c4411d811201743af875d023a075c45f81a115a5075e2ac81d72cca076a0ebc2eb06da08e435e8927071e1bbc2f686030c3e0e840eb81f9113a1eec3df85ad042a30f45ba95db15a5085636c85a72e2a14120fccb9926c9075e11c8b6f18da0a3436c81d92e2a16ac2d3959928710476175808904721af402e875f0eba162431781d705a607e4493838f0dde180c30f83a12322226c08e889d0f7e16242e682150f5223acaed8c38842b40d43dd82ad16dd0476565811d0b4507e60ed96650ab1076e0d0800883af1624044805d0ebe1d7487f87210e46075c0d0811c83af08bcad9864d03422b0446e8ab482eb0d9429840cdae661632044c05d0342009202ec21f043a033410a811104365a1444e81db07b2087c10e821503ae0224066925d107e1be40ba805d172505d68938bff25de129c21887d9064a16cc5a590e51819017610f83d9019a497437c8855042a18a40ba805d224e07e210fc21d019a085431481d70c1205d4044875d1116304402e86c50a8e2f2c399889d102a030cb76912719462c4460283d9015a129c922421d81121d7c2424215a24e04443ae8c3103ae033460484a70c56307c6a683d903b7030c65141d7811203343af81110eba075c6188b9d17fa187c2919429224e19f458a8c1518124bbca0e8c1f2502076c5aa90e5184d075e08881d70a920854a14821ba24e220a10ad12717dd075e044875f090a0224066875d03ae2e4460889332d0a148c44e8b0924ba328460541d7a24e033431486c50e66227492e80890eba075c4458bf90c3e148c33e8b1107b243f460d41d7819a18a43628733113a21540448215171a2e3c30f85232d5619f45798b9525de075c8728b38842b033431486c50e66227442a817500ba08545df8bef0d6a5aac68b86d917e9085606686290d8a1ccc44e88550c3e148c33e83d90b9207e65e28c010d6a5aac68b86d9182d05d60668111224e05d45468523010d02261718111052e03343af875d011230c458a860b03f20e3c37e941d183e1a643e08869119e34d43608c1483f30224088841b182a0a5c58a8bcf043a1c5406691270e56147c6048883184e15cc5fe4089852e033404481f9042a086c44c910708362f0c584911701a1086e35e91932cde0ecc5e0911117850856044875d042907e606682970ebe1d741c786ef124e1bf41d085ed0c061a640fc8215883630420fcc2e30d7a475444e8c4f107e302c47986db0f820abc4bd4089819a18a417182970ebe1d7436285470e6622743e4883f01120e3c37789270dfa0e842f686030d3207e462788f326ae218c3e08c0103b216b49df897a83f31b1431485470e6622743e48b1112c24d5c10d84eb100e301425280c5240102260fc86c5019a18a42a387331132441c14b82150112445c28f8b0481130a5c3af8a3701122a3210ac1f90a3e2efa0fcc6c5019a18a42a38733113a2154273875d03f22f2c3959127176219620fcc0cd052e1d740fc8215224e022a10ac6c50c52151c3998899220e227442a91170e56449c58696ab160d07e65888795153103363af8a970ebe03345e48111185a1d7456d86bd03f22e5c16e949b224e300a0fcc75f019a2f240888c2d052e2c3c3ca841b181d033617580cd23ba1d7c10a8bf70c3e03345958b0f06da04445cc81f9172e30b43ae8adb0d7a059c21b867d07b2087c39993450c4a05246b1421f913a497487e8c18842b1d7c0668b2b161e2a5c1b68111173230b43ae8adb0d7a111405682092b420854b4183b50436227464c8e1d0f561534601421582221d7c616875d169e22fc1b28c21241a449c6078c03041725ec46e420985d64772066c75f152e0db40888b990eba2b6c0fc8b97185a0e841db9365169e22743df820926ee2c3c1058bf7019a3062105d11904130db43af811117321d7456d8c2d07424d9444e87bf076e2d3c0fc8b9706f60824a238bf68413306454b80cd2dda2c3a0fcc2eb02221d7c616875d15b61af41c786ef124e1bf41d08603183235ac3dd872b12f507de876873683e72ab42a3893283e304443b141e38222153c0e6856883b757fca7688d483af0ed423b833283ab0bb408a8056803b106c3a7801c81a706cc08886dd0ec61ad41d280d303422b7c098800881a7044436e876306da0a5c28f912701a6))))) (q (q (q (ReplayFast.packedGroup 6 0x449c53e836303c329e415581cb09c62a1413a8a8b0d9a05442cf41dd8c9e08f20e5c1dd14fa0aac0e58a85150e1a8cbab888921d60784068919f1516224442a96ab1506190c08886d10e9507860e58a8503ba022ca1481cc83bb072c543855b03c203441558a8b150a077415c41e183962a142ad8a8b0c522a1c35e82ab0c0e1a8c2a3944c8397449c54381cb15161af453e966f11321d9c15581ed21e629ea0e5ca7d02225b4c0688545039657a4065854f03c107b61b581ed15150daeb878a7d28520d8e06882ab233e22643b392a715010d7e347800886bb07c48d742b9ae5a29e210fc70311324e34903910483c73d440c28e7c8327449c62481e3032631aa0f1c21f03c62b6a10fc01b18d6449c624819398220ae48df88990ece4a9c62e411f8326047a047c95b043e023c86a434d88fa23fa0ead25302e504c61a692c1071504260ed800480a34da40ea400f83e22b8c54e8281224e2aec0079429223246f4043861b2e7210dc56881612d1a1fbc977860d00a2148406597191516349431d81312c7e3b12007caad224e04240078ac68213449c55d843103e22b8c54e828109ce1b040f5835d0db21cac004810906ae16b444893cd0296207429083e70a150d768938abb15b20d74448835686bb2b8c42a974115a107be395963f03dd0d5e14092a715a108f60f8813483df449c3958abb110a2b620b7cad102de16bc56c416f95a216b410285b7009205ba028c1ef0ec22b8c14086a90b5a4a9c4b3888f07b21f5c41e80510a3a137426f86b902320024b7f834f0d15014657185ad05024a9c447883d12ce0f646b786e12dfe143c028800883df07c436e804985022b8c3b08adf0a4e1ac413884dd02320f6402480090d564f4444787d70d9e11cc54582dd05fa0d2c0f7870a80932b8c29386b109ba0f64140804903df16b44b38ad08093012457141cd847a2efc0e68bdb03de106c49991cb11321d9c9538bd283df2efc0e68bdb03de0d7411e835717aa25a44b58b87037e24cc36285472396226c44c883d0ece1c6c0898bd7069e43c40d096ff095207dc20c853d04060694234435d847a1a8c3558bd70afa2e1a1abc357039a2f6c11e912717a215242be8b870d5607bc41a4357847a2f5c0e68bdb0d7a449c5e8966f11321d9c1ae893308360d5a1aec1cd17b608f45eb86bd224e2f44b3788990ece227442a96ab15061cac1abd3d1170d074631d95dd20e616a49778010839b07445eb81cd126608f4088801b17aa1b548d8835717a2190c2638a8286af04443a541d18d9204440e891d117a90736b6981cd17a907464a9854f0ad1073608881cd03a10d4e7c5885f1f010d4632786dd03e10d36117930886830f346a18c5e867b449ca7e924d0a6d05766a18a56828b10b40ae801e80bb01740a2410380ba040a19ac05d0b690cce02e8d60866301744e3432780ba26ea191c05d0cb50c6602e83868627017442c430180ba154a17fc05d16c10bce02e92b685db017447441f180ba07c2174c05d18390b8e02e839a85bf017458942d980ba2fea16ac05d16a50b4e02e8b3a8597017457042bb80ba314a15cc05d18d10ade02e8be2855f017452342ad80ba2b12155c05d15110a8602e8a9a8537017456b429780ba2ae2149c05d15550a3e02e8adc851b0174476428b80ba30ba141c05d18490a0602e8ae484ff01745e6427b80ba301a13cc05d170909ce02e8c6284d70174609425180ba30ca126c05d1855091e02e8ba4848b017457c424380ba2e6a120c05d16ad08f602e8bd8846f0174620423580ba2c6a118c05d164508ae02e8b2c844f017456740e981d24902111c05d073106567b39079032a3a8a10fc41708322eba0f5c3e903d62aea10ec2ed2c3902161768084843707ac89383e9157507ce7bc818d1ca207cc943853083e709cc7bb81791ef23dcc2b3856b08a2147408891bd03e508562988365258107e643092c10af107b61de833c83b701741cf416d846e39c46a1816c83af19843348d3082e305dc0b841d5a3ea15ba001c003046d05c60b88e3c837f50a4893800e835f3f7c813823b1c11060e02e818282b7022c0aac0871471050e0ad83c3078e409a09dc25104d104c655d8ad907d62b1a08ec3a90a4103962198c1481c30ed454e40df8222280a069c6b9260e0e04ae840cd90364b0411840ab815656c2061c1bf0b6e17d2044c08b011102ee0458a8c80bb017407080c323e21ad4a1d890f224e13848a591f301c902265568a8d004a28e202ec05d0112068405d40ab83aa0552044c75d00ba02243af8adb015603340f640ab8156471205bc08b155102ae3af875d01122b6c2918297111601741c880cd00322aa4543889902860e9c883962d0a69022605591c5016e1d7c05580890d7a01743ae88f301a62c0406f8ae926b2226c08e8af7124e1bbc17285ed0c06233c2d68215164d047635e805d011202dc3af80ab01a6037c5749359113620f458096ff164e1b6435a8d1681bf43fc58040d38ebe02dc069805c816f022402e80b7023a0e9c8ea88f311360db435e80df0275047605591c4816f02ac8e2805d011223cc05b83ad023a04ea05bc0ab011223cc50a86b90e5a17cc35e82e3189e5a148ea942f120102ae044805d0e4602ac14b8927016e068451a40b78ebe017406980ab052e1c8404480cd010e02dc51c40cd8342) (ReplayFast.packedGroup 6 0xbdc4c481851cf503a627397291775035666b820713a902d636f8358815f1aac0e3944d0d8622fc56a4047808e17ea049c81b2a3205ea032c3530b8a114c2268de0808b253caa0896c80730844049400d801a050c1e28005007206040c7818b030e01147d190331d1a3d5437b809f0ed6155c2a880d480c71b642d2403982860d8401c4045878a061c69f8f548073003401c8005003a565429083ab047900e600683c5085500360068b791c1100360068143023e00e4006814302b646dc64381af018500e6006814300720abc0ad81af236e321a01cc00d028608e40f7400da04e0bd40a180ed1c1200140328f65001a00e40d78fdf028e0c1478a8107015e011201cc40506220c0c01c823901d241e420b840f082a420483a907b0dfe559c14f86d900c500e617a83111e2a01143c6877f1c1203b405a8445007241e488f841708124204644907680731014074400d8282013407686b9001a0c0c01c81f5201e0cbc34f400d9c1206bc7ef81fb001901960328142828f101418f814720f203a607481aa828f103c20a907509ae41ea074c4d103e21bfc3809081083241ea01cc0ed05ea0c4478a814712e1003601c82f501d21dd4153800d0f623c540e183111fbd07be157811f823e00720f6c64f03e1074e61881a115c5072e77e80c28307350c138415585ba0d3c96393df05f9048e9b480d0821f31cc67f40c3821e06840df8123075a030c9b288990ece0552061c1a101861b3c52240c3821e06840df80c30247151c51e40c3818606840848a45021e06fc3b08122818706840e58d1f0185048e0f688f2821f072c0c18b3303de048c59a8527021d048e0f781cb03062ccc8938b1f02462c7421881bf164a43cc448888f103a215441e81d30d8215143958afb2dfe16b40a593cd07ce142c57741ef8396048c58e81bf224e2c7c3678b3521e6224436c8855166a2c940e9cb2f2e8223ca0c1c1830d9e060c0e581bf164a449c58f8b35098e1b6459741838396449c58f8123163a06fc5928545065a2bbc0c18b3521e6131c44889d9165d060e358852709ba08fc1ec85ad12ce23ca091c1cb037e2c948938b1f2232289c47981610d524a9c448888f24ba215441e81ef166657fc59782210306343409182db03a62792110c6930d761b2cb5c8b3483df072c47992a7112221540df8b25224e2c7c52a9739166a0f64977974112ce118c59741ed875a1aa4953883511122c8487591ca83a70eb41d28b02832f065c171418383e200140cb81f10305072e0d381ec832f347c0ed416f8b062332068c00701a104d63038605044d001e09a801d153a05bc2a1800682df00740b78521027204d454e8a2b0bc6007409a8a9d0d8a05bc29081391096227431b82210542065c54687ad000d065e00e816f0a4204e409a8a9d0d8a10dc8738a0a82df05bc893801d152e04d454e8a8f0176021c8cf889d10aa5b1c54a95ff152505be0f09127026a007454e8a8f233e227442a8a9909ce0f6cab78a950bce21d45494135803a04d400d8a96826b00740b781970d925cfc09a80ba832f05bc327835c82df007415081390a42146c1af41359a5a021a088c2a1003b030c08880d7026a0a5c00e854f01a24bf414d83eb01a235742a28403219d056e0f680c2826b156c061c0d7026a04e40df80d105020b2c11380c3053616c446e815a81870b2c1768281051a089c061872b001104d60cb80d70ec204d48938102826b035c11380d7026a056e8938296826b044406b8761051e0a0400c8899220e04e41d3813500125afc96341358a4e1acc06b811105021d841478025055e006444e81390c0a15c42388521044a188c41f925d0b5a582c154857d0012088c356934b04c9035e06b801702b604d40898ade826b056c09a80d7002e149c568816f19364fc20adc68f026b088c00b80d7000a012636e81110091035e09a8139074e056c06b80090a92087a06bc13903962b2c1d38cbb01ad072e00c88990ece4a9c09a846f01162a8c09c801911321d9c1d391072d7e223209ac15b026a449c55a801911321d9c0d6d2a71561067e30381ac826b056c00b86dd026a0f7c0248196826b2ad455d895302224d4409a415b8226005e0ad8139002e08940cf912703de0e9c3418a4d0d7a074c16e800903962ad420d8d5101a22a7c13691ca839704e40cf81ef0d7a0e9c35186350a924bcc8e681610396446462541cb833e1a8c0f786bd02720e9c31a92f30c26152499780170396056a0f7c23d000a088c20d823d04ea001411180d106ae224442a81ee84eb46bc00b423d8222003a0cfc19f15c609d456d823d003109d60ad8017044a353c0cf8ae3144608f644c8767254e2b320cfd5e9002f037c09c852102b608e40cf88f5001e2b8c002822315a2005c2e9419f827214840cf823d0d7a282c0b091192d8908f609c8521033e1834566415b82b607b6088818282b704e40f68a49037e03442a391cd02c214d411e815b148508f60f68a49037e03448e588990ece060c3b08a4502ab43cc0aa41ed830608f409c887d06d222643b081ed001d08f609c887d06d222640c181f10dba01240f6d1cb037e03420f0c761032d072e3f78aa2832f15f409a4139839607b45458455039607b454586c902220784155912714fa04e4542808b0c56065c0e687050ade132c26285ad094a0de44de800883db)) (q (ReplayFast.packedGroup 6 0x188c1f0801f09ae0bc40688167070600848a881c90371018629485270a4a15842a5854f224e08e4088852f2a32019c4ef810719220454960925304de00ac13181bb1ade02dc04580610f162a8a08ac97502a61a54228927b1441044629485270a4a1584287854f224e14dc88c85f702fa28440888d09016e022c6b88aac8223158429b8a110886152c893812301b5019e07b85290a4e14942b0854b0a9e449c2979519020e044419e925306d6257c4da89dd030e05e403382fa822354644ba809306f60efc1628225005603fc328801f12a2079409082b4820f05f411382fd059a07d42fc92c1056903de2b09127273a02cc12f9519103603064278313021a1ae419089d4817f449c9ce8561016654644ba80990a4e02f407c802b0ca20dac4a840b3a24e4e7429485270a4a15842a585372232110c059891f02f605fc19d8337028e13544e840b38bee0dbc0be80be81531bcc06840a7a73a203c49c406786f60342022c37d1d4100560ee8a250222088c00a80b3015203dc033912701da51a48a2914b14be043440780c11876050c0409703008a10ac4cf8cd32abe029c0e78201032a4f6408384ab007a00141a8917081ef03dc0ee81110446005405995e501da51a48a2914b14be020c10f833f05f20a4426e8d2f07c903de0ee81110446005405982b9229603b2059c1dd0166093413292c100ce00541118111057e03b4a348ea081670774059852f00ce0054111811101da297c08687cd018205ac15e81d70add03b63a889a51a2603ac0b740c1802a088c0ee9469021a1f34b8182a3057e3a82059c0150446077408880a9823e5c0cb838d13021a0662033d45f002b088c0ee8067134a344c7b68139002a07740338d13022226941118f6d1d4e14bc04c880f144a0efc137826505fa225ca7f95b9018201f403d80dd15fa08841b88367039e07e407b8973199e03b40d082c0802b0774088822300ce26946898f6d0a5e1ef408a880f0166005414a820f015100567b682f103da1ba42b18014816707740338d13134a088c09c8f6c80cf088c088875100ce029e0ee810d044651a4b818f6d044604442b18c9080cf07740869703022251a41118f6d02d6029c8a2955f19a6452c040808314be30ec3e695e5144a25e41838067039e041c0fe80b30856153c893920d022e0efc328956f19ba1cf208bc03d0a9e449c906856f077e0fec038826f011e4acc405823b04c102ce03d80810166075c64840678102020c4ef89d702e2045c15c83e500ce13720b8c25704921d2414440158af6005432889f082db05c40b641dd84460444486811128d2043c689830882731d1c002411183ba034418b81390012077408886ab03c20b7400e8a9d15320ecc27941dd81a20774b6f943f241a029c90b439b8a5e153c1cd439f855e0094150439d835e07121cbc26f072e0f721cdc2fd077d025629381ed01290e660ed90fe81af5abc06b41af8c9e06ba1cbc64f0c7106063278180829f053c06b41d183a2035a0f0c1e101ad006e00d80d683af075c06b439596ce035a16bc2d701ad04ee09d80d6868f193c1a340fd81fa035a089c11301ad015602a80d680e301c406b4117822e035a0bec17d01ad0e4eb2580d6819f193c06741038c9e040a04ac09501ad0cd619a80d68723336c06b430d861a035a199c33301ad097612e80d6871f325406b436786ce035a1c3d64901ad0e0667b80d68497092c06b437f99ca035a1bcd66d01ad052e0a580d686ef321406b437598fe035a1b8cd5101ad0dbe57f80d686d7193c5da43699a9e035a1b1cb7f01ad0b3616680d686c328c406b435f945a035a1aec73b01ad0d666a080d686af193c9c843539a7a035a0d9c64f03650cbeb9c80d6865b5c7406b431f8c9e507202cc05901ad0c5eb6980d68623577406b43059a56035a181d58301ad0bf669480d685ef349c06b42dbab02035a164d53301ad0af62b680d68573193c9b542aba21e035a153c76101ad0a7e33780d6851f19a406b428d8cc2035a13ac65f01ad09b632e80d684cb190406b424d8c7e035a11fc63b01ad089e30e80d68443186c06b421f8c9e173a10cc2c901ad082e33980d6840f132406b41fb89a2035a0fcc67901ad07d633f80d683e307e43d341ef8d461aac44541c38d4e1a8c16941af8366069c0e18b6b0a8a06ba0e1c5470a92449c5ad41afa24e2d8a0d5d09b1d9505be83e81871ed505664a4894681e70f1c079403982b200e2039c16f05d9001e0038072833f1b1465c4145843205120a6c14d26bd03ce0a680f282b709bc18b41558c5e13b206bc1bf01ad037ea8583a5069e50c40aa83c903f61e340d287cf0579035e06b815b181e449c62380df18ce46fc44c8767254e316a06bc0df033e06bc06b8beb074a007463a815b0c1a1aa4953969b11220b6c16e88551a6e2ee456d872b18fa5d0462840d782b6035c0ad8547239622643b392a70355067e1758d3702b606bc56d836d17325e0c49288990ece4f1c0d0819e835f30b42a39127180606bc1758d3715b65be444c876702b64a9c60c41af8a8e2f2427b815b043e2e5c395857d041630820d5c15b18522f9206cc0d9123d06060f8854d214d056e12681a1051d051e29a87810a6d047e08f8ea9031641fa008c01109be347c09441418d7a1b140c9411f831e59ea083ce7b030a3d3a076d55f2e9e) (q (ReplayFast.packedGroup 6 0xe2c0078c31182a010c065853b17fa349460f92a711222154ba08c270db208fc87d81ed063e166476d405b80aa069c17582290716003c021826f026230240658883135a26c45ce910b04725a647698e4303da158c2b0852f023606ac5d588a714ae01c412580ef082a097c3b5898b22e63a4a021c043001e016c03680770086016c114805503de02445a883690d7a0e72048c04300ee016c11483ad06d206bc0c04077801e068403b800f0086015402d806d03de2d245a88549195a1af429d81c5168e08fc6924077801e010c02d806d123606845a48b510a92071c3068b4c80db068416a405b82ea016c02a81a70a9a15040f788bf066a181c0de81c5106a071c36183ad1845016e45f800f034e015402d85410a960bcc19a854d037a1ccc44e8855034209ec141828b2d5609aa02dc05b117e0bdc0f6832709aa42a40c790e080b7003c0d38055066a22fc0f6805b05160aec1d68549214d016e0de81a1048609ec14186a70a925be42d9889d1136237442a883d100a09aa021c22905d60e2c0d3805500862cf45aa82791706016c113806d001608fc5bd8d6516e501b602181a70452015402d836916c601b42a281bf16d501b68bf82eb008608a402a81a7001e016c1b4813104f234945ac853b2141016e13c8b55170607bc59e834f2eae223c41e805b0dc616dc5b9405b97061b040d98b6a8087003c0d3804300b30684128404386ca015419a88bf034e07bc30387191122215402185311902152c2a6819318aa57fc63c404380aa07bc11481a7066a181c38c888f107a07b445f82eb071605d42a5854d0086309c5d98c65069e067cade86e28087181c38c888f107a224442a86572c3221bcb0882a903b203941a581d50539003e11482eb0716069c02a8169001e010c290836522420162021c26f0086036c96a94cb06d2155c0f68173153a0a845268a98801f069c02a80090452003c3a6854100b214840218eb90196016c9a188990ece01b49e88181052d01b62a0934311321d9c31b8369052e2a3c55b90f300d71b9454f850f06b9016e0218eb901962b8c54e8281157655841814059801222fc19a805915c62a741408ad906ae1a9c1a793d10d7e460202cc05905420b2c14d86a7069e11d202cc6290c0e02ba021c26f023a0382007c2eb04520e2c0d381ed001e0aac29083b50086158401881bf2a1d010e0d3800f03da0aac2908637076a08a41b4910b00aa0024175838b02c208e4021844507260cbc6929429086e081c12c825f25de08fc13683e91952227c3ce894b00b204aca3483f30ed6066c09e8ce3075e23ec079804b0196418446184b480b3252c04781e902b20b840f184af0976080c01e88230ee204f48a5894c8087069c00781ed0556148431b83b504520da4175838b02d20154004804302b60a5c55b8a9f0d7a1272021c1a7001e07b415585210c6e0ed4114836900aa0024175838b02c215042a593431ade227c3ce80430256066c0658297093a2a7a021c1a7001e07b415585210a824d0c44e881d0452089c175838b00160a34136823f0ac6152c1da8369221605a402a823903d2295c0ac82e1082e010c02c805b0162341c9d4405b88a248cc54f8aa51266024402d405982b20b84101856303d2105c52b894b044e08e40198403095e01640db80b100ce1144a8d894d2269016667793da808743ec1a183490aae02f40db403198be06240f9402f8c4a35bc017873311321d9c9e882a105960eac158834f03ed00be54e8281040a010a013d57304520de416d822700620b2402c82130722009c01793ed036a1ed42b394bf19da1b6416b878109fa1362013c22923c2009c1c84059872201542ab8c8e80ab0e3402a87e704520e340c8916280ab041c1c680d703da015411483791a26252cae8916305b603dc113930301a602641d0810d10b60c2c02c80270836015c03680710ac208fc19c809b00ce023c4a18997187607b411c806b034204447ac8ba922e601dc4c785b111a1044602e81110a762ff45f9893302aa2fd2088c33105060ba4b978250820f035c0f68227051a01b207bc3291a861f9a06bc38d000902e6108917a80e7595429040679286158461d856306ea035c2908541054e08f49a1889d24ba0ed44cb80b900e6019c209808f25de0c448b54067932e252c91e801d00ce03dc1bd8913041a2b9a07bc99705c2083422e4067929648f403a80668173158461d856306ee252c237824d06be154424f835b01a2104c039923d24ae266c4ac837b03d1026e097840100fe1392045c08f00ce2174461406792961dc491e882313363a3406584b8809f022c010806100ce14bc0f682fd22160e841758227001608fc14693f30f8606ec3128071224e4e742a585410472138426f93db129a028c35083d925de0d14047834b0aae4ea422280b90a4208f428b889d24ba01cc0278ba10b0a2b32027c9971296013c1018771104612ec04d404f92963d6429e88391076013c40884bb1ffd02e64cb857b017202fc57e8ea6817f080c05f40b9817201da05fc94b034245ca05cc8d10b6206844c740b390160684495408b813208a4127880f002a57940ef406780421ac41388473101d01862b780218ac21494293852900c203dc010817d059a07d4196823f22ad008603080b3013214bc07b9127273a14a429285610a9602fc04980b92e4e) (ReplayFast.packedGroup 6 0x76c014401380f60204041800f0a9654f402f84e1263604cc35c8013005a00cc1ed9169017a0b1c00583010ea1010e035800f0a96449c021856f011607ec5de924d103654f43c8811309c20344028c00b0d720422021c11300d6003c2a591270ade01b4068800b0086014401a891f0676065a036c027177a32441bd83db002a1ae4a5484dc80d7149c007855f0ac2152c893806d00d6024c045924d24a601fc03e837f27de0e02045c209004e0342035c00f0ac2157c036838f00d600f403b8536810b0494502407786460012036c00f0abe1584893801b00da0dbc03a806b012501d689392c10a6d01ae00785610abe006c035804e80db450c027809300d7014c002806b123d01a6b1d8b1480cf491c8ec881280af005400581ed0211013e0278014801f06fc034800f224e14cc9ce809f25820e4cac280570152019c19986932d8501a6893800f0a66355c2b3809f273a015c06895e52e060054173810d140a1bac0f640578a66449c10a800f80d2003c0348f6d11fe0c8c1bd805704be0302035c32306f60e3c1df405791fe28940688267021a015a034d53d0a66543c9ad80830259009600e802502a200241c680c2804f05fc0d48a10801f009c007406782c6005201ec5f1008e00f202dc0c3055d014e0ab86b908360cec6a2404f8016042201fc0d10836005201ed28706dd00ee0f6881a804f063c013402f975a031a013c189031a3942007c5bb18bd002e893800f076e0e840d3803b0016009c11e943f03d6145c44c8767005e2a6415090f322322a32017c1a7004e00ec11e800b287e003c1d083b7224e07ac28b88a10ed2226c41e8d6f00aa0024017803d05960d3cb7f83c90b5a0aa429985370ac60dda01ec00f076e00ec290912700aa00240d3800b004e50fc6b7823d074207ac28b88990ece00f4065889d103a1f2431b802f03de4bcc991849d0bc2177c9908325090603c420484bb1042200c29e403d835a0a5a013c00f076e00ec29081a700aa002401791270742009c0658abb156e0a5c54786370d7a12740354027801600ec02a8009224e003c1db8575004e155c19480d8804f0bac1148389076e0db401384bd01b5009e73b823928923914740810504be094c6e3808d005631343cd81648017003c89383b725820dec01d802f00aa009ca348a5f228a452c040807b007a002c29885671322082c4d0400b844e08a4005852f051a08fc136813b0bba019a01ec7870ade0d740254027801e0dec002802f044e08a4013828d04160a7c00580950acd009e00783b7007614840d3823d0c6e05a40b3912725820dec0b08055005e089c1d0822904d2009c16d85f7047e09d413687c3241a026c0f58ca9113e1e7401e803f065202e40278566807f26e44a1803f025656c40cd808b019601d4547403f80ce3db201ec13d02164d6c4b9403b805e089c893800f076e01541148239007a00ec02d854b0ac6158401f837b258205a4005852f051a08fc13693f30276252c04d87c31372023c02980690af601b41018077033a02ca03bc06d04ee3bfa036cafd1e0d01a602a800f076e449c017803d0076016c2a58561007e0dec96081690452089c005828d047e09b4297813b0ac6252c04d808f00a608e4a349145229601ec9d48445030a3d9c25d88272abe3d543e882c280a708e471f9469228a30ec0d08e9b1d1a3a9405a8eaa807f449c00783b70742015401f8d1300a500fe1758229071200f402d85610ac6152c0178227224e003c1db83a100aa01a429b85f7007e34ec029403f8a6e0ddca348913129625641368071096e0c142208c3b15ce55b410084af00da3404685895d097600fc911406d84da0d8a034c2eb04520e2401e805b0ac2158c017800f0742025c12c84df223214dc220942106ed016e2999127001e0edc02a92c100b60e8404b9469069900ee08c803b007a00bc893800f076e0e8402a8229047206fc04b938100b6158c2b084df27b64bbc0368c8f00e20e4429b814b011e0a341bd93a92a62252c027857b088a1f0c19481ff137214ac03480bf10522bf425d904a80db01fc03d941107e614dc1bd804e80b700bc00789910a6214cc07c85f706f6009a02cc1772e9d014e04b946919f200da025c22704520dec0058bbd061900f60029127001e0edc02a83130aea2782018c27d052d00be0f69127001e0edc1d081a700aa00c42a0854b009615d44f080090a4200f40178d248097003c0f6804386f60012018c0310a6500f60048521020602dcab080ba806356140d981ed224e003c1db805504520dec960816700a600c42b480ab0f0d00c60428693237a14c42f894f10ad2543c8bd821c801f449c02a81a7001e0bac021826f026208a4885838b00b206fc02d8883076a00f40f8803106822e3ca34876b04be2c2a01ec0550452442c175838b001e010c137813100b20ed40d381bf00b6220c03681ed044e4d0c44f879d0a5e158c2b0800b02d2092c038823f007a3acc0ae8a570382032c3b587c312322e3a01ec3b5047205dc0bc804b128a07a417081590162451420b825f013604040f184af007a0532025c177076a058409594690ed6066c2818f231e0633040258bff180a260c288814c80db206ca3490a502ee3caa02dc1a1001d01660df800f034e016400781a1034e3024175804304de04c4036815d00b501b60d382eb0452)))) (q (q (ReplayFast.packedGroup 6 0xdec2a580d08003158c00b801f0046281404c80fb22720decaf2801505ce0004195831c8047005c00f837b0ac6350c407954102a605e434a401f8ac6001200bc5632a82005c6a1881a802f157c20e8563140900361c38010800f005c0098011001a003c2a58007004e007c5de80610139007e00d8c91140a1e4440d8333077d005e0098011001a003c2a59127273a00f429b809f000e0054042816a8027004400f80050a4e003c027801306f6014c29b803d002d004e007855f0a96449c045809324a6004c0fa402185ca0b3c1c2401f801e00442a5856f03f60cf400f953d04e20144270401f801e004448f881b009601da00bc0e70125004e292800f0abe00842948527007a0cf410b80750a6e01f41328381009e01dc68f859d00f10046006800f0a96150489382a70ac200440098017180a2fbc0118bc100162c1c5f78613180a2a3c04e801f0a7602b4a9e91f9174d008e30983b3174e14ec547401780220034007854b054e05042a0966f11321d9c00b80072df6073464187e8802f003c006854b054e0504b3788990ece18d400980110a82002c00b870d0c6a15040e38a98802f1c3443581c700b9004e008800d001e152c15381410a820eb439b88990ece4a9c009800b039606845664013875a1cdc44c8767002e0eb4b7d87e903990046008912704f6068414b4011801a003c2a582a70282150489386352cde227440e801300220b64218848307ce0cc401190e505a9008e11f8635103a120c1f387130046002c16f913705d1008e13f8ca705090046007800d0a960a9c0118287002210bc2188537126608d40b0800b06e60732008c00d001e008c14380130022152c15381412cde226c41e889d103a18d42a0848307ce00a4005823107d608ac11f802d0e560912016c8f90b5a018a014c00d001e152c0d080068047003c00683ad002600442a582a7028259bc45087691132441c44d87d7113a207431a8541224e008c0198483005a00a42c682ff0caa1cac0e180df05a500a6007854b054e008c00686350a820504b37889d103a004c44c9107075a00cc241802d07ce004444d883d10aa15842b1912704ca00a415b86550462439417e8219044a0e5413984410b5a164467996ff03b2091c925825c8053003c2a582a70046003431a8541028259bc44e881d0026226488383ad0066120c1f38028805b0f9c499824107d600b2019c42f086214dc12081cd02c20bf43fd82348047003c00680130a960a9c0a0966f113a207431a85610a82449c01186b909ba4bbc01984830862068414940338ab200a40d082ac805b439411b402987d60684872829a8047004c008800f001a152c15381412cde226c41e889d103a18d42a09127066a0904169843111f2120c2d683e705fe1b640a54013801e00342a582a70ac2158c06581850026068401180292a7a138435c8521066a001a014c00f0342062c06585630a9600a429083b7000d00a6062846d03d1008e007854b224e4bbc26e84df0d7254f429082650526008c032807b06a5004e893800f0a96158c2b082a7030a032c06282d905aa0994150801f2a7a004c97780651a020d4c03d82a480270a8400f953d01960b5416c8185018a004c7c189371f0a11442978ddf05fa0272009c0cb05aa43941984011854e0a2c0d082ca801b010c153823d0036003c035854b0026007ca9e8023024a0034146828f008e00443da8003034200ca008c9390a5e0524022400d80d6010c153823d003e0044006401f89c21ae400a800b013a076c3a8400d80260a9c11e801b001e158c2a5953d0046007c014833d02ba24e4170803327520f04006951b020100a6007854b224e049417a953d00360374014939d005a14bc960970304de565417e951b187606846ac80331bfe0b04702403397fa14ec128402d84120c2419982be803f003c2a59127054e004c01186b909ba0494a9e823d0ac6007c03f8029005a504429b402d854e08f40079127273a2cc42a5953d0036074c2b1852f25825c0c137822f2b2a0bf4038951b062a01a46818c3b1222276c0bc81a1009a387c4d6831a805303fc49c95a100aa029a00fc00f0a9654f419e815d12724ea40bc80b0802301ac0218013054e08f41d0801f00460fb4014832b002100a615380230d72137403f802907b60f92014c07f001e0a9c0118563224e002c04e80ff00520edc9604029a24e003c14c81250a6e0b1c01a85f10bee0ddc18a8555045a06e2011c0152296002c0ed8034803f138435c80150016027404b4011801e0cf4035804300260a9c11e801b0022007c014800b013a00b48a58022805b003c03586b909ba010c00d856300260cf4008801f00520b94153800b00d208f4a08853706f601bca1c81bb01fa06845fe825100822d52014c3db002a0efc35c826503ca00a2008c00f067a006c00883db002a0efc35c83ed04ca0ce4014c4dd02420d8a008c013054e08f4005809d0022059c092802383b60c22008c00f054e002c2b1823d0036074c89380110252109c17283770a6e0deca1c873d22b207440d08c270b62307a009c2a7047a006c0e9800f0a96020c040807b067a004c1d0802d2a7a008c014402da63600b41ed80bd012d00a60af8015001602740ed83091682557c29783830dbe01c439e4013801e01ec19e80810106004c49c93a919fa008c09380150016) (ReplayFast.packedGroup 5 0x4e002800b02ce14bc00080070026076c191856f2a12006450281692b421244a018359003e035200cc00700761244502401385e20016003800b0002152c00980050a5e076c39583150646350c89381690ade11840d8958f0199004e6a19127001605a4297854b0002001c0f680110ac20884006973b2d1a10e40f39403095e01f403d80dd22961cacaaa80c900260c8c18a830f020200bc0ac8c3b133a1b7c33d4013800e00040f6800d0a9600448938221087214bcb4685611a865cec0f3807d00f6452c395800b02d2500caaa8167014a08cc17a80dd004206d401c8943034203242578b412abe205c03389f105de260a005c00f0002002c4078013002b07b40064013800e0b8c009400b802a001c17180a301d9001e00b801903da001c1128024800f005c00c81ed000e14cc00d85630a96002c1df82bf0a1a54f449c8d130019001e00b801903da089c0058007001e449c1c984372d1a0e6c4d2880f01d6295a00cc027001e000403040178afa1ff400a40139922203c1784009802e08e40df80d10012021c0094017805206fc06880090226002a004c1bf01a2069c0198023055a0a04150839f003a151c1d682290012429c17586cf0716005c87d80190b5a0bec1a380930add00660df80d1034e008c140839f0452002415682a100320bac1c5801d0d9e227441f88550c5203a414d88bf026a01ca004c1bf01a2069c01182810542006444e883f076e148400481352ca9002601181bf01a2069c14082a1005600241db852103460694018402b837e03440d3802305020a8400c889d107e00740198135005614843839654805706fc0164023837e0344019800500560dec011838d0246033a011c033037e03440d38023153a0014015837b009e4da42908527072d00ae0df80d105d606fc06881a700462a7401a803300560024027831927a2149c448839710aa148436788bf196e2b642d6862701d100ae0df80d1034e086c0118a9d00664c1c0678029045e0acc1c5802b043e4d6c637881b01ea0cf2011c0350a8e474c44c876700464a9c5494035837e03440d38ac71522008e0198022803b0a841cf800b003900ce0f6857d002a00cc00582eb0a4e0282018c2a10032227440e87c907560ac4176862d224e003c0df80310a820ab4b1080cb0d8a04fa019c033001200f40a880350a4228dcab48a92807b012402b403587320052019c015034e0e7c140402d876e0342012c3710021007e2b7836103ea05140a78914802f005c00f855f0305005e00085632a82206c00b800480470094002401f800200fc00f81a70016021c011402980b628da011d1270111007e1038006802f)) (q (ReplayFast.packedGroup 2 0xe0038001000a0f5424882d10005001600085330a96001ca9e800505c60c24248810e800b00040038005092228440008533000e001424893692aca0052002c001000e30d400085330a9654f401b4001801e152c000800b000e001400981ed001a079c248807b26b6006402c84588033001c19180eb08b1) (q (ReplayFast.packedGroup 1 0x243417181db0d7234fc2b0852b19864da41ea813704aa56a4100849102da038c17a854b23b600442228437044210e4038808f0976208c3ef81a106a9) (ReplayFast.packedGroup 0 0x9002e000400289e10002001400181ed224e14cc2b1825b000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33553 : (runProg 6 (evenMask 217) (s33553,get4 s33553 0) p33553).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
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
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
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
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5993 := (m.poolC false [5, 30] [48] 0 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h16 h30 h64 h78 h79 h91 h96 h106 h109 h112 h114
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u80 := (R u16 Z758 16)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u110 := (R u112 (R u109 (R u106 Z2375 106) 109) 112)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have good : Claims4 f s33553 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3632,(R Z7574 u110 110),(R u1 Z5 1)⟩,⟨(R u4 Z987 4),(R Z4677 u114 114),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1816,(R (R Z5602 u96 96) u114 114),Z1816,Z1816⟩,⟨(R (R u117 Z2752 117) u125 125),(R Z6828 u64 64),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨(R u68 Z171 68),Z3862,(R Z7739 u30 30),(R u68 Z171 68)⟩,⟨Z1153,(R (R Z4820 u78 78) u114 114),Z1153,Z1153⟩,⟨Z2001,Z5867,Z2001,Z2001⟩,⟨(R u57 Z2914 57),(R Z6958 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z387,Z4134,Z387,Z387⟩,⟨Z1315,Z5111,Z1315,Z1315⟩,⟨Z2233,Z6226,Z2233,Z2233⟩,⟨Z3097,(R Z7108 u30 30),Z3097,Z3097⟩⟩,⟨⟨(R u16 (R u15 Z708 15) 16),(R Z4424 u96 96),(R u16 (R u15 Z708 15) 16),(R u16 (R u15 Z708 15) 16)⟩,⟨Z1485,Z5310,Z1485,Z1485⟩,⟨Z2582,(R Z6562 u30 30),Z2582,Z2582⟩,⟨Z3378,(R Z7268 u110 110),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3690,Z7640,(R u65 Z24 65)⟩,⟨(R u53 Z1038 53),Z4718,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1854 68),(R Z5643 u96 96),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2788 117),Z6860,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z213 65),Z3886,(R Z7791 u110 110),(R u65 Z213 65)⟩,⟨Z1178,(R Z4840 u78 78),Z1178,Z1178⟩,⟨Z2027,Z6010,Z2027,Z2027⟩,⟨Z2946,(R Z6992 u30 30),Z2946,Z2946⟩⟩,⟨⟨(R Z464 u42 42),Z4182,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u91 Z1368 91),Z5161,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u112 Z2273 112),Z6358,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3197,(R (R Z7136 u30 30) u64 64),Z3197,Z3197⟩⟩,⟨⟨(R u16 (R u15 Z761 15) 16),(R Z4457 u96 96),(R u16 (R u15 Z761 15) 16),(R u16 (R u15 Z761 15) 16)⟩,⟨Z1553,Z5368,Z1553,Z1553⟩,⟨Z2658,(R Z6658 u110 110),Z2658,Z2658⟩,⟨Z3470,(R Z7328 u110 110),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3763,(R Z7659 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1098 u30 30),(R Z4763 u78 78),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u117 (R u109 Z1914 109) 117),Z5700,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u117 Z2836 117),Z6892,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4004 u78 78),Z7818,(R Z279 u78 78)⟩,⟨Z1207,(R Z4872 u78 78),Z1207,Z1207⟩,⟨(R u112 Z2064 112),Z6078,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u57 Z3002 57),(R Z7015 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u16 (R u4 Z551 4) 16),Z4245,(R u16 (R u4 Z551 4) 16),(R u16 (R u4 Z551 4) 16)⟩,⟨(R u91 Z1389 91),Z5231,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2401,Z6442,Z2401,Z2401⟩,⟨Z3244,Z7180,Z3244,Z3244⟩⟩,⟨⟨Z882,Z4497,Z882,Z882⟩,⟨Z1611,(R Z5510 u96 96),Z1611,Z1611⟩,⟨Z2690,Z6724,Z2690,Z2690⟩,⟨Z3533,(R Z7388 u110 110),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3806,Z7699,(R u4 Z154 4)⟩,⟨Z1122,(R Z4783 u78 78),Z1122,Z1122⟩,⟨Z1969,Z5808,Z1969,Z1969⟩,⟨Z2894,(R Z6916 u64 64),Z2894,Z2894⟩⟩,⟨⟨(R u16 (R u4 Z339 4) 16),(R Z4037 u78 78),(R Z7852 u64 64),(R u16 (R u4 Z339 4) 16)⟩,⟨(R u57 Z1254 57),(R Z4901 u78 78),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R u106 (R Z2185 u105 105) 106) u110 110),Z6145,(R (R u106 (R Z2185 u105 105) 106) u110 110),(R (R u106 (R Z2185 u105 105) 106) u110 110)⟩,⟨(R Z3073 u64 64),(R Z7043 u30 30),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z599,Z4306,Z599,Z599⟩,⟨(R u91 Z1424 91),Z5266,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u112 Z2486 112),(R Z6494 u30 30),(R u112 Z2486 112),(R u112 Z2486 112)⟩,⟨(R u112 Z3307 112),Z7239,(R u112 Z3307 112),(R u112 Z3307 112)⟩⟩,⟨⟨(R Z942 u27 27),Z4540,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u106 Z1743 106),Z5555,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u53 Z2725 53),Z6758,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3585,(R Z7525 u30 30),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3639,Z7579,(R u1 Z11 1)⟩,⟨(R u68 Z1002 68),(R Z4683 u114 114),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1825 4),(R Z5607 u96 96),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2756 53),(R Z6839 u30 30),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z175,Z3873,(R Z7752 u30 30),Z175⟩,⟨Z1157,(R Z4824 u78 78),Z1157,Z1157⟩,⟨Z2008,Z5958,Z2008,Z2008⟩,⟨(R u57 Z2921 57),(R Z6970 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u1 Z401 1),Z4142,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1320,(R Z5118 u96 96),Z1320,Z1320⟩,⟨(R Z2238 u105 105),Z6246,(R Z2238 u105 105),(R Z2238 u105 105)⟩,⟨Z3101,(R Z7117 u64 64),Z3101,Z3101⟩⟩,⟨⟨(R u16 (R u15 Z712 15) 16),(R Z4433 u96 96),(R u16 (R u15 Z712 15) 16),(R u16 (R u15 Z712 15) 16)⟩,⟨(R Z1498 u125 125),Z5336,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2613,Z6594,Z2613,Z2613⟩,⟨Z3413,Z7278,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3696,(R Z7644 u30 30),(R u65 Z28 65)⟩,⟨(R u117 Z1058 117),Z4728,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1862 68),(R Z5647 u96 96),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2808 53),(R Z6868 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z225,Z3958,(R Z7796 u64 64),Z225⟩,⟨Z1182,(R Z4846 u78 78),Z1182,Z1182⟩,⟨Z2034,Z6030,Z2034,Z2034⟩,⟨(R u57 Z2951 57),(R Z6998 u30 30),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z487 u78 78),Z4198,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u91 Z1373 91),(R Z5182 u114 114),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u112 (R u106 Z2281 106) 112),Z6378,(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,⟨(R (R Z3207 u110 110) u125 125),Z7143,(R (R Z3207 u110 110) u125 125),(R (R Z3207 u110 110) u125 125)⟩⟩,⟨⟨(R (R u16 Z784 16) u48 48),(R Z4462 u96 96),(R (R u16 Z784 16) u48 48),(R (R u16 Z784 16) u48 48)⟩,⟨(R u15 Z1561 15),(R Z5404 u114 114),(R u15 Z1561 15),(R u15 Z1561 15)⟩,⟨Z2662,Z6678,Z2662,Z2662⟩,⟨Z3488,(R Z7349 u110 110),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z88,Z3780,(R Z7672 u64 64),Z88⟩,⟨Z1103,(R Z4767 u78 78),Z1103,Z1103⟩,⟨Z1931,Z5722,Z1931,Z1931⟩,⟨(R u117 Z2846 117),Z6904,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u15 Z296 15),(R Z4015 u78 78),Z7825,(R u15 Z296 15)⟩,⟨Z1212,(R (R Z4889 u78 78) u114 114),Z1212,Z1212⟩,⟨(R u112 Z2070 112),Z6094,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u121 Z3026 121),Z7022,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4262 u96 96),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 Z1393 91),(R Z5236 u96 96),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u15 Z2421 15),Z6457,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3257,Z7185,Z3257,Z3257⟩⟩,⟨⟨Z891,Z4504,Z891,Z891⟩,⟨(R (R Z1628 u30 30) u64 64),(R Z5517 u96 96),(R (R Z1628 u30 30) u64 64),(R (R Z1628 u30 30) u64 64)⟩,⟨Z2709,Z6732,Z2709,Z2709⟩,⟨Z3540,Z7395,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3828,(R Z7704 u64 64),(R u4 Z158 4)⟩,⟨Z1126,(R Z4788 u78 78),Z1126,Z1126⟩,⟨(R Z1974 u110 110),Z5814,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2900,Z6923,Z2900,Z2900⟩⟩,⟨⟨(R u4 Z346 4),(R Z4041 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1271 121),Z5069,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2191,Z6162,Z2191,Z2191⟩,⟨Z3083,Z7056,Z3083,Z3083⟩⟩,⟨⟨(R u109 Z645 109),Z4373,(R u109 Z645 109),(R u109 Z645 109)⟩,⟨Z1436,Z5283,Z1436,Z1436⟩,⟨(R u112 (R (R Z2503 u80 80) u110 110) 112),Z6509,(R u112 (R (R Z2503 u80 80) u110 110) 112),(R u112 (R (R Z2503 u80 80) u110 110) 112)⟩,⟨Z3339,(R Z7252 u30 30),Z3339,Z3339⟩⟩,⟨⟨(R u91 Z954 91),Z4550,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1773,Z5582,Z1773,Z1773⟩,⟨(R u53 Z2735 53),(R Z6769 u30 30),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3591,(R Z7535 u110 110),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3647,(R Z7591 u30 30),(R u1 Z15 1)⟩,⟨(R u68 Z1010 68),(R Z4692 u114 114),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1833 4),(R Z5622 u96 96),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2760 53),(R (R Z6844 u30 30) u110 110),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u1 Z182 1),Z3877,(R (R Z7762 u30 30) u64 64),(R u1 Z182 1)⟩,⟨Z1162,(R (R Z4829 u78 78) u96 96),Z1162,Z1162⟩,⟨Z2013,Z5978,Z2013,Z2013⟩,⟨(R u57 Z2929 57),Z6976,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4154,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1328,(R Z5124 u96 96),Z1328,Z1328⟩,⟨Z2250,Z6266,Z2250,Z2250⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7124 u110 110),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u15 Z716 15),(R (R Z4446 u96 96) u114 114),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1535,(R Z5343 u96 96),Z1535,Z1535⟩,⟨Z2635,(R Z6626 u64 64),Z2635,Z2635⟩,⟨Z3422,(R Z7286 u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3729,(R (R Z7648 u30 30) u110 110),(R u65 Z32 65)⟩,⟨(R u117 Z1065 117),(R Z4751 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u53 Z1874 53),(R Z5651 u96 96),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2818 53),(R Z6877 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z250,(R Z3984 u78 78),Z7805,Z250⟩,⟨Z1191,(R (R Z4853 u78 78) u114 114),Z1191,Z1191⟩,⟨(R Z2051 u48 48),Z6050,(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R u121 (R u106 Z2975 106) 121),Z7004,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R Z517 u27 27),Z4208,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u91 Z1377 91),Z5188,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R Z6398 u64 64),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125)⟩,⟨Z3228,(R Z7159 u110 110),Z3228,Z3228⟩⟩,⟨⟨(R u1 Z823 1),(R Z4467 u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1568,Z5409,Z1568,Z1568⟩,⟨Z2668,(R Z6694 u110 110),Z2668,Z2668⟩,⟨Z3495,Z7364,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3786,(R Z7681 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1110,(R Z4772 u78 78),Z1110,Z1110⟩,⟨Z1939,Z5749,Z1939,Z1939⟩,⟨Z2878,Z6908,Z2878,Z2878⟩⟩,⟨⟨Z323,(R (R Z4027 u78 78) u114 114),(R Z7832 u64 64),Z323⟩,⟨(R Z1229 u96 96),(R (R Z4893 u78 78) u114 114),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u112 Z2076 112),Z6114,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u121 Z3036 121),(R Z7030 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4290 u114 114),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1409,(R Z5244 u96 96),Z1409,Z1409⟩,⟨(R u112 Z2432 112),Z6470,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨(R Z3263 u125 125),Z7206,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R Z913 u114 114),Z4510,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1680,Z5521,Z1680,Z1680⟩,⟨(R Z2715 u114 114),Z6745,(R Z2715 u114 114),(R Z2715 u114 114)⟩,⟨Z3550,(R Z7502 u30 30),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3833,(R (R Z7729 u64 64) u110 110),(R u68 Z163 68)⟩,⟨Z1130,(R Z4795 u78 78),Z1130,Z1130⟩,⟨Z1981,(R Z5855 u114 114),Z1981,Z1981⟩,⟨Z2904,(R Z6928 u110 110),Z2904,Z2904⟩⟩,⟨⟨(R u4 Z353 4),(R Z4045 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1279 121),Z5074,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2198,Z6186,Z2198,Z2198⟩,⟨Z3087,Z7062,Z3087,Z3087⟩⟩,⟨⟨(R u16 Z656 16),Z4405,(R u16 Z656 16),(R u16 Z656 16)⟩,⟨(R Z1470 u30 30),(R Z5300 u114 114),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6526,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3353,Z7258,Z3353,Z3353⟩⟩,⟨⟨Z970,Z4602,Z970,Z970⟩,⟨Z1789,(R Z5589 u96 96),Z1789,Z1789⟩,⟨(R u117 Z2740 117),Z6799,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3613,Z7546,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3682,Z7620,(R u65 Z20 65)⟩,⟨(R u68 Z1016 68),Z4706,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1838 4),(R (R Z5639 u96 96) u114 114),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2781 117),Z6850,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u65 Z206 65),Z3882,(R (R Z7768 u30 30) u64 64),(R u65 Z206 65)⟩,⟨Z1169,(R (R Z4835 u78 78) u96 96),Z1169,Z1169⟩,⟨Z2023,Z5993,Z2023,Z2023⟩,⟨(R u121 Z2936 121),(R Z6981 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z440,Z4173,Z440,Z440⟩,⟨Z1336,Z5135,Z1336,Z1336⟩,⟨(R Z2267 u48 48),Z6282,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7132 u30 30),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u15 Z724 15),(R Z4452 u96 96),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5349 u96 96),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2646,Z6642,Z2646,Z2646⟩,⟨Z3428,Z7290,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3745,Z7654,(R u4 (R u1 Z36 1) 4)⟩,⟨Z1076,(R Z4756 u78 78),Z1076,Z1076⟩,⟨(R u117 Z1907 117),(R Z5694 u114 114),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2822 53),(R Z6883 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z270,(R Z3996 u78 78),(R Z7812 u110 110),Z270⟩,⟨Z1202,(R Z4857 u78 78),Z1202,Z1202⟩,⟨(R Z2055 u48 48),Z6066,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z7008 u64 64),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u91 Z535 91),Z4234,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1385 91),(R Z5195 u96 96),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R (R u109 (R Z2347 u105 105) 109) u125 125),Z6425,(R (R u109 (R Z2347 u105 105) 109) u125 125),(R (R u109 (R Z2347 u105 105) 109) u125 125)⟩,⟨(R Z3235 u64 64),Z7176,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z859,Z4478,Z859,Z859⟩,⟨(R u91 Z1592 91),Z5414,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2680,Z6713,Z2680,Z2680⟩,⟨Z3527,(R Z7373 u110 110),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3794,(R Z7688 u30 30),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1116,(R Z4779 u78 78),Z1116,Z1116⟩,⟨Z1957,(R Z5802 u114 114),Z1957,Z1957⟩,⟨(R Z2884 u64 64),Z6912,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R Z332 u79 79),(R Z4032 u78 78),(R (R Z7839 u64 64) u110 110),(R Z332 u79 79)⟩,⟨(R Z1234 u96 96),(R Z4897 u78 78),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u106 Z2178 106),(R Z6130 u30 30),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7035 u64 64),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4298,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1419 u27 27),Z5257,(R Z1419 u27 27),(R Z1419 u27 27)⟩,⟨(R u109 Z2439 109),Z6486,(R u109 Z2439 109),(R u109 Z2439 109)⟩,⟨(R u112 Z3298 112),(R Z7234 u110 110),(R u112 Z3298 112),(R u112 Z3298 112)⟩⟩,⟨⟨Z917,(R Z4529 u114 114),Z917,Z917⟩,⟨Z1712,Z5530,Z1712,Z1712⟩,⟨(R u53 Z2721 53),(R Z6754 u30 30),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3568,Z7513,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3858,(R Z7735 u30 30),(R u68 Z167 68)⟩,⟨Z1137,(R (R Z4813 u78 78) u96 96),Z1137,Z1137⟩,⟨Z1988,(R Z5861 u114 114),Z1988,Z1988⟩,⟨Z2908,Z6947,Z2908,Z2908⟩⟩,⟨⟨(R u68 Z372 68),Z4122,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1304,Z5086,Z1304,Z1304⟩,⟨Z2222,Z6206,Z2222,Z2222⟩,⟨Z3092,(R Z7085 u30 30),Z3092,Z3092⟩⟩,⟨⟨(R u16 Z667 16),Z4414,(R u16 Z667 16),(R u16 Z667 16)⟩,⟨Z1475,Z5305,Z1475,Z1475⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6542 u30 30),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3372,Z7262,Z3372,Z3372⟩⟩,⟨⟨(R u4 Z980 4),Z4613,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1808,(R Z5595 u96 96),Z1808,Z1808⟩,⟨(R u117 Z2745 117),(R Z6819 u30 30),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3617,(R Z7562 u110 110),Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3633,Z7576,(R u1 Z7 1)⟩,⟨(R u4 Z989 4),(R Z4678 u114 114),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1817,(R Z5604 u96 96),Z1817,Z1817⟩,⟨Z2753,(R Z6829 u30 30),Z2753,Z2753⟩⟩,⟨⟨(R u68 Z172 68),Z3864,(R (R Z7740 u30 30) u64 64),(R u68 Z172 68)⟩,⟨Z1154,(R Z4821 u78 78),Z1154,Z1154⟩,⟨Z2003,Z5868,Z2003,Z2003⟩,⟨(R u57 Z2917 57),Z6964,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4136,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1316,Z5114,Z1316,Z1316⟩,⟨Z2235,(R Z6230 u64 64),Z2235,Z2235⟩,⟨Z3098,Z7109,Z3098,Z3098⟩⟩,⟨⟨(R u16 (R u15 Z709 15) 16),(R Z4425 u96 96),(R u16 (R u15 Z709 15) 16),(R u16 (R u15 Z709 15) 16)⟩,⟨Z1487,Z5311,Z1487,Z1487⟩,⟨Z2583,(R (R Z6566 u30 30) u64 64),Z2583,Z2583⟩,⟨Z3380,Z7272,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3691,Z7641,(R u65 Z25 65)⟩,⟨(R u53 Z1041 53),Z4721,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1857 68),(R Z5644 u96 96),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2789 117),(R Z6862 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z214 65),Z3930,(R Z7792 u110 110),(R u65 Z214 65)⟩,⟨Z1179,(R (R Z4843 u78 78) u114 114),Z1179,Z1179⟩,⟨Z2028,(R Z6014 u110 110),Z2028,Z2028⟩,⟨(R u57 Z2947 57),(R Z6995 u30 30),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z466 u42 42),Z4186,(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R u91 Z1369 91),Z5163,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u112 Z2274 112),(R Z6362 u30 30),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3199,Z7140,Z3199,Z3199⟩⟩,⟨⟨(R u16 (R u15 Z764 15) 16),(R Z4458 u96 96),(R u16 (R u15 Z764 15) 16),(R u16 (R u15 Z764 15) 16)⟩,⟨Z1555,Z5371,Z1555,Z1555⟩,⟨Z2659,Z6666,Z2659,Z2659⟩,⟨Z3471,(R Z7333 u30 30),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3775,Z7661,(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1100 u30 30),(R Z4764 u78 78),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u117 (R u109 Z1917 109) 117),Z5704,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u117 Z2843 117),(R Z6897 u110 110),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4005 u78 78),(R Z7819 u110 110),(R Z280 u78 78)⟩,⟨Z1208,(R Z4873 u78 78),Z1208,Z1208⟩,⟨Z2066,Z6082,Z2066,Z2066⟩,⟨(R u57 Z3010 57),(R Z7018 u110 110),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4246,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u91 Z1390 91),Z5233,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2418,(R Z6446 u64 64),Z2418,Z2418⟩,⟨Z3245,Z7181,Z3245,Z3245⟩⟩,⟨⟨Z885,Z4498,Z885,Z885⟩,⟨(R u16 Z1612 16),(R Z5512 u96 96),(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨Z2697,Z6725,Z2697,Z2697⟩,⟨Z3534,(R Z7392 u110 110),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3823,(R Z7701 u110 110),(R u4 Z155 4)⟩,⟨Z1123,(R Z4785 u78 78),Z1123,Z1123⟩,⟨(R Z1971 u110 110),Z5809,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2895,Z6920,Z2895,Z2895⟩⟩,⟨⟨(R u4 Z340 4),(R Z4038 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z4902 u78 78),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u106 (R Z2186 u105 105) 106),Z6146,(R u106 (R Z2186 u105 105) 106),(R u106 (R Z2186 u105 105) 106)⟩,⟨(R Z3074 u64 64),Z7044,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u15 Z602 15),Z4310,(R u15 Z602 15),(R u15 Z602 15)⟩,⟨(R u91 Z1429 91),Z5267,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u112 Z2488 112),Z6498,(R u112 Z2488 112),(R u112 Z2488 112)⟩,⟨(R Z3312 u96 96),Z7243,(R Z3312 u96 96),(R Z3312 u96 96)⟩⟩,⟨⟨(R u91 Z945 91),Z4542,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u106 Z1749 106),Z5557,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u53 Z2726 53),(R Z6760 u110 110),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3586,(R Z7526 u30 30),Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3641,Z7586,(R u1 Z12 1)⟩,⟨(R u68 Z1004 68),(R Z4685 u114 114),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1827 4),(R (R Z5619 u96 96) u114 114),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2757 53),(R Z6841 u30 30),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3874,(R (R Z7753 u30 30) u64 64),(R u1 Z176 1)⟩,⟨Z1158,(R Z4825 u78 78),Z1158,Z1158⟩,⟨Z2009,Z5962,Z2009,Z2009⟩,⟨(R u57 Z2922 57),Z6971,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4144,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1322,(R (R Z5121 u96 96) u114 114),Z1322,Z1322⟩,⟨(R Z2239 u105 105),Z6250,(R Z2239 u105 105),(R Z2239 u105 105)⟩,⟨Z3102,(R Z7118 u30 30),Z3102,Z3102⟩⟩,⟨⟨(R u16 (R u15 Z713 15) 16),(R Z4434 u96 96),(R u16 (R u15 Z713 15) 16),(R u16 (R u15 Z713 15) 16)⟩,⟨(R Z1499 u125 125),Z5338,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2623,(R Z6598 u64 64),Z2623,Z2623⟩,⟨Z3415,(R Z7279 u110 110),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3725,(R Z7645 u30 30),(R u65 Z29 65)⟩,⟨(R u117 Z1059 117),Z4729,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1863 68),(R Z5648 u96 96),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2809 53),Z6871,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z228,Z3966,Z7797,Z228⟩,⟨Z1183,(R Z4847 u78 78),Z1183,Z1183⟩,⟨Z2036,Z6034,Z2036,Z2036⟩,⟨(R u57 Z2953 57),(R Z6999 u30 30),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z493,(R Z4201 u96 96),Z493,Z493⟩,⟨(R u91 Z1374 91),Z5183,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u106 Z2282 106),Z6382,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R (R Z3208 u110 110) u125 125),(R Z7144 u64 64),(R (R Z3208 u110 110) u125 125),(R (R Z3208 u110 110) u125 125)⟩⟩,⟨⟨Z811,(R Z4464 u96 96),Z811,Z811⟩,⟨Z1562,(R Z5405 u114 114),Z1562,Z1562⟩,⟨Z2665,Z6682,Z2665,Z2665⟩,⟨Z3489,(R Z7353 u30 30),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3782,(R Z7674 u110 110),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1104,(R Z4768 u78 78),Z1104,Z1104⟩,⟨Z1933,(R Z5739 u114 114),Z1933,Z1933⟩,⟨(R u117 Z2847 117),Z6905,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u15 Z301 15),(R Z4016 u78 78),(R Z7826 u64 64),(R u15 Z301 15)⟩,⟨Z1218,(R (R Z4890 u78 78) u114 114),Z1218,Z1218⟩,⟨(R u112 Z2071 112),(R Z6098 u64 64),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u121 Z3027 121),(R Z7023 u110 110),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4266,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1394,(R Z5238 u96 96),Z1394,Z1394⟩,⟨(R u112 (R u109 Z2428 109) 112),Z6458,(R u112 (R u109 Z2428 109) 112),(R u112 (R u109 Z2428 109) 112)⟩,⟨(R Z3258 u125 125),Z7186,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z895,Z4505,Z895,Z895⟩,⟨Z1659,(R Z5518 u96 96),Z1659,Z1659⟩,⟨Z2710,(R Z6738 u30 30),Z2710,Z2710⟩,⟨Z3546,(R Z7397 u64 64),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3829,Z7706,(R u68 Z160 68)⟩,⟨Z1127,(R Z4790 u78 78),Z1127,Z1127⟩,⟨(R Z1975 u110 110),Z5815,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2901,Z6924,Z2901,Z2901⟩⟩,⟨⟨(R u4 Z347 4),(R Z4042 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5070,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2193,(R Z6166 u64 64),Z2193,Z2193⟩,⟨Z3084,Z7057,Z3084,Z3084⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4375,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R Z1446 u96 96),Z5284,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u112 (R (R Z2504 u80 80) u110 110) 112),Z6510,(R u112 (R (R Z2504 u80 80) u110 110) 112),(R u112 (R (R Z2504 u80 80) u110 110) 112)⟩,⟨Z3341,(R (R Z7253 u30 30) u110 110),Z3341,Z3341⟩⟩,⟨⟨(R u91 Z958 91),Z4552,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1782,Z5583,Z1782,Z1782⟩,⟨(R u53 Z2736 53),(R Z6775 u110 110),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3593,Z7536,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3651,(R (R Z7596 u30 30) u64 64),(R u1 Z16 1)⟩,⟨(R u68 Z1012 68),Z4697,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1834 4),(R Z5623 u96 96),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2761 53),(R Z6845 u30 30),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3879,(R (R Z7764 u30 30) u110 110),(R u1 Z186 1)⟩,⟨Z1163,(R (R (R Z4832 u78 78) u96 96) u114 114),Z1163,Z1163⟩,⟨Z2014,Z5982,Z2014,Z2014⟩,⟨(R u121 Z2930 121),(R Z6978 u110 110),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4165 u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1329,(R Z5125 u96 96),Z1329,Z1329⟩,⟨Z2252,Z6270,Z2252,Z2252⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7126,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u15 Z717 15),(R (R Z4448 u96 96) u114 114),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1544,(R (R Z5346 u96 96) u114 114),Z1544,Z1544⟩,⟨Z2636,Z6630,Z2636,Z2636⟩,⟨Z3424,(R Z7287 u110 110),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3730,(R Z7649 u30 30),(R u65 Z33 65)⟩,⟨(R u117 Z1067 117),(R Z4752 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1900 117),(R Z5652 u96 96),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2819 53),(R Z6878 u110 110),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z251,(R Z3985 u78 78),Z7806,Z251⟩,⟨Z1197,(R Z4854 u78 78),Z1197,Z1197⟩,⟨(R Z2052 u48 48),Z6054,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z2976 121),(R Z7005 u110 110),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u91 Z522 91),Z4210,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u91 Z1379 91),Z5189,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),Z6402,(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125)⟩,⟨(R Z3232 u64 64),(R Z7167 u110 110),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u1 Z825 1),(R Z4468 u96 96),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u15 Z1569 15),Z5411,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2671,(R (R Z6698 u64 64) u110 110),Z2671,Z2671⟩,⟨Z3498,(R Z7366 u110 110),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3787,(R (R Z7684 u64 64) u110 110),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1113,(R Z4773 u78 78),Z1113,Z1113⟩,⟨Z1942,Z5750,Z1942,Z1942⟩,⟨(R Z2880 u64 64),Z6909,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z328 u79 79),(R (R Z4028 u78 78) u114 114),(R Z7833 u110 110),(R Z328 u79 79)⟩,⟨(R Z1230 u96 96),(R Z4894 u78 78),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2079,Z6118,Z2079,Z2079⟩,⟨(R u121 Z3037 121),(R Z7031 u110 110),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4291 u114 114),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1412,(R Z5245 u96 96),Z1412,Z1412⟩,⟨(R u112 Z2433 112),Z6474,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3291,Z7209,Z3291,Z3291⟩⟩,⟨⟨(R Z914 u114 114),Z4512,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u65 Z1689 65),(R Z5526 u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2716 u114 114),(R Z6747 u64 64),(R Z2716 u114 114),(R Z2716 u114 114)⟩,⟨Z3563,Z7503,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3837,(R Z7732 u64 64),(R u68 Z164 68)⟩,⟨Z1132,(R Z4796 u78 78),Z1132,Z1132⟩,⟨Z1982,(R Z5856 u114 114),Z1982,Z1982⟩,⟨Z2905,Z6929,Z2905,Z2905⟩⟩,⟨⟨(R u68 Z361 68),(R Z4046 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1280 121),(R Z5075 u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2204,Z6190,Z2204,Z2204⟩,⟨Z3089,(R Z7064 u110 110),Z3089,Z3089⟩⟩,⟨⟨Z657,Z4406,Z657,Z657⟩,⟨(R Z1471 u30 30),(R Z5302 u114 114),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6530 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3355,Z7259,Z3355,Z3355⟩⟩,⟨⟨(R u4 Z973 4),Z4604,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1796,(R (R Z5592 u96 96) u114 114),Z1796,Z1796⟩,⟨(R u117 Z2741 117),Z6801,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3614,(R Z7548 u110 110),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3683,(R Z7633 u30 30),(R u65 Z21 65)⟩,⟨(R u53 Z1027 53),Z4708,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1848 68),(R (R Z5640 u96 96) u114 114),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2782 117),(R Z6852 u110 110),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u65 Z207 65),Z3883,(R Z7783 u110 110),(R u65 Z207 65)⟩,⟨Z1172,(R (R Z4836 u78 78) u96 96),Z1172,Z1172⟩,⟨Z2024,Z5994,Z2024,Z2024⟩,⟨(R u121 Z2938 121),(R Z6982 u30 30),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z452,Z4174,Z452,Z452⟩,⟨Z1337,Z5136,Z1337,Z1337⟩,⟨(R (R Z2268 u42 42) u48 48),Z6286,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨(R (R Z3181 u30 30) u64 64),(R (R Z7133 u30 30) u110 110),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4453 u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5350 u96 96),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2647,Z6646,Z2647,Z2647⟩,⟨Z3441,(R Z7291 u64 64),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3746,(R Z7656 u110 110),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1088,(R Z4757 u78 78),Z1088,Z1088⟩,⟨(R u117 Z1909 117),(R Z5695 u114 114),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2833 117),Z6884,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R Z275 u78 78),(R (R Z3997 u78 78) u96 96),(R (R Z7814 u64 64) u110 110),(R Z275 u78 78)⟩,⟨Z1203,(R Z4858 u78 78),Z1203,Z1203⟩,⟨(R Z2056 u48 48),Z6070,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨Z2999,Z7009,Z2999,Z2999⟩⟩,⟨⟨(R Z541 u79 79),Z4236,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u91 Z1386 91),Z5206,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2368,Z6426,Z2368,Z2368⟩,⟨Z3237,Z7177,Z3237,Z3237⟩⟩,⟨⟨Z864,(R Z4489 u114 114),Z864,Z864⟩,⟨Z1594,Z5416,Z1594,Z1594⟩,⟨Z2681,Z6715,Z2681,Z2681⟩,⟨Z3528,(R Z7379 u110 110),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3797,(R Z7691 u30 30),(R u4 Z146 4)⟩,⟨Z1117,(R Z4780 u78 78),Z1117,Z1117⟩,⟨Z1962,(R Z5803 u114 114),Z1962,Z1962⟩,⟨(R Z2885 u64 64),(R Z6913 u110 110),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R Z333 u79 79),(R Z4034 u78 78),(R Z7841 u64 64),(R Z333 u79 79)⟩,⟨Z1235,(R Z4898 u78 78),Z1235,Z1235⟩,⟨(R u106 Z2182 106),Z6134,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7036 u64 64),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4302,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1420,Z5259,Z1420,Z1420⟩,⟨(R u109 Z2441 109),(R Z6489 u64 64),(R u109 Z2441 109),(R u109 Z2441 109)⟩,⟨Z3301,Z7235,Z3301,Z3301⟩⟩,⟨⟨(R Z938 u27 27),(R Z4530 u114 114),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1724,Z5531,Z1724,Z1724⟩,⟨(R u53 Z2722 53),Z6755,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3570,(R Z7518 u110 110),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3859,(R Z7736 u30 30),(R u68 Z168 68)⟩,⟨Z1146,(R Z4814 u78 78),Z1146,Z1146⟩,⟨Z1995,(R Z5862 u114 114),Z1995,Z1995⟩,⟨Z2909,(R Z6949 u30 30),Z2909,Z2909⟩⟩,⟨⟨(R u68 Z373 68),Z4125,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1310 u30 30),Z5087,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2223,Z6210,Z2223,Z2223⟩,⟨Z3093,Z7093,Z3093,Z3093⟩⟩,⟨⟨Z670,Z4418,Z670,Z670⟩,⟨Z1476,Z5306,Z1476,Z1476⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6546 u30 30),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3373,Z7263,Z3373,Z3373⟩⟩,⟨⟨(R u4 Z982 4),Z4614,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1813,(R Z5596 u96 96),Z1813,Z1813⟩,⟨(R u117 Z2747 117),Z6820,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3619,Z7567,Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3635,(R Z7577 u64 64),(R u1 Z8 1)⟩,⟨(R u4 Z990 4),(R Z4681 u114 114),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1818,(R Z5605 u96 96),Z1818,Z1818⟩,⟨(R u53 Z2754 53),(R Z6835 u110 110),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z173 68),Z3866,(R (R Z7747 u30 30) u64 64),(R u68 Z173 68)⟩,⟨Z1155,(R Z4822 u78 78),Z1155,Z1155⟩,⟨Z2004,Z5872,Z2004,Z2004⟩,⟨(R u57 Z2918 57),Z6965,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4138 u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1317,(R Z5115 u96 96),Z1317,Z1317⟩,⟨(R Z2236 u105 105),Z6238,(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨Z3099,Z7112,Z3099,Z3099⟩⟩,⟨⟨(R u16 (R u15 Z710 15) 16),(R Z4426 u96 96),(R u16 (R u15 Z710 15) 16),(R u16 (R u15 Z710 15) 16)⟩,⟨(R Z1495 u125 125),Z5312,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2584,Z6577,Z2584,Z2584⟩,⟨Z3382,(R Z7274 u110 110),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3692,(R Z7642 u64 64),(R u65 Z26 65)⟩,⟨(R u117 Z1053 117),Z4722,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1859 68),(R Z5645 u96 96),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2806,Z6863,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z218 65),(R Z3950 u114 114),(R (R Z7793 u64 64) u110 110),(R u65 Z218 65)⟩,⟨Z1180,(R Z4844 u78 78),Z1180,Z1180⟩,⟨Z2030,Z6022,Z2030,Z2030⟩,⟨(R u57 Z2948 57),(R Z6996 u30 30),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u106 Z476 106),Z4188,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u91 Z1370 91),Z5164,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u112 (R u106 Z2279 106) 112),Z6374,(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,⟨(R (R Z3205 u110 110) u125 125),(R Z7141 u110 110),(R (R Z3205 u110 110) u125 125),(R (R Z3205 u110 110) u125 125)⟩⟩,⟨⟨(R u16 (R u15 Z766 15) 16),(R Z4460 u96 96),(R u16 (R u15 Z766 15) 16),(R u16 (R u15 Z766 15) 16)⟩,⟨(R u15 Z1556 15),Z5388,(R u15 Z1556 15),(R u15 Z1556 15)⟩,⟨Z2660,(R Z6670 u64 64),Z2660,Z2660⟩,⟨Z3472,(R Z7339 u110 110),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3776,(R Z7663 u110 110),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1101 u30 30),(R Z4765 u78 78),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1924,Z5705,Z1924,Z1924⟩,⟨(R u117 Z2844 117),(R Z6900 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z281,(R Z4008 u78 78),Z7821,Z281⟩,⟨Z1209,(R Z4874 u78 78),Z1209,Z1209⟩,⟨(R u112 Z2067 112),(R Z6086 u110 110),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u57 Z3011 57),Z7020,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4250,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u91 Z1391 91),Z5234,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u15 Z2419 15),Z6450,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3246,Z7182,Z3246,Z3246⟩⟩,⟨⟨Z887,Z4500,Z887,Z887⟩,⟨(R u16 Z1614 16),(R (R Z5515 u96 96) u114 114),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2699,(R Z6727 u110 110),Z2699,Z2699⟩,⟨Z3536,(R Z7393 u110 110),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3826,Z7702,(R u4 Z156 4)⟩,⟨Z1124,(R (R Z4786 u78 78) u96 96),Z1124,Z1124⟩,⟨(R Z1972 u110 110),Z5810,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2896,Z6921,Z2896,Z2896⟩⟩,⟨⟨(R u4 Z341 4),(R Z4039 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 Z1268 121),(R Z4903 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R u106 (R Z2187 u105 105) 106) u110 110),Z6150,(R (R u106 (R Z2187 u105 105) 106) u110 110),(R (R u106 (R Z2187 u105 105) 106) u110 110)⟩,⟨(R Z3075 u64 64),Z7048,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z624 u45 45),Z4312,(R Z624 u45 45),(R Z624 u45 45)⟩,⟨(R u91 Z1430 91),Z5281,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u112 Z2497 112),Z6502,(R u112 Z2497 112),(R u112 Z2497 112)⟩,⟨Z3317,(R Z7248 u30 30),Z3317,Z3317⟩⟩,⟨⟨(R u91 Z948 91),Z4545,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R Z1761 u114 114),(R Z5573 u114 114),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u53 Z2729 53),(R Z6763 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3587,(R (R Z7530 u30 30) u64 64),Z3587,Z3587⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3642,(R Z7587 u64 64),(R u1 Z13 1)⟩,⟨(R u68 Z1006 68),(R Z4686 u114 114),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1828 4),(R Z5620 u96 96),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2758 53),(R Z6842 u30 30),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3875,(R (R Z7755 u30 30) u110 110),(R u1 Z180 1)⟩,⟨Z1160,(R (R Z4826 u78 78) u96 96),Z1160,Z1160⟩,⟨Z2010,Z5966,Z2010,Z2010⟩,⟨(R u57 Z2927 57),(R Z6972 u30 30),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4145,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1325,(R Z5122 u96 96),Z1325,Z1325⟩,⟨(R Z2241 u105 105),(R Z6254 u30 30),(R Z2241 u105 105),(R Z2241 u105 105)⟩,⟨Z3103,Z7119,Z3103,Z3103⟩⟩,⟨⟨(R u16 (R u15 Z714 15) 16),(R Z4436 u96 96),(R u16 (R u15 Z714 15) 16),(R u16 (R u15 Z714 15) 16)⟩,⟨Z1531,(R Z5340 u96 96),Z1531,Z1531⟩,⟨Z2632,Z6606,Z2632,Z2632⟩,⟨Z3417,Z7280,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3726,(R Z7646 u30 30),(R u65 Z30 65)⟩,⟨(R u117 Z1062 117),Z4730,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1864 68),(R Z5649 u96 96),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2810 53),Z6872,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z248,(R Z3980 u78 78),Z7800,Z248⟩,⟨Z1184,(R Z4848 u78 78),Z1184,Z1184⟩,⟨Z2040,Z6038,Z2040,Z2040⟩,⟨(R u57 Z2955 57),(R (R Z7000 u30 30) u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u15 Z500 15),(R Z4202 u96 96),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R u91 Z1375 91),Z5185,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u106 Z2284 106),(R Z6386 u110 110),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R (R Z3209 u110 110) u125 125),Z7146,(R (R Z3209 u110 110) u125 125),(R (R Z3209 u110 110) u125 125)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4465 u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u15 Z1563 15),(R Z5407 u114 114),(R u15 Z1563 15),(R u15 Z1563 15)⟩,⟨Z2666,(R Z6686 u64 64),Z2666,Z2666⟩,⟨Z3491,(R (R Z7358 u30 30) u110 110),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3783,Z7676,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1105,(R Z4770 u78 78),Z1105,Z1105⟩,⟨Z1935,(R Z5742 u114 114),Z1935,Z1935⟩,⟨(R u117 Z2848 117),Z6906,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z304,(R (R Z4025 u78 78) u114 114),(R Z7827 u110 110),Z304⟩,⟨Z1221,(R (R Z4891 u78 78) u114 114),Z1221,Z1221⟩,⟨Z2072,Z6102,Z2072,Z2072⟩,⟨(R u121 Z3028 121),(R Z7026 u64 64),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u16 (R u4 Z563 4) 16),Z4270,(R u16 (R u4 Z563 4) 16),(R u16 (R u4 Z563 4) 16)⟩,⟨Z1405,(R (R Z5241 u96 96) u114 114),Z1405,Z1405⟩,⟨(R u112 (R u109 Z2429 109) 112),Z6462,(R u112 (R u109 Z2429 109) 112),(R u112 (R u109 Z2429 109) 112)⟩,⟨(R Z3259 u125 125),(R Z7187 u64 64),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z901,Z4506,Z901,Z901⟩,⟨(R u1 Z1663 1),(R Z5519 u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2713 u114 114),Z6739,(R Z2713 u114 114),(R Z2713 u114 114)⟩,⟨Z3547,Z7495,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3830,(R Z7711 u64 64),(R u68 Z161 68)⟩,⟨Z1128,(R (R Z4793 u78 78) u114 114),Z1128,Z1128⟩,⟨(R Z1976 u110 110),(R Z5853 u114 114),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2902,Z6925,Z2902,Z2902⟩⟩,⟨⟨(R u16 (R u4 Z351 4) 16),(R Z4043 u78 78),(R u16 (R u4 Z351 4) 16),(R u16 (R u4 Z351 4) 16)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5071,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2194,Z6170,Z2194,Z2194⟩,⟨Z3085,(R Z7058 u30 30),Z3085,Z3085⟩⟩,⟨⟨(R u16 Z653 16),Z4386,(R u16 Z653 16),(R u16 Z653 16)⟩,⟨Z1447,(R Z5298 u114 114),Z1447,Z1447⟩,⟨(R u112 (R Z2505 u80 80) 112),Z6514,(R u112 (R Z2505 u80 80) 112),(R u112 (R Z2505 u80 80) 112)⟩,⟨Z3351,(R Z7254 u30 30),Z3351,Z3351⟩⟩,⟨⟨(R u91 Z961 91),(R Z4597 u114 114),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1787,Z5584,Z1787,Z1787⟩,⟨(R u117 Z2737 117),(R Z6778 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3594,Z7537,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3675,(R Z7601 u110 110),(R u1 Z17 1)⟩,⟨(R u68 Z1013 68),Z4698,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1836 4),(R Z5624 u96 96),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2762 53),(R Z6846 u30 30),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u1 Z193 1),Z3880,(R (R (R Z7765 u30 30) u64 64) u110 110),(R u1 Z193 1)⟩,⟨Z1164,(R (R Z4833 u78 78) u96 96),Z1164,Z1164⟩,⟨Z2018,Z5986,Z2018,Z2018⟩,⟨(R u121 Z2932 121),Z6979,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4166 u114 114),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1331,(R Z5126 u96 96),Z1331,Z1331⟩,⟨(R (R Z2264 u42 42) u48 48),Z6274,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7128 u30 30),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u15 Z722 15),(R Z4449 u96 96),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5347 u96 96),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2639,Z6634,Z2639,Z2639⟩,⟨Z3425,(R Z7288 u110 110),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3732,(R Z7650 u30 30),(R u65 Z34 65)⟩,⟨(R u117 Z1069 117),(R Z4754 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1903 117),Z5662,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2820 53),(R (R Z6880 u64 64) u110 110),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z254,(R Z3986 u78 78),(R Z7807 u64 64),Z254⟩,⟨Z1198,(R Z4855 u78 78),Z1198,Z1198⟩,⟨Z2053,Z6058,Z2053,Z2053⟩,⟨(R u121 (R u106 Z2978 106) 121),Z7006,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z523,Z4218,Z523,Z523⟩,⟨(R u91 Z1381 91),Z5191,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),Z6406,(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,⟨(R Z3233 u64 64),(R (R Z7169 u64 64) u110 110),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z840 65),Z4470,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u15 Z1573 15),Z5412,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2675,Z6702,Z2675,Z2675⟩,⟨Z3501,Z7367,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3789,(R Z7686 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1114,(R Z4775 u78 78),Z1114,Z1114⟩,⟨Z1947,Z5751,Z1947,Z1947⟩,⟨(R Z2881 u64 64),Z6910,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z329 u79 79),(R Z4029 u78 78),Z7835,(R Z329 u79 79)⟩,⟨(R Z1232 u96 96),(R Z4895 u78 78),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u106 Z2176 106),Z6122,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7032 u110 110),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4294,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1415 u27 27),(R Z5246 u96 96),(R Z1415 u27 27),(R Z1415 u27 27)⟩,⟨(R u112 Z2435 112),(R Z6478 u110 110),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨(R u112 Z3293 112),(R Z7228 u30 30),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨(R Z915 u114 114),Z4518,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u65 Z1698 65),Z5528,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2717,Z6748,Z2717,Z2717⟩,⟨Z3564,Z7510,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3841,(R Z7733 u30 30),(R u68 Z165 68)⟩,⟨Z1134,(R Z4797 u78 78),Z1134,Z1134⟩,⟨Z1984,(R Z5859 u114 114),Z1984,Z1984⟩,⟨Z2906,Z6930,Z2906,Z2906⟩⟩,⟨⟨(R u68 Z366 68),(R Z4047 u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1288,Z5083,Z1288,Z1288⟩,⟨Z2207,(R Z6194 u30 30),Z2207,Z2207⟩,⟨Z3090,(R Z7067 u64 64),Z3090,Z3090⟩⟩,⟨⟨(R u16 Z663 16),Z4410,(R u16 Z663 16),(R u16 Z663 16)⟩,⟨Z1473,Z5303,Z1473,Z1473⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6534 u30 30),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3357,Z7260,Z3357,Z3357⟩⟩,⟨⟨(R u4 Z976 4),Z4606,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1797,(R Z5593 u96 96),Z1797,Z1797⟩,⟨(R u117 Z2742 117),(R Z6802 u110 110),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3615,(R Z7551 u64 64),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3684,Z7634,(R u65 Z22 65)⟩,⟨(R u53 Z1032 53),Z4713,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1851 68),(R (R Z5641 u96 96) u114 114),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2783 117),Z6853,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u65 Z208 65),Z3884,(R Z7786 u64 64),(R u65 Z208 65)⟩,⟨Z1176,(R (R Z4837 u78 78) u96 96),Z1176,Z1176⟩,⟨Z2025,Z6002,Z2025,Z2025⟩,⟨(R u121 Z2943 121),Z6983,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z461,Z4178,Z461,Z461⟩,⟨Z1338,Z5137,Z1338,Z1338⟩,⟨(R u112 (R u106 Z2269 106) 112),Z6350,(R u112 (R u106 Z2269 106) 112),(R u112 (R u106 Z2269 106) 112)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7134 u30 30),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u16 (R u15 Z759 15) 16),(R Z4454 u96 96),(R u16 (R u15 Z759 15) 16),(R u16 (R u15 Z759 15) 16)⟩,⟨(R Z1551 u78 78),(R Z5351 u96 96),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2648,(R Z6650 u64 64),Z2648,Z2648⟩,⟨Z3465,(R Z7292 u64 64),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3749,Z7657,(R u4 (R u1 Z38 1) 4)⟩,⟨Z1095,(R Z4759 u78 78),Z1095,Z1095⟩,⟨(R u117 (R u109 Z1911 109) 117),Z5698,(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u117 Z2834 117),Z6885,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R Z276 u78 78),(R (R Z4000 u78 78) u96 96),(R Z7816 u64 64),(R Z276 u78 78)⟩,⟨Z1205,(R (R Z4870 u78 78) u114 114),Z1205,Z1205⟩,⟨(R u112 Z2058 112),Z6074,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u57 Z3000 57),Z7010,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z546,Z4238,Z546,Z546⟩,⟨(R u91 Z1387 91),Z5207,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R (R Z2370 u42 42) u45 45) u48 48),Z6430,(R (R (R Z2370 u42 42) u45 45) u48 48),(R (R (R Z2370 u42 42) u45 45) u48 48)⟩,⟨Z3242,(R Z7178 u30 30),Z3242,Z3242⟩⟩,⟨⟨Z871,(R Z4490 u114 114),Z871,Z871⟩,⟨(R u91 Z1597 91),Z5417,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2683,Z6719,Z2683,Z2683⟩,⟨Z3530,(R Z7384 u110 110),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3801,(R (R Z7693 u30 30) u110 110),(R u4 Z152 4)⟩,⟨Z1118,(R Z4781 u78 78),Z1118,Z1118⟩,⟨Z1963,(R Z5804 u114 114),Z1963,Z1963⟩,⟨Z2890,Z6914,Z2890,Z2890⟩⟩,⟨⟨Z334,(R Z4035 u78 78),(R Z7842 u64 64),Z334⟩,⟨(R u57 Z1242 57),(R Z4899 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R u106 (R Z2183 u105 105) 106) u110 110),Z6138,(R (R u106 (R Z2183 u105 105) 106) u110 110),(R (R u106 (R Z2183 u105 105) 106) u110 110)⟩,⟨Z3052,Z7037,Z3052,Z3052⟩⟩,⟨⟨(R u68 Z592 68),Z4303,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u91 Z1422 91),Z5263,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2444,(R Z6490 u64 64),Z2444,Z2444⟩,⟨(R u112 Z3302 112),(R Z7237 u64 64),(R u112 Z3302 112),(R u112 Z3302 112)⟩⟩,⟨⟨Z940,Z4534,Z940,Z940⟩,⟨(R Z1734 u42 42),Z5538,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u53 Z2723 53),Z6756,(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3581,(R Z7521 u64 64),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3860,(R (R Z7737 u30 30) u110 110),(R u68 Z169 68)⟩,⟨Z1150,(R Z4815 u78 78),Z1150,Z1150⟩,⟨Z1998,Z5865,Z1998,Z1998⟩,⟨Z2910,Z6950,Z2910,Z2910⟩⟩,⟨⟨(R u68 Z379 68),Z4127,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1311 u30 30),Z5104,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2224,Z6214,Z2224,Z2224⟩,⟨Z3095,(R Z7094 u64 64),Z3095,Z3095⟩⟩,⟨⟨(R u16 (R u15 Z706 15) 16),(R Z4421 u96 96),(R u16 (R u15 Z706 15) 16),(R u16 (R u15 Z706 15) 16)⟩,⟨Z1479,Z5308,Z1479,Z1479⟩,⟨Z2576,(R Z6550 u30 30),Z2576,Z2576⟩,⟨Z3375,(R Z7264 u64 64),Z3375,Z3375⟩⟩,⟨⟨(R u4 Z984 4),(R Z4674 u114 114),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1814,(R Z5597 u96 96),Z1814,Z1814⟩,⟨(R u117 Z2748 117),Z6823,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3620,(R Z7568 u30 30),Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3637,(R Z7578 u30 30),(R u1 Z9 1)⟩,⟨(R u68 Z999 68),(R Z4682 u114 114),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1822 4),(R Z5606 u96 96),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2755 53),(R Z6838 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z174 68),Z3868,(R (R Z7750 u30 30) u110 110),(R u68 Z174 68)⟩,⟨Z1156,(R Z4823 u78 78),Z1156,Z1156⟩,⟨Z2007,Z5954,Z2007,Z2007⟩,⟨(R u57 Z2920 57),(R Z6967 u110 110),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4141,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1319,(R Z5116 u96 96),Z1319,Z1319⟩,⟨(R Z2237 u105 105),Z6242,(R Z2237 u105 105),(R Z2237 u105 105)⟩,⟨Z3100,(R Z7114 u110 110),Z3100,Z3100⟩⟩,⟨⟨(R u16 (R u15 Z711 15) 16),(R Z4428 u96 96),(R u16 (R u15 Z711 15) 16),(R u16 (R u15 Z711 15) 16)⟩,⟨(R Z1496 u125 125),Z5328,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2585,Z6582,Z2585,Z2585⟩,⟨Z3412,(R Z7277 u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3694,(R Z7643 u30 30),(R u65 Z27 65)⟩,⟨(R u117 Z1056 117),Z4726,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1860 68),(R Z5646 u96 96),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2807 53),(R Z6865 u110 110),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3954,(R Z7795 u64 64),(R u65 Z219 65)⟩,⟨Z1181,(R Z4845 u78 78),Z1181,Z1181⟩,⟨Z2033,(R Z6026 u64 64),Z2033,Z2033⟩,⟨(R u57 Z2950 57),(R (R Z6997 u30 30) u110 110),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u106 Z482 106),Z4190,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u91 Z1372 91),(R Z5179 u114 114),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u112 (R u106 Z2280 106) 112),Z6377,(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,⟨(R Z3206 u125 125),Z7142,(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩,⟨⟨(R u16 Z772 16),(R Z4461 u96 96),(R u16 Z772 16),(R u16 Z772 16)⟩,⟨Z1557,(R Z5403 u114 114),Z1557,Z1557⟩,⟨Z2661,(R Z6674 u110 110),Z2661,Z2661⟩,⟨Z3475,(R Z7342 u64 64),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3778,(R Z7666 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1102 u30 30),(R Z4766 u78 78),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1928,Z5721,Z1928,Z1928⟩,⟨(R u117 Z2845 117),Z6901,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u15 Z290 15),(R Z4013 u78 78),(R Z7822 u64 64),(R u15 Z290 15)⟩,⟨Z1211,(R Z4875 u78 78),Z1211,Z1211⟩,⟨Z2068,Z6090,Z2068,Z2068⟩,⟨(R u57 Z3013 57),(R Z7021 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u16 (R u4 Z557 4) 16),Z4252,(R u16 (R u4 Z557 4) 16),(R u16 (R u4 Z557 4) 16)⟩,⟨(R u91 Z1392 91),(R Z5235 u96 96),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u15 Z2420 15),(R Z6454 u30 30),(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3247,(R Z7184 u110 110),Z3247,Z3247⟩⟩,⟨⟨Z888,Z4502,Z888,Z888⟩,⟨(R u16 Z1623 16),(R Z5516 u96 96),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2700,(R Z6730 u64 64),Z2700,Z2700⟩,⟨Z3538,(R (R Z7394 u64 64) u110 110),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3827,Z7703,(R u4 Z157 4)⟩,⟨Z1125,(R Z4787 u78 78),Z1125,Z1125⟩,⟨Z1973,Z5813,Z1973,Z1973⟩,⟨Z2899,(R Z6922 u30 30),Z2899,Z2899⟩⟩,⟨⟨(R u16 (R u4 Z345 4) 16),(R Z4040 u78 78),(R u16 (R u4 Z345 4) 16),(R u16 (R u4 Z345 4) 16)⟩,⟨(R u121 Z1270 121),Z5057,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2189,(R Z6154 u110 110),Z2189,Z2189⟩,⟨(R Z3078 u64 64),(R Z7049 u110 110),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u109 Z644 109),(R Z4370 u96 96),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1435,Z5282,Z1435,Z1435⟩,⟨(R u112 (R (R Z2502 u80 80) u110 110) 112),Z6506,(R u112 (R (R Z2502 u80 80) u110 110) 112),(R u112 (R (R Z2502 u80 80) u110 110) 112)⟩,⟨Z3331,(R Z7251 u30 30),Z3331,Z3331⟩⟩,⟨⟨(R u91 Z952 91),Z4546,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1765,(R Z5576 u114 114),Z1765,Z1765⟩,⟨(R u53 Z2732 53),Z6767,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3589,Z7533,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3645,(R Z7588 u30 30),(R u1 Z14 1)⟩,⟨(R u68 Z1008 68),(R Z4690 u114 114),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1831 4),(R Z5621 u96 96),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2759 53),(R Z6843 u30 30),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u1 Z181 1),Z3876,(R (R Z7758 u30 30) u64 64),(R u1 Z181 1)⟩,⟨Z1161,(R (R Z4827 u78 78) u96 96),Z1161,Z1161⟩,⟨Z2012,Z5974,Z2012,Z2012⟩,⟨(R u57 Z2928 57),Z6973,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4146,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1326,(R Z5123 u96 96),Z1326,Z1326⟩,⟨Z2242,Z6262,Z2242,Z2242⟩,⟨Z3104,Z7123,Z3104,Z3104⟩⟩,⟨⟨(R u16 (R u15 Z715 15) 16),(R (R Z4445 u96 96) u114 114),(R u16 (R u15 Z715 15) 16),(R u16 (R u15 Z715 15) 16)⟩,⟨Z1533,(R Z5341 u96 96),Z1533,Z1533⟩,⟨Z2634,Z6622,Z2634,Z2634⟩,⟨Z3418,(R Z7282 u64 64),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3727,(R Z7647 u30 30),(R u65 Z31 65)⟩,⟨(R u117 Z1064 117),Z4732,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1871,(R Z5650 u96 96),Z1871,Z1871⟩,⟨(R u53 Z2817 53),(R Z6873 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z249,(R Z3982 u78 78),Z7803,Z249⟩,⟨Z1186,(R Z4850 u78 78),Z1186,Z1186⟩,⟨Z2042,Z6046,Z2042,Z2042⟩,⟨(R u121 Z2973 121),Z7003,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u15 Z506 15),Z4206,(R u15 Z506 15),(R u15 Z506 15)⟩,⟨(R u91 Z1376 91),Z5186,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u109 Z2336 109),Z6394,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3211,(R Z7154 u110 110),Z3211,Z3211⟩⟩,⟨⟨(R u1 Z819 1),(R Z4466 u96 96),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u15 Z1567 15),Z5408,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2667,(R Z6690 u110 110),Z2667,Z2667⟩,⟨Z3493,(R (R Z7361 u30 30) u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3784,(R Z7677 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1108,(R (R Z4771 u78 78) u96 96),Z1108,Z1108⟩,⟨Z1937,Z5746,Z1937,Z1937⟩,⟨Z2859,(R Z6907 u30 30),Z2859,Z2859⟩⟩,⟨⟨Z310,(R (R Z4026 u78 78) u114 114),(R Z7831 u64 64),Z310⟩,⟨Z1224,(R (R Z4892 u78 78) u114 114),Z1224,Z1224⟩,⟨(R u112 Z2073 112),Z6106,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7027 u110 110),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u16 (R u4 Z564 4) 16),Z4278,(R u16 (R u4 Z564 4) 16),(R u16 (R u4 Z564 4) 16)⟩,⟨Z1407,(R Z5243 u96 96),Z1407,Z1407⟩,⟨(R u112 (R u109 Z2430 109) 112),Z6466,(R u112 (R u109 Z2430 109) 112),(R u112 (R u109 Z2430 109) 112)⟩,⟨(R Z3260 u125 125),(R Z7205 u30 30),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z911,Z4508,Z911,Z911⟩,⟨(R u1 Z1666 1),(R Z5520 u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2714 u114 114),(R Z6744 u110 110),(R Z2714 u114 114),(R Z2714 u114 114)⟩,⟨Z3548,Z7501,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3831,(R Z7728 u110 110),(R u68 Z162 68)⟩,⟨Z1129,(R Z4794 u78 78),Z1129,Z1129⟩,⟨Z1977,(R Z5854 u114 114),Z1977,Z1977⟩,⟨Z2903,Z6926,Z2903,Z2903⟩⟩,⟨⟨(R u16 (R u4 Z352 4) 16),(R Z4044 u78 78),(R u16 (R u4 Z352 4) 16),(R u16 (R u4 Z352 4) 16)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5072,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2196,Z6178,Z2196,Z2196⟩,⟨Z3086,Z7059,Z3086,Z3086⟩⟩,⟨⟨(R u16 Z654 16),(R Z4398 u114 114),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨(R Z1469 u30 30),(R Z5299 u114 114),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u112 (R (R Z2506 u80 80) u110 110) 112),(R Z6518 u110 110),(R u112 (R (R Z2506 u80 80) u110 110) 112),(R u112 (R (R Z2506 u80 80) u110 110) 112)⟩,⟨Z3352,(R (R Z7256 u30 30) u64 64),Z3352,Z3352⟩⟩,⟨⟨Z966,(R Z4598 u114 114),Z966,Z966⟩,⟨Z1788,(R Z5587 u96 96),Z1788,Z1788⟩,⟨(R u117 Z2738 117),(R Z6796 u30 30),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3596,Z7540,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3677,Z7606,(R u1 Z18 1)⟩,⟨(R u68 Z1015 68),Z4702,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1837 4),(R (R Z5638 u96 96) u114 114),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2763 53),(R (R Z6847 u30 30) u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3881,(R (R Z7767 u30 30) u64 64),(R u65 Z202 65)⟩,⟨Z1165,(R (R Z4834 u78 78) u96 96),Z1165,Z1165⟩,⟨Z2021,(R Z5990 u30 30),Z2021,Z2021⟩,⟨(R u121 Z2934 121),Z6980,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z436 u105 105),Z4170,(R Z436 u105 105),(R Z436 u105 105)⟩,⟨Z1334,Z5134,Z1334,Z1334⟩,⟨(R Z2266 u42 42),(R Z6278 u110 110),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3158,(R Z7131 u30 30),Z3158,Z3158⟩⟩,⟨⟨(R u15 Z723 15),(R Z4450 u96 96),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R Z1548 u96 96),(R Z5348 u96 96),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2645,(R Z6638 u110 110),Z2645,Z2645⟩,⟨Z3427,(R (R Z7289 u64 64) u110 110),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z35,Z3743,(R (R Z7651 u30 30) u64 64),Z35⟩,⟨Z1070,(R (R Z4755 u78 78) u96 96),Z1070,Z1070⟩,⟨(R u117 (R u109 Z1905 109) 117),(R Z5693 u114 114),(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u53 Z2821 53),(R Z6882 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z257,(R Z3988 u78 78),Z7810,Z257⟩,⟨Z1200,(R Z4856 u78 78),Z1200,Z1200⟩,⟨(R Z2054 u48 48),(R Z6062 u30 30),(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u121 Z2979 121),Z7007,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u91 Z529 91),(R Z4230 u114 114),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u91 Z1384 91),Z5192,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),Z6422,(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125)⟩,⟨(R Z3234 u64 64),(R Z7171 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u65 Z849 65),Z4472,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u91 Z1590 91),Z5413,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2677,(R Z6710 u64 64),Z2677,Z2677⟩,⟨Z3505,(R Z7369 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3791,(R Z7687 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1115,(R (R Z4778 u78 78) u114 114),Z1115,Z1115⟩,⟨Z1954,Z5752,Z1954,Z1954⟩,⟨(R Z2883 u64 64),Z6911,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z330,(R Z4031 u78 78),(R Z7837 u110 110),Z330⟩,⟨(R Z1233 u96 96),(R Z4896 u78 78),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u106 Z2177 106),Z6126,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 Z3039 121),(R (R Z7033 u64 64) u110 110),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4297,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1418 u27 27),Z5256,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u109 Z2438 109),Z6482,(R u109 Z2438 109),(R u109 Z2438 109)⟩,⟨(R u112 Z3296 112),Z7229,(R u112 Z3296 112),(R u112 Z3296 112)⟩⟩,⟨⟨(R Z916 u114 114),Z4520,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R Z1706 u105 105),Z5529,(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨(R Z2718 u114 114),Z6750,(R Z2718 u114 114),(R Z2718 u114 114)⟩,⟨Z3566,(R Z7511 u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3854,(R Z7734 u30 30),(R u68 Z166 68)⟩,⟨Z1135,(R Z4798 u78 78),Z1135,Z1135⟩,⟨Z1986,(R Z5860 u114 114),Z1986,Z1986⟩,⟨Z2907,(R Z6931 u64 64),Z2907,Z2907⟩⟩,⟨⟨(R u68 Z367 68),(R Z4048 u78 78),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1302,Z5084,Z1302,Z1302⟩,⟨Z2220,Z6202,Z2220,Z2220⟩,⟨Z3091,Z7084,Z3091,Z3091⟩⟩,⟨⟨(R u16 Z665 16),Z4413,(R u16 Z665 16),(R u16 Z665 16)⟩,⟨Z1474,Z5304,Z1474,Z1474⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6538 u30 30),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3359,(R Z7261 u110 110),Z3359,Z3359⟩⟩,⟨⟨(R u4 Z978 4),Z4610,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1803,(R Z5594 u96 96),Z1803,Z1803⟩,⟨(R u117 Z2744 117),(R Z6805 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3616,Z7554,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3686,Z7637,(R u65 Z23 65)⟩,⟨(R u53 Z1036 53),Z4714,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u68 Z1853 68),(R (R Z5642 u96 96) u114 114),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2787 117),Z6854,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z212 65),Z3885,(R Z7787 u110 110),(R u65 Z212 65)⟩,⟨Z1177,(R Z4838 u78 78),Z1177,Z1177⟩,⟨Z2026,Z6006,Z2026,Z2026⟩,⟨(R (R u121 (R Z2945 u105 105) 121) u125 125),(R Z6991 u64 64),(R (R u121 (R Z2945 u105 105) 121) u125 125),(R (R u121 (R Z2945 u105 105) 121) u125 125)⟩⟩,⟨⟨(R Z462 u42 42),Z4181,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1339,Z5147,Z1339,Z1339⟩,⟨(R u106 Z2271 106),Z6354,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R Z3183 u30 30),(R Z7135 u30 30),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u16 (R u15 Z760 15) 16),(R Z4455 u96 96),(R u16 (R u15 Z760 15) 16),(R u16 (R u15 Z760 15) 16)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5361,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2649,Z6654,Z2649,Z2649⟩,⟨Z3469,(R Z7316 u110 110),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3756,Z7658,(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1097 u30 30),(R (R Z4762 u78 78) u114 114),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u117 Z1913 117),Z5699,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2835 117),(R Z6891 u30 30),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z277,(R Z4002 u78 78),(R Z7817 u64 64),Z277⟩,⟨Z1206,(R Z4871 u78 78),Z1206,Z1206⟩,⟨Z2059,Z6077,Z2059,Z2059⟩,⟨(R u57 Z3001 57),Z7013,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4242,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 Z1388 91),(R Z5222 u96 96),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R Z2374 u42 42) u48 48),(R Z6434 u110 110),(R (R Z2374 u42 42) u48 48),(R (R Z2374 u42 42) u48 48)⟩,⟨Z3243,Z7179,Z3243,Z3243⟩⟩,⟨⟨Z879,Z4496,Z879,Z879⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z5509 u96 96),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2684,Z6722,Z2684,Z2684⟩,⟨Z3531,Z7385,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3803,(R (R Z7696 u30 30) u64 64),(R u4 Z153 4)⟩,⟨Z1119,(R Z4782 u78 78),Z1119,Z1119⟩,⟨Z1966,Z5807,Z1966,Z1966⟩,⟨Z2893,Z6915,Z2893,Z2893⟩⟩,⟨⟨(R u4 Z335 4),(R Z4036 u78 78),(R (R Z7851 u64 64) u110 110),(R u4 Z335 4)⟩,⟨(R u57 Z1253 57),(R Z4900 u78 78),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R u106 (R Z2184 u105 105) 106) u110 110),Z6142,(R (R u106 (R Z2184 u105 105) 106) u110 110),(R (R u106 (R Z2184 u105 105) 106) u110 110)⟩,⟨Z3072,Z7042,Z3072,Z3072⟩⟩,⟨⟨(R Z595 u80 80),Z4305,(R Z595 u80 80),(R Z595 u80 80)⟩,⟨(R u91 Z1423 91),Z5264,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u112 Z2485 112),(R Z6491 u64 64),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨(R u112 Z3304 112),(R Z7238 u30 30),(R u112 Z3304 112),(R u112 Z3304 112)⟩⟩,⟨⟨(R Z941 u27 27),Z4538,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R Z1736 u42 42),Z5540,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u53 Z2724 53),Z6757,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3583,(R Z7522 u30 30),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3861,(R Z7738 u30 30),(R u68 Z170 68)⟩,⟨Z1151,(R Z4817 u78 78),Z1151,Z1151⟩,⟨Z2000,Z5866,Z2000,Z2000⟩,⟨Z2911,Z6953,Z2911,Z2911⟩⟩,⟨⟨(R Z384 u80 80),Z4133,(R Z384 u80 80),(R Z384 u80 80)⟩,⟨(R Z1313 u30 30),Z5106,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2232,(R Z6218 u110 110),Z2232,Z2232⟩,⟨Z3096,(R Z7097 u30 30),Z3096,Z3096⟩⟩,⟨⟨(R u16 (R u15 Z707 15) 16),(R Z4422 u96 96),(R u16 (R u15 Z707 15) 16),(R u16 (R u15 Z707 15) 16)⟩,⟨Z1481,Z5309,Z1481,Z1481⟩,⟨Z2581,(R (R Z6554 u30 30) u110 110),Z2581,Z2581⟩,⟨Z3376,Z7266,Z3376,Z3376⟩⟩,⟨⟨(R u4 Z986 4),(R Z4676 u114 114),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1815,(R Z5599 u96 96),Z1815,Z1815⟩,⟨(R u117 Z2751 117),(R Z6825 u110 110),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3627,Z7572,Z3627,Z3627⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33553 ok33553)
