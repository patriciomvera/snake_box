import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s28569 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3359067) (lf 90119) (lf 90119)) (node (lf 6641602578041397330052) (lf 9298077847537477845046) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 98530627489893313900199942) (lf 720654011879129102) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7584194637) (lf 936845485690978352) (lf 7584194637) (lf 7584194637))) (node (node (lf 9597722763) (lf 126452897726510) (lf 9597722763) (lf 9597722763)) (node (lf 8707709976289488486564) (lf 138552827412566) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16174948497) (lf 7231862348601457147924) (lf 16174948497) (lf 16174948497)) (lf 8121131061)) (node (node (lf 12013756563) (lf 1080990363466727526) (lf 12013756563) (lf 12013756563)) (node (lf 9002857885867424759956) (lf 9372081013107238862932) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 118211661586583) (lf 7674674279463350894614) (lf 118211661586583) (lf 118211661586583)) (lf 1139548161054703804)) (node (node (lf 981886983751221386) (lf 1080976068271767598) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 103916399648923) (lf 675616916093714444) (lf 103916399648923) (lf 103916399648923)) (node (lf 14967054497) (lf 7010555469509138186272) (lf 14967054497) (lf 14967054497)) (lf 3408175))) (node (node (node (lf 1597575) (lf 3457387) (lf 1597575) (lf 1597575)) (node (lf 3288670247) (lf 126456320278586) (lf 3288670247) (lf 3288670247)) (node (lf 5302231115) (lf 7305703364793423233038) (lf 5302231115) (lf 5302231115)) (node (lf 7584211047) (lf 936849883737489464) (lf 7584211047) (lf 7584211047))) (node (node (lf 13758472331) (lf 12483354682) (lf 13758472331) (lf 13758472331)) (node (lf 62125695672337) (lf 139654889193596) (lf 62125695672337) (lf 62125695672337)) (node (lf 14430134419) (lf 7231970434992514236436) (lf 14430134419) (lf 14430134419)) (lf 8121147495)) (node (node (lf 1237015) (lf 8043591158634331406380) (lf 1237015) (lf 1237015)) (node (lf 135802505339063) (lf 9298240003512342544486) (lf 135802505339063) (lf 135802505339063)) (node (lf 12691900403601361141784) (lf 7305793441184017317910) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 8389599345)) (node (node (lf 103364831641740) (lf 1144046255204073518) (lf 103364831641740) (lf 103364831641740)) (node (lf 139100906021045) (lf 828739303424589836) (lf 139100906021045) (lf 139100906021045)) (node (lf 134156257886372) (lf 855771896305139744) (lf 134156257886372) (lf 134156257886372)) (lf 3277113))) (node (node (node (lf 122887) (lf 3375485) (lf 122887) (lf 122887)) (node (lf 3154485291) (lf 9298140900131284402234) (lf 3154485291) (lf 3154485291)) (node (lf 59929625468941) (lf 7305766415188206534670) (lf 59929625468941) (lf 59929625468941)) (node (lf 13577312605488510795824) (lf 8191291220809935880252) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 2214731791) (lf 16107217008) (lf 2214731791) (lf 2214731791)) (node (lf 12282405043) (lf 9298239989218691383372) (lf 12282405043) (lf 12282405043)) (node (lf 119311307530437) (lf 7010456384819777716246) (lf 119311307530437) (lf 119311307530437)) (lf 16577781975)) (node (node (lf 3825410071) (lf 8043699245025388494892) (lf 3825410071) (lf 3825410071)) (node (lf 31339772813353) (lf 846764697520144416) (lf 31339772813353) (lf 31339772813353)) (node (lf 104576584825608357357895706) (lf 6789194537325686030362) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3293449)) (node (node (lf 6375858203) (lf 138550545711156) (lf 6375858203) (lf 6375858203)) (node (lf 8523341879) (lf 666610816350584846) (lf 8523341879) (lf 8523341879)) (node (lf 16712081639) (lf 7674692301558441803812) (lf 16712081639) (lf 16712081639)) (lf 3342661))) (node (node (node (lf 1187975) (lf 11543814188) (lf 1187975) (lf 1187975)) (node (lf 97318390292645) (lf 14630469710) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535523106831) (lf 7674521155976508391444) (lf 44535523106831) (lf 44535523106831)) (node (lf 811091) (lf 972886377337913414) (lf 811091) (lf 811091))) (node (node (lf 11879587985) (lf 119855827861582) (lf 11879587985) (lf 11879587985)) (node (lf 64324987297813) (lf 1144034160575987790) (lf 64324987297813) (lf 64324987297813)) (node (lf 52232775720983) (lf 6936714444521079078934) (lf 52232775720983) (lf 52232775720983)) (lf 1007675)) (node (node (lf 14563942553) (lf 1135007169977434158) (lf 14563942553) (lf 14563942553)) (node (lf 833265998702641304) (lf 936853182742134846) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 52232909938767) (lf 8191210137324945391642) (lf 52232909938767) (lf 52232909938767)) (lf 3490079)) (node (node (lf 11476983971) (lf 9150422830154240180278) (lf 11476983971) (lf 11476983971)) (node (lf 945866985711370435) (lf 6789095451536813932558) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 811083) (lf 999890383050342438) (lf 811083) (lf 811083)) (lf 3342673)))) (node (node (node (node (lf 548875) (lf 3490139) (lf 548875) (lf 548875)) (node (lf 88859811084653856798556166) (lf 8855401025763917086774) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 117661100425350) (lf 738668410388643854) (lf 117661100425350) (lf 117661100425350)) (node (lf 7315497005) (lf 7010609525898806263864) (lf 7315497005) (lf 7315497005))) (node (node (lf 10403045515) (lf 12080021509) (lf 10403045515) (lf 10403045515)) (node (lf 8707709976289488437388) (lf 136354072559706) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6107603027) (lf 6789194534027151147028) (lf 6107603027) (lf 6107603027)) (lf 16980582645)) (node (node (lf 10182836929063844724740) (lf 1144046255204073477) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1499191) (lf 8855473100950141190230) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571270) (lf 7010609507207108591638) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 140204310388959)) (node (node (lf 10403094669) (lf 136347495546926) (lf 10403094669) (lf 10403094669)) (node (lf 9224227824150620029098) (lf 6125039685380314759180) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 122060287901856) (lf 8191147090228696973344) (lf 122060287901856) (lf 122060287901856)) (lf 3244337))) (node (node (node (lf 1335443) (lf 3408241) (lf 1335443) (lf 1335443)) (node (lf 3825606697) (lf 139650460008506) (lf 3825606697) (lf 3825606697)) (node (lf 14698520779) (lf 6936804512115580141582) (lf 14698520779) (lf 14698520779)) (node (lf 8523735143) (lf 999900278654992440) (lf 8523735143) (lf 8523735143))) (node (node (lf 112711552868493) (lf 13691297868) (lf 112711552868493) (lf 112711552868493)) (node (lf 132503030833297) (lf 1135019264605536332) (lf 132503030833297) (lf 132503030833297)) (node (lf 1744981) (lf 7305766418486741418004) (lf 1744981) (lf 1744981)) (lf 8523800663)) (node (node (lf 100615582834835) (lf 112161729380396) (lf 100615582834835) (lf 100615582834835)) (node (lf 105015642841255) (lf 846753702403866636) (lf 105015642841255) (lf 105015642841255)) (node (lf 16711885015) (lf 936831192039817238) (lf 16711885015) (lf 16711885015)) (lf 3195139)) (node (node (lf 6375612443) (lf 100067638165556) (lf 6375612443) (lf 6375612443)) (node (lf 16980091061) (lf 7305793435686459179020) (lf 16980091061) (lf 16980091061)) (node (lf 13208400242012121219110) (lf 882793494069411872) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3391803))) (node (node (node (lf 1171591) (lf 3473789) (lf 1171591) (lf 1171591)) (node (lf 3959775243) (lf 9372062984415078187066) (lf 3959775243) (lf 3959775243)) (node (lf 114912724082829) (lf 7305793436785970806798) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175177937) (lf 891817185998585918) (lf 16175177937) (lf 16175177937))) (node (node (lf 3288473613) (lf 16912449541) (lf 3288473613) (lf 3288473613)) (node (lf 12550856883) (lf 9372081008709192351820) (lf 12550856883) (lf 12550856883)) (node (lf 119311307415701) (lf 693636812161368086) (lf 119311307415701) (lf 119311307415701)) (lf 8120901689)) (node (node (lf 5972893717) (lf 8855401020266358947884) (lf 5972893717) (lf 5972893717)) (node (lf 66524279119913) (lf 1130506872374657072) (lf 66524279119913) (lf 66524279119913)) (node (lf 122610245001371) (lf 7674638252865355120666) (lf 122610245001371) (lf 122610245001371)) (lf 3244301)) (node (node (lf 6375858191) (lf 9298077846437966217268) (lf 6375858191) (lf 6375858191)) (node (lf 139650796044470) (lf 6124994650483552600078) (lf 139650796044470) (lf 139650796044470)) (node (lf 1974441) (lf 999889283538714660) (lf 1974441) (lf 1974441)) (lf 3260743))) (node (node (node (lf 1253509) (lf 963864887317676076) (lf 1253509) (lf 1253509)) (node (lf 95119232770189) (lf 16912449614) (lf 95119232770189) (lf 95119232770189)) (node (lf 100949364644900102929465414) (lf 7674539170375017906196) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2023669) (lf 999917870841036888) (lf 2023669) (lf 2023669))) (node (node (lf 1204243) (lf 138547525812302) (lf 1204243) (lf 1204243)) (node (lf 103916265447603) (lf 1144046255204073550) (lf 103916265447603) (lf 103916265447603)) (node (lf 103367511432038939215151126) (lf 7305658333195195957270) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2056379)) (node (node (lf 3959644179) (lf 1116994970222805038) (lf 3959644179) (lf 3959644179)) (node (lf 1116994424628641944) (lf 6493893502061884063756) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 6376087631) (lf 6493992592248802672672) (lf 6376087631) (lf 6376087631)) (lf 3244321)) (node (node (lf 88253503491431971867082756) (lf 12214452278) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 11953832472922519257092) (lf 7305604285601620901902) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1958125) (lf 8191183127821809025072) (lf 1958125) (lf 1958125)) (lf 3490133)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875298467) (lf 9298140897932261146678) (lf 127005875298467) (lf 127005875298467)) (node (lf 1035945575395639430) (lf 7305658328797149446158) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175177901) (lf 7674701319752812838968) (lf 16175177901) (lf 16175177901))) (node (node (lf 13624369291) (lf 12214902838) (lf 13624369291) (lf 13624369291)) (node (lf 34637770711055) (lf 136354877866086) (lf 34637770711055) (lf 34637770711055)) (node (lf 6107586627) (lf 7674638249566820237332) (lf 6107586627) (lf 6107586627)) (lf 2072821)) (node (node (lf 12147925139) (lf 1144052852273938439) (lf 12147925139) (lf 12147925139)) (node (lf 34638307581975) (lf 9372062999808240975958) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798002144061472918) (lf 846759199492243478) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1148555360443678942)) (node (node (lf 12684894357) (lf 981902372551442478) (lf 12684894357) (lf 12684894357)) (node (lf 9224227823600260169882) (lf 720652912367501324) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 843875) (lf 7674674284960909033504) (lf 843875) (lf 843875)) (lf 3473717))) (node (node (node (lf 106501) (lf 3391859) (lf 106501) (lf 106501)) (node (lf 1384615) (lf 1135009369000886330) (lf 1384615) (lf 1384615)) (node (lf 981896882577490058) (lf 828740402936217614) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 8523735087) (lf 7674728343549600366652) (lf 8523735087) (lf 8523735087))) (node (node (lf 5301723147) (lf 14228168788) (lf 5301723147) (lf 5301723147)) (node (lf 131953275011216) (lf 9150539935839179931724) (lf 131953275011216) (lf 131953275011216)) (node (lf 51133264076869) (lf 7969930269934786052116) (lf 51133264076869) (lf 51133264076869)) (lf 7986667575)) (node (node (lf 819738705199775878) (lf 119858310889516) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 135801968320663) (lf 855762001170251790) (lf 135801968320663) (lf 135801968320663)) (node (lf 136903762026649) (lf 6493974574551758274586) (lf 136903762026649) (lf 136903762026649)) (lf 3416479)) (node (node (lf 4228128783) (lf 112162266251316) (lf 4228128783) (lf 4228128783)) (node (lf 34638576148527) (lf 999876089399181324) (lf 34638576148527) (lf 34638576148527)) (node (lf 16577781959) (lf 972865486616985632) (lf 16577781959) (lf 16577781959)) (lf 3522875))) (node (node (node (lf 204807) (lf 3408255) (lf 204807) (lf 204807)) (node (lf 12550758563) (lf 117661435084876) (lf 12550758563) (lf 12550758563)) (node (lf 130305886822541) (lf 891790797719519246) (lf 130305886822541) (lf 130305886822541)) (node (lf 1085498367919390896) (lf 7674737355146901635140) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 5436219409) (lf 17046683653) (lf 5436219409) (lf 5436219409)) (node (lf 12550824083) (lf 1035945568885194830) (lf 12550824083) (lf 12550824083)) (node (lf 972894631594852500) (lf 6936696430122569564182) (lf 972894631594852500) (lf 972894631594852500)) (lf 16712114393)) (node (node (lf 10268893333) (lf 98961281417262) (lf 10268893333) (lf 10268893333)) (node (lf 11511308765289616048152) (lf 101161714286648) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1126020317460381850) (lf 8191183115727181119514) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3277077)) (node (node (lf 10551960982613441822734) (lf 9298122882434240004148) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 1597507) (lf 7010438366023221690382) (lf 1597507) (lf 1597507)) (node (lf 893027) (lf 7231952430489609371686) (lf 893027) (lf 893027)) (lf 3457357))) (node (node (node (lf 1384601) (lf 1135001673023848492) (lf 1384601) (lf 1384601)) (node (lf 130304007577765) (lf 131955623329876) (lf 130304007577765) (lf 130304007577765)) (node (lf 1712209) (lf 6789122476433113088020) (lf 1712209) (lf 1712209)) (lf 2023635)) (node (node (lf 5570224147) (lf 1080981567373705302) (lf 5570224147) (lf 5570224147)) (node (lf 99517816152213) (lf 9298122900026426048596) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441748119) (lf 7010555464011580047382) (lf 119311441748119) (lf 119311441748119)) (lf 8389501021)) (node (node (lf 6107389979) (lf 14362001454) (lf 6107389979) (lf 6107389979)) (node (lf 34638576115755) (lf 639588119074684940) (lf 34638576115755) (lf 34638576115755)) (node (lf 8523604055) (lf 6789149504627947126816) (lf 8523604055) (lf 8523604055)) (lf 3195173)) (node (node (lf 99517145063587) (lf 126456051843126) (lf 99517145063587) (lf 99517145063587)) (node (lf 13758931139) (lf 6125039686479826386958) (lf 13758931139) (lf 13758931139)) (node (lf 1958091) (lf 7674692308155511570480) (lf 1958091) (lf 1958091)) (lf 3490135)))) (node (node (node (node (lf 1597573) (lf 3506535) (lf 1597573) (lf 1597573)) (node (lf 1035927981128999046) (lf 12482887738) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 5436416069) (lf 6789194530728616263694) (lf 5436416069) (lf 5436416069)) (node (lf 16980484301) (lf 882806688208945208) (lf 16980484301) (lf 16980484301))) (node (node (lf 81000834017446539126980612) (lf 981884783385329718) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 91277957943849737030778894) (lf 138554572243056) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14295916739) (lf 7674674278363839266836) (lf 14295916739) (lf 14295916739)) (lf 2007221)) (node (node (lf 14295441557) (lf 1116987273641312300) (lf 14295441557) (lf 14295441557)) (node (lf 105015777091763) (lf 9298239996915272777818) (lf 105015777091763) (lf 105015777091763)) (node (lf 66526426882073) (lf 7674701301061115166742) (lf 66526426882073) (lf 66526426882073)) (lf 9408965512754617893054)) (node (node (lf 87971266199692) (lf 1080983764853276718) (lf 87971266199692) (lf 87971266199692)) (node (lf 68723570860077) (lf 7674638245168773726220) (lf 68723570860077) (lf 68723570860077)) (node (lf 1941669) (lf 7010609512704666730528) (lf 1941669) (lf 1941669)) (lf 3506487))) (node (node (node (lf 1155205) (lf 3252619) (lf 1155205) (lf 1155205)) (node (lf 12416589993) (lf 9150548933142830039098) (lf 12416589993) (lf 12416589993)) (node (lf 59929625501773) (lf 7674692289463813898254) (lf 59929625501773) (lf 59929625501773)) (node (lf 17114718439) (lf 7969885255928744820796) (lf 17114718439) (lf 17114718439))) (node (node (lf 9664848006) (lf 14630838362) (lf 9664848006) (lf 9664848006)) (node (lf 3691421747) (lf 9150566957436944203852) (lf 3691421747) (lf 3691421747)) (node (lf 51132995510293) (lf 5903651740395191353366) (lf 51132995510293) (lf 51132995510293)) (lf 16712130743)) (node (node (lf 963870385950048390) (lf 138550008840236) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9076626847213796245654) (lf 855765299705135124) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52233044189211) (lf 7231844337501482516506) (lf 52233044189211) (lf 52233044189211)) (lf 3178761)) (node (node (lf 4228079639) (lf 119858847760436) (lf 4228079639) (lf 4228079639)) (node (lf 69823216705583) (lf 6493920524759159963662) (lf 69823216705583) (lf 69823216705583)) (node (lf 1108016365720617126) (lf 7674638258362913259556) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3195205))) (node (node (node (lf 335897) (lf 3539327) (lf 335897) (lf 335897)) (node (lf 33538393350181) (lf 138552156323916) (lf 33538393350181) (lf 33538393350181)) (node (lf 1062963875027697804) (lf 5682272796012252938260) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1007735) (lf 936856480807256132) (lf 1007735) (lf 1007735))) (node (node (lf 14026940559) (lf 112159246368844) (lf 14026940559) (lf 14026940559)) (node (lf 33538930286629) (lf 1035947767908483150) (lf 33538930286629) (lf 33538930286629)) (node (lf 1098997070629994644) (lf 7969714098252183502870) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 1121531563521802424)) (node (node (lf 10805780629) (lf 1080962874132037678) (lf 10805780629) (lf 10805780629)) (node (lf 136901614297257) (lf 936852083230507068) (lf 136901614297257) (lf 136901614297257)) (node (lf 68725718605901) (lf 8191201130125690634266) (lf 68725718605901) (lf 68725718605901)) (lf 3211543)) (node (node (lf 1319057) (lf 102266795671606) (lf 1319057) (lf 1319057)) (node (lf 14161584323) (lf 675618015605342222) (lf 14161584323) (lf 14161584323)) (node (lf 909411) (lf 7674701309857208188966) (lf 909411) (lf 909411)) (lf 3490127))) (node (node (node (lf 1812045835) (lf 112159246352430) (lf 1812045835) (lf 1812045835)) (node (lf 130304812884133) (lf 119861129461846) (lf 130304812884133) (lf 130304812884133)) (node (lf 12396576851988690042896) (lf 7674566191972782178324) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 1126035163149123762)) (node (node (lf 14161191059) (lf 1080983766262743130) (lf 14161191059) (lf 14161191059)) (node (lf 134702591025301) (lf 9298239993616737894484) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804250415303) (lf 8191147084731138834454) (lf 135804250415303) (lf 135804250415303)) (lf 139105000128748)) (node (node (lf 12550627467) (lf 16643981358) (lf 12550627467) (lf 12550627467)) (node (lf 94905178115550791936065562) (lf 6051207673089068548108) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 17114587351) (lf 7969741125347505913888) (lf 17114587351) (lf 17114587351)) (lf 3211559)) (node (node (lf 12148056227) (lf 139650191573046) (lf 12148056227) (lf 12148056227)) (node (lf 1630279) (lf 7010483402019495477262) (lf 1630279) (lf 1630279)) (node (lf 1663147) (lf 855780692398161968) (lf 1663147) (lf 1663147)) (lf 3227993))))) (node (node (node (node (node (lf 548871) (lf 3391835) (lf 548871) (lf 548871)) (node (lf 1368103) (lf 963870381587415094) (lf 1368103) (lf 1368103)) (node (lf 98531217821732469624815622) (lf 8191075022739054264334) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584194605) (lf 8191291214212866113584) (lf 7584194605) (lf 7584194605))) (node (node (lf 10403029131) (lf 131950455947310) (lf 10403029131) (lf 10403029131)) (node (lf 8707655931444491223180) (lf 139652339056726) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 131955422757008) (lf 7674584206371291693076) (lf 131955422757008) (lf 131955422757008)) (lf 8389566549)) (node (node (lf 14161240211) (lf 1117019160485757030) (lf 14161240211) (lf 14161240211)) (node (lf 9002839869819446395028) (lf 8855419057754612645974) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804653068487) (lf 7969822184643240591382) (lf 135804653068487) (lf 135804653068487)) (lf 2089087)) (node (node (lf 10805797013) (lf 1135019264605519918) (lf 10805797013) (lf 10805797013)) (node (lf 103916399583387) (lf 8191029985643268849676) (lf 103916399583387) (lf 103916399583387)) (node (lf 14966988961) (lf 7674638256163890004000) (lf 14966988961) (lf 14966988961)) (lf 3440943))) (node (node (node (lf 1204363) (lf 3506539) (lf 1204363) (lf 1204363)) (node (lf 3825541159) (lf 131953878499386) (lf 3825541159) (lf 3825541159)) (node (lf 6107537483) (lf 7674638246268285353998) (lf 6107537483) (lf 6107537483)) (node (lf 8523751535) (lf 8191291218610912624696) (lf 8523751535) (lf 8523751535))) (node (node (lf 112711552835723) (lf 963872583899070522) (lf 112711552835723) (lf 112711552835723)) (node (lf 11215841098488869093392) (lf 954875276826361932) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14698569923) (lf 7674692292762348781588) (lf 14698569923) (lf 14698569923)) (lf 8121147479)) (node (node (lf 5838659603) (lf 8486313016404165951532) (lf 5838659603) (lf 5838659603)) (node (lf 101717107859607) (lf 9298276032309361573990) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564384981) (lf 7969885235038023893014) (lf 14564384981) (lf 14564384981)) (lf 211114689265784)) (node (node (lf 2214813719) (lf 1135043453861691438) (lf 2214813719) (lf 2214813719)) (node (lf 12685107373) (lf 7674692288364302270476) (lf 12685107373) (lf 12685107373)) (node (lf 1892455) (lf 8191210140623480274976) (lf 1892455) (lf 1892455)) (lf 3309881))) (node (node (node (lf 188423) (lf 3391869) (lf 188423) (lf 188423)) (node (lf 3959791659) (lf 9298239979323086733370) (lf 3959791659) (lf 3959791659)) (node (lf 100344827939109294114947140) (lf 7674701296663068655630) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16175194321) (lf 972880879779774524) (lf 16175194321) (lf 16175194321))) (node (node (lf 3288473615) (lf 16107233392) (lf 3288473615) (lf 3288473615)) (node (lf 12550840499) (lf 9372026965513663807564) (lf 12550840499) (lf 12550840499)) (node (lf 119311307530389) (lf 7231817313704694988822) (lf 119311307530389) (lf 119311307530389)) (lf 16577781943)) (node (node (lf 5972893719) (lf 8486421102795223040044) (lf 5972893719) (lf 5972893719)) (node (lf 66524279136309) (lf 846766896543399972) (lf 66524279136309) (lf 66524279136309)) (node (lf 104576584816600607743361050) (lf 6936768489915630878746) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3326217)) (node (node (lf 4228046863) (lf 139650057355316) (lf 4228046863) (lf 4228046863)) (node (lf 8523341871) (lf 5682272792713718054926) (lf 8523341871) (lf 8523341871)) (node (lf 16175128745) (lf 846766896073637924) (lf 16175128745) (lf 16175128745)) (lf 3162439))) (node (node (node (lf 1253511) (lf 11543830572) (lf 1253511) (lf 1253511)) (node (lf 103915728511147) (lf 15435874382) (lf 103915728511147) (lf 103915728511147)) (node (lf 52232238784527) (lf 7969669061156398088212) (lf 52232238784527) (lf 52232238784527)) (node (lf 811059) (lf 999907975236386886) (lf 811059) (lf 811059))) (node (node (lf 14027071633) (lf 126452897726542) (lf 14027071633) (lf 14027071633)) (node (lf 93091568025198314593337380) (lf 1080990361923141710) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48934106488855) (lf 738672808435154966) (lf 48934106488855) (lf 48934106488855)) (lf 2072827)) (node (node (lf 14564139161) (lf 12482723886) (lf 14564139161) (lf 14564139161)) (node (lf 1116994424628740264) (lf 104460249169982) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 69825364451415) (lf 8191246166121964421146) (lf 69825364451415) (lf 69825364451415)) (lf 3522847)) (node (node (lf 12013854883) (lf 9297996782744185028662) (lf 12013854883) (lf 12013854883)) (node (lf 1613893) (lf 6936669404126758780942) (lf 1613893) (lf 1613893)) (node (lf 811051) (lf 6936804530807277813808) (lf 811051) (lf 811051)) (lf 3375445)))) (node (node (node (node (lf 286739) (lf 3539291) (lf 286739) (lf 286739)) (node (lf 88859811120682653817520134) (lf 9150548930943806783542) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 126457193447558) (lf 6494001589552452780046) (lf 126457193447558) (lf 126457193447558)) (node (lf 1974509) (lf 7674692312553558081592) (lf 1974509) (lf 1974509))) (node (node (lf 11476787339) (lf 12080685108) (lf 11476787339) (lf 11476787339)) (node (lf 34637904994343) (lf 138553095848026) (lf 34637904994343) (lf 34637904994343)) (node (lf 6107619411) (lf 6936768486617095995412) (lf 6107619411) (lf 6107619411)) (lf 2040053)) (node (node (lf 10182981044251920580612) (lf 1135043454599921784) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 34638441930791) (lf 9298194958719975735382) (lf 34638441930791) (lf 34638441930791)) (node (lf 8191327264458147414166) (lf 7305757412386998288406) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 140204310388927)) (node (node (lf 12684845205) (lf 138546787237934) (lf 12684845205) (lf 12684845205)) (node (lf 9224227824150620029082) (lf 6493974566855176880140) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14899937440) (lf 6936804522011184791584) (lf 14899937440) (lf 14899937440)) (lf 3260721))) (node (node (node (lf 1597587) (lf 3441009) (lf 1597587) (lf 1597587)) (node (lf 11342766245) (lf 954865381221711930) (lf 11342766245) (lf 11342766245)) (node (lf 13758980235) (lf 7010591488410552565774) (lf 13758980235) (lf 13758980235)) (node (lf 7449927759) (lf 7969849227131725791292) (lf 7449927759) (lf 7449927759))) (node (node (lf 13758734477) (lf 13691314252) (lf 13758734477) (lf 13758734477)) (node (lf 97318323159184) (lf 7896161338824648720460) (lf 97318323159184) (lf 97318323159184)) (node (lf 51133264076883) (lf 7674701299961603538964) (lf 51133264076883) (lf 51133264076883)) (lf 8523800631)) (node (node (lf 118207768879251) (lf 11543363628) (lf 118207768879251) (lf 118207768879251)) (node (lf 105015642841239) (lf 675618016075104270) (lf 105015642841239) (lf 105015642841239)) (node (lf 14564384921) (lf 8191291199919214952470) (lf 14564384921) (lf 14564384921)) (lf 3227907)) (node (node (lf 2214780943) (lf 9371765743541136310324) (lf 2214780943) (lf 2214780943)) (node (lf 16980091053) (lf 8191237151226128269324) (lf 16980091053) (lf 16980091053)) (node (lf 108203214782563297027211302) (lf 891800693324169248) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3440955))) (node (node (node (lf 1237127) (lf 3539325) (lf 1237127) (lf 1237127)) (node (lf 11611234467) (lf 9372080998813587701818) (lf 11611234467) (lf 11611234467)) (node (lf 112713566560397) (lf 7674728318260832927758) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175177905) (lf 7969930293024530235454) (lf 16175177905) (lf 16175177905))) (node (node (lf 5435957261) (lf 16912523388) (lf 5435957261) (lf 5435957261)) (node (lf 12282388643) (lf 1080980466318344270) (lf 12282388643) (lf 12282388643)) (node (lf 134704738771093) (lf 8191048005539336503318) (lf 134704738771093) (lf 134704738771093)) (lf 16712130777)) (node (node (lf 3825475609) (lf 9298122878036193493036) (lf 3825475609) (lf 3825475609)) (node (lf 11511025036863824265240) (lf 96763667775536) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1126021967331868874) (lf 792718202986954778) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3260685)) (node (node (lf 10551960982613844508694) (lf 1080962874132250676) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 17047216314) (lf 6493929531958414721038) (lf 17047216314) (lf 17047216314)) (node (lf 2039977) (lf 6936768496512700645414) (lf 2039977) (lf 2039977)) (lf 3293511))) (node (node (node (lf 1384581) (lf 981879285827190828) (lf 1384581) (lf 1384581)) (node (lf 103915460059277) (lf 17046683726) (lf 103915460059277) (lf 103915460059277)) (node (lf 100949364644900102929465358) (lf 6051252713483388846100) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 2056437)) (node (node (lf 1543675923) (lf 981902375571374166) (lf 1543675923) (lf 1543675923)) (node (lf 101716973740197) (lf 1135043453861691470) (lf 101716973740197) (lf 101716973740197)) (node (lf 103367511432038939215052822) (lf 7674593214670058078230) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 2072701)) (node (node (lf 6107127827) (lf 13690830894) (lf 6107127827) (lf 6107127827)) (node (lf 1116994424494424216) (lf 7010402336126691033100) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 8523604059) (lf 6789140497428692369440) (lf 8523604059) (lf 8523604059)) (lf 3277089)) (node (node (lf 10773096719422698307588) (lf 116560447045686) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 11953868501719538221060) (lf 7674539167076483022862) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 2056429) (lf 7010609521500759752752) (lf 2056429) (lf 2056429)) (lf 3408215)))) (node (node (node (node (lf 1138821) (lf 3408231) (lf 1138821) (lf 1138821)) (node (lf 819747502366670982) (lf 9298276005921082507318) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 4899528773) (lf 7674593210272011567118) (lf 4899528773) (lf 4899528773)) (node (lf 2072813) (lf 855785090444673080) (lf 2072813) (lf 2072813))) (node (node (lf 1155085) (lf 12214919222) (lf 1155085) (lf 1155085)) (node (lf 91277957943850287122169894) (lf 138553901154406) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 6107586579) (lf 792714904452071444) (lf 6107586579) (lf 6107586579)) (lf 16980549845)) (node (node (lf 14295408787) (lf 810742494416715820) (lf 14295408787) (lf 14295408787)) (node (lf 93696104730989123407855654) (lf 9372081014206750490710) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798001593970114710) (lf 8191201127926667378710) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1148555360443678910)) (node (node (lf 12684894349) (lf 1080981565829988398) (lf 12684894349) (lf 12684894349)) (node (lf 1548349) (lf 7674584201973245181964) (lf 1548349) (lf 1548349)) (node (lf 811075) (lf 7969822190140798730272) (lf 811075) (lf 811075)) (lf 3408183))) (node (node (node (lf 172037) (lf 3424627) (lf 172037) (lf 172037)) (node (lf 11879653541) (lf 7896161328929044070458) (lf 11879653541) (lf 11879653541)) (node (lf 1679437) (lf 8191183109130111352846) (lf 1679437) (lf 1679437)) (node (lf 7449731119) (lf 7969876248729490063420) (lf 7449731119) (lf 7449731119))) (node (node (lf 5301985295) (lf 14228185172) (lf 5301985295) (lf 5301985295)) (node (lf 131953274978448) (lf 8043744298613848326220) (lf 131953274978448) (lf 131953274978448)) (node (lf 64327672078421) (lf 936830092528189460) (lf 64327672078421) (lf 64327672078421)) (lf 17114800375)) (node (node (lf 963853893275631750) (lf 126455380754476) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 7010591510958326464662) (lf 882783598934523918) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16711884953) (lf 6789122479731647971354) (lf 16711884953) (lf 16711884953)) (lf 3514795)) (node (node (lf 6375612431) (lf 12080234548) (lf 6375612431) (lf 6375612431)) (node (lf 4228341815) (lf 5534689832924518449166) (lf 4228341815) (lf 4228341815)) (node (lf 16577781927) (lf 999887084515459104) (lf 16577781927) (lf 16577781927)) (lf 3350935))) (node (node (node (lf 204805) (lf 3441023) (lf 204805) (lf 204805)) (node (lf 12550758539) (lf 119860458373196) (lf 12550758539) (lf 12550758539)) (node (lf 1062963875027697860) (lf 8191246159524894654478) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 958563) (lf 891820484533469252) (lf 958563) (lf 958563))) (node (node (lf 9731956877) (lf 17046741118) (lf 9731956877) (lf 9731956877)) (node (lf 6863008549520194945170) (lf 1080981565829988430) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1098997070630109332) (lf 7010483406417541988374) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 16712114361)) (node (node (lf 10805780631) (lf 963869282075574318) (lf 10805780631) (lf 10805780631)) (node (lf 101717107974313) (lf 855787289937690684) (lf 101717107974313) (lf 101717107974313)) (node (lf 9224371956382669815962) (lf 7010609509406131847194) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3293461)) (node (node (lf 1318945) (lf 9298140896832749518900) (lf 1318945) (lf 1318945)) (node (lf 4765294659) (lf 7231799294908138962958) (lf 4765294659) (lf 4765294659)) (node (lf 1007725) (lf 7674674288259443916838) (lf 1007725) (lf 1007725)) (lf 3408207))) (node (node (node (lf 756688309946728580) (lf 1135001673158066220) (lf 756688309946728580) (lf 756688309946728580)) (node (lf 103915728511117) (lf 136353669906516) (lf 103915728511117) (lf 103915728511117)) (node (lf 62127843434573) (lf 6936696429023057936404) (lf 62127843434573) (lf 62127843434573)) (lf 2023603)) (node (node (lf 10134659219) (lf 1117010364392734806) (lf 10134659219) (lf 10134659219)) (node (lf 103916265447589) (lf 9298140914424935563348) (lf 103916265447589) (lf 103916265447589)) (node (lf 122610110881991) (lf 7231916392896497319958) (lf 122610110881991) (lf 122610110881991)) (lf 8389500989)) (node (node (lf 50031738707979) (lf 14630469678) (lf 50031738707979) (lf 50031738707979)) (node (lf 94905178124558541550665770) (lf 8190993956846249820172) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8523604047) (lf 7010510433512864399392) (lf 8523604047) (lf 8523604047)) (lf 3260709)) (node (node (lf 11342749859) (lf 131953610063926) (lf 11342749859) (lf 11342749859)) (node (lf 14295802051) (lf 6493974567954688507918) (lf 14295802051) (lf 14295802051)) (node (lf 1958059) (lf 7969840213335401267248) (lf 1958059) (lf 1958059)) (lf 3539287)))) (node (node (node (node (lf 1138823) (lf 3359083) (lf 1138823) (lf 1138823)) (node (lf 1035927981061849222) (lf 116560715481146) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5973286981) (lf 6936768483318561112078) (lf 5973286981) (lf 5973286981)) (node (lf 16980484269) (lf 7674737348549831868472) (lf 16980484269) (lf 16980484269))) (node (node (lf 9887797121270329483268) (lf 1035927978913873974) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1450033) (lf 139654083887216) (lf 1450033) (lf 1450033)) (node (lf 14295916691) (lf 7969822183543728963604) (lf 14295916691) (lf 14295916691)) (lf 16443416757)) (node (node (lf 117110136316053) (lf 98967589650476) (lf 117110136316053) (lf 117110136316053)) (node (lf 101717107957911) (lf 9372026973210245202010) (lf 101717107957911) (lf 101717107957911)) (node (lf 12691760790363645214744) (lf 7969849206241004863510) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 8523849849)) (node (node (lf 103364831690900) (lf 1080990361923141678) (lf 103364831690900) (lf 103364831690900)) (node (lf 68723570810925) (lf 792710506405560332) (lf 68723570810925) (lf 68723570810925)) (node (lf 2007237) (lf 7305757417884556427296) (lf 2007237) (lf 2007237)) (lf 3522871))) (node (node (node (lf 1220741) (lf 3449251) (lf 1220741) (lf 1220741)) (node (lf 1450153) (lf 9298122885732774887482) (lf 1450153) (lf 1450153)) (node (lf 51132727140365) (lf 846754801445732366) (lf 51132727140365) (lf 51132727140365)) (node (lf 139654084813030) (lf 8191246184813662093372) (lf 139654084813030) (lf 139654084813030))) (node (node (lf 9597698182) (lf 15436128358) (lf 9597698182) (lf 9597698182)) (node (lf 3959857203) (lf 9298140910026889052236) (lf 3959857203) (lf 3959857203)) (node (lf 102762974726248130400632900) (lf 6493947550754970746902) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 17114783975)) (node (node (lf 1253401) (lf 139649520484396) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651826838) (lf 846759199962005526) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 51133398278171) (lf 7674566195271317061658) (lf 51133398278171) (lf 51133398278171)) (lf 3211529)) (node (node (lf 6375563287) (lf 126455917625396) (lf 6375563287) (lf 6375563287)) (node (lf 8523341883) (lf 6789068429939049660430) (lf 8523341883) (lf 8523341883)) (node (lf 1974503) (lf 792723700545093668) (lf 1974503) (lf 1974503)) (lf 3227973))) (node (node (node (lf 598041) (lf 3244417) (lf 598041) (lf 598041)) (node (lf 26941055082509) (lf 139651667968076) (lf 26941055082509) (lf 26941055082509)) (node (lf 1062962225558880396) (lf 5903633724897170210836) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 974947) (lf 8191291225207982391364) (lf 974947) (lf 974947))) (node (node (lf 10805715085) (lf 981896878013235276) (lf 10805715085) (lf 10805715085)) (node (lf 33538930286613) (lf 1080983764853276750) (lf 33538930286613) (lf 33538930286613)) (node (lf 1761367) (lf 720658409925640214) (lf 1761367) (lf 1761367)) (lf 1024123)) (node (node (lf 12416393365) (lf 12214255662) (lf 12416393365) (lf 12416393365)) (node (lf 136901614297241) (lf 972880880249536572) (lf 136901614297241) (lf 136901614297241)) (node (lf 68725718556749) (lf 7305766421785276301338) (lf 68725718556749) (lf 68725718556749)) (lf 3227927)) (node (node (lf 2617548835) (lf 837769591484006454) (lf 2617548835) (lf 2617548835)) (node (lf 13624729795) (lf 8191029986742780477454) (lf 13624729795) (lf 13624729795)) (node (lf 1007727) (lf 7969849215037097885734) (lf 1007727) (lf 1007727)) (lf 3539279))) (node (node (node (lf 2885787659) (lf 9060335662) (lf 2885787659) (lf 2885787659)) (node (lf 130303739076749) (lf 126458199326806) (lf 130303739076749) (lf 130303739076749)) (node (lf 12396716465226405969936) (lf 7969714097152671875092) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 2007157)) (node (node (lf 10403111059) (lf 1117012563415990362) (lf 10403111059) (lf 10403111059)) (node (lf 103915996881045) (lf 9372026969911710318676) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311441649815) (lf 6936804516513626652694) (lf 119311441649815) (lf 119311441649815)) (lf 1139548161054703804)) (node (node (lf 14698111115) (lf 16912449582) (lf 14698111115) (lf 14698111115)) (node (lf 94905178124557991190806554) (lf 6493929530858903093260) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 140202699612375) (lf 747685505248051232) (lf 140202699612375) (lf 140202699612375)) (lf 3309863)) (node (node (lf 99517413531813) (lf 8043699250522946633782) (lf 99517413531813) (lf 99517413531813)) (node (lf 47834058006599) (lf 7231844330904412749838) (lf 47834058006599) (lf 47834058006599)) (node (lf 1126030764565676202) (lf 7674728336952530599984) (lf 1126030764565676202) (lf 1126030764565676202)) (lf 3277145))))) (node (node (node (node (node (lf 155659) (lf 3440987) (lf 155659) (lf 155659)) (node (lf 56628540153895) (lf 1116992771199713334) (lf 56628540153895) (lf 56628540153895)) (node (lf 98531217821735768159698950) (lf 6789140487533087719438) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8389501005) (lf 972874282710007856) (lf 8389501005) (lf 8389501005))) (node (node (lf 11476770955) (lf 136348502523950) (lf 11476770955) (lf 11476770955)) (node (lf 8707709976289488486540) (lf 126458467762266) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1728595) (lf 6494001592850987663380) (lf 1728595) (lf 1728595)) (lf 8389566517)) (node (node (lf 7748434236364146507923) (lf 1135033558995271782) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857884217955877012) (lf 9298140915524447191126) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122609976533143) (lf 828744800982728726) (lf 122609976533143) (lf 122609976533143)) (lf 8523604031)) (node (node (lf 10805797005) (lf 126450682937390) (lf 10805797005) (lf 10805797005)) (node (lf 105015911276699) (lf 6493947545257412608012) (lf 105015911276699) (lf 105015911276699)) (node (lf 14564335777) (lf 7969786161343779700768) (lf 14564335777) (lf 14564335777)) (lf 3457327))) (node (node (node (lf 1335435) (lf 3539307) (lf 1335435) (lf 1335435)) (node (lf 3288670245) (lf 136351925076026) (lf 3288670245) (lf 3288670245)) (node (lf 6107553867) (lf 792711605917188110) (lf 6107553867) (lf 6107553867)) (node (lf 7584211023) (lf 972878680756518968) (lf 7584211023) (lf 7584211023))) (node (node (lf 11611021453) (lf 1080966174076698682) (lf 11611021453) (lf 11611021453)) (node (lf 11216124826914660876304) (lf 981896874993238092) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14698569875) (lf 7969840197942238478356) (lf 14698569875) (lf 14698569875)) (lf 8121147447)) (node (node (lf 5838921751) (lf 100067101294636) (lf 5838921751) (lf 5838921751)) (node (lf 135802102669479) (lf 9372081032898448162936) (lf 135802102669479) (lf 135802102669479)) (node (lf 136903762043093) (lf 891795195766030358) (lf 136903762043093) (lf 136903762043093)) (lf 211114689233008)) (node (node (lf 2214813711) (lf 1144050653250650158) (lf 2214813711) (lf 2214813711)) (node (lf 16980091067) (lf 8191201122429109239820) (lf 16980091067) (lf 16980091067)) (node (lf 65427854647335) (lf 7674728328156437577760) (lf 65427854647335) (lf 65427854647335)) (lf 3326265))) (node (node (node (lf 319495) (lf 3416479) (lf 319495) (lf 319495)) (node (lf 3959808043) (lf 9372026955618059157562) (lf 3959808043) (lf 3959808043)) (node (lf 100344827939109294114947084) (lf 855762000700489742) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16175194289) (lf 8191327249606954909756) (lf 16175194289) (lf 16175194289))) (node (node (lf 5435957263) (lf 16644087928) (lf 5435957263) (lf 5435957263)) (node (lf 12148170915) (lf 9298276018015710412876) (lf 12148170915) (lf 12148170915)) (node (lf 117112149942421) (lf 7305604289999667413014) (lf 117112149942421) (lf 117112149942421)) (lf 16577650871)) (node (node (lf 2214797333) (lf 8855355984270085161004) (lf 2214797333) (lf 2214797333)) (node (lf 66524279136297) (lf 846767996055027750) (lf 66524279136297) (lf 66524279136297)) (node (lf 104576584825607806998102042) (lf 7010555466210603302938) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3178765)) (node (node (lf 6375530511) (lf 7822338320538517733428) (lf 6375530511) (lf 6375530511)) (node (lf 140200551866551) (lf 5903633721598635327502) (lf 140200551866551) (lf 140200551866551)) (node (lf 16711999657) (lf 936838888621211684) (lf 16711999657) (lf 16711999657)) (lf 3211591))) (node (node (node (lf 1384583) (lf 918828891043889196) (lf 1384583) (lf 1384583)) (node (lf 97318390292621) (lf 16107044942) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232104534087) (lf 5903651739295679725588) (lf 52232104534087) (lf 52232104534087)) (node (lf 679987) (lf 972891874896052304) (lf 679987) (lf 679987))) (node (node (lf 14027202705) (lf 131950455947342) (lf 14027202705) (lf 14027202705)) (node (lf 93091568025198314593337364) (lf 1135033558256894030) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 52232641372183) (lf 6789149499130388987926) (lf 52232641372183) (lf 52232641372183)) (lf 2089211)) (node (node (lf 7969822190145161576596) (lf 102259816349742) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1116994424628740248) (lf 999903577525436478) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 6376087639) (lf 936833391063072794) (lf 6376087639) (lf 6376087639)) (lf 3178785)) (node (node (lf 801734203301724323) (lf 9371783759039157452854) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 46734412128323) (lf 7010456380421731205134) (lf 46734412128323) (lf 46734412128323)) (node (lf 614443) (lf 7674674293757002055728) (lf 614443) (lf 614443)) (lf 3424597)))) (node (node (node (node (lf 548883) (lf 3244381) (lf 548883) (lf 548883)) (node (lf 88859811120685952352403462) (lf 9298122883533751631926) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1035945575395639430) (lf 6789149494732342476814) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16980517101) (lf 846777891189915704) (lf 16980517101) (lf 16980517101))) (node (node (lf 13624270987) (lf 12080021511) (lf 13624270987) (lf 13624270987)) (node (lf 26941189316623) (lf 139652607492186) (lf 26941189316623) (lf 26941189316623)) (node (lf 5839151171) (lf 7010555462912068419604) (lf 5839151171) (lf 5839151171)) (lf 16712114389)) (node (node (lf 83418980840614172431630340) (lf 1144050653854679160) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 34638441930775) (lf 9298239994716249522262) (lf 34638441930775) (lf 34638441930775)) (node (lf 9076798002144061571222) (lf 7674692293861860409366) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 140204310257855)) (node (node (lf 12684845197) (lf 139646433083438) (lf 12684845197) (lf 12684845197)) (node (lf 9224227824150619963546) (lf 6789122472035066576908) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14899871904) (lf 7010591498306157215776) (lf 14899871904) (lf 14899871904)) (lf 3309873))) (node (node (node (lf 1597603) (lf 3482023) (lf 1597603) (lf 1597603)) (node (lf 11879653543) (lf 1080966172667134010) (lf 11879653543) (lf 11879653543)) (node (lf 14698504387) (lf 7305739393590442262542) (lf 14698504387) (lf 14698504387)) (node (lf 7449927727) (lf 855787289467928636) (lf 7449927727) (lf 7449927727))) (node (node (lf 7527046280383705464964) (lf 1089614) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 131953275011240) (lf 8043735291414593568844) (lf 131953275011240) (lf 131953275011240)) (node (lf 51132995624981) (lf 8191210134026410508308) (lf 51132995624981) (lf 51132995624981)) (lf 7986798679)) (node (node (lf 118209782161559) (lf 116559775957036) (lf 118209782161559) (lf 118209782161559)) (node (lf 100617327796375) (lf 792711606386950158) (lf 100617327796375) (lf 100617327796375)) (node (lf 16711885013) (lf 972859989058846742) (lf 16711885013) (lf 16711885013)) (lf 3260675)) (node (node (lf 4228128791) (lf 102266661453876) (lf 4228128791) (lf 4228128791)) (node (lf 1135011022429913260) (lf 891789698207891468) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 16040911047) (lf 8191246169420499304480) (lf 16040911047) (lf 16040911047)) (lf 3473723))) (node (node (node (lf 1368199) (lf 3359103) (lf 1368199) (lf 1368199)) (node (lf 12550774955) (lf 13690847308) (lf 12550774955) (lf 12550774955)) (node (lf 114912724033677) (lf 8191237152325639897102) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507057660081) (lf 936853182272372798) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 3288604689) (lf 16912449543) (lf 3288604689) (lf 3288604689)) (node (lf 12282388627) (lf 1135023662652096590) (lf 12282388627) (lf 12282388627)) (node (lf 134704470204565) (lf 6493974572352735019030) (lf 134704470204565) (lf 134704470204565)) (lf 16712130745)) (node (node (lf 5972959257) (lf 8855473077860397006892) (lf 5972959257) (lf 5972959257)) (node (lf 94300641405253634983526424) (lf 846777891659677752) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1126021967331868826) (lf 6936804518712649908250) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3178773)) (node (node (lf 10551960982613844508686) (lf 1135006070466002996) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 17047216310) (lf 6789077437138304417806) (lf 17047216310) (lf 17047216310)) (node (lf 16712081577) (lf 792724800056721446) (lf 16712081577) (lf 16712081577)) (lf 3342663))) (node (node (node (lf 1253521) (lf 1035922481355735084) (lf 1253521) (lf 1253521)) (node (lf 103915728511141) (lf 117661971955796) (lf 103915728511141) (lf 103915728511141)) (node (lf 100949364644900102929432590) (lf 6125039689778361270292) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 2007251)) (node (node (lf 1812111379) (lf 1035945571099918422) (lf 1812111379) (lf 1812111379)) (node (lf 101716973740181) (lf 1144052852273938510) (lf 101716973740181) (lf 101716973740181)) (node (lf 103367511432038389123694614) (lf 747680007689912342) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 8389566557)) (node (node (lf 3959644171) (lf 639022) (lf 3959644171) (lf 3959644171)) (node (lf 1531963) (lf 7305550241306580729868) (lf 1531963) (lf 1531963)) (node (lf 69825364418639) (lf 6936714450018637217824) (lf 69825364418639) (lf 69825364418639)) (lf 3293473)) (node (node (lf 10773132748219717271556) (lf 117659958689846) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 11953868503918762827780) (lf 693632414114856974) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 1941707) (lf 7231970450385677025328) (lf 1941707) (lf 1941707)) (lf 3424599)))) (node (node (node (node (lf 1204357) (lf 3424615) (lf 1204357) (lf 1204357)) (node (lf 1035920284480454790) (lf 9372080996614564446262) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5436416071) (lf 747675609643401230) (lf 5436416071) (lf 5436416071)) (node (lf 1941709) (lf 7674728341350577111096) (lf 1941709) (lf 1941709))) (node (node (lf 9887652990688889487364) (lf 918834388602028086) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 91277957943850287122169870) (lf 139653412798566) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14430150867) (lf 8191147083631627206676) (lf 14430150867) (lf 14430150867)) (lf 16980549813)) (node (node (lf 117110136283283) (lf 11543101484) (lf 117110136283283) (lf 117110136283283)) (node (lf 93696104730989123407855638) (lf 8855473103149164445786) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777753) (lf 7231979443291280621590) (lf 1777753) (lf 1777753)) (lf 1148555360443547838)) (node (node (lf 12684796045) (lf 1117010363385823278) (lf 12684796045) (lf 12684796045)) (node (lf 33539064504365) (lf 6936768482219049484300) (lf 33539064504365) (lf 33539064504365)) (node (lf 811043) (lf 828750298540867616) (lf 811043) (lf 811043)) (lf 3424567))) (node (node (node (lf 303109) (lf 3473779) (lf 303109) (lf 303109)) (node (lf 12416524453) (lf 8043735281518988918842) (lf 12416524453) (lf 12416524453)) (node (lf 51132727140421) (lf 7010609502809062080526) (lf 51132727140421) (lf 51132727140421)) (node (lf 16175194343) (lf 882808887232200764) (lf 16175194343) (lf 16175194343))) (node (node (lf 79174434898054) (lf 14362386518) (lf 79174434898054) (lf 79174434898054)) (node (lf 1080961228892078224) (lf 9298122895628379537484) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 51133264076821) (lf 972858889547218964) (lf 51133264076821) (lf 51133264076821)) (lf 16712130791)) (node (node (lf 7896026202252887867526) (lf 131952938975276) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653869361651925158) (lf 78071970103310) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1117012018962530456) (lf 6936696432321592819738) (lf 1117012018962530456) (lf 1117012018962530456)) (lf 3547567)) (node (node (lf 6375858209) (lf 116560312827956) (lf 6375858209) (lf 6375858209)) (node (lf 69823216705591) (lf 5682263785514463297550) (lf 69823216705591) (lf 69823216705591)) (node (lf 15503777959) (lf 6789194542823244169252) (lf 15503777959) (lf 15503777959)) (lf 3547567))) (node (node (node (lf 204817) (lf 3473791) (lf 204817) (lf 204817)) (node (lf 837764100167843978) (lf 131955086458956) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 936861435992506508) (lf 936826793993306126) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 958547) (lf 8191246189211708604484) (lf 958547) (lf 958547))) (node (node (lf 10805715087) (lf 17046683655) (lf 10805715087) (lf 10805715087)) (node (lf 1482805) (lf 1135024762163740750) (lf 1482805) (lf 1482805)) (node (lf 9002984002601856041108) (lf 7231844335302459260950) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 136905641107641)) (node (node (lf 12416393367) (lf 981883680853491758) (lf 12416393367) (lf 12416393367)) (node (lf 101717107974297) (lf 882808887701962812) (lf 101717107974297) (lf 101717107974297)) (node (lf 51133398294605) (lf 7305757414586021543962) (lf 51133398294605) (lf 51133398294605)) (lf 3326229)) (node (node (lf 158331889188880) (lf 8855473082258443518004) (lf 158331889188880) (lf 158331889188880)) (node (lf 13356277955) (lf 7305586271203111387150) (lf 13356277955) (lf 13356277955)) (node (lf 893003) (lf 828753597075750950) (lf 893003) (lf 893003)) (lf 3440975))) (node (node (node (lf 1138699) (lf 1089582) (lf 1138699) (lf 1138699)) (node (lf 130304812916909) (lf 138552693194836) (lf 130304812916909) (lf 130304812916909)) (node (lf 44535523155985) (lf 7231844334202947633172) (lf 44535523155985) (lf 44535523155985)) (lf 2056403)) (node (node (lf 10403094675) (lf 1135024762902249558) (lf 10403094675) (lf 10403094675)) (node (lf 101716973625493) (lf 8855473099850629562452) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804653084887) (lf 7674638250666331865110) (lf 135804653084887) (lf 135804653084887)) (lf 8389369917)) (node (node (lf 12550627475) (lf 15435874350) (lf 12550627475) (lf 12550627475)) (node (lf 94905178124558541550665754) (lf 5903624713299868942348) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14967070935) (lf 7231871362397781671968) (lf 14967070935) (lf 14967070935)) (lf 3309861)) (node (node (lf 99517413499043) (lf 136351656640566) (lf 99517413499043) (lf 99517413499043)) (node (lf 14295867589) (lf 6789122473134578204686) (lf 14295867589) (lf 14295867589)) (node (lf 2056395) (lf 846773493143404592) (lf 2056395) (lf 2056395)) (lf 3178841)))) (node (node (node (node (lf 1204359) (lf 3391851) (lf 1204359) (lf 1204359)) (node (lf 1384489) (lf 117660227125306) (lf 1384489) (lf 1384489)) (node (lf 5973352521) (lf 7010555459613533536270) (lf 5973352521) (lf 5973352521)) (node (lf 15906480301) (lf 7969885253729721565240) (lf 15906480301) (lf 15906480301))) (node (node (lf 9731940491) (lf 1135007170716205110) (lf 9731940491) (lf 9731940491)) (node (lf 62125695688749) (lf 138555109113976) (lf 62125695688749) (lf 62125695688749)) (node (lf 14698602707) (lf 828743701471100948) (lf 14698602707) (lf 14698602707)) (lf 2023543)) (node (node (lf 14295670933) (lf 810742496161595436) (lf 14295670933) (lf 14295670933)) (node (lf 105015777091751) (lf 9298276025712291807322) (lf 105015777091751) (lf 105015777091751)) (node (lf 103972048106303450790821912) (lf 855766398747000854) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 8523849841)) (node (node (lf 103364831690892) (lf 1135033558256893998) (lf 103364831690892) (lf 103364831690892)) (node (lf 103916399665325) (lf 7231952416195958210572) (lf 103916399665325) (lf 103916399665325)) (node (lf 2007205) (lf 846764697050382368) (lf 2007205) (lf 2007205)) (lf 3211577))) (node (node (node (lf 1351813) (lf 3187075) (lf 1351813) (lf 1351813)) (node (lf 1515689) (lf 9371909862027747311674) (lf 1515689) (lf 1515689)) (node (lf 51132458639373) (lf 8191201123528620867598) (lf 51132458639373) (lf 51132458639373)) (node (lf 1974385) (lf 7969930291925018607676) (lf 1974385) (lf 1974385))) (node (node (lf 1187857) (lf 15436144742) (lf 1187857) (lf 1187857)) (node (lf 3959873587) (lf 8855473095452583051340) (lf 3959873587) (lf 3959873587)) (node (lf 102762974726248130400632852) (lf 6789095455934860443670) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 17114783959)) (node (node (lf 1677910037) (lf 918828887218683948) (lf 1677910037) (lf 1677910037)) (node (lf 9076653868811560468630) (lf 855766399216762902) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825608357357961290) (lf 720660608948895770) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3227913)) (node (node (lf 4228079631) (lf 131953475846196) (lf 4228079631) (lf 4228079631)) (node (lf 4228309039) (lf 7010429358823966933006) (lf 4228309039) (lf 4228309039)) (node (lf 2040039) (lf 7674674287159932289060) (lf 2040039) (lf 2040039)) (lf 3260741))) (node (node (node (lf 598057) (lf 3309953) (lf 598057) (lf 598057)) (node (lf 33538393350157) (lf 14227767374) (lf 33538393350157) (lf 33538393350157)) (node (lf 1062963875027648652) (lf 6789077440436839301140) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 974899) (lf 999906875724759108) (lf 974899) (lf 974899))) (node (node (lf 11879456909) (lf 1035940073541779532) (lf 11879456909) (lf 11879456909)) (node (lf 31339638464533) (lf 1117012562409111630) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106587207) (lf 8191075027137100775446) (lf 48934106587207) (lf 48934106587207)) (lf 1040507)) (node (node (lf 14563877013) (lf 918834384642424878) (lf 14563877013) (lf 14563877013)) (node (lf 136901614280873) (lf 103360737542204) (lf 136901614280873) (lf 136901614280873)) (node (lf 1567303803656110156) (lf 7674701303260138422298) (lf 1567303803656110156) (lf 1567303803656110156)) (lf 3277079)) (node (node (lf 11208532131) (lf 7896044233139708969014) (lf 11208532131) (lf 11208532131)) (node (lf 14161600707) (lf 5903651735997144842254) (lf 14161600707) (lf 14161600707)) (node (lf 909387) (lf 855775194840023078) (lf 909387) (lf 909387)) (lf 3211601))) (node (node (node (lf 5033271307) (lf 117656804573230) (lf 5033271307) (lf 5033271307)) (node (lf 130304812884109) (lf 131955757547606) (lf 130304812884109) (lf 130304812884109)) (node (lf 16174948557) (lf 720657310414012436) (lf 16174948557) (lf 16174948557)) (lf 8389599349)) (node (node (lf 12013723795) (lf 1135026961925505114) (lf 12013723795) (lf 12013723795)) (node (lf 6936804533563976614036) (lf 9298276022413756923988) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804250415255) (lf 7010591492808599076886) (lf 135804250415255) (lf 135804250415255)) (lf 139105000128700)) (node (node (lf 14698373275) (lf 17046683694) (lf 14698373275) (lf 14698373275)) (node (lf 105016045559987) (lf 6789077436038792790028) (lf 105016045559987) (lf 105016045559987)) (node (lf 139652943790294) (lf 6789194540624220913696) (lf 139652943790294) (lf 139652943790294)) (lf 3326247)) (node (node (lf 11611218085) (lf 8486421108292781178934) (lf 11611218085) (lf 11611218085)) (node (lf 47834057990211) (lf 7674566188674247294990) (lf 47834057990211) (lf 47834057990211)) (node (lf 1941613) (lf 882802290162434096) (lf 1941613) (lf 1941613)) (lf 3293529))))) (node (node (node (node (node (lf 286731) (lf 3473755) (lf 286731) (lf 286731)) (node (lf 56628540203047) (lf 1135007169977630774) (lf 56628540203047) (lf 56628540203047)) (node (lf 127008023044291) (lf 7674584203072756809742) (lf 127008023044291) (lf 127008023044291)) (node (lf 8389500973) (lf 999895880608481328) (lf 8389500973) (lf 8389500973))) (node (node (lf 13624254603) (lf 138547525812270) (lf 13624254603) (lf 13624254603)) (node (lf 8707709974640019669132) (lf 131956025983066) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5839167571) (lf 6789149498030877360148) (lf 5839167571) (lf 5839167571)) (lf 7852433461)) (node (node (lf 1220629) (lf 1135039056419192944) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424645268) (lf 9371927891819419615318) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804653068439) (lf 8191183113528157863958) (lf 135804653068439) (lf 135804653068439)) (lf 115457101795695841518534718)) (node (node (lf 12684894363) (lf 131948912164910) (lf 12684894363) (lf 12684894363)) (node (lf 105015911211163) (lf 693631314603229196) (lf 105015911211163) (lf 105015911211163)) (node (lf 14899937488) (lf 792721501521838112) (lf 14899937488) (lf 14899937488)) (lf 3522863))) (node (node (node (lf 1597579) (lf 3285391) (lf 1597579) (lf 1597579)) (node (lf 3825541157) (lf 138550948364346) (lf 3825541157) (lf 3825541157)) (node (lf 13758980291) (lf 8191147080333092323342) (lf 13758980291) (lf 13758980291)) (node (lf 7584210991) (lf 8191327247407931654200) (lf 7584210991) (lf 7584210991))) (node (node (lf 13758505101) (lf 1080966174210916410) (lf 13758505101) (lf 13758505101)) (node (lf 132503030833321) (lf 1080976068271784012) (lf 132503030833321) (lf 132503030833321)) (node (lf 8043744303020015894674) (lf 846758099980615700) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 8523800679)) (node (node (lf 84023517546404981246148614) (lf 102266124582956) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135802102669463) (lf 138001326563388) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441764505) (lf 8191246163922941165590) (lf 119311441764505) (lf 119311441764505)) (lf 3162371)) (node (node (lf 4228128795) (lf 1144052852273938478) (lf 4228128795) (lf 4228128795)) (node (lf 12685058221) (lf 8191210129628363997196) (lf 12685058221) (lf 12685058221)) (node (lf 13208400242012121219142) (lf 7969876233336327274528) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3359035))) (node (node (node (lf 581639) (lf 3441021) (lf 581639) (lf 581639)) (node (lf 3959775267) (lf 9298276008120105762874) (lf 3959775267) (lf 3959775267)) (node (lf 100344827939107644646129676) (lf 8191210130727875624974) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132507191877809) (lf 7674728344649111994430) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 2214731789) (lf 16644104312) (lf 2214731789) (lf 2214731789)) (node (lf 12148170899) (lf 9372062994310682837068) (lf 12148170899) (lf 12148170899)) (node (lf 134704738771141) (lf 7674539171474529533974) (lf 134704738771141) (lf 134704738771141)) (lf 2039929)) (node (node (lf 3825410069) (lf 1080958476085739564) (lf 3825410069) (lf 3825410069)) (node (lf 66524279136281) (lf 846773493613166640) (lf 66524279136281) (lf 66524279136281)) (node (lf 122610245066907) (lf 7231916395095520575514) (lf 122610245066907) (lf 122610245066907)) (lf 3195149)) (node (node (lf 6375858199) (lf 8043699249423435006004) (lf 6375858199) (lf 6375858199)) (node (lf 12819316918) (lf 6051207674188580175886) (lf 12819316918) (lf 12819316918)) (node (lf 2040049) (lf 972867685640241188) (lf 2040049) (lf 2040049)) (lf 3227975))) (node (node (node (lf 1187973) (lf 94567060324396) (lf 1187973) (lf 1187973)) (node (lf 103915460059301) (lf 16643981390) (lf 103915460059301) (lf 103915460059301)) (node (lf 52232104501263) (lf 6493947549655459119124) (lf 52232104501263) (lf 52232104501263)) (node (lf 111830139851395718072385586) (lf 999913472794525776) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7674638256168252850316) (lf 136348502523982) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 93091568025196665124454420) (lf 1135039055815114830) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 103367511432038939215151174) (lf 7010510428015306260502) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 2056411)) (node (node (lf 1269787) (lf 1080966172666970158) (lf 1269787) (lf 1269787)) (node (lf 9150418326558640242840) (lf 5903597691702104670220) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 69825364451407) (lf 999883785980575770) (lf 69825364451407) (lf 69825364451407)) (lf 3211553)) (node (node (lf 1351717) (lf 112162400469046) (lf 1351717) (lf 1351717)) (node (lf 97926090784102505085681668) (lf 7231817309306648477710) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 109412288176133264657432618) (lf 828759094633889840) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3473749)))) (node (node (node (node (lf 548899) (lf 3318163) (lf 548899) (lf 548899)) (node (lf 100616656707747) (lf 9371909859828724056118) (lf 100616656707747) (lf 100616656707747)) (node (lf 126458200121478) (lf 7010510423617259749390) (lf 126458200121478) (lf 126458200121478)) (node (lf 16175177933) (lf 8191201146618365050936) (lf 16175177933) (lf 16175177933))) (node (node (lf 11476885643) (lf 12080701492) (lf 11476885643) (lf 11476885643)) (node (lf 34637904994319) (lf 131956831289446) (lf 34637904994319) (lf 34637904994319)) (node (lf 5839151123) (lf 7231916391796985692180) (lf 5839151123) (lf 5839151123)) (lf 16712114357)) (node (node (lf 10182981059645284720644) (lf 1144052852273938437) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 31339772698647) (lf 9372026971011221946454) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076770979996205891734) (lf 7969840199041750106134) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 140203773386943)) (node (node (lf 10805747853) (lf 1080980466318344238) (lf 10805747853) (lf 10805747853)) (node (lf 9224218816401005428890) (lf 7674566187574735667212) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14497218720) (lf 7231952427191074488352) (lf 14497218720) (lf 14497218720)) (lf 3424565))) (node (node (node (lf 7158066364012550996100) (lf 3359091) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416524455) (lf 1116994970222968890) (lf 12416524455) (lf 12416524455)) (node (lf 14698504331) (lf 7674674275065304383502) (lf 14698504331) (lf 14698504331)) (node (lf 8523735119) (lf 8191210156016643063868) (lf 8523735119) (lf 8523735119))) (node (node (lf 5301739535) (lf 1105998) (lf 5301739535) (lf 5301739535)) (node (lf 1080961228892078224) (lf 8486457149184428113996) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 46734814781461) (lf 7674728321559367811092) (lf 46734814781461) (lf 46734814781461)) (lf 7986798647)) (node (node (lf 118209782145171) (lf 117659287601196) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015642742935) (lf 846754801915494414) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564368537) (lf 999881586957320214) (lf 14564368537) (lf 14564368537)) (lf 3293443)) (node (node (lf 6375612439) (lf 9371783757939645825076) (lf 6375612439) (lf 6375612439)) (node (lf 1564735) (lf 8191291194421656813580) (lf 1564735) (lf 1564735)) (node (lf 16040911015) (lf 936836689597956128) (lf 16040911015) (lf 16040911015)) (lf 3506491))) (node (node (node (lf 1630343) (lf 3383707) (lf 1630343) (lf 1630343)) (node (lf 11611234443) (lf 116561923440716) (lf 11611234443) (lf 11611234443)) (node (lf 130306155323533) (lf 7674737325460087685134) (lf 130306155323533) (lf 130306155323533)) (node (lf 16174948529) (lf 999903577189875774) (lf 16174948529) (lf 16174948529))) (node (node (lf 5436088337) (lf 16912539772) (lf 5436088337) (lf 5436088337)) (node (lf 12550824099) (lf 981902372551442510) (lf 12550824099) (lf 12550824099)) (node (lf 1098997070630109380) (lf 6789122477532624715798) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 136905775325369)) (node (node (lf 5973155865) (lf 12080021550) (lf 5973155865) (lf 5973155865)) (node (lf 11511308765289750265880) (lf 855785090914435128) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1126021967331803290) (lf 828747000005984282) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3195157)) (node (node (lf 10551960982613844475918) (lf 8855401024664405458996) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 139650796044470) (lf 6936651389728249266190) (lf 139650796044470) (lf 139650796044470)) (node (lf 136355549855912) (lf 7010591501604692099110) (lf 136355549855912) (lf 136355549855912)) (lf 3375437))) (node (node (node (lf 1384593) (lf 1080958477495304236) (lf 1384593) (lf 1384593)) (node (lf 97318390243469) (lf 119860995244116) (lf 97318390243469) (lf 97318390243469)) (node (lf 100949364644899552838074382) (lf 6493974571253223391252) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 2007219)) (node (node (lf 1812127763) (lf 1080981567239487574) (lf 1812127763) (lf 1812127763)) (node (lf 103915996995733) (lf 8855401042256591503444) (lf 103915996995733) (lf 103915996995733)) (node (lf 122610110882003) (lf 6936768487716607623190) (lf 122610110882003) (lf 122610110882003)) (lf 8389566525)) (node (node (lf 6107127819) (lf 14227767342) (lf 6107127819) (lf 6107127819)) (node (lf 33539064487979) (lf 7674485122781442850828) (lf 33539064487979) (lf 33539064487979)) (node (lf 6376054863) (lf 7674584212968361459744) (lf 6376054863) (lf 6376054863)) (lf 3178789)) (node (node (lf 95119098552483) (lf 119858981978166) (lf 95119098552483) (lf 95119098552483)) (node (lf 117111747289283) (lf 8191048001141289992206) (lf 117111747289283) (lf 117111747289283)) (node (lf 1941675) (lf 7305757426680649449520) (lf 1941675) (lf 1941675)) (lf 3473751)))) (node (node (node (node (lf 1335429) (lf 3457383) (lf 1335429) (lf 1335429)) (node (lf 8486322021408760414342) (lf 112162668904506) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5973286983) (lf 8191102044336818536462) (lf 5973286983) (lf 5973286983)) (node (lf 1941677) (lf 7969876246530466807864) (lf 1941677) (lf 1941677))) (node (node (lf 9887797105876965343236) (lf 963870384875814966) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 91277957943850287122137102) (lf 136355548954736) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14698586323) (lf 7231952420594004721684) (lf 14698586323) (lf 14698586323)) (lf 2007253)) (node (node (lf 12147957909) (lf 1080958476085477420) (lf 12147957909) (lf 12147957909)) (node (lf 93696104730988573316399126) (lf 9298194960918998990938) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 66526426882133) (lf 7305766419586253045782) (lf 66526426882133) (lf 66526426882133)) (lf 1148555359906676926)) (node (node (lf 846764701211852940) (lf 1135024762163740718) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 68723570860085) (lf 7231916387398939181068) (lf 68723570860085) (lf 68723570860085)) (node (lf 1941701) (lf 8191183119025716002848) (lf 1941701) (lf 1941701)) (lf 3473719))) (node (node (node (lf 565253) (lf 3506547) (lf 565253) (lf 565253)) (node (lf 1384613) (lf 8855401027962940342330) (lf 1384613) (lf 1384613)) (node (lf 44535388872717) (lf 7305757407988951777294) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114734831) (lf 8191237177614407335996) (lf 17114734831) (lf 17114734831))) (node (node (lf 79174434898054) (lf 14362402902) (lf 79174434898054) (lf 79174434898054)) (node (lf 1466419) (lf 8486484170782192386124) (lf 1466419) (lf 1466419)) (node (lf 48933972254741) (lf 999880487445692436) (lf 48933972254741) (lf 48933972254741)) (lf 16712130775)) (node (node (lf 963870386017198214) (lf 136350985551916) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 9076653869361651925142) (lf 846758100450377748) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1794139) (lf 7010483408616565243930) (lf 1794139) (lf 1794139)) (lf 3383707)) (node (node (lf 1812127759) (lf 117659824472116) (lf 1812127759) (lf 1812127759)) (node (lf 4228341807) (lf 5903624714399380570126) (lf 4228341807) (lf 4228341807)) (node (lf 135805189808295) (lf 6936768495413189017636) (lf 135805189808295) (lf 135805189808295)) (lf 3178821))) (node (node (node (lf 335889) (lf 3506559) (lf 335889) (lf 335889)) (node (lf 1417261) (lf 136353133035596) (lf 1417261) (lf 1417261)) (node (lf 8707800064226900869260) (lf 999877188910809102) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 958515) (lf 7969930296323065118788) (lf 958515) (lf 958515))) (node (node (lf 11879456911) (lf 17046757502) (lf 11879456911) (lf 11879456911)) (node (lf 33538661834773) (lf 1144031961552699470) (lf 33538661834773) (lf 33538661834773)) (node (lf 1098995421161226388) (lf 7674566193072293806102) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 16711884985)) (node (node (lf 14563877015) (lf 1035926877187244078) (lf 14563877015) (lf 14563877015)) (node (lf 136901614297269) (lf 891816086956720188) (lf 136901614297269) (lf 136901614297269)) (node (lf 68725718605909) (lf 7674692296060883664922) (lf 68725718605909) (lf 68725718605909)) (lf 3162391)) (node (node (lf 1319065) (lf 9298194940028278063156) (lf 1319065) (lf 1319065)) (node (lf 13624713411) (lf 7674521152677973508110) (lf 13624713411) (lf 13624713411)) (node (lf 892971) (lf 846767995585265702) (lf 892971) (lf 892971)) (lf 3457359))) (node (node (node (lf 1006739467) (lf 1105966) (lf 1006739467) (lf 1006739467)) (node (lf 103915460010125) (lf 139652204838996) (lf 103915460010125) (lf 103915460010125)) (node (lf 62127843418185) (lf 7305631310497920057364) (lf 62127843418185) (lf 62127843418185)) (lf 1728691)) (node (node (lf 12013707411) (lf 1035947770123173978) (lf 12013707411) (lf 12013707411)) (node (lf 134702591025317) (lf 9298194957620464107604) (lf 134702591025317) (lf 134702591025317)) (node (lf 122610110881943) (lf 792716003963699222) (lf 122610110881943) (lf 122610110881943)) (lf 114852565098911132447113276)) (node (node (lf 14698111123) (lf 16107044910) (lf 14698111123) (lf 14698111123)) (node (lf 94905178124558541550600218) (lf 7231790286609372577804) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 17114587355) (lf 7674593220167616217120) (lf 17114587355) (lf 17114587355)) (lf 3162407)) (node (node (lf 11611185315) (lf 138550679928886) (lf 11611185315) (lf 11611185315)) (node (lf 954875284410613892) (lf 6936696425724523053070) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 2056363) (lf 8191201142220318539824) (lf 2056363) (lf 2056363)) (lf 3211609)))) (node (node (node (node (lf 1335431) (lf 3441003) (lf 1335431) (lf 1335431)) (node (lf 2751782949) (lf 119859250413626) (lf 2751782949) (lf 2751782949)) (node (lf 1663051) (lf 7231916388498450808846) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 8191246182614638837816) (lf 1957999) (lf 1957999))) (node (node (lf 11610988683) (lf 12483338298) (lf 11610988683) (lf 11610988683)) (node (lf 62125695688721) (lf 139654620758136) (lf 62125695688721) (lf 62125695688721)) (node (lf 14430134467) (lf 7010609506107596963860) (lf 14430134467) (lf 14430134467)) (lf 8523817079)) (node (node (lf 7822230218758660702340) (lf 7896017206044386557996) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 105015777091735) (lf 9372081016405773746266) (lf 105015777091735) (lf 105015777091735)) (node (lf 12691900403601495359512) (lf 8191210135125922136086) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 8523817073)) (node (node (lf 103364428988556) (lf 1135039055815114798) (lf 103364428988556) (lf 103364428988556)) (node (lf 12685107381) (lf 7674674273965792755724) (lf 12685107381) (lf 12685107381)) (node (lf 1613989) (lf 7231979448788838760480) (lf 1613989) (lf 1613989)) (lf 3227961))) (node (node (node (lf 1613957) (lf 3219847) (lf 1613957) (lf 1613957)) (node (lf 1400875) (lf 8855419042361449857082) (lf 1400875) (lf 1400875)) (node (lf 59928551661581) (lf 7231979438893234110478) (lf 59928551661581) (lf 59928551661581)) (node (lf 7583965233) (lf 936852082760745020) (lf 7583965233) (lf 7583965233))) (node (node (lf 1140973581) (lf 16107044869) (lf 1140973581) (lf 1140973581)) (node (lf 3959840787) (lf 9298194953222417596492) (lf 3959840787) (lf 3959840787)) (node (lf 102762974726246480931749908) (lf 6936669408524805292054) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 17114783927)) (node (node (lf 2214797335) (lf 7896125292435443646508) (lf 2214797335) (lf 2214797335)) (node (lf 1515577) (lf 846761398985261082) (lf 1515577) (lf 1515577)) (node (lf 104576584825608357357961242) (lf 8191075029336124031002) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3260681)) (node (node (lf 6375563279) (lf 136351522422836) (lf 6375563279) (lf 6375563279)) (node (lf 69823216672815) (lf 7674512145478718750734) (lf 69823216672815) (lf 69823216672815)) (node (lf 1892521) (lf 828752497564123172) (lf 1892521) (lf 1892521)) (lf 3293509))) (node (node (node (lf 79791760605869320014184452) (lf 3342721) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 90673421238057828838834188) (lf 14362001486) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 52232238784583) (lf 7010438369321756573716) (lf 52232238784583) (lf 52232238784583)) (node (lf 1007667) (lf 936857580318883910) (lf 1007667) (lf 1007667))) (node (node (lf 14026940557) (lf 117656804573262) (lf 14026940557) (lf 14026940557)) (node (lf 33538661720085) (lf 1135026961187029070) (lf 33538661720085) (lf 33538661720085)) (node (lf 52232775721031) (lf 6789140491931134230550) (lf 52232775721031) (lf 52232775721031)) (lf 1007707)) (node (node (lf 12416458905) (lf 1116992771199516718) (lf 12416458905) (lf 12416458905)) (node (lf 136901614280857) (lf 999902478013808700) (lf 136901614280857) (lf 136901614280857)) (node (lf 1826911) (lf 855768597770256410) (lf 1826911) (lf 1826911)) (lf 3408159)) (node (node (lf 12013838499) (lf 8043618185729653817398) (lf 12013838499) (lf 12013838499)) (node (lf 14161633475) (lf 6493947546356924235790) (lf 14161633475) (lf 14161633475)) (node (lf 909355) (lf 972868785151868966) (lf 909355) (lf 909355)) (lf 3244369))) (node (node (node (lf 1812062219) (lf 119855827861550) (lf 1812062219) (lf 1812062219)) (node (lf 6936768500368374268044) (lf 136353804124246) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027432081) (lf 6493992585651732906004) (lf 14027432081) (lf 14027432081)) (lf 8121131093)) (node (node (lf 14161207443) (lf 1080990363332509798) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424759972) (lf 9372062998708729348180) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122609976631447) (lf 7305739397988488773654) (lf 122609976631447) (lf 122609976631447)) (lf 139105000063164)) (node (node (lf 120409073868939) (lf 981896874993221678) (lf 120409073868939) (lf 120409073868939)) (node (lf 105016045559963) (lf 7010438364923710062604) (lf 105016045559963) (lf 105016045559963)) (node (lf 14967054545) (lf 6936768493214165762080) (lf 14967054545) (lf 14967054545)) (lf 3457325)) (node (node (lf 12148121765) (lf 9150503894947532996662) (lf 12148121765) (lf 12148121765)) (node (lf 56630687948871) (lf 7969714093854136991758) (lf 56630687948871) (lf 56630687948871)) (node (lf 8389533805) (lf 891809489417191472) (lf 8389533805) (lf 8389533805)) (lf 3342681))))))
set_option maxRecDepth 524288 in
private def p28569 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x47a098c04b0261080601e820087ef00fc1fb43898dd20e221c5c6e907150e36374838c871f1ba41c746ff8dc61bfa37dc6e30df51be637186f89f1b01247c64a418db629027c1c6db1f053bae3738eea9f430e640b886551ce51c9e39380109f3f3d8414c4f9d92ee081c54740b5816a022c7cdc08d0bf53e6654c897b053a24e2206c40d07ba19e27cbc25304a219e47cac49f094200ba7a4c1491e913e4e6e58de3061e33ba7c8c02b004610c27c7c3df0862008c2534e718342066c04180ac8fb31b74317846b0e0e39c43ec4f8d81b23e227c5c3db08153e2604680b694831b7c3708a409f0f15cc2b88ad49f0b0e1c2fd4f838dbe1b7458f45318d1a14c436c4f7786b63dda7c0c47d0aea10c27bfc6b70d1a149436c4f7d849a0e8c0c282849ef7055c0aa86d89ef31a3424b86789eef0d640394cab95260ffc5404c7798f22edc2308c7699532ef46558461195134e6025804d06792fee5fd8cd5036e34e27bacd3d19b606dc6004f738b2218b435782070b513dc633684f10db13dbe3598f5c8f2b1eac358812510761e5418a47918f221dfe416877e9edb00e401f847d08b93dae2128e749cf7091473d426384c617ea7b4c3c51eb91f5e41687d69dc31a3c7704f678dc209141d883729ecb00ec01e82c3073e0c127b1c5f30ca13d863c287ac9d233a443334ee1807600f41608f60852f18b435782071dc20a5a7b0c35706051e7e3cf805e9ebf017c3cf809a9ebb18dc3894815902a20ec3ea4f5b87760f044ec4f598afa163239ec8390e7a017a79cc05f1e7207a27abc15500e53d563fa8757907a1d5a7a9c53300e520c642288310ccd3d467a18927072e246a7a1c399073626b23adcf430eb53d3e06681d49e9300dc25b8f4902163d363fb874f907e1d3a7a5c5210ff31fe441c87689e93106c290479f8e8e1cea3b4c76903a91e263cf87889e8f2a841dc897a9e8b20ec3ca4833907620cc3334f4390721da276cc6ad09ce3b642d347dd8fba1d1e41f87469e83058407080729e7f038c0394f3d814a0a1279dc3e309753ce63b8873a9e6f1ea43c94f35890201ca799c24307320dda798c3771e56151226cc33d066a03ec0aa813289a3134433684d89cf30e8c73c4f2f85a20b3c7734f2d8dbe0af40b88e810a7e3cae3d887b510153ca637286bb0c721c4a78cc6b11e313c1e78387128fdb20ec3f6481d8c4a11cc2f3881d08d13c9e40887d89e4b03940394f238f6a1ec2790c797102f20b440b4ed18dc20ed47684f1f8dc20af41d983729e3b3a3c4204edb8b223b6a78dc0d7016d3c6609283169e2f0ffc2d34f15874a1ba437f4f1384720daa788c5230af93c3e16483cc9dd710a424b85509cdf1ba4736838f1cde0b3c1688eea8e7f1cfc02f4e6d8dd217e412882531cd93c363b4879f90721e7a785c2370b9d207640e88450fa51e8e40787a29e13122c2744f078ce60e22410c8210bcd3c1631b87109dd31ba433b82cf05a23ba42a948438dd2153433b83908e631cc44214f038c2211f422c4f0187ea114a77acef50fd9213e30e884e9dff09341d1884f81560a12400c84f10013bf634986fc9df718dc38b4ef98166315a77bc0fb0271144624c849b005d0ac611d82aa855b0ac403782ac8a171444338850a9deb20ec42945ab8b2216aa40dc6bd0e211cde39b881b0bcd3bce2f38841109e206a404c8091ce23a52399c73310113bc629780729ddf02ac1434eed908a200a775c42f1dd310b40174ee78856109c0174e8d9d1a200a772c09107be040c01747d1905a1f42771c4890aaa14f23c3c6171d4d1cd639a87869dc316a43c1c7831dbf20ec40a4edd84820a74149436586ca179a76dc3ff0b553b6640b882d0fdd3b5e1438ed581ba0aca769c5e7100e20b44104ed1857a0dca767c245057a0dea766c15702611f3e29e84451002213c3e74ecb9002213c4204785905a1e12764c0bb0172008c03681329d8f03cc08f4213809a084a39fc8270e7d16be1ea840a860f01342d7821485fb0bf433783069d8b013411682129d8712742a64ec181f203dc33c4ebf85860e2275ec1310d8a04ca75dc2c1066d3ae633986770a113ade2c186509d6b13bc27a86789d67040c2608547094d3ac601d815b00e53abe0ee82011d5b1a641804255809e0952755c04d04960852754c22d04560a0212ac3db081107861c381e104a93a9e374824d0bf53a96026822f00e53a8e114834a98e706240c68c729d43013c0394e9f8b7a0d9a74ec6e50d7619e274dc183030e0c1232fc6630cbe19742f385a9103a21144094771907e1dc23e1c04d045a08623d3c83d0f85195e36d86550a820dd440086570e6e210437b46558db61e9c3d787370e662104404853f0a8219542ea86f69d330edc05981cc9d2f1b8c30986910df53a5636e86ab07821c1a417ce930dee210439b87a7105e0dcc2f186669d2717442eb866706e63a46419883b0f553a3e42787a69d1b1cc44284e6b9cd6154a745c2c306093a2636286789d0f1b9c21485509d0b04740cd4e838c321bfa740c17106f539fe1fa85a09cfb21443d4c8450f5139ee15d83729cf309341c64e778bce21441b2c84510390d8e1b2807106c539d636f84890aae14f2739c6df02e20dda426c84f10991c0634987009ce31ccc42b4e6f8aa219dc1c74e6d8aa239ae25184a5005d246612282431231) (q (ReplayFast.packedGroup 6 0xe4283fc2451ce541f61648678a0df1a3c837507b8d3619e283cc2b9106541de1cb88369f730b047dc46fb8d2a1bea83ac6a1106541ce1658214a0e30edc122883ea0df0d5c36c506d90163c8c41f506b8bae1bda834c17106f125163028944a0cf122429f506583fe0c12830c3cd20c1418e1cf8ebea0c30e7c81c501d823a407282fc7310ded417611982b2a0b71094319846ea0b318e42dc50578166108414c90558e6a179a829c6c10cf141462f0853ca07b1a14303903ca09f1acc38a504d8c5240ec4298e94a097033c0ea50498c5e3a52823c1ff05f9411630286f6a0870494274c51709d141063028fbe9cf70544098480982e239ec29f85df101140fe35588050e6620cc42b85d91d29251630389449e431abc1038f731e420c4a81ec39b0ded40ee2c886af106540e6161838aa06f0ecc5224ecf8c663b3a81ac253071940ce2128423154d40c612183991e3d40be0598633052940b615e8f189e1304943588f08a0571094059863308d540a615e8374a04f19541ba502582ae04da811c22f0431408634d811d09a5407e34b84d2a03b1a6c180501b82be0da280cc4e31cc50fbe1f784ce8f131e24152501785860c027e7c3a31f9d09e613c85faa02b054c0984fdb890e3f6a809c1ff2023185c2d0500f88523fd2806c24305760de2805c2c30cf140261fa84d0a00f02ac22d5005811602ea801c24d1d7d40061288fff84a614427fec15f00e53fee214854a9ff30f641fb4ff78d7618e43884ff58c3a02ac22c4ff38d0e20ca77acef509d13fc624b84ce9fdf05f47374fed83be08027f5c3f90b713fa61ea84089fcf198c41f4fe583b2163a7f1c495099d3f8611882129fbf056c1b04fdd87ce1ecc02f4fdb8a2e139a7ecc6dd07760aec383883110a13f5e39986669fab02cc6294fd381f605540984fd18056102a7e7c24d071d3f361cf838e9f971094245881310323bb479387f10a8a11bc0db84ec9f9319a433884d28f1b1e3439d4fc79f7e15023d8c3bb0f6219727e2c2bb06e93f0e04480ba9f7712547dd4fc190a23bb44084fbf9d961bda7dec6070ded3eee1fa84ce9f731a3c1804fb7824e1d5c3964fb587ea12542918697099d3c0630a8f009f67022478d4fb1811202da7d7c6b30e213eb624b854a9f570aec1bd4fa981b202e27bcc4251ef239d27d3c7d7100d3e9630c86f89f47122c2ac84230a793e862f887109ef3201c3eb846a9ee3184c34886f89ed312247afc4250a793cce3e088049e6300ac0984f2d81f604c278bc50b0a1212840984f078aea12742a54eef848a0dea771c23b0b9d3b763ea87ed09cd3b6606b80b89d9f09043f24ec986ca204a408c42310213ace0188f5e9d5f1b84798481d884220723e7c6df0f9d3a7e11a8e9e905f1b6c4174e9384863e8205ac04901693a062c88ed89cf70ecc79644d99a721362735c6e71cd531ce01e8eae8ba7174c74942978b220a5a42fc6ad1e2d21763728f06907f1b84740483d8ce23dc241dc6e71ef120e63728f68906f1b8473d48358dc23cca416c6271db9209e0258ec8904b1874777482187623b3a408c6df1dc51f260c28c7289df13bc75943778dc20dda084c0330211169e2c885a683d700d40f541ed806a07b20f4c03503d10fa601b83e887cf00dc1f343eb806e0faa04cc031013102560188094812f00c404b409b8062026a093c043024d0436019810c84130114104420b808a082a106c0450419043e019810e87db00dc1f6410b8066042a201c047080510060238400880b011c20245a98b2216a2008c82700211ef641387bc8ee7209c3b9474b904e1d2a3c5c8270f151f1e41387c88e5720e439547bb90721eea3dac8390f8d1e6e3da879a8ec71ed43b147f190221fc23f4c8110fd11d8640887608fcb20b4410478f90761e3a3e0c83b0fc91ece3d987c08fff1ecc3ff47e18f661f82407c7b310bd1f363d987cc8f1b203c3c6477b901e1dea3bac80f0ee9208e407885c8e5320fc39447b9907e1ee2393c83d0e4d1dde41e87768ccf20dc333481f906a199a2f3c8250bcd1d0e41185e68e83207c2f3405f8e86017a39dc74100bd1ce639d805e8e5b1ce402f40118e5a0042397c72f00211cae39580108e531ca400847b18f621ed442c87068cbb15ac1dd817106ea199436e83770bca19742ef8707108b2144401c845100615121b9c6e106e50dee370837a86eb1b841ba43798dc20de237bc6db0ded1c1e36e87068a831b7c2a045458dbe151229ec6df0a7914fe36f853e8a871b7c2a14f8b809e3e2a7c4c0491f113b360258ecc9edf1b947b74f5d8dca3d7278dc0491e353bfe30e8efe9edb183c7b64e798dd239e277dc6e51df53c163728f0490371b9440d4ebd80963af2183c22d060d1c0611582128dc71b8c3804efd8dc63bf2763c03b1d8d16be02785ae9def012c77b4e838dc63a0a761c6e71d853afe3748ebe83c3023c0f04215809a085210bc04d042d086e026821a8823013c208440b809e102a204c04f0811103e027840e8e2b1b9438a47138dca1c4a38bc6e50e2d1c4637287108e331b9438c4219809a08622a7c6e70a9d1536373854c87231ba41c845538dce154a2a5c6e70a95154637385508dfb1b8c37e40bb809202ea099c04b026504d602581348273012c09c4137809604da05cc049017102de02480b6815b00e4056411f8076) (ReplayFast.packedGroup 6 0x306c8668b95239a476a8c6c3d11afe20346fb857f1be2033c8e785230a5e12a401f84c9191606840cd8033236e33bc02180eb021606ac3a78c1b0092034c7f480731bde08748c651db8ece0752406c52307a220346bf51d989ca10028ebc0f302650c6619083190cf1475611b8ea0901b06a40d7880ca39b1d1c3dc91cca39f0f446bf85230a5e2d240a2814b027e322c6f18cef0986132c07991ce901b33bc8d98d428a73125c2a643d18b0a16046fb8df50a5a148c29784a903b20f444068539047a37dc1b591c906d21a6c1608133060a33bc01e80730092071460d4539991637c46f181470a7247148e4813319de03ac08587510e9647545ca81850376350a8eac43b0196025c03b91d3816e306a29ccde31916051c11b82311b6e0bf416e810f0e9a1d5c4dc85391a8646cc6778f9301d61594093480d83b216046fb8523092e152c2a68f892366306c0e28cee87a3148c25481830992350c1e88dec8abb08f41b543d19bea16146f88419086a157440687bb07ce0f441e991d1881237ba2aec5810aba14e46fb51cfa1d204d28e6c43d07ce002404b51cb8446087c6f182f51b6d472600a801d00e5471e0ef82d2a38b004c00d8072a3870bdc1758678a22f445c08751c1887a025a8dfc4f3081146f635b86b5082146ee02383d31fb90bb608f82ed05f219e28dcc14521c9021604280870bf546de27b91b2a2d708ac8b550e1806643828dac03302921074870409980ee10dc04c51818c2246028d9c157211546c601c80db00e546be3dc87c4a35b03b416e8108a357055c27b8132a3531cec3d1834aa34f03b40a484b502163d367a6851aa34b13fc07f8132a34703ec76651a1843e431a045c08b016d467e01b841b0e7d467616d81470211429616f90a4a3371d440855199807a00e41435197818e01e404a50ad86c642b41b44f3983b63ce28cac7390e9e043a8c9c081016d3d260768f48a3231f943d68378a31f01bc036836aa31b105439c518b8f7a1d728c4c16306d5461e2f28542a30b08dc14151839e6612f28c0c2a90ca145fe42887a906e945f610a8338a2f708b410a5179847a0d828bbc80b1e460dd20bbc17b02ee00ba7aac36106d60c243638f55024d45d639d87a31d4545ce20b83d3096e100c28e87c70ff545c60ab84fb026945be0ab84fb0a6945b63de87fa8b6f16dc10b4ec782a23b1a8b5c1dd04011a4e3498fa4a2d30b3c1288388a2cf3f842dc5165846e16828b1c61507e2168281ac61d050d05fe0bf903488af037407284568c9b03547d846478c9a191c2fd51618852153a774c6771dd139ae2fc825104a639aa8afc48b0a894576360907a874318341d086faa0f7125483d50419f461564820485f8b22217a8adc1c317ed45660a98132a2af19dc2a38e6d0721455635e8714a2a7055409b51518aee413a774c553085e3ba2737c5471cdd1da639e8768a0fb1ae483e514f8c2e0a1283ec6e920f9433e125824f219d39fe34b8e7ea29b15d4761514b84660aaa8a4c5751ff5451e1638ec1060945161648388a28718dc40d51418fca207a89fc5770e2144f63eb8468a2771b9435f9139858219e289bc24306e544d636186789fff19dc88e8fff071d44ce17d84d0a2630b1c0888300a25f125c810512d823a134275dc6b906ae3aea895c3f509ad44a607e80ff224f1b44365867883d30b740f4512581fe03f433c5123818a025c3a487b508c21002890c0d5016d447e0ab84fb0265117625b80eb0219115622e85ed08a944761678251071d446e08491198696445e3d187528003000404b51158062032c39645ad8b5a102a889c5b109f21042888c0c70062010c07590e1a1c21ce2887c5ef0bf21162886c15f01aa4312321c6490c8617ea885c2f5023d43d634c85a08e3318e438c476fa1ea1dba847c071211d4416882810aa21308ec15951078bd217c422c51058f661d52881c6d70b9d44061198286a1930b04864444f8d7e1c52224c5ed0bf20a0219dc449089e17ea199c33b0ce60cca87fc14901d6138c09350fd8982131c33c50fb87ee14d401085cb1ea543e640b881ea1ef0b341638366a1eb1ddc10450c181a64302879c1010cf143c606c80b6a1df03ac08550ed8b3a3b02875d0d903d143a6193831b0cf1439e848810aa1cb03b408550e38a0a1022870c74f0215437e20585bb090543760f690db84161ddc3b750d98eea1d4a86bc30f03b6082a86ad091012d434e4d889b90ab22702868c2dd02121d443a58773012e001c0f650cf858e00ba866c0812197034c05b50c98d720cd2863c1db03d9431601f8072801b1cfc02f875d0f9a049c0068400a1873d444e08939072a289a860c081015942fe110820aa17b127428650bb894e19e285cc9370732289285bc48b090e2bca85ace91106d42ce35286a3141942c606180c11b0542be06780c517e542b60ad8304a15712d408550a9863e04da853c245052942960ed81e8a1471ba41648e88a143054c09b509f81aa02e284ec3c3213718c43835099836e2fe281dc2b92075425e1648336a08b1a0c8225095890e410a7dec6831f79424e16483c52102420a1c6c38b071a19cc2f98712a1231d2c3a8508f80da0aca846c423088d3d567aa851ca0df1ae4837508b81f604ca844c2b90629421e120902e9f730d5c7dc5085849a0e8c1c450838d7e0f1438950818be6))) (q (q (ReplayFast.packedGroup 6 0x37bc2cf8ded0692106c6f9802b083237c48df851d9bee3d3422ec16101c647221a4c3251bde167c6f68c8b027a010c0198205003a00a4015845d222643fc03680bd0e7a1d241a485a31afe46c407180d5172a37c460d809904ae147410043498046007400a802916921b5c1a491f906123e548e18366a1ff005475090df82c235fc2d1c02b035e46fc6fb445d864a37bc2cf8ded1916048400a8df3096e11742d190df1d42075c0b250df896e04f4021820501d202f487045a38052080409e8043040a03a42d190e08b5b01b48d880e3172a10dc6f845a3802a00ac5a480bd1d42057c6bf80c7019e2e546f882690b5a0cec86f445d8b3a322c1928def0b3e37b425b813d008600cc1028023002a0b5416381ff08ba0c043a887bd0e7e0fb405e84331d4202b40af8b95018e35fa192cc8b09aa0c946f991fd09c604f40218033040a008c1e984b707d61edc3dc87a70b461ce27e8c4e300860814011874d0ea21e9c39f85a3880202f405791d2864b13541928c8b0b3e37b42d18e9f8612048400e8015005202f474f80728b470f4c184813d00860484019820500521cb402f87a70f660fac25490ff0b46085c7e88f928b47168c2de840309b614d287fc30902423a7e0b182131f25135620991fc864b322c09e8043006608141928df30b3e37b41e98e9f09ca37dc26a805f0f660fac876c4b91be9135600e8015017a01cc0b08d7f019e135274fc043040a03a400e8015024e1d7439f80bd00e605846bf80c7018216ce5ca919318350d26021820501d2058c8e491f9017a136c7db4325869247f2102c2051bc6089c6db82231b9608745a4832501f243b433482f8864b08146f182231b960874014832504290d2625b83d321fe462c1f54325840a378c1138db70b3e37b464582231b9647ac67780590b4616d46f783251be63a7c271834922e50c961028de3044e36dc19282231b9644d42de85b30b3a47ac6778b49237a14d40b08d7f241247ac6778101240d46f61028de3044e36dc014821d0b32167410082231b9647ac6778023003a00545a48f9505ee19e414281011a86068c6bf91af82c246c289ac2050a3b0b1c75644d58afe37c2192c01d002a00a40118511040a378c1138db70b3a167c1e884d485f300a41098215059a44d217bc0291d5616cc10982cd0cf1081619291eb19de087428e8def040a0b5416382f919160bdc182859f1bda3a7c6f981631fa31b5c1b44f4d835e35fa17bc205064a087401482f71b6e087c8f942f9840a0b1c192821d00522d2407c82f9239619e46e585b3042d3a7e271805d00b2117425b8f4c840b3a7c28e8def064a47ac677805d043a00a45a48f491be6138c7e882171b96087c6db859f1bda0f4c8d78c8b096e0fac3db87a70eae100c10290fea35f056c76086cd06cd45b68b6851a9fa3087419280230b7a0d9c036815f23d93d260b186d706cd3a7e19286d306c516de20191af07d514767a485b70d8e0c948f58cef00ba016410e802916921b3436986d71eaa3b046f98dcb1916087c6db859f1bda12dc7e88e9f05aa11743aa87ff240614727a4c5b7064a0874014816302b637cc64586d31eaa372c7a491ee9eab16d410b4f49805646f43638023003a00540148b490b3e16f46f684111e923e548798d428b6f0c947aa8df3240216dc645836305aa0b1c9028304a41319e408192078346350a902d1eb19de017402c859f1bda12dc22e87550ffe146c901c02b09b610222dbc325043a00a45a4815b1d820d9c8e585b71b95480619291eb043a19b4337869906ce01b40ad815f020a47ec6bf51ffa3ce306a8fdd1e723e33ec460d4f55864a08743acc16306d10c9601587591b6e087c6e583250b6a102a192cdef0eb236dc10f8dcb064a0b3418491eb19de017402c821d01d2008c00e801500522d247aa91f909b63e5409386790eba166c3e391f09eab37bc6f980e923d633bc184805909c6049c3ae87c70eb236dc10f8dcb063a37ac19282cd00ba08740148f5523e337b41e984030b4608527aad1eb19de2d242cd91fa8eb30c248f58cef00b203a40158f550d860c843628deb23f237cc2088def09c6049c3ac87b923e147f62cf8deca3e347ac677805d0b3e37b41e983eb096e47c464551f987a247d28f8c0f523f13d568f88f54a3f719e408191f98372350a8fac1630dae14d28f8cb4921da322c18482d523860d5c1aa84a10936167c6f691f10a6a37ca8f8d1eb19de0164015845d0e9a1d5c87f91d09eab2d248768c8b059a47ac677859d0b3e19e46f684a10206350c7aa815f034635fa7aad1eb19de017402c821d01d200ac1b585bd0dae37cc20884b71bde138c7aa51eb969247ac8fa8de306460c9c8f851f5a3d62d2411182271b9636dc19891e8a3d708748fa8de302aa47ac1b051f782aa136c09b51f5843a00a411191f38426372a8f8cdcb23d247be10f8db6a3d72d248f58699224947b66bf91e723a547ae07980fd043a19a41808155064e1b341b451e98b3a44928f3c1ab034a33bc07d8d42a3cb0f541fb51e381aa306c0c181b71a8547860658437012d477e20a8400a3bb08f403951db892e15428e7c43b1be9473635f8712a31b08bc1b0480da24a04ca1e8c80d1bee0f44291852f231a33bc8db813301e6066a8c6c80d1bee37d42bf8df1231a37b420c83d11afe033c8e784a90356) (ReplayFast.packedGroup 6 0xc7c09840079692001c038812919de003c26d800d1be644a41e8400d825233bc0798c8b040a085c0064205882e0812006c12919de00340798c8b01d2042c3aa87ff000e1484364823d1bc5003e00782059bde04a4677800d01e6322c00380e9046208dc11e8dcb1b6e378c16e82051be6085c08687510ee64682192c44d015908160948cef01fa03fc5a4912709f1003e0948cef01fa03fc00380711692003c20b84131be637b4893859b07a213f4892400f800e01bc01191d3000e01bc011800f064a119c6f88df70b06479c6bf400f825233bc023800d01e6322c019820501d2168c00784010f8a1e9c3a7872d018203146bf8df10216085c2c28df28b47011c006812919de03cc645803301f6350c00382050b4610041e98ded046e08f46db8de305ba16c439f8751235916c6006812919de03cc645800700de08140748023018a02fc6f88b95089a02b4084825721d5168e0948cef01f6350c03f8047001a03cc6458033040a03a401587c50f4e1d3c394872d07a6031405f8ded1be22e5422683f70952042a006c12919de03cc64580fb1a86001c038806f00462d240a481471be6378c00691250daa0f4427b8df7016e04ae0df8c1a825304ac26d800700e2168c6f983d10d9604ac26d800700e2168c6f983d100de008c5a486d10b5a04a46a145ad820643ca2d1c12b09b600ac27191d089ab10ec1f6c07707d904ae0958de3047a001a22ec6151cfd04ae22e812b1be6050c074821702161d343ab833f025637cc0a18121000e03a409382311f250fb605f809682570fb46bf85851be21354003813d191603d40958d4289ab135422ec45d1915147613485fa88bb03d422e8d4289ab001c03784d5019603142d944f388be477a26ac043000e135411884f289ab13543ae44f38242001c0748127047a3e4a26ac033040a1cfc003802b082a37bc2df840a88bb001c095c06f02550fb6003806f034647ec6a142f7806e106439f4007800e0bdc6bf80f319de03d490342f7800e05648e480f323c633ba144c6cf0daa3b02095c023025306dc8e94105819e1da2069c0fb032d003636784fd07a1001e645801d000e00340a281491afe46bc6f9400d800e04a46db8c8b003a00540068df3235e35fc082807301a647fa082c20501d200a40b18de305ba04243a88773020a04ac1848212825703a46f18205223504168638dca801b001c64580e9042e042c3a887bd001a10cc0828ded08360fb2006c129000e322c00682170512008c05680e902161d443b98205239204ac6f6919f03ae35fc0cd80c123e104ae011801d002a00a401583f70a221a5c2cb812a8513081407480bd01be46d46f8412b9b6e08145a48257050207ac17b81db1b950416074821702161d543ff800d040a00742268df1236a107405e80cf0a3643146bf84db02a633bc2718fe91bdd001e645800d172a001c144845d1be605240748205005613cc08284d521c2105c8e8410589b62e5400380e919160a2422e8df30292042c3a687570cde19b433484f3239204ac6778105024e143c18480291f623d5460d8f9323ce057c6bf44f381d205240858751001a081405e919f0b3637b222ec00d040a03a400e80150da2166c6f6845d19de04f42d1807307a202f48708413083237bc6f884f30a39168e09e820502c2437c6bf8def082644421e8c3d10a691176006820501d2007400a815700e602f422e90e1082637bc27cc3d122dd117607d8d4300f2005400e815700e6016c0a281471afe378c22e85ad01aa47e46f88c1b09b613ec6f783d322450a266458b49051204f40a4814719de37cc6f185a322490a265ca8289017a135605f8c1b0693008c05b4289972a001c0748c8b001a0814011801d002a00a401590e1051210cc1a48515083637b41fb851109a50d266458b95000e0a246f991cf1be211740d04289801a03a410290e102161d443a5802300562d2404b800900f201dc6a18c1b01f6040c0808cef0cf20a246f991131bde10548788df0851303a4085803300560a246f785b10815001e64580071be6085e25a8df4801b010c26a8cee800f12a40948db719160814074802b169237d425c8ded0b360fdc219800d0d8e44a436b8cef1bc604f416e81090ea21d4c3a587730f4607b41a680071d3e025a006c433025236dc645820501d22d241a48cef027a00340b081631afe378c06390d0801b322c5a4834919de04f421981291b6e008c00e80150052472429a80bd1f2a11fc6f8800d0cf2040487b8d431bc601e486a91ac801b136c6458cef027a010c0948033040a00a433984f90d8213d436283051bde085c6fb8f49082a3e4c22f800c8693055c89284fd0a690a2620b8fd084ff09fc2f78288864b11848e94129991604a42cf90ed1bd904a6645832519de3d3426a81291afe054c1a4820501d2007400a90e1017a01ca7a6cb490292051c6f98de323d2168e27e91f889ab00a40158047008a168c6f78dcb025e16d42084129a3fa322c1928cef028a0d2410280e90046007400a802909aa01cc0ab81291be612dc2d190e10182474a2d1c047008a37bc7aa8dca89ab322c1928cef01f6350c0a28349040a03a4015806d017a13546f984b721c2011c0d48def21c637da26ac3d1064a33bc5a491290a6a13f48f44349864a33bc01584d51bde167c6f6841b1be613ec2044325864a)) (q (ReplayFast.packedGroup 6 0x1faa779c5910c563bca93ac7a924960d921e8c3d10be2499a939cd8119e206ac60e52718472406a937ceed20a1499637087a924c949b67468f5e8a2719b4289526b8a1a142c24f840a8af71af42bd8714a4d3186437d52678af6206a932d24b106147b68f6902e9b43311468e81ab1b41498e1d3824d1d4e20940fa90aaa4c3059c0cd4fcb82e23f2a92fc2c1022e0d54180525d8c26168290dc4892435496e01f803d0b41142635e8508816b035405a44a5894a3a1a92cc47d0c1e495e2148458a0eb164483a525580221d42929c6c51f2d49461e69084a47b0af4341923c8d1f1adc34782c31f2e3f32927c6830db649362439218a497178c3318372a47b121c91e50bd8a521adc85e50678aae419a8e7c557239d492634582009f9b0b0c7e6524781560ab2922c4210fc9490e0db8c56a4830ffc620523f8c661f9291ec6b1105d48ee026804f0b7148e62ab85691ed111162118444905b081c41652378fba11e291ac3a31fdd48ce0ee8214a463188435085a8a45f0e7c7f7522d82fa453225fc033006e12fa3efc7df0f760fa2915c17123d146ee3568591084a15841ff91bb0e8548662c892188e5f1dec397444388e6110a914c81710bd36c625b8db0a44f127433c47378c561cda846c5552119489601683f10401488e166802ea443150c5cfc5e506ed2e765cf84351739487e3d58543243b1784419521ba4223f2a90cc6ad1065485e14987830b5148360558e17241945261629148a3df122431382450dc218047e591ef0cb6198c908521581ea047a909cf61205d48463708805101620cc79185e306f5478e71481bf18613f2e2aa91e29c4b0ffc7e5885e9c2f0e9c0eb811723d5326e70b8c9b1c49483e370817123df155421191eea41b18742f99107206a46640fd9134a293092c8a4520b8bda17e4143520982e210947575207a19a06728ded1bd0301481601e803904fd480e0c080f5034113a635184e8a4030fdc80951ff805606028fec5ad0301419634c90649743388421b8ba0a0f31a9483c51fb82aa15728fccd87184a06ac67b51f380e201b415544478842111a8f8c0dd015947be76991e2a3db3bb43c050d18c121f92006c0fb00190f5e1eb84309c2f389425a84b91c2d36ce6008cdb038a36ca6cbd0d11b2d326e64b84b11935365e6cb8ccf038a2fd2868d0d11a0e06cc5e651eb81560682801c39d200547a62448569084a15128f3c5691021381e70381af19ed3ba6037806d06d139ae7358ee9071d114622584510bf5478e24484230a85477e2f485f108a539c611c83689b3b068406e8e709a2330ec6ce81ab1a2147661eb83f6a3af0f341c551d382ba047a117c22f0429389e0ab81329c3b389c68184e51c394746048808308b138967128c9d096e38628e7c4890a85459e8b385f107c1472e1ef84a69087210c2fc854ea38719dc1c085509d733ae47668512a37f45942e745ab8c560ffc7e585aaa37b009c25351bb8fe213b2100c5a122ca08028dac8170b5546c63088650a35f1e143cb51ad82aa04ca8d0ce912051464e8b981770a9a153c2529191885e00ba8c5c21103c945ce251842d0a9545be21480ab0c3a116a8b6d0ad05fd458e01683dd21bd45260fa81e4a26f0b0c7e7513588fe01ca82ac42520aa40ba891c611223709341405113848a18b4888c6e12321443684185f3218d442e3598712842f18c42b980b3042e1c1a7f5c49d22913f1e21185591f8d11b63eb87850c4e02cc81782990c7e080c7f5846c872b0aec1ca9136a0af18cc82b50d58bea4352881c41323750bb60ad82eca1ff051c88d4fcb8ad23f2a821c6b1208540fe36e903ea09b1b748264f978dd23e5a206c04f08192076300881c8f9f108c3e7424f874e093a84ac6b1212920262b588088f6315ac3d84c73845631ca871c2bd21c5437e31c90de9aff051c6bf475d80961d7287bc147235902660628098a14b087c852410b828a042a879c23d221907a611381e8a1df08f48814e9f82ae3a7a37dc3a90df543b60a891d69e9308f47a44f5584623d52875c15b221543261ab90c890bf18ac42f50b1818a42c2857c0d1215d42a60aa90a8928b17fc4a250498ae64122410c6e1104113be1ec84ee90731afc41c47198d761c62809c69920251c060ee8700a1c7090c1da8372a1bf1aec8b350d58b5a02440c050d1835606bc61950c7878a451256bc2c715ad42ae7738f2f02ea0e3a815c5692055402e1d586fe849f1a640ff882522c6093c125802f058e04441824fd18ace15027a6c6c30b713cfe0c1818901cd3a7e27e8134899b1074068872c898b131426686789cff076c0f54df381b23ec26f7c5290a1537b607681492155372e0a7873c800700dc3dd873d00060f9a6bfc2dd021d33be2f485f30501306e3278482977b1e2c3b5432581be0c925cac23b1e492d26048808f0bf52c1e24a901e811703640454ae18462085256bc2c5005d1d760a98f3e8eaf1064258843522da0f9a3a9c6bd1eb91b2e374900a8cb3177c40b85a68887108422145e78d123e922dfc66d0ce21b622d9c5b315ae15a458345b38ade159457042958c4e0a522d8c65b0cb2179a2d1c3c301662ef2290c0b3183913e60fb81e48803185422c4217842e07321e8c49d0af6152a10bc76110ad0816307823b0c9e4314229412988320f4c22f91d8801f04f4877400d82aa) (ReplayFast.packedGroup 6 0x2d3c8d0527788fa1942936c7810531411e37a92609ff7201440588331e46178c1bc46678aee199a171cffb05c60db41848f6d208e26e2934c55f2539411e184836d1ff62754171867f0d4a4ac44db4ffb85c64b52102c60f040a1942333cf050ce23fea171c66705c5410e1d9867f0d4a49ea333d2690cfe12a435286c7057a0db418486670aae1c8437a904313aa3db445a8a87090e0ecc96792650abe4ab2821c6670dea1c84934867f095203c435286c7057a49b454d83b31fd64b3c45a855f24f1199e934836d0612199c4ea92d31eda3cec5454f6d885215dc953854a9e7719fc35292b093ab15e435e92a28ccf49a40788aa086e703c433f86a5208e2bb2171c9d50e42199c1b982e3090e136c33f84a90d4a1b1c4de92cf0aee450c4dc49d58cce0dcc17184870cfe1a9415e836d061227047418fa5072619a4951855f076649dc8214667a5aa0dce171837313aa1c8428b848709b619fc35286670aee1fa47b68f3b11724ad412789309e77121c8a147e9a2862a1a333c7210cfe12a435286c7057a1b847fb92cf151e164495a91430cce24d454387e91e7645ba4eac9d505c54b3e23e8cad0b0e075c29a49d593aa49a426d83b3024a0db41848a8b094a0f1c68e437385c6121c96787210cfe03c454d847d06e62a3480792b512754b3e93484db01e20db418489d5163e12941d98125079234724eac48706e719fc352914285c74b444db92d5259e3a0c1c983ab0d7a0af487185791fee1c541d789d510261ea41b98f6705c527564ea894f253e26ea4eac9591ee6275296ac0f113854b4693492d111694b4e93488b58cfe03c43528a810e422a0c45a88b714fa18dc23e860f0ca208ec969857714be411c53c52d388fa32b47a08586a5a349a496752b58c0e4ad2967cfeb0cfe1a9415e86e1259e438c2bc8ff725a61c845438a8f25a225da969c2bd0dc22a2c4bd8a9325a3122496452cf9fd619fc07886a5151a12248a152b38aee3fea953c67125470f1c38a526d951a155c2aa8aa124d2296a309c61324b549860598c44a4ab01b42415245848606dc1bd51878686253a8a1c3b3230d3d9e15e8f66a1c715e48a1504789124aca7c4c11d208d1d363d48eed0e993bc634b8ef109a53bae30292449c9f059c7754b658be2116a489c6e10c6209143f244ad8dc2090c30187e485c7090c48940f185c61c6c07883b50d4a0af4256474d8a8a179441f44ad95161d3442887a920e225ea078c71b05c60ed4381836d061203c40ec83c9095a29d424b8b65092e1b1c18485750b022a048509021024a27041b1834319f92d96534854b1f124b044bd44ad8d4a0ed438d82e301e229a482488530fda15cc184870306da0f2415e86e10cfe4a9c5408575229a393c5b28183095a20ca078c6a5076a1c6c1718a69209221443d488530fda3d1407882bd21c62a0409292a7062a29d41a189c112f604749308820a1c745340b3882112f53f067e08706919b4b2c2b3926c85c703c474b417385c62702078c17301e1232624a85232041216679188590f5e1ccc24585630e0e17742a2474d94d24b2c54543138a1a1b042d741738e363dc41c9817321c60b8e1d3893882e71c6c7b88f2310b24b42078c71b1ee24a8c1c986a513820d0c3408a69119a23241da82bd01e205cc54540f1919a23241da82bd2092214c428878f1e8a1ea493282e505c60c5418990291da203c400781db02ce09243a6914d0e4e123454044918a46162a0b9d2cb10a621443c78f450f52499417282e3062a0c4c81484930922003c0ed817324a91dbe0ed876f03d94a8e7b8867f0e361a9496792a315154b3e7b8867f0e361a941c983b5259e2144968d04914d14b3e15e87a924ca40a42438167229a2a02966c56d14f14b2e31785670e0d09c6317856d0e0d098613082710bf54b262c890f91ee54b1e40b8f72995b11f42c644ad895a32b2843c29d210d0286050842b08b14afe30a8ee7257e00ba8a7c24d229d4b16360850ca587054409a52c1816615cc62352bf87e2114a95ec0b320b542261a19088a577093415552a9848a4ada90fd2a90df1461e15e86df02e24a6c90f9186a57303f409c5057848a415a95bcf1d06e54ad61cc90311e3b3c7437b52b3a53648aa958c5652539129609c8ef70949415e3029056a55f0ef482bc59120ad4ab63f59042a55702cc61a52a98cda152a953c5712129414642388411066200482852a5a24a04e28dad1b50fdd415e1039056a30f461c1bd50d18dc2090c21090d0a54715ac94e52a18462086294fc20724614a761d982bd0dc212240b8929b0a8a3a462f285e11d2220fa94dc3b3057a05c49085299876e20da94bc13306654a562b58fc121394a4e4199291900a14f2799c4bd1e6614f234ac69507521bf2947c1710dc241c490887ab243a1512946c80705361f5c328847120553e861cc8fa11f79212e0b885571ce61ebc791873310964a3291fc425247d4a3637b85d5239d4a2e008876aa51317cc142528787e20f828c8d1732322152a2a9c17b085e154a942c61105091cde2c88736a2eb08a48ba50699d1e41a2941c19b0342020c0c051138b22444a83fc3b720fd4a060be8fcea4470b2c911527f82fa44da8ccc5f9085a10bc8cc802ea4fb1af433c457b878e15ea7d0cf1d106915362a6854f0ce23e8293dc2bd24f342542439277a4ca)))) (q (q (q (ReplayFast.packedGroup 6 0x1116302855908893c3678681d4a5ef3ca410a52f58ab21bda979c2550b710a4e1d88f67040e3d841494367847a0d9a7c9c2cf04a20e42003c0071cf63e4a6cccc351b3206ac68443018d320c141808235203530a661481ab19f54bc61f984d69db718ac76d4fd1884a3f42977c2310665489e37392269c670eec2b987068e8318ac2c887411dbe217a046c08d13f1329665284b91c653aa675482189df315a477c52ed93e60b8c511481f808a207a975c639227d48fe370923ea5d3122c0b88544a5cf4b9c2a2523f8ad205c4212923f0f5a201c74cd0710cca15123afc171084a3a643af8eed0f5215143328eeea5cf202c3b181d0a5cb0e6449d52e38bf2114a7edc6a31fb54b86214860f08fa114a50aca4b05c6285296fc569163d4b7608b81a092cb18bc3188964a5b71c7c57c52d981ba0ac26fac3b706ed375e2b492d492d337d461d828d1bad257e4af83b512d14b5e1208364a47f091491f4ab18aae156455852d59ed6155c7df5211a4221512969c47d0b1d4ac635892b0a5a318446778650a36b46d427652798e3a2a5a712c6ad1c49479e93c91e6a59f039424152c78aca3e8a956d229100d41ae3d4873120d60dda953c64b0bf547b68f69238a53b15a491c80b3100e1f5c82d527b8c6e44fa805c66d0cd215dc805913ea4f33e9c815498d8c4a189c4c652778a5a1a3436c526997b63ea476c8d2b0c7e33e2912c63724271acc89f51fd86120f1a8e1c47d201d3cf63088f3ca3432d248fe5091a122003a7d2c08903013dce08c84d09e731a5c1fa845522ca44d2781c47d08a93b26296858e9d2f0a6c3284b4f85721a1c41849918fae11ba40fc21f1e71197e34486f8874b13c433c42b581ba0ad20bfcec91ee502360468aa1103628a41d28e96811b206c514865f151a05f4363830920c20d8c4c8865f151a29ac40d8a2912fa05f418480b3077a48941e68c2b04a602340bf91c30721197e535865f14b6108430286db103628a436383090ab2207c1b18991138625f41de9225079a05e473c8b4f12763b3c424903c903f197c52d8a6b103628a4184881f0586108430286db12fa494449d8ecf0e423e9454d481f8cbe296c2ac8a6b100e207c24584891506232453b481f8ad23d7a32fca6b0cfa1b6c46b88d3103628a435283091e0624ec30387211536468454684252426207c2dd8a950c5625f412082070cbd207e7d2842524ee207a909c309103628a446988d70e422a6c8d08a8d14d61b1c2458489150629dc90988c906c649a293bcecf12f93e962c88fa4a4d3183c23e80a1244b0c244be83cd017602cc1de8c2aa3433fbc214817d238639b41e683909e07235c469881b14520e8c1268825015607dc8558f032341487e30e824d0746209405583f503ee42ac22d5213867e264434dc39f023a1a6c80b51a18e422a6a899c48b0ac23d7a870c45d07ea44ca40dc0f121c23dc455087211536414440d518b8ac24102870c2e301e229dc8678aa10e422a6c870893b0732206e4be881b1f4943ce3079276a1c30b8c0788a7711ae234c30d50cf87523bf230dc3a7023a404c30d906507e6433a85ec0eb21c1415e21187e4a0a30e5c4e1476f843e1dba821c615244909c635482709e7715d485e49d58596462a371c04921e5186e30b83a7023a404c0ff828720ca0fcc04f8ad687570eac30d86e2916b0514870481b9ece4b1c3d647e98aee1e6437c921f0cd217c489f47998aee17a42f68619a27e19c42a545538af2206a274c55b24790b8e1b683090aa61fa417185770c310b8e2a9879905c61b841b68309078e3ca42748a5312e629844ea905715091fa62a987990e420b8c33f86a5057a0c2452a88c31182156c30288b514fa121c3f48577232600a409281391a5e15bc53248b58dc20db42bd86bd0af22a1c388903312ee3fdc244861f048a22d454745538f321c8433f80f11536154c541848701e21a9415e86e11e753e962dd8a948aa71e6407882e314b6156c1b683091f4a2a3424e85750aa60f2453583b312fa02ec9304fa58f3203c43908a9b0cfe1a9415e86e109123cee4be85bb25922a523ccc4e91ee23cec7d28a8b0aee0db43cc500b8be2152a7d2cf7109d22a2c184836d1e7615ec5408517090e15dc7fb8a99152629a431083ff0ade3a027b6c5750b193cee0788acf9ee22a824eac3b112e526461a189c28f330c2430cc3c71df513a6171867f01e21a9415e836d06120ecc0b892b12436296c4ea8a5086e7186c80542e38c320b8c1cb83730cfe12a435286c7057a1b8427486370c1e438c23e92cf0ca2157c2bb829b0ba20ecc8218acf1322091490990768ba312242ab90510dee17442ea8833100a39d2274c6190e420dcc33f86a506da0c242748f6d150d18663cc837306da0c2430c8f6d151518661b9836d0612186474186f9072619a4951855f06e60db41848f6d13aa410c53c4e098f523d9a45ac59122811e661b9836d061227543cc8f3b11691e661b9867f0d4a0db41848fa50cd249a495144e98912155c8a1437386e61c8417183970dd60d0c16a80f10d8e0db41848363153611f41e483b31c120eb48078e130aae2a321b9c2e3068603c415e83731ee22c7c1d986a51fd62c4c243812515da0c542b787990fe213a21b9c37306120db41e486c705c60b541b18489068619fc35282bd0dc23a0c1c983b302e2) (ReplayFast.packedGroup 6 0xcf419a80ff2359178e2f285e30dbe12247b092908f1b06945ec4475892a149443042a384421e3415140af884211d4057846a91a706c40d68bda9197163c0c784d0918b0c2c4ad41e983b607a2181c6990605230627b90248a0f05548d290e9026204dc283912491630b0445848bb80264772458c6c520f50826022872f04110d2e0a382dd069522b61e9841307d522a62ce8678914b13248fa489f8dd20b0c8ae489180de173a40ac6a30c4a0ffc2d3c5a7102a11a22dfc0130b7e08f47fe488b866641cc19b4875a21e1154438c59f050521be7248c4508c23932430c68d09a5184e019803116e910fe210862508d10a3e147828d1bb90a2e6128c1505163112163c699058e0c12170c013226a3fd2035c013265d01a60098b9480cf45ec19c403f8026012c7ab403d8d06155c7df91ce807340ac7d391e8802b17a42f982868027005444f8013007e404c009803d007e43d44308067118a182c01c4067a6ba0e640098ee1002a182c2de9361118100ee1e38f28802b004c34c8f64802700544608013002a184c03588cb1152496c2de8721118900e646086130e42232a00cc685072e4aa2009c8ad10ea01a4430803b00ce00540358069055e10cc2418891002602dc00c803f04823fdc2058c4d05c202cc01c803d16de301c12d8c2285c31824210888b002a184c2398435120e23fc36d868507363bcc37b403b80d200ec448888b002a184c239890710de1a141cd85790aee23bc8c588f88077157c0598067002a01ac03482af0c6610842198483002602dc4458613007600e401e803f18962dbc6038bbf1162308c235843f04b60b7c17087d320be21c2034c6330842019c00a84330906004c05b888b0c2600ec01c803d007e22940598c4b16de301c5df88b1087e0b7c16e82e1185e01a42af846b0fa61cc437b88ca80d3224403486bf11761c42034c06900d60d8245dc5e926ad229605988d3002a184c23989070c0a222c34286db0c66004c03380b7007e22ec45282bb072e091483b92b70f5a10d45998eea91a711cc00a8613120e18cc44883af01663ca446988ff0abe15e42bb88ef11f20ffc2ac85de91a7019c00a84330906224400980b70072006401f87190816313421b8b7308be2db245dc067002a01ac15983a3240922c601c803f189610f45b74891a61a234a2a1c1b103863332257c2dd1ad10056445930d002a234a00bc48b0a85005603580690b8e0dac0338015002e00f401f935d0db61a1443a88c5269e182c2dd85a11162085445d86690cde12bc9b18890895f1a8401d803f05720d0c96482071ba212bc64353638672438c099536190ea218414e9360a6af019c01c803d00d617cc31b9356a6c321d445d889f11224d7e12282929ca30b2419e4c4d9ca2312c626845f1891479e23991e6a61b4c349aec61311954d6e34486fc9bf710ec6fd53598d323a2a9abc2b305054d56341856725a94d4e1dc9076a61b4c3438d85c711894d462ab86830c0a3efc40850bd808642f27dbc0431f6d4d3e01e803f0d2e182c2d04fc78c0a3f1a9a6c1bf036e33729a5cc0303762f129a4cd6b05be362a9a3c6690ce2135a84ccd372132334a9a2c1711b6345dc29f4c7d9b5236c463e53438c3a0a0a9a0c57f08a9496e30a925b0d16173a348c2bb0d0e156c3028690a67f1b1434c82c1244d3c762ad8fa08d230e5c78e83748c271a443095237809a012c33b867106790fb61f68461246d4cf606c848283d307a486c90f685470a34151533b92fa4ce61dd8962a66f3fdc20753359d8e4cce26184cb0cf14cc635792c89cab11c42c34e519ca2396c2308e549ca3119c2318e50938f270438d89be938b271c2ab89c487cf00241f340058e8e1d3c0028096a65f08ec039532d882a1cfa995c23d21894ca60e9858ea64f41841e44eb1847a3ac285ec13d2179372e20b8dcaa64b0e6437b532382a6422a8cbd1970e8e1d9c06381d4a643096c03c80c901292c0603b8094942b28545804aff96022bec3908afea63f46ec54d4eb384b63aca98ec08d153d3cfe1568f3ea63728a41d889f88a8310942a0531984520334152531785ba43fa98ac035044e1da28ddc97d053a24ea085c48b23750016002810a9b870b6c16e8dc2a6271b141e29300a6232a8454d8721153d49e638d9278a5b74b6c57e4a4d8846109452650a3892a1a5c851530f92e60a744985309892a4c22986c71d11813a269118e888b9b1734039530b9cce315c2308e62a5af18e435d923aa3ab181c96b4ae99446289c3908a24821b00f48ea400b821a002c0f64a4595d248b45224ae9a616291457485710ae62b4a75cc6731d712ba6574922d161d2ba62b78ae8948b4c2c522857314594c2e9858a2d0ade0f4451b530b94ca15bc9168a7ca6131a3485153078776427473e8eee842f0f0c10b483b8d7220ea458c8b1116601ca8d7c30f041539ee0798e7a9c6b3c648d78298994f38d465384b71c852e7e5cf8656852718b414948598d522162982c8010cc23d7a981c56f024a349a7eac56f1fa94c062bc8714a05b0ecc816474d8aee464a2efc42522663e9c237437b8ac6122c42c874d06f621442ef8706a5ff0aec34292b6a5fb1aa42b887069db71ab476d52fb8d4e1c1a108c63904223d3297cc3951fe739f41384f6189123fca2a0c5690a8139ce122902f1ec239ca6fac2451be9)) (q (ReplayFast.packedGroup 6 0x1045ea5377818603245b3412781d6049a1eecfe908120f7426b531fa63e49e47cc5375829204f466c4c63827e05346314c5f835606c462f53739f321c7498f4325a38a0c929b8c11d0342066c041902109a219dc8328324a6df1c74513536d9eb625f288cc1472232043a9b5c69905e219e29a6c26f23e12fc6022804117e12e3611382291b752e265c4822317190cee19d80aca69717ec2a491a089ff13fc367531582964c52898c2c922611f9e35487e69d730b4475c4d358d82143a5fbcbf71a6a06dc6684be5998234dc0d58be4a12342440de81a703722f12848d099034a068c5e84e5397524d340d181a917b52ea65d4934d26952ea65ee8cb9038a34fa2e6c471175217347294ba9887610d45d44095a1220252648cc991946320c12c8c908dfb064437e4c69977e31a40db8c609323081c2b783ff13214da60928ce6a4b7172c03946c38d321b0c89c4fbd8b16161c78cc15f01c622ea29fc48b0aca14fa765c6170bf521362b5871b1d962134399885724463c6492d85c715213c662dd85bd24f121362b58ecb0e3a12242ab871b0d063da429e85d50dee2104426922314ca299c2e08a629d970f0c38d89790e3a0f0c2e389769c6b155c8338ecb1f7918662fc85f30aee18624c8c0b30c663c6471a87970bca26423efc66f0cee133a005c14705ba002a23cc4190fbe11e260dc0e518354d9e892915890c316fc430534d834a4d3285dc5a1249200a40ef90baa6cb1e148434d3197be34c40d58cba8cb319643a0534f804a4d3a9b1c1211eea068c0d58beca6c3369421e8b8e93570aec15e89aaa6bb035c039535780960134199534f80460b4a99cc04d046201ca5d1c84d0e0d2e4e5c98ba2930b189c312862113094cbe354909ca65b02cc3ec4ba39b82096c5d1532587fe177a151c41305452fbe66581ab17dd26be4f282b9135d4c5e216842f005d4c367b088049f3f059c348483f840e18b41de8245057a3e7c41f5303817602e4012806f04254c061e2844ea5ff08a43b452fb848a0ee41bb513da27a201a979c06d06c14b6e160835706054b565bd81ab16d14b2611b823d06054b0683789f8a56f4adc53792bf8ab2293a95bc5570ab6294a12cc25905b2246a27cc24b09f14aa611c823504fd4a4e0769316a523407c1fb519d81d64672947c44d07ed49f631f80d108f520762c883ff1039498e239896c8bb317742ec9292895b090c25687ad06ed25ae52a829d12d5497e2b5853ea4b71c7454752538d1619e291ac2c105fd1cb60198145019a1cb284dc3b9213548ce11982fe969f2d3c428522f8cca0dd2911c62925f5487e1159232a41b021405652058ce240828f4c39d226e093416190650c2e07fc0c48286a0af1b7c82b51dd8d1a14b48eac6b30db146b606f84828b1349542c45199885e476a8c9c4811fc93f561ff8fd49deb18a41ff856d1d011f9e2b881251dea1f9a8c8c57724263eb62f88faca2f70ffc98151679d82474a8aec3ff0ade314a790c2b91e414236238858e8fcf15c474a479185ce1e4412f4447806200dc22344bf8d06155c24484bf0fce1f4401880370c0a4232852ca17072e26c276ed0a505be1dcc3a88108975b086c016840a88d31ab41ff862b0ac210942458edd08d1173672f84371759004e00985cc8e9b004c3a64e8980263a2279cc0131e71455e009921e8c37004c30d4ef180263bc28a3c013257d39ae0098e6aa277004c911513580264642898c01324a5443e00992348d1f004c3475103802648ba87dc01324c536760098d9ca157004c89a50018026464a79ac0131e691d76009875c9fff004c855424f8026093a56bc01315ad3fbe0098fee82ef004c0bb4f978026455a7cac01320013dde0098ffe9cdf004c7374f53802643ea7a0c0131f293cbe0098f969dcb004c7724ee780263dda752c0131ea53a860098f409cdb004c7974e01802639b26fec0131dcd144600985109bf7004c7524b9b80263a82017c013005d01ce0098072972f2e5c5cd8e01086e37f25cdc43d1bf52e5e5cd8b99086a2e5a87ace25128141ee33986d8a0f323f447a88e91c4a24125c9c25d04b22e4a4afc95f077e0ee44f05073812210c247fc6e524f91b3e33886750cda4a92190c39d20060b0c3748699023a23fc34d935909a619e4367823506421d6210ac63904293c960098f248ba31b6c2e8410b8c56042a483c047120d3d8636f8f60800b031c0024019857600626e5c0471b95417e93c92da8bbf15842ef505b872e4bfa82ac6db23a90dee354837a9ce70edc7394eb98cee3ae23afc3b70ebd207e01a881ea02f052c0ea4dd78d06375a7fec68325a910fe239843e9f7f0f0c99c4f658c0e4c927abc5f125e538ce3178e329c4b18ac7124f098aca3c2274dc6991d35042609e81089de71af4980498d8c462632775c69924bd3b8634c90168d971a643654e8b8d3244c2724c69922750bfe34c82fe860b1a64182466b8cd619b433484cb05d9374636f90549ad30edc947484b8d06212a643c02d22cd313636d8eea98970f0c9604c078bda46625cac68120f12dd61d3920c96e700dc8814b6d8d32451a221c60108852cce009823b1e81042607581088b6b1674206c5b50819241e067932c91ff004c89b839d0d3204740bc8e8b03ea1442051c01307ea126c2888ee70146116a47cc48b09da416c3eb87ee91df) (ReplayFast.packedGroup 6 0x2f260bc802e978f011c0228ce8976b01140208bc897331dc40f64b799732337c16f8cfa8f934d2416d82dd1ad91e7e3e48c7105b231aa002c033217a001416e8d05179a2df426a80410f3d001685e803316f22f1c671843b0082001439c4b9985b60b746704b89985606b45e64b8584e60ab25bdc48b22852da65b48d45038632ea5b4c1bd036e33c23decb6916f606dc5c2474b97322ed2309c03323290f9e462861317e20f9c62d8c7918e231d46368141061e106411191a887cf2ee408787510e960f9c6bb8cd71b22088c9bf474b99aa363c6ba80eb061e088c87f43e78f7a1d2c20c82f707ce2e225dcc147028a04f46674b8ba5aa2e2a5dbc41907d52ece024935c87cf10dc1f391e097332e640d281a317652e6662d81b7176d2dbe8488be5036206b45e14b6799ee06dc6a549d5836e33d24c6c23304720bf24c2ce4925450eae1d580c7019e2e621d5cb8b0196360a05fc3ab17e602fc5c548c5930a27544c64863918a218a4eac0cb018a2d9a4c6cb8f017e2ff24c2c0c7019e03045b7491983e20c0a486ce53176923160d581af184d218e5e581b319f1218631e82ac9057052c09f8c5c9053319c5dc81bf19291a6e85890af18451a5608e937b203919d65f98ccd038a3622320cc6f18be2ee21d5c0c701822da2179cc851912323448c88c4810b0a4c04283a7270e1b5c7c4408585260bcc11e83570d9a1b5c042811d09a2408433b912f219e11d417583ab07624b5c83c839f2546438436d855f10c6275412188a08763233c38e88d6875704749c140858526047423a82f306ae0d7c36b902109a244bc867823d010a162c2c7855f08e24dc41928393073e06640b383ab00760ec4534897b144e39cc54543b1930a17fc320923b105620a476f87a91bea288450c885f14390eae0b3839308e212141d5898d0b7a438448643ab8e3a235c4be92c1151a28a485582450762293475742f3852614b463242eb83ae076403942938c7a0a4c1d583a7270e2184877861b25ae3182149c63d05260bac867823d2036057c809811d03b20bcc1cf906509a24cac9c083cb246d0bce14982eb047a433c832938685d70a4c33a82f3075218f408e869520261254338823d0d320bac0b184c106d216842f488731e520f7418e85b885d70e7c08e869509a2165c87082ea8d2b08f42e74675a026126c24c86770cea18f4149823d023a4e1c18281a121de058c2cc81f927161a5434d8c6100e5404e149823d2042058c34a83691c9221ca149c11d0c7a21841d482930cea19dc24c849b25920c0c2cf84d10b9e16640fc901320cb18f429781d9270221ca809c8730d374b5c31c939d005d0a4e08e869909ae167c18182c12026232403282c510c20ea41c9869b010a21cc832874d24760a4c3909117950229a45498e2515152466642829117710a4e4fa8a2512320a4c5485013823a1a6426b863d0b9e167c18182c505822184464901320cb0f7486f50138c7a0ea49c84c618c7a4c4438f88c690e718f49c84861823a0ba634c901d05fa19dc88b4085810a0ba436b8861074e0474810867720c92186439808505d21b5c08e938f03b221824eac8b7117a22bc40e88aa90e721cc33b811d18c2021417486d7023a13444ea8873092a19d489786cd06be08f434c9013073e163c8e2863926e748ec98fc29d126724c449789331c4a24aa91dc97312e225d4712896ca38b165c19291a10331404e04282e90dae0474268938510e531861d3906493ab021417486d7219e18f42c79371074e4dca486ca81154229a45498a590d52108465585a6864b037c19243d587aa16f42054873810a0ba436b902085d3021411e82e9238a058c260901318c20ba48e284c10c7a0214809816321de08f4867829b023a1a6443982f306d24e3c2d080730bde2754288809d03320224073857f1fee4c7a439c2e9238a130431e80852026058c33b823d219e047418281a127164e04039890d10e60a74443490d8c7a49e4390890ca38b021411e811d09a24e1c1d391c502be4e3c0ec90c4a38b0474268863d010a165c9c390e1073e08f42e782e905d7047424b84950ce219d434c858b0b1e120c06f81990afa18e48d042e9810a08f4174815f24760b041b442e9810a08f414d863d204243bc0b1923b05d20bac22e811d0d32135c0d083f3238948ee31e811d272e433c34c84d70b3e0c141d3931ea38b19cc8e280612711471686291c5247633bc056408598ca14b49ba8677203a0e9c08e92c918ca02140b08c6183b24e3c0394085823a4dd433b83030c7a4b240fc85990b9e40741d38675219e4e3c288939f03323184042539f9692318631c8c60a73b02145a48198a73717ac2fa8458a6eb31942969374a7333ca438985e9237d4e5e34c92c91d3a173a9bad375219e0e9c31e93959f321c849c9c937053a25e2630c63d263d2efe63c8c6103562efa9c8d31124f21c7c54e5375823a4dd417e538f90ee0a74431538d98ba31c40d58bbaa6eb047434c91178b3e135a632c11d2042134433b859f060531660a2937486a3051c88b8350976b2ed463281ab18b14e2e030809d03f21442061c0c317f94e2604e8ad6a70f047481084d1270b19dc9c1c59f0609498e931892908e624aa931c63d053a498c4b553818b9e4b5c039537f861e44629becbeb0356331a9bdc2350609026e12d809aa6f3))) (q (q (ReplayFast.packedGroup 6 0x3ca4977888a86230c4463c42b5877a264207bc63d01ee15dc2c0857f056a057487684af0e1a0f6429a83f508aa433464043d98dca14b436a90cd0da20f648b346d58a5a1b94876863d17fa1b4411d916707b203745b243d99d8211540ce82ef0cf20d761ec84a6851314b436a828905da459c253835d00423a92257c2b521da05742bf858101ee12bc4e890cd08aa2e16264853496cb02ac15749d1a1da1f22349cc970b9e08dc22e44af8afe160488582f7220d0b6e257863f13a10ad663f8b65219a15fc2c080f70c7a02ac05382db19160ad45fe91ab02ae472216dc19b0c7a1a4c04282db170a2ff2644c615208642ea63fc5330d661b946a180f716ca18f405582ad0b0215fc66b8b658b0206622e8c6830ba10b6e876902521262d9216cc2db19120b6463f4beb819a4dda5ebccb30c7e324a5b2c19b033202ac1d6469b8bd22d92061c69b018503de07b8d3b1a8e16040cd815d0a6917162e28cc717d6070c6ae45c59a9217145eb4d49837a06dc68c4d4781ee18f42c0857f0336067487690cd17fa3516299806a9a83307c6a381b719e534ee07b8581033643b40ce90cd02ba18f4296857f1903000c5fe4be7886a2d9e640872114b1000e06e800280d7037476a806500d52abe035806505652ab638785fa8527343461c81b71aad09b62458d6881f32d9c61240f781ee03e40ae8535052603e407b86e50c7a132426584c3023a3b8c35d826d20220ab2149cf7101f2057431e80f70a6a132c2618293155e2ab403780b8955b1b942e78f290c723a74556900506fa095476583ac955f16042bf80f921da2ff2556c6e51e521aec74e85b906fa0be416940f98c7a03e42c08d4881f303dc2bf80f90b023264645863d033243349c0815717f90ea65f38dae81f315fc2c08d410d2e248a07bc63d075203dc1d382ac81ef351437286b302ba14b408f80f901ee494a1d4c57f1a8a43b435986e50a5a15dc2c08aad07522abc67ad2b714ea29642aa8a8a955f33d46d74aad8dca1acc8768d4b0d32044417786791ac234ea555d2b714b12a8e5568aa3155638945574d61894e009c05d4d4ba1da057408f8023017634ea5fdc15d07ee3fe4015925305de047a344c63f172d0ea634483a922cd2f9e31f8d8697a72fec5f381a503462f4a6a2c5810c7a35146a4cb8503313516299857f0b021acc3728d411a8746ac8d280fd24a535060cc8cd7a19a2ff669d8bfd19ae4df269dc63f1999335e66b8cc89a6308dc7f64cd7834a068c31f8bd6999b34c4664ccc9034a068c5e54cc997e606dc6664bfd99ae2ff40db8d3a9907122c9a24c439dce44ec99c83388f1b320c9b1878d1ee917160dc8c42851f1714039428b851e0a2c6648df89a4306b40d88bce9253279c52c8929142e1a0c95a4cf98cee0ce266dccdb0386300267acd65034634a2678c9ad136a26a417189be99d7358c0d78cc499d30f1c96d82c103f245f2671c08301591006215840099c30b6c1794cd588ba3c048b58f5699930a446e64cc381e64b0a624c9b1135a253c4da91ef13710bde86687c885b7255c16f82db1b69099e20a8bb905ee06ac62441778b3a099c0fb817721a931c60218c709977018c29a4c9980da14d264bc5cf191701c429a4c83a6c6332213ad173191907a66498dbb1a96379c0f48dcc842b077410a426384ea098a491c157124531be11d8bb298470c74774428f851e0a2a4eace031846071467a49238dca04cc81286bf224920ae2f492888c2714444ea42799056184a133c26704f124861219110923f24dc492881b124d247683983d718dd11a648f8923124211a448e4c8194ce11cc52b49d58d2e4bc401749579b6e378c16e8c8a92ab0f1484b49539a92275461144ad82e212b24a8c95712aa254423489528a3b0e6c492427b84f6147263cc9f113de27b423489e8825737dc0958d4298df126426b4c1992da0a7449541bf9bd235040df8c1893af32ac53449d393a6320465182dd1b8109ce0cc8273033527464e88c78895f31bc2578d7c93a7320416d82d9190527466c882dd1add27364e689d713a611a44e84c819b7a326416f8e0a84db08cc1368fed0cf12e3e0128c8096ef00cc01b803116ed0eae1d58b8e98e3011c9bc4bb9882a106469046139772316c0a08c70800b00143094c959b0233340e18bf29923132c261831897cb37c46dc8be51bc9000621e8000875703341d54b8f875603440648b8e991f10c4646c02723fd25ae1c28678865325ac49442d383c60ca416943118622384468c830f1bb10c461888d01061633aa188c30d0622374a5b7c30d062237523e4cb6f0f9132168f8934d20213206014818098db17bc9714c6b827e052c680488b8d7e222a3cfc18d03121e7a150c10f192109660878c8f04b2325a14fc2a1053e2452633cc65015a4e0411b86972021319644886bb07bb18e42dc869707b9043e007810e976b010c5da4be797ce06ac6614bc383662f0a630c5cf046e49725e3c043178d2f762338e1a8d37033434d47c9a13242445ee81c31971030e061869a8f3f1f243cf4c5f834606b40d78d60821f2de4087482b828a20aa39ec1630ab9030e06880c280130294039400384764e02000c003000200dc39e8749087a47040048fdc80031d240004c27969200ba12ccc8104b232821a8c22705ba0d425f8d34f03012f9616c8f511381) (ReplayFast.packedGroup 6 0x3dc8db851501861aec35f870d0b9e3b8c8778c6104620c44087c68916cd030e00284c30996132431e806b0afe03dc07a86e50cf2062c77e811d01864e643878385191a12bc169840919223d348088ee3126648ec14e8b9716ce2f92061c4c3023a1b942658679099218f478581df1e5218e42cc8201070a2642035c0f7000a062407b8fc304b203dc00286b30dca18f42bb857f00d63cfc144406b800a03dc29681830dca1acc0f0857f118a15dc12c870f01ea057408f86990316043c3638107236e059c2af87030a2a099c17f9235056e19dc161806b191a165c20485bd18e20a84157827b26c231ac06181d50dea1db44118722855f38846e28e5f1b5e39642099314854315dc0b3855f04f611cc2e68577075e33d44998a5d13ae3e8450c427b954609a4341827b20ce12242ab918284f725fc5598ab713f60ad4552426995522ad455d8e25157d099e34c80f505e219e48e5888b0b323e1212cc0f703c2001429686e50d6615dc38780f502ba047c34c91e91321078600280f701ea0574296811f03161b94359810f236e145431e8f290e263aec2f98ebf03c215dc2bf8b8f191a222c1568fe107ee0bb418886891251078635987130be617a40ff8286821f062c9ad40c3987206ac686406b8cf20e148d04005800a433431e80f700d6001437280c31976322c64c91f5192e15dc2bf86390d7606347b8810f01560abc0f082fd04b2274c31f826585b2255a12cc9bf0e4227020f0c6150b3e167463684530b5a4d2c8e58e6d0cf1043e31e806b0186325c35d86391e5215dc64c80f7000a020c3728ce3021e099476584311eae323c01683c51d89043e06191f501ee001431e806b192e3ca42bb818d19763264671810f05fa185c1d78f710d7618e42bf8581236e059c37284490f0e468433d8cf5189234445eb8dc305be36fa087c6170d7618e404186e50b3e09a42ce81f704f616b49a5802f1dca09541e28c86818718f4035800501861a4c35d80ab010a15fc66a40c38c7a03dc035800501061b9406191f11dc6099479486390d763b2c34b854921aa32141c290fc818718f4035857f095203dc2c08005010646dc37280c304ce02b40c680851dfa22442bb8f290c721a5c632891d03c2308c8b585fb04f2165c16d81d50ece1d3c087825905422f9c5eb42db87520b6c86942678c7a01ac2bf858101ee001404191b70a2a06341b980a50aee14bc9c09339043a08dc11e844919de099c35d85b91fd2319a133cbb5018612a4372878725060e0c07486bf0e1a0c445b3863f08ee190445a8c9482ef2b5c182410994ea1c845394005800a01ac07b863d0d26160479481a106fe15fc34986bb0c721b9422a86150b36495c8d040059ee216040d080f7070215dc64684090c7a01ac2bf91b70abe1b9400283af0e1a1c3c1798cbb191632641fb8fb1118a4e048fa813b056605dc16a8699074e16b44458e4907b2075467a89290ece1a243a7810882ef23145bb81a1072632340b383ad02ee404433d83d919ea31241338943171a1a24710426798e2075467a87690ed6099c62a81ab1a510f6667a83a885e71c3c38685770b020684372808507060eb2002c63d00d63ca464b80f71f860e042c080850a5e12a479480f70aee3234204863d00d615fc8db8515118a31c439e85cf1dc62244785933907b209e410e831116ce18fc23b82f3000a32521c1c69713210e062c0863d00d603dc0bc81a102ea0dfc1c083831e52173c64b8f0b00ca08c40f2861287cf1c344b5406b81ee15dc1f3806b0dca020c0c081010206449a10ccc43078d01ae36b857f07ce43342c0863d0d6614cc368806b01ee46dc10c85770a5a1b940539339031a47ac77085e70e1e0e1c2288c888bcf3b842f386b312aa14b428a8f2922160c4491d91df0516167c31f8ce1136a27042ab89b8843318f42bb83e70a5a160407b857f031a35143688ee126b646dc35989550d8e157c37287030a2a16f42e585ad081e0864555870f070a0e1c8938485239617ec3c385fd0b3243340618279012618f491d879f03aa1d9c3b6874f10461c8c95b896917ae24fc931930f0f9e0ca249fcde7233a33da3cfc3a90f3e24fa555c083219a3b849ad86b312aa442c8b483110bd217cc2f883890cee2aac2cf83e1005e41e491d92b705152aae86682812476498c1458ce1127f4adc4e043e78dae160407b8577155606841c9852d0afe24fc8838c8d07ee3f0c31c840f0bd2197c38785330d8e46dc0b3855f0e0618f45b283ad055a0b5475d80e726720f9a5b2c52d127e03dc2bb8aab0b02068438786b3236e1b941d386d107b216b45f8888b224d2aae2c081a101ee0e04359893f0bd21c3c2f9852d0aee1b9436891270b5a13bc25383a320c600b4924493f8da224fa4a1caab142e294c52c82bb204d24fe2c081a101ee442c1bf86b30dca16b431e8b65055a24fa1f3c8c504f224cc49483e703aa1d9c3b6874f10461c8c95b810908e6298471a8a5c82132efc0848d2887cf0f9c4a18a611c6a29a24a1c47318ee36bc25c8da49253293c5558928927f03dc2bb857f030216047d2801b0a66039c92d493d928624f487a893e96cb1b9435980f70a5a442c1bf85ad0aee32342bf818108020fdc80885992341264630b91a09117151c8de46d5a2c6129a257c101095d0d4671083511b8912be0428bf087b3)) (q (ReplayFast.packedGroup 6 0xa7e30b8874852718ac2d3428981960fb213dc61d21f509a62fc8ffe84cb30745e581b917bd08569398543179606b45f94201835e06cc5ec41e1a6763efc1db8a28826717ac2fa845a825719a4289410f861a0c2c67640f98d2e44aa035c06b1cce2ec421b8e5c81872e7421d843d1c2901ae0358bab086a2eba035c43b087a396a00cc0e700d5001e380821b058a0bfa002d31723b5000e31e80051fee00647718019000618f40028ff7192d000e00c80051fee18f43498007000a000c31e91ad0b19000e003818f0005001e00c80051fee18f4349863d000a3fdc00c80c30006047426584c9003205740028ff70c7a161437e81910306076429c8f0b21de4ce48df827f0bd217bc38886730d7e0e3c0878007172e2e4c499400784fe24f415182691e862e4c00340c391220b6a00cc63d0032351406140f781ee397a061c63d000a006407c8faf0be217a410a845908fe030a07cc0e10185006600180051f5e00640c790cd21da17c47fb863d03120b64157854f090602ac1004019800643b40028faf0be217cc2f486b31fee057407c812b1f86062c14282af02661a6c23f88a5267208040be80190a9504ce001812b01ea05740028ff721da03e4296811f0d323ebc2f985e90d66062c1428fc30c7a0abc2418061026616840fc9001040104ce1fb8ff90d9609d2095c0f9000643b40028faf0be217a4359815d0dca153c296819d0256116423f82890da24ce48b382ef073e0ce4951412b81f200147d780030dca1acc296819d0bd21b445fd916705f6168207cc003030600147d7800321da17c42f986b302ba1b942a7852d03b20a24368933922ce3f344c2801999f24a8a001c00301f2006431e92468007006407c800302ae012c09991b3004647c4599827281f318f409580051fee03e4349412b803218f48d680050b1a000c81286bf000a389c38880191fee008c07c863d01b6064c0568f0b19dd03e600181570dca44a409940038c7a000c00c924701f1000e07c8003000a18f410a40f981f2001400c812b00060b647fb863d0d26120a095c003003200147fb90cd081e03e429981e10c7a037c241844d015610cc8668ff7053e4e3c855821d04ca04ac9b942658f1a24347298ba917a6051467584b916e5077e2ab8cf682573ebc2f8904f0d66077a07cc0050b1a000e00c863d000602ac15680f9000a0a4a07cc003000a3fdc31e86930032064c0018e83030a00148b080ab0b0a3fdc28a8faf219a477c13d859f01f2274c2348951053a275207cc63f04ca04ac07c86f51381000e002800305273fdc31e90ee800718f400c80db05260584061800285270bf400c8585030a064c0028ff70a2a18f48668c971e160ba42548efd0a720a844e98c690526273439086f506a10bf600c80db02c206140028ff70d66413c7d78f710a5a4cdc84f85f10a9e0c441e38f5326720ce433b82cd05960bf2188c01901b6058400281851f5e17c42a785f3213e4cdc2968f7103263fdc1c7911d0cee0b447a982fd87c2061467a923b05fa00bc04f931f01f10bf645588b9115e479c45942f383ee168216cc0df0b19006616c863d003200147fb869285b7120c2c642d98c7a006416c80051fee224424142d9800a163400c863d000a3fdc64b801905b200147fb82da85e31c8446342d9800a3fdc16c80190b0a18f477e8085033e46cc3268f0b21de09fc15089d313aa2e4c48d42a1854218fc13289b285b30b640028ff700320b6e31e8ee285b33dc400280191fee18f478586971246061c00c8585000a427c31e82d9272a03e44a987bd08762d9a10cc2190e290b661d18617050617cc388871705a71afc1e342af800a1632151c9ff0e422802150c47316cd086638b86732101006636b80050032086413dcfb91dc20f1c82742198d6600147d780190d3209ec10c869b0542167c96d42a1800a413c00c839f078d09ee372826782ae203210cc019000a0e7c827821906ae0f1a10cc52d003200141cf86991f5e17a482786b31fee26146748ff922c9006600c863d000a3ebc10c82ad0be23fd407280c284b32b942128b16843300147d782190032007c0d04219800a3ebc00c869b000a3ebc00c801f0be617a4827865f03320dfc43883ac817f2fac05f401f8b0a441a00cc0050032007c7d785f30bd218f410a80e105660ab40c39100842b4b3c2c64201926648ec14e81e190c619d200fc6b3003200147d786e50da216b400f904f23661b5c13c852d0be217cc2f48ff7081e1b1c32f81a106fe0eb412b82830b3e08dc10a8b77178e07dc7e192a3061245f433b854b0302006c75280bd1b2e080411481e11e1a0d3a100ccf51c0e19d20f0ccf51b5636a460082a31af5007e2968019000a3ebc0b085f30bd2061c0ec82851ea6007a0efc17b02fa152c2518218803f172c924801f05d50066368801881ef119c62a4019833218f4002904f0a5a0764061819f1f5e17c42a78923213e16147b881610be617a47fb83af1ea603dc00c937312a500661d18283046e0bac45090790bfe4adc91d8019111d03de344863f105203e46a084b91545030e2998aae80d74614039400581ee00140c4806b000a0574061853509924d02061c06b01ee001407a815d0a5a047c35985770afe115420084ef0d960602035c0f7000a0624035800502ba14d42bb80050996132431e806b0afe) (ReplayFast.packedGroup 6 0xa525e4c17517912b1e35290888bcb05c434182bb072e1bdc01e88410bca41a2561d1e714d5295e5648ac7158526be50b89af14ad30ae50c8473144530a615c903e984f18c484e82411ced2b9634f909c92a70914838866320ad0cce4a98ae50665142624a8508984704944fb42938d5a0a4a601c3c326591e261148789069d059619c8165267105fe2c8824502fd195e0b8865697fb3e9c8994bfb877a27e25f9c2451f552fc61a18f2097df0ffc18649898d56412484e89889247248c74a4507884a20521eac6b71efe141c1ea850e96372c6c2b28b0e97d71c745464ac78e422b1a5e7c665179d2fa615e82b497cf06c467e4be589164b9a5f1cc2b181e0c3c5e843e78dca0f9a5f0c9ed13de38944f84bdf8fe23f6a4ffca9d13ee206c513446d848a11b232cc6ad0cb123164ff892e88971b4c22588c518be33025ecc1b511892f5e337907a97ab29d44e9c71d14e1222e52d887194b21c7452a447b883211ea421c88b1085176e32789d2889706a443843ef89320fba1c0c6710701021e043844a8bb3176c2ec48f98ac223e25e7c6ad23692bde30a8f388017089c00547dd844e4a4a23dc437019647843ee847a942b49e450a4af39142223c1cb88ce959b2bcc5668af71c4a2bc25e3c23705fd2f0e7de86d884df09bc8a54bbf8c6e1c8a322c645254d2ab628884d2923b1ba41c38aac8a9f153c48e8bf5036e333a48ec1a503462f3219bc91d066d1ef66148d8a8f3f32fc0d58be28e47182c32845c58f7a1e7c3918d9284cb099431f85c48b7f1b1419c450d8d6e142c286804f0b7d1f863f0927c85b30b6498e4bb596ee26c228fc6c90a3d2ec622691e4975f2a744e0834313ed21ce988927910e51c7e390871f0dad2dbe5b78212975717bc7b14b6f8b86086a45ac49509ad112e22583d6821f2dbc0878d0485b31a7c35589f484fb0b6445a426b84d609f42fd4ba9a7262a5a5cec6690cda14325cbce65196612dc72c4b9392b6461c4bc40f781ee117c2318c50916b316445a814318b51ef60a687bc971b2864533881b13d12766512834313b12dde52b834313cd14ce2998a6696e7125c26943339c8a138c68941e38d7e0ccc19b81e325ed2da603792f296cf0194031836b26ad1cde12186e10e6d2d969868f68964b29ac1ff8a9496234c3c5434ae589be13946874abf936a29cc1a189ea956b29842398a52853b0a744b74ab39566159c2b18ad295672b6c2b68b02955f4b345304aab8b2218b482b4aa5937227bc1a18a8893571aa44d54aa3950e1c845444a1595821c7c562465987fe19621dfc97b077e27da507c6071d9d282e23e860f08b126ae35589aa93ab188c4ea4a0193de29bc1718a8893ff0a744b849178486091448b49fba2fe09c24eac6a90ac63f024e9d08f00d10c0e1608302939b269c4cf871f134526be52782e313cd0c5e15e90291e6e0c5a4d5c69f1415264638e8a7c930b1c6c544497fa4522a124b5c6e105761a1c85a49698e3628923b6c71b14ad0ee61dc876c92cf29ac4abc71b14cd255638d897892a738ec71c84e11a1521ce4398a9892a31c74543494395ce1c7c57540a38c3a028a1edc3db20e524fe27084df1a4924f691792209267122c2b092ad1ebd12362c9848d1065246648c85449253109476991329247214c428926f1ec12476117833c85270ffc149437b85760dea48cc6e11ff5243637384970d8523be24390f8906f1ac415e883288030ee420088368edb09c473e92fa8da71db43698da2918b21c469b81c7197122d616c8c5918f50d8608c811d06c1222e7cb85508207040c44548b3846a0cca452ca81143a0e5c4db48918b9201ca0dec1b1037a34f23b6c6d30ed921d635c875e90c70b0475646d390c6317c66581b519811b3636986cd0cf121c60dd81c119a5218e0d381a31a3d212e0d281a3179d21160f781e4907f311c68f81ab1b4520a607a802e8fcb1f9465345438a86336c6d048238d161b62179c61705e51f9665284b1096a32823dec1430f791f3e014811e8f7b053c667479f829604fc681476d9a7e06e466e47698ce2133a03ec07d206e27ca03ec3c113e501ee03e807b0fc91d7e34c91388e7b283c1718b108e47050466c46fd83e20bfa36bca1516491b463468ff087df1a341f7469381be4832344c425108a4b2a33acc03038633722fac5f5152d190616289188c272a5c4f98343137903c698e8a1f13de03c454445f5a5da29c22d5c2c90b560cda2f3c637236117360b18f128b57058c1b1918f1bf639422d3cd2f2486359a19dc0df067516865c78c8d01f6309a2a7ccbd17c206ac69945438a8606b40d58c448a8734740d88bd88a6727a41a189b28a2710dc14444af89123cca251c2a7055201ca23bc3af109511a62f685f10ca111461dd8a2687db0fb41dc8976889302cc41f44019cfa426a1f6c3c312cd08066d982011a5e06ac62b43d9818e03045b5426596d209921e9cf5b26364db21d4c3d30826100a1c1c38317d206ac6624383834a068c5ea435186a22ea45f781af17850e0633b88ee85131054144410b8dbe042a003d023000d032611682b28137032404d435182ce394a1a5c2c91d710c464d589ae861b15a495e430b844e0d2a17ec6ad0b550bee10f90d685d315a43af4127827a049a16dc6bf12a90b660a28c62855f087c73f42a3884e4a1a150c6331ba1))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13c026804911ca02cc6088c1307fe117c4788579182d1d4e43b88e70ea64b5c0268049117a22bc10380b3052e18fc60948e79126221635f83c518b11d4e44283af0ea6240c47392371c922d9a481c3af0d663164473c3bd112522161d788e7110a413c481857910f9240e1d78753110621ec96b888100c201240258e2510fe05f4884826491cf4b5c03286c70b9d1d4e43b83b711411be696b88bc80c722bc03186f88df70ffc0598c408df33dc4467406380c6171c1b492d70ea61bec37c48c78ab224ca37dc5771df5018e45780630df649ec2a686bf02fa47f444946fba5ae438c37cc8b9117a389445b465791ce240a306c5590cad0dae302923e80c7171c031836991ae1c6c4634063915e018c026804b00ca171c1b488cf0c1a1bec1b58f150df219a4337833907910da696b8f71120a438c47a83ff12161a84031806510be20643f88c8f0a2a324447e857724f615342c686730d7e05f40c1818706d23ab420a4c918ac2122c2734c8fa5ae161c2bb907898b30b2469c4be381660ef45f146cda5ae15e447643678d9a0d9a62ac58b03062c1a07bc0f726151db63b68a5a9377316453b49438ae649e44a1484f8ae64b7a40ac0df01591f66244882e8e3326dc4f6834314fd1706343924c882b15dc10886e722e63fdc1e884110a9a29a454089d70b82000c54c922524f63bec33486710d7e27345d784148b8317042c5454d8aee15322e0d323030e0cca20ac56f1c3d08463ec83d10a82170452c884f15322bcc3ec874d0aee45cc452800314d215bc1088a9d0d661052108c42108e62054549871908120842427c9bb0fb117062a08af321860e4c8e1884f0b812f0e31892fc93a315bc14947d98a8217061e587d88a83274462a85c1072e15044dd8a228a832bcc2e0839713a2315431e854115d1213e427824b0e9911ae312842108e611aa427c0ab201e11fc427905d206927462e0839713a21c7451149d194321c0c579896307962f0c4e847d98b82289c7a390c30726322c15d88cf12f629a42b989d10aea229413886a910aa4c1c0b387d9219a323a3ecc8cf12f627442ba85730fb2253c2c1900e93a3400401289d097870e4c5e190cd1f86323e84f819c978707842e08bc3191731545504bc3a186470c2ba855f1786229413886a90fb221525e1c397208e258a3ecca2714b225ec21080b30fb1274605d8c4a929f27440cd47d9988a1f645988439122517062e082bf1372253c4e189bb8aee49ec4d6c2d31df5253e2e085c7138d17062e089bc911f0c6436c421184220f1a2e0c2bf1372270444787210e3a26fc4e1854198ca1acc2bb8415a0162f0a15fc9ad138226cc0b886f50a82201c40587850fae1d8c79185c1137a105415f894e8b8326cc4d6817113821bd42a0873310ae15a44dd9051138e0eec91185c09377430c30889c113661bcc37a89ad0dca18dc4a788ef01662cd491f45c18b8226ea20ac565084a05c48af8807129e09141db8294857f15a40b88245076e0ba4319902b016640bc18690711042033420a829903a20afc110813f11123eda5bdc17109160af41d98b7b0dde36c2644cb4b20ad2e762978f728627142c5ce849506263f8a638c0cd25fd07060e081bb1a1130b66a681bb19f50bde17b81988bb31a1c24486ab0572176227ecc7109fa40925eec4f11c4d17862f0915e979303ec80a48fb8b1e163475a91f48cd703cc09a8e9f0cd51da6334876891e710740a7873a904b0bd48b5478782ba43b473d80f31d8e3af4278875e85df0bbc33c466b89e20bb226ad0e709a90e9673d80f321da0c9c18d866b0749118e2318c331c46118470f446388c630b422f8c2e88c7118c5ee44e189c23872134c269049a0e8c0fb882487e30b440ba8fce84d30e8c1348787049a209477f823301560b840eb869b033a0fc45e448e791ce23cc71288fa990f156c8224c858902460263fc78d06fe344251ac5290b1528ce2ad8a6e8d5f1abc63f4a2b944228cc51a8e25145509be06e826e97b70904085428997b62e0c69382891a55320625a851a98ff18b4103921698f315e42c544918af2124263bc125158d2dee3588b7a84db15941364c71a24a3b32636c1710916200e817842510061e02635c1710ad2109474c49238d06248a634c125016623e2633cd71181a06ac6724c658a52000a631cf7b1019283e36d8a0e924710942ab84ae92430ef49b447379f9e3c3c73c45d98bb2248a29dc62b0b22109437086070486248439b9141108214ec7b24c5f827203f462f48efa00a3e6c05d44938ad2109431980b320fe09141db81711ce60ba43d687af1d5e03343c287d70ec2124c14c830d205607441108415027e3eda416c6b70d1a125433c47838b221ab4477885e850b081c9188783105900262518611049a0e8c8918285046e00224e6c31906c526964bd897d0e3a25da4d0c9a1139921660b88858934349e44d0872113493126624896e89c3138c2708e1e97b32c3c58dd2e514512c3e38d8969073224da559cab316352abe4c88b0e8da71ae434c880d1d75112e3698bd9089516ce55785b297c32f844f44aaf955e15ac2d94c618d3245b262fce7b22a63ab262dc6111d4d316638d8a7298ab414451449418c0e18144a04c4992c6256c171897897fb2ff48154c43a56227a261ccf1708163cc4935429581661e143eb902b0c7e) (ReplayFast.packedGroup 6 0x4fc59b8b5b169a2cec029830906360c8c1939335168a436c473405380a22d0409f8b3b028a2cdc079814b169a05345ad805b02762c9c2c98591198619ac8b884db095213245ab85b716a901460a7805117922cec09e8183166d01460a78051169a051c0a08b371cf62cea028cb3f00a22cdc09e8b3b02922d6c0a78b2700a61a6427e4053829e2cfc0288b3702923d245ad4051829e015402980510b2a164c0c78b5d165201e473d8b3b028603bc5ad87270e8a025c21d88e98b0a2d62473c59511d1053e02a80590b2a164418488e716b605240a1814f166e2cec5a6818301e60c6c1918327167e2d1410587790e8e23c2474c2d505ea23a2478cb27031e2d745948079012e47042198b55098a3fe417648e78612014c02880590b2a164c2c888e7167604f459b88f5168a082c3bc818311e123d64738b3b02822d3409e8b37063a2d4c0c181b9167d23c659f80ef0e5201e4476c18f165123ae0c18b3e91d307b45a148e78612014c02880590b2a164c2c888e7165e23a407480fb01e62cfc59b807f028e1ca45a687790646082c5a248e98612016c02c813b164e16542c9859122b2447c75e84db09e22d5c3af84030f961dec10588e891cf016c02c813b164e164c2c880d50692456488f8ebd09b613c45ab875f08061f2c3bd88e711d32d14191832d169a4cd40a38b3691cf16542c8820b061202dc0118ecc91cb38bc68481c51869238e98c8bbd1e9d196e0b38004856b0ad4092856f07fe2f3a329c3b7084a15a40b8923f0cc2194c32d8663242123862ba8c5522990046008919a8bcb155c2f248df8aca4ba246ec3a32245083e10781e491b74a9446cd0251cf63f2214ec29d125917662b585d891af2da48bc848302be163a467d2830b5a066a461c6051bad1b3e87690250d9e407a45ec75324ae22ee0538062908b083c42248b98776289245bc31d246922ce901819c85af0b5c7b0422b845622ca143ceab243e0a1a457c2c10d3243b440683271d5922ae1a981fb2469229e362875e914727ac50d881b14e522860b882bb072e45dc8af489d91322eaa44dc3f3005d09a62a6900b0b16060c5b9401b803609a2004c01b0011226600d8f18912f006c556428f80360a3a2edc01b0bb5224600d88909087006c42145a180361682251c01b0945001600d80048033006c00c4177803605da175c01b05d5225600d8fbc9127006c99540a38036028a190c01b06410b8600d82e0910f006c792488580362cca441c01b1175220600d8eb08027006c009474d80361d3243fc01b1d1121f600d8af690f7006c8ab461b8036186a43cc01b1de1081600d820490ef006c8a3486d803639aa435c01b180d21a600d913490cf006c89848658036443a347c01b0d1d20a600d91028ea7006c85546f980362dd2366c01b2001197e00d8f34849f006c127465780362b5a288c01b1fdd01a600d806888af006c7ca443180363dda1d8c01b1cdd0e0e00d90c486d7006c7a0436980363cba178c01b1dc90ace00d8ee684f7006c752423380363a820d7c01b1c0101ce00d8dfc80cb006c288402f803600ba031c01b00e5013e1cf806121c6013a030c63721e5013e2e382c30c6e420c307804f226e0e3c8f985f91ce20bfc11982ab0b3e115a027c04f00361b9431b860f070e17ec2138b490586420c13d801b23e639c475682ff01ea07e4017404f858618dc8418f6f1eba400c794838d10ba45a4338808f003647cc738840f1d5a0a8c414404d835e2fe2025c6370bf501262aa8200804320540cc401b9ee2006a00ecbaf157e155c552401b80361c0c1d8801d0b8e230a00ec369119d006e46b801b003a018403282b3110a4b5c027804d009222f4461889310ee081c32f8eff115e4e3c0598c0a803b3dc400d92d7119e22f446188a110ee22bc00e85910bfe02cc91f8883117222dc2bb88e4803b233c17888c28037018c00d857724f605f44d6401b80c6438c31b804f08fa3dc400e801b004210c40c08c5b1072012a031d0e30c6e013c23e8f710036008403188390a9a10c462d804a80c7018c4d68f0480c7171c871804f08fa3dc496b85830aee018c1c9865720f20e0c36688eb14a2237c43e88a30b220daa1c1c67d117222ac8c588ae80c7013c23e801b0042067440a865720f219f40318e852401018e45c88b7115622bc579918a80974b5c37c804b120a23a447a838305f9012e96b804b11ba294443288d900c621e43038bda809718142ac886700961d4c43d88df1556201c96347538b22156430286df0c5624a43a992af112d012e36f80490096238c476889b1102049431980b3165624a2433c86710d221b4120888090cf21ec120886690d315643a98241126621a23a9c559126621f237cc8fd11ee21ac47088db1282226443f86db04824aba32fc0610905018e52881251129013e031804f11863dc41d843838706221a22fd36510a9013e031804e87072414103889c809f013c03292d70b9d013e457888308be4b5c4738577009e23c447688a311d616443a9923f0bfa17fc32f88f4809f006c22f801d11ce15dc0c0888300c2013c024804b00ca1be43a983ff01660e0c62782b311723084174863f114d239e37c8883116e1d4c05988e5809e01248ae4883809e012c2bc8dee8ea721f444180031c4a21fc2bb858688bf239c96b87531202220c10392d71202)) (q (ReplayFast.packedGroup 6 0x409c405380a62ca40408f1a80a70004661803f0272024c0694011807e2d040008051164e16542c98157047631bc1c18b2f01ba0104594803100ee014c09a8cc301d244a459b8011095214d2029c4f700fd00fe0708153012d00d673d8b36800300045a280c102aa0c7c5a9803516aa00fc10e8221168e0e0c07080d7027a2d0201fc05b166e00cc0608001168a01140298b5b061201442ca859104161ddc3bd80f3046a05145a3803f16b2107488a873b1652031409d403f81ca00fa0a2c0c101e608d418485950b2200045a2820b0eee016c59b8033063e2d4c022805316b601442668b590eba00fc5a080d9027b06c459740f3861216542c88001168a082c3bc8771006a2d54060815500a62d6c5a182af04ae03cc20e8b5900d208f45a3832504b62ca2079c3090b2a16440008b450416030402d877b166e00cc01a8b5502aa0114028873b017a224a02dc03516aa0304193831b00022d141848b270b2a164407984c51d8e43ac16a8b43043e437201ac0c1063e2d4c0aa8001168a014c5ad83090b2a164c2c8841b00b62cdc0798035043e08845a18b4721d612a41f587bf0ef608341488c6f165d016e0298b5b0836030418f8b5300022d1418480510b2a164425b80570f7e1ecc3bd8755041608341108291168e2cbc06b8fb100b503060008b4500a62d6c18485950b222d34111820b0ef21ee40608b37027a2d540a1c41b00ad04f65a68001168a088c18485950b22082c3bc877101822cdc07fc1410197165416e81ec81832d3418485950b2200045a2822304161ddc3b287790e8e054401a8b5501822d040c1818f167e2ca401880cb047608dc5a393211685032e18485950b2200045a2822304161dec022805316b6018c3ae80bd11e62d62060c0511e9e07545a380bd012f08ec1c14035861216542c88001168a082c3bc87b900a62d6c2c9800b88360fac2588b5c80032c9c1968331006a002c0a880010b3a19e424a880c8003014c5ad8323169a00d42548593065a0cc4593800b098a2d5420d83eb0f6600dc0a8832f16a601445a1822700022d0499c80bd00be011c0da814316ae14145af400180a2063c5ae8b29000202f499c400b806a0c8c5a68331065a014c1848b3700161e7404b8b550b3e0c2c5a1409780a600d41f184d080172cdc2548b4d164e1d3c3b8800b1686077434b867900ca125459b8b5b16ba37b459f93230106068202bc593096e0faa01ac323169a0cc41968309164e165402b814f06620cb4593866d019605140608b4700ae08c41918b4d00a62d6c1848051008e105c07f8b5901a2025c5aa859f246a2d0c7638035166e0b748ba40ff80a62d6c20b804700a21d745a080cd012e2d547fc859f086611345a18eb31651032e0608b4700ae08c41918b4d00a62d6c18480510b26164426d850116ae011c20b84030f961e9c3d18ea305aa3b1c59b80330e5a13345a0875d16b10306060812d00d22d640a4850116ae03fc06280cb02790526060805706462d34198832d06122c9c2ca88a7029219e2060c05706462d34198832d06122c9c2ca80c1029f19e43af81498b3a3b1c5a18b3705ba07b43b8879d06150306198832d164e19b406080ff028b10345ab40c186622c9c0608b59019e4d9c5a040c184621d745a080c7018204f6594813ba19a2cba07fc05316b6105c023805706462d340288595012e2d542cf923516863b1c01a8b370e720b745cc409780a62d6c20b8047061201442c98591006e467c02f87a10f9a1ecc20183eb0a2e12dc1a68b3705aa3b1a02bc23106462d34198832d164e015c09d8227045203fc5a18b4703ba167c1838b55028a16d409e8b5718e6054404b414580a62d6c028859309b604b40348b590eae2d7209ec26110d6472a04bc59300d231bc0318b59165e03742308b29086e11e2029c157012e014c09e8b4506462d3409d822709e22d0c0ee85350b7a2b8209ec053012e2c9c111821f027a2d345a186c509e20c6c454413d844647d45a6407f83662d7a029c13d00fe014c8d9819a827b01fc18485950b2204f45a2820b0efa1f34029859309b613dc27d8b5f16ae13cc2028b5908ce2cbc8668df3032d01fe18485950b2204f45a2820b0efa1f342c9807f09b613dc27d8b5f16ae13cc474407f861216542c8813d168a082c3bc804500a62cdc019859326462cfc076872900ea01fc8908b2e827b025c0ab830900a20c8c1978b4d16a604f45a08149028a14d45a385810b0a1b1c5af8b59069e1c1431f87a5101e1c920a4c13d16820cc41968053166e2c9c2c9859109b613c427d867916ae166c5aa841308061f143dc805580aa051e25c8b5c828b08b4119413d82ae0cbc5a9813d0287069c8458b3e827b13dc09e409780a62cdc1848b270952025c26384c121d22d3409d911905ba05062cf8b42827b06d45af40978d2e025c02984d682772c9c1118227168a2d0c19683311151025e07f8bdc80b7439459f4059844222145a340558b262edc474405380aa014c5a68157164e08741148223044e2d1c5a28b43110e0cb419880590b3e4dac5ac8b5500c62ecc27880dd165e16d4594851316ad01560798309164e16542c880551d8e12a42648b5500b22d1410587790f7222b488f8b5680b30cb4198933480ab2c9c08e878680a72c9c1d24051964e16542c8805900a22d040a2814d0296) (ReplayFast.packedGroup 6 0x194c2fe824502e2122c46f928d1005033e2af8579019a296421180cf01a22b9c4c58a310c02189c46f880710163c8c4a940d192f615e452c855f019a2a643008653144d033e5868ad5132e28ec3008652819b296421186bf212620e484183c50592059c26c863904060334403915f150103363eb8a69019e2c340668996819f205c3eb8edb16422674066c0b308d5032e20485b88193179c2be40c1970206ac0d18b711be62e1a05ec9ef024a29e205bd21f050e0374140409b8d320c6443140998c0a108c30640818dc220da03fc615117901e64628a7c80ef1fa420a407582421382034c3090c25017e5ea8a7680bb2614545405b8dd6150202cc24b1089015e166802901f60cda02ac6c70e3d014e36f892880a3183c229400f821e003a023c88500d2161a022cba716d607145bf4043a0be2bfa01fc03f1a2635640dc8e2e807f07046a981c7197d00de1fa8f010c2a45943a94035826204dc25080fd11fd00ce29183128063191c064401182ba2e12007cddd021e34741878e12801714bc03140018016000459d80551682160c5af81c50376011a005cb5d006200447d98b470066003c5a08b2916b210ec0058b5500a2412c3b3874701360502019c011006202248654031801e2d040008059167500460078b41000200dc59d400f801e2d6c0088b3f0b02000459d81bb16bd0046008800116762d7c0e2864d165d0046007858116b5003e0008b3b006a2d0400780eb01de23ac59b400f806a2d040188b59083a000459d80430b2a164c0078011166e00cc59f803f165e014c3fa872700ee011201fcb59006a2d0400780330c9a2cfa019c011166e10740404011806210740058b5500022cec0288183167e06dc59780110fea147c01f4031806600c44768b36808b0614594403f8dc62d3201acb59083a00d459b803300a201143ff800f007d00d65ac841d00022cec0d181ab167e2cbc7d98b5d168e0624594803108761f84022400f80162d540008b3b09b6138c7f48b56801700d45ad8593001e002a01ac03516b2017c01a805516b100d62c9800f006a2cdc0a38bb6806f068c59f403582ba00dc01a805716b201a45a3805b169a017402fc585168101760008b3b00860144638405b80ae2d642c9800f006a0fa40ae888301be2d7421e8b2880af164c007803507d210d45ae403582ba165402e841908262d645ab8069168e01545a0803501c61de40868771168607ac12d88ec80ab000459d81a30356011e59f8df3165d003e01b800116761efc3db877b001e2d04023805d083610645ad8b5900ae2cdc02a80d900b306ac597405780022cec02185950b2603ac39381ab00ea43c4597405580022cec2ca859102ba220499c8b4d235e2d12023c00f16821ecc01b804580022cec0218051034606ac0d68b3f165e2d4c7d98b47019a017c1148221044a2d345a28b4303ba0c747f0400f8f6e00dc007804516b612dc0088b36808b1efc3bd80350f761d243d987b7006e000459d804300a216542c9858516b2011405e80e101aa036c02f8b47165e2ca402c8229044a026403b8b45169a2d0c12b8727104a03ac59b40458b0a2d640b087bf0ef600d43db87a7006e000459d804516ae04a42c08b5e808b1ecc0008b3b008601445cd821d00be03140688b2f18de2d1a01ac0011676164420d841908262d6c5ac8b5702c2038c99c8899021a2d145a682fb1685003e3d9875500022cec01a800f166d00d63db80370023000459d80430b2a164c0c7818316522cfc03c80ef0e4d00060008035000201145e48b3f01da00445aa80510b22428426d80470f8a0ea45ab84fb16b612dc8828142808f01140088b550f72050c02a8b5a808b2d04000804516b6468c4608b3f03522d7a022c0011cf62cdc0088b5500a2106c25b80570f721ecc3fb87550a3646e426d807e8023000473d8011168e011c0a990a1202a03f40228773166e2c9c02d8b4d045203fa022c001008e405407e90a102a6011459f8e7b166e2c9c3a8805b169a167c87b8b4280b712841b3859f058d011e0088b4700a22d04023876b1e9d011e02d8b590002164c3e38047204a230426d84fb16be13cc5ab40478f8e000473d8b37168200cc02d8b5900222d1c02885930b222d6c20e80b716ae011c20191f7169902de02d8b5916b6107402280011cf602dc26d8fe8816f2d6c59b8b3f0103469c5ae4045800239ec59b803300222d1c02d8b5901a201445e48fd323463bdc5a08b4d16b6136c114841d00a61ff43fd8775120e1cfc0658b57008a2d0c5a281dd1ea9016e0008b2700b62d6c0408b4117923b3427e8e7b0056131c947819e8103016c5ad8001164e074c8d18ecd09fa39ec01584c7251e065a02dc011168e000402880b7168202040608e7b166e033c0aa8b4d01a6011c5ab8bb10952016c0a04047819a011c20b92fe81a702dc0008e7b0341033e0008e7b00c63cb406f8196818300cc0188b371652054406f8062810301c40378011168e00040408130816f00445a3800102a61d740719015010339ec04088931699020659b80230b2208dc99c8b43168a0b743b7828d016e2cba03fcef7167d016e11380cb21b235fa029c051007f32045ae40118bb600fc008805309b62d045ac8b5b083a033c0008e7b16b62d040288b3716ba1fe46404053807e2d040298b2f00b603ec0d28b3e80b7))) (q (q (ReplayFast.packedGroup 6 0x42631e8a8110e6000c54e817714d22a4c4eb82690ade217c0848bdf103105de549863d10e6000c72a8228811729a454e897b13ee0ef431e8a810aca122c859808b0a6e21cc0598425045a23e497386bb0c720fe40b385b921be4c0c014911d074604e47cc80ed855a2f2a03bc033267e4c4c03b4015a0ba005206bc63d15462a2a02ac06510f204640898697005e0fcc8b28062808b31f425884b918f500ce02a80430aea3fac373922d1e0e1b342bd914d22e617b42fc85f11f1a0b1c79d803305de0fdc2958585058e0f2410085f50cbe0f4c06b80ed008a10f44d740ed8d26063425181ef0501015602a8f3b0b8e0b7202ac0550aea0b1c761405580aa0f4491683c880ab0154076922d1eb503b62ba9155263901567b685751e0e45348b9809103060154175914d0aea060c3268f070bda48b436681870c82239437f821080ab406c1b18235030e05da021c57505da00cc78385f1229a48b40b38f3b0c7a3fac93382ef05e24cf42c28f7101da010c02a82010ab61b5c5098a4712861aac15e930713410bc678385f124ce17b479d85750b1a061c37f887285df15d48b9849d258a102c28542ed8c7a0b762ba8feb229a2f248d185891e590b1e5e491a30b150b163629226855f02ac9a142918a46000a143c2bd0766122c74888df09164a6a130ca250a2e286a12dc0851371092e5448a250ca6299a11cd207129d08ce4c3899b046310941ff8561227a457a114ca9d14d208a4545422d950225ec5348cab11f22a2a114ca810ac2141a113c39f0306089a03ac0751c3a341c26f8cfe841b2e240d58be6837f0ab41b181bf1f320ca410685590ab62c4429c829d14e1089e1618300836f0ab40df8b1100f215946a88c33036e341a112cc311c520714682421f86c608046cb8aa5175e08762ac8bb4810f021c135420da3c6353a105d0ed033107c67ce89f283db1a6417741dd87862fea0eac0f505d906e60598a2c835b0b1437e41a98006162a0cbc2ff047a318206ac00d01aa163a06ec06f02a64b2206ac0d5023a03720a9c06311022f1a06ac00d01aa2eac75f80dd0dd2148c0a9910d0136125c7ac41538b8e0b0c75692c90eb103762e382c3001a1a6437480dd11f63ab206ec15d0a6a3ad42c640d58b8e03740bc82c301aa1ba434c800d0b1a3ad40a980dd01ea06b4016819709860ec4253419782a6035416186e90d3200342c68eb501ba065c0d48ebf07ce14442be41ad8586065c0d48ebf0dd21a6475a80f5005e06b421682f107ce15f20d6c2c3032e06a4374864483530b0c37486991d6a4aec08e8c9881bb0b0c0cb838f257603740ce415f84821aba0a9c2c3060a09bc0d040d58b1e003606a800d03721ba42c581d701a6003402781b901aa162c28885b307420b0c23e82eb03761a541c78cf5200a169a06ac04f001a20a42be408b98462a02027c15f009e1afc35d86710586003406a81b9011606a407a858b0e1a103c75f91690bf2094c01783e10b3e054a0d4c04f05860c1404586bb0ce200340d4870d081e3afc8b485f904a6167c1f08175005d06a60af81b90b15022e006804f0d7e317c0af82c307160e3c386808b06a1057e02786bf01aa0b0c1808183071e057c44e8bc705d5013e3748699058619e40d484990372013c0d6843108ae41cc0258597225906a63748699058619e40d481ad87623c120d4c649035103060608b908353003434c804f0dd20b0c33c86371e0a3d747c78583123a012c62d82530351003687181d5058606b41c7800d0dd2229c0f5865f03e207720f5c6e9114e0b0c1c78ebf116e07940eec17906d507560d683cd1d7d06b634c8867079a003432f9039058606b40ddc18303763a6a0d6d039001a1a644338f2d037206b20ddc2351d5906b604582c30d320da42fc83a108fa3c1c2a1920519e9057e16180e5032e4aea006c2c30d3200341b4825304a20dac43385f900e203540dc81ad207206ec0af90ad0b3e05d401783e10a06162a0d6c00d0d32219c1e6400d9d7e00341e688b702a316ec90f400d801a06b475f400d85860e3c75f800d02a23b820d6c06d058606b41e640d581aa07061af81bb822e3b820dcc2c303723ab41828163046a197a0dcc15d0cbe0b0c0d8c23d178d06b60aa85be835320540ce4197847248ca0aac35306aa018a0a9c5c918c1053e25191b0829302cc4bc4147828e02cc4be871b12f5051e535871b14d105064d380b315d904d6535895714d104c62b4856b14d5017602e8a8c821b04c453240db849a04f41c791370592036c0af917881b7043467788dd027a09341c783730ce605040868cef027a09341c782d1229e3bfc1b982c9202a063c43680db0ce61c445eb81610a5a14a499c814719ea16cc6e48d67196e04d43ee414799ea16cc7144145954a118c53041438aae4afa0a0c71110e504f60c2914e827714cc2b48aa4826b34bc6f0830f1c5104c6534871d14d504a65458beb150d043e2ad855914dd043611b82ea81ff4ccc8e940fd94fa29945438e25151d03ee17a8fde81e730b470740ef82b64852025c6e5009503b650a8a5681d71db452c40e99aca06e472640e39c5612d464f40d98dba1aac5a78e9481af345461f81ab1b3d0356240801281a722bc62f40d18d923c22067c23b05d64b4a066c97b14d21afc0678f5d075e157c2bc80cd14b2108c51386371502) (ReplayFast.packedGroup 6 0x140e7b889d684b33dc412c45019ee233d227dcf71138d13ce7b8887282e73dc40b944f19ee242da276cf711f3113a67b88a4089c33dc47c144df9ee22442266cf71121d13267b88938898f3dc452c44c19ee227da25bcf7113c5129e7b88a1089433dc4506449d9ee225ea248cf71132d120e7b88a3088f33dc456a44679ee22b12231cf7115d511867b88a3a88bf3dc458e44579ee22c12229cf71162d11367b88a9288973dc44b044379ee2281a21acf71164510ce7b88a1288633dc44d1442d9ee2289a20ecf7114d1106e7b889a688333dc458544159ee22c4a209cf71150110367b88a4a88173dc458644059ee22b9a201cf71133d0fae7b88aec87d33dc456443e79ee22a621f0cf7114850f467b88b1e87673dc458c43b19ee22c821d6cf7107590e967b889c087433dc4554437b9ee22b021bacf7113050dce7b88aba86d33dc44e443679ee2252a1afcf7115f90d4e7b88a74869b3dc4578434b835e3e4c4218391085a10bc168c2d1005d0cc68668ed910550cb67b8829514450cae7b88a8a863f3dc454e40598596016207ec03b01f9007e2bc8331065a007c1e381d90a1a0c7c41e86bd0dca0cac9294331803e15e47fb86bd2602075c61c432d8aa617c487181d31e0e00ec196401fa1c60d3c1e881d3065a0d4c1a783d10a4614a42c2909f0aa617cc2bc8ff721c6007c0c2838f069616bc8ef833106be3dc41a6401f9ee20d3c1e885230a52427c2a990e30af2007c198835f069b0d344cf435f8dea2a8c5328ef912ed0d5615680e100290d4e1a783d10a46427c2a990e30af20e4c0c9801f06610d3e294803a86630cc41a68a8714ca4adc77c434d9ee22be45608ae71632155477c43319ee226644c3898f133e230c4c0432d94462a1c53282e912ed0b1e7b8805f0b8e0b1a193c8271f86112a115c68304563dc44fa92b100b908ae4fa82bd1ee200ec54b84db03c20f244fa81250456470c19380eb042213a2115c9f503c20cb437a822b26390cb65ec923c864f3dc48e183a701d6317c2ad8d1c8457257c3548683090e49944288271140a15c44c440078e364c74171803b13e60cb42bb84870d4608ac6788ff705c60c9c1c98399000e24948a4874c865b1a8c3418487140215946b48c4884571c6c98e822b072e1a8c2438683007628042fa85570ba218dc417855f075e1c5a115c2e30d46121c01d822b072e27cc193c5771fee1a0c93d86671df619c41d7882f0ba6156c2a6854b12ba27f40b3841f222508ae38d931c83ab221c2c641ada67e0d4c431923521da08ac0d6874d0a220f2a081c19d0342040c0ea432598fe150a0a4c425207a21244209305141d051e7b8814702910c8e7d4909f0b1d0736403880b0fae1d8c81581cd08e24ca218dcdf30c9a163a18cc17d0a990c4e7b88b1b15410c3e7b882c68617148c470430782f23f3a180c73d14790bfe76091c70cf10bee5928a8285e33dfc11e836085df170c03142ed8d721b9c34c933f18c63aea107c2bb07760dd2106c5910c52415a0b0c20d199e2fd40e18d8c825f32642c7412b885e17e433780330a56197c2e18f8b025604bc107802e808f16342c3846902c2011a162c06f0905030e0618ba11c31022e8a6857501160b1216ec06d231e4a5a105d08b041501160228c7d1b4e12d463a42c7937629d214bc84f15be15ac5764295a6de28a2140cbbf21dd09d635c888e84d32084795915e84971a1c7ec4235877605c41bd422d8786117c5e1422984861d02109c2b90d021b7c352812509162b1c3c98eed0bc220c2100c243095a198475741ef8d46122c90e88de805704dc09c8071005600a410980ca83530edc37d4109876e0422021c0430aee06a20bfc671256503b669186c919fd035e1208245124d00ee7b8803a811719dc165810110d101de74692fc807701dc3908a6700ee1c8404589f50c7a21cc07685530af2010c31c897901ae2a440598569040e00ec2448a7309220a44284909f175a305a01dc0770e4218f443980ed12f2022c4fa85530c722a44103803b0086035c2b4842501663bcc2f985790db605fc7e689bf05721a14998417f8db6059c7e1837f0a8a305c61e8007100a1bbc81d89be81db01dc3908a7f0c7a21cc001808b13ea04942b780ed154615dc2c58979214202cc93440ed80ee1c8453f856f011627d409286b1007618f4439848b084a05fc5488f290d7618e41d78979016623e497383f902ce16e486f9303005244741d18139175203b20bfc425091617fc36d83ff0cb21fbc276408b807601dc390863d10e64c4c35f9301078a424c1648a6714fe15dc79484d901ae2a4410182fc807701dc2ff87210c7a21cc01d86bf12f2299c12580b30aee44fc7fb85f1152215347838fc304ea29fc208915c807701dc3908a250c7a21cc0458a7f007625e20bbc5650d621b6c5bd86ed050d00ee533817700762a420bbc9f517d22892045c0770e4227d42ff86db0c7a21cc2a980430c3e18e4533897901ae2a44212817e80ef18f4439808b00ee035c31e887301162a74534897b0166154c31c8a931de60ebc2bc810915d24c044fb929f052e206431f8f27205504260bb87ad100e31aa045c63d150221cc0848f291fee0ebc2bb80d714d210940458ae911be201c4bd8177848a0a52045c63d10e63fdc2bb80d71e520f1404541098c7a21cc0848577222d)) (q (ReplayFast.packedGroup 6 0x1c045b69359023a1b5201ac03501ee01d4076c529009d01d607b83af01da007418c81751dee3f0c20981cd055a13b403a8225024a2f2c20e80b30939073620980f702ea03b40b383190036107424e856f075e02cc0e689f3076604948198be4839b0ebc001832b036f02cc2b7848b084a07342a2417581ee0ebc0768035003a0c640db8fcf055a13b40ba832300ea086452f84570922087c1b34225886e112c2538925043f02cc3018241165a0a8210cc2ad09da05d419182850c7200ac666820583b2075c147407593e61014205840300ea0494059863900562f2a0dbc0f701da00d4161837d028a05d663283e6828b2f5c5b491791102075c0cd40f781da00d400e8f290e263bcc03a85f300060c8c07b83911cf24ae45eb82ad0f92226413240f79de600740768f2900ea000c19187130be6418c01a8ef702f205d407b840f028a421415684ed0429051633b82cf17ae00bc15188d681ef007438985f320c61c542f885e90b06061c0c284590712235c5eb40ed806a007437283c5059244348499313210a06fc0c382ad09da085405ac68b18c501d61c6840a809f007c63c403580760f9a00ec6b30d761afc0db837b0632008435f86bd0e1a00742c590250d660d54656858d1f52087a00ec43100421c3438581b70d7e1aec35986bd0ce219cc33480350632013c84f801c807f0ac45d5401d807e07640eb90a1081e011c1028075073e00741b180ec80eb3f3c1c7819f04a602b201fc03f0b0d013e01a83190862008435f86bd21421c340db86bb0d6619c433986690b0a3ea420780b501ee0644027833306c61bd42a5807481ef42842c2840f016a11f47e7801d071e067c1298814803b0e7c0c9801c806b008432686bf0d7a428438681b70d761acc33886690632089c0c1818506c6007401a8585081e03b607b8533044900d620780b4803b0d8c850803509a600742078074806b42842c2840f06c605142b28035024a2f8201acd2b170610ec1444021836e1afc35d86b30ce603b410c8021006a0dee01d821c806b0e442f985ef06f63ada010c4310d7e03b410c86730722093412985f3037e19a43e48e7b006a23048f9858f21e60082218c6b3007606dc35f86bb04390e364f98403080a03f41d84285889a1304142841c81db03b4359803b036e1afc35d8363073e089c06a821c871710cc21a843101fa118a076c3190d7a1afc77b8673037e1acc01d81b70d76087477d8be101da1f0c91d816192422f8c1038a6281db1af435d86bf036e1acc01d821d081e0c6477b8673037e1c240b090f307160494128897512f225b41ff80ec871713044f889e913de231c4f34251877a049468d8bd119fa02cc3648a66843b27cc4bb8a8f01fa29920b0c70906321af435f8ef70ce606fc359803b036e1aec2c0857f0a860584128821b043a27cc4bb81f11241087618c86bf0d660d54879854b043a2a92128c25122d2418c0c58613003a4d1c2cb865086f7038484282b086ab0e7c06a431199ce23048a98ddb0d92373a142c0fd093906de0db86bf0d761acc35e86e5050a1c2c386892f038a184447792a112e227b453d8a5f040e02cc60b856914f249fc1b1871918190ad6568820714050a160db86bd125e19cc84241bfa00a3f0c1c841b78d7e1aec35986bd13da29ec53f8971077a0a1453e81b7073e03540ec81d7112106de53f89ed17e226da0b7c54b263a1c74309415980e6116a002c17b000903f6103862d0569022e045803281e7028443b40db995a3c4496940b5816a34b449f8d2e816b02d473484e51cc102d649f9018807f063c01f8159023a14d201fc191030600442c284550b02056401f80f306220bac07e816f016a036c7e783d306aa19cc38840b5830644340018159023e132c261837b21da160407981b70ce6221405a41b79e0a184c84f81b6816b060c1c6910d0dd216142c080ff071e1c2c2f78bab016a184c0df437b8dd20d8c4e682c9071505be2c2858108aa05ba07ec58508aa160428292a902de14142c284550b02000c1e9837b018603f4309437ba14a0dea1e9c637029d0c460898534807f00fc0c180110b0a11542c0815901e603f40b7c0eb0b6601aa07ecff70d7e3c1407e40f38a721f3c366403f8076060c00885850b02330c01f80f30a2215341e440f386c603cc38c8aa50aca38dc6ac8ba51c8205bc23d4301898214744d442978a2208420e2c03b14f901360e2804c81b3017414b856912cd001e16a85770abe00cc25480d907a6141c18883010956001c4f29095024a1fcc3cd8ac6800f12a400344ab8952141c1158a4881b315dc1e7803301b215dc38d851681b30f4c2af80d90b12145a06cc9ab0dba157c4b189e11472259484e82b9024a121c42987e701b22d8c59e8e7b095516264d58397080208ac4ca44b3956228cc55c4407880e34d20b1c16300c512ae25a84b309562ce441941299ee204a202ecf7100b90a567b88294843f3dc410f41bf9ee206fa14bcf71052d04d67b88134821b3dc4086457b9ee2222a075cf7101d500767b8801c82833dc40a040cd9ee203322b0cf71191508467b88210857f3dc415f454b9ee22eba1dfcf71077d15067b889a48a3f3dc47c344519ee2114228dcf71222d017e7b8805e8a2f3dc44ff45139ee22b32286cf7110e1142e7b88f468a133dc445245079ee21b5a282cf712185) (ReplayFast.packedGroup 6 0x94011806f00da0cdc0f1867705820084296918e805705c48884021833206740f6811e801f3bcc7948039005600540078fa9177d003e00a8f5d004219c43348efb0aee18dc8798f6f1de61b9400781370272236403882f90a020a2c624400f801e01a47798f291df615dc7ae80210f922e3c10d80e5247605845f040699de63ca47b78efb0aee3d7431b800f0ce20054879836322a601a405e85432042140205ec57f050101a61918fa90501003e7b78efb00d23ca495085811de6428484f8f5d00421a742bb800e80d308f480d401580723ca4779801500d202f40618f6f1df63d742bb869d24e2160485087c31db2003e27480e5050a2f8400782510dda258c143897281cb25c44f68be314bd030e7798015017a3ca401c802a817b038435f8f5d2211005601c80691de63ca400a8f6f0c6e3bec8e6857724761f0c76c829b017a030c12283b717c20394059902f188a1e0437a8e0881cb0edc0728ad1056a4d7c37a8ddc81cb0edc0bb812515ba2b6410383108187288406189dd13be38944ed40c3877a081c6b98c0f035602cc1888a2e817b02f451084b7090603f423040bd8abe09141db80bd094210dc63684a6817b02f422b8419089211e205ec3b70abe0e2c0928311040e0964229817104d1005676c80c3002a1f2205bc6f50a85005601c8069017a27cc2278577191a2e3c35f8f2900ae00bc04180c3066e0b0415b8ef30822059c2af91cd0be617a484782ad01ae03dc1c981a1002a485403780e5016e3b2416e40f79db20a6c2a180f712c6261c4cc89930806256421288a081ef03dc51081b9145a490451b40f7848a0ddc3d68785205e2b8c5698adb080a1ab4376826c81af25dc1db8a2281873bcc061908f2115030e77990ed04e60ab205ec0391e523bcc184802a80d300747ae8026807318f401a803b2216454482786b30c7a3bcc00183230dca01a40ec8583221200e405a82650d164d9a05ac185030e20aa034c63d1de6000c2c7806901ca4422034c63d007601a488585f10bd2454401c80b50d1607fc2cf90070c7a00ec77980030b1e1acc79482f322a20c8c3729255101a45e419b87df0a02150a05ac63d00763bcc001858f221617cc2f48283055e029492a888280d300ec3598ef30006208a01ccef300063ca4191803880a71ab413640398072014c20e8069093901d6245920880d302cc60e83b70859014e2ff805312e229e452f86531439014e01d8053143225b44958a61076e05dc1cc8deb13d241bc1d6405389d2014c50f8973076e1482029c5ff084a014c4b18915045225d2029c4250bfe035c3298741144100e603c930f18323894510810912e900d600e86e5063200d40138053000600e41e282c9221a424c2279085037e0e4c0c382ad0abe163c01d80b505b60c9410a835b06b21bb44628b110ea641041944039804e00ec01380530006007418c803500d2030c2c586e5007213fc95c9252807300740138053000601a418c8035018601d42c784710646162c2af85ff0dca00e45888c190c4a0a742ab8dd71ef2150c3c680b30e1e0e1c0bc89150676097406040758006021493b807511ae04648044039804e014c0018069003a0c6401a80c30b1e11c4191858b055a1b9410a8ccd19920ebc387837f070e05e419d81a1007203dc08c8074807302f453c89710072297a05ec13d017a256c07d8972827b27a453080fb824a077a05ec0b3007202f45e540f794de297453681b712dd030e1568003214207640eb909f007601d406180f713d62974536896f016604945e540f7851e2f8491d840f077a03dc53d815f125d03de07b855713de298454280fd12e503de6ff8cf709c63812061c5ff0db623145888c19053a48e421288070c7e1f5c32c902b051e25d203ac08522f249da034c02700760e8c00d83f1004e014c001801d00d201d42c782c524aa46b40d0827f01f6477436c8699023d01d60138053000601d400d8069074604f203ac3a31f9e44dc0a24069a59e3f948844053804e013e779834f009d009e01a8319004e4c4c2a98ef30af2013c31c83af0a5225dc5328aa30166187c2f985e9084a15a454781f10b2201a449a83a31d520cc460b4027803a0c640138053078a0b2484984d9040629f45328a8705fa2a3a034c24120aa49b2029c0270057087453e4027806a007418c86391fee420c4f98075004e00ac2dc83f900a625dc532929d150d014e5778a6f1596263c3588c68805727cc2af93030056006c53e897714ca2a1c4de8a7114aa4adc358863301660ae42f18605166a014a015c55f14e225dc5328a87137a24d42ab8148804f01d431c908313e600747fb802b1e5200d418c84a9004e0df41bf80c3260603dc8ee8a9700d207142a781250b02160c0c881931a0632f45e68d011a0a2df462e8aa30a3205ac26a40c38c721b9406591630d2e19e2013c0750c72420c4f9801d1fee157c79483af006a0c6401383dd01ee030c0ec81d72671030e0cd8167018503de2de83628187477407b8a96804f01d431c908313e600747fb855f1e520ebc0158035063204640e685b9019645e47f4802723ba02ec03481750a9e160c0c780c308aa29520e6c11900ea18e484189f31fee157c79483af006a0c648c691dd02ea44747f04175952e059c07bcaa3038a084c4de40758c72420c00e83190dca0e7c36591630196)))) (q (q (q (ReplayFast.packedGroup 6 0x288451683ff1f86258c0dc8c52806301e408d86e501460f9c01889990e9a15342bb900b005a00947fb84110176266c4c383ff0ade398c629855b0dea260471d92b3030e19c42c58dad04ce06ac69340318062059c2a6811b150d00c608d8a8700f2003c1d780a309520f9c3a68577201600b40128ff7082202ec01883f702b63c74179810a82b72a9c7ea8abc80631d3401280bb0aee3fdc051802d082218643cc8245001e0ebc37283e708524acc0bf86770c3e00c40858607073220d43d6877f0f0a056c10181e503ce097c049859f08b5056e12283af053202cc53240318852403c23f81f709f200c41574079806a046c00783af01460f9c5818a370e9a15342bb81671fee264c5848ad30c5a0914059815b0ab62944959817f0cee05ac3d687850532429c10184f900f105ae1f3883517e6252437c89ce82b7028c007811b160615dc01a8a3713262b4c0598ff716121644122862d0e9a009405d802d082215340b383af07ce1a0c36d8c5118ae11940ad820305321e0483586f306c9056e0518035146e0f9c00783af02362c0c2a681671f4225242bb899315a602cc7fb874d005a104401280bb18a22c242c89149182a273c2d2839712d61a4424292b314a104ce00e8161150e4bac10e411b814629f41f38557001e0ebc2b280f902e2037c749853f100e202c791897714ca26f449a8eef048a18cc3318c4d049e295208ac2b30db1037e0b885e5072e0aec2eb85d506f23cac8e740a381be0f9c54d80a3137a0454543922d1fd6453451183ed1f3e295208ac0a3137a037c54d83e7109a0e5c1cd871b144624d454b89770036295494a86a70b7a2a3a051c0df1536028c06f83e713e600cc5438a9b0aae12241e086ab119a043206fc039152e037c4f982e301f300d451140df8aa617c426d83e70612058451188bf12ee29947838a8709261bcc32940a387ce1c6c54b852920dd009e93c83e68017009c005807388ba07dc05180f88017009c005813308ba08dc1fa934709a214b42978f0b0ea63352013c45d00e607dc11b83f50d2e028c267815d004e21f2039c00b00e604cc22e823707ea173c06f876902ba05aa06fc45d046e335408c875280e70fd434b852d0ed21b64440815b014e21f201bc2430c0e0fd42968769020e11740f3868505761e44049887d02b614c2005c45d03f208dc1fa8615006e03e4268849b00e63c0422d80df001500de22e81f90d2e045408d8073006d04ce22e823702661ba410c82c3113e20b42e7421982661ba424a845d0d2e3eec43d85251e1634c48294133892a1a5c30a845d07ea3eec11b88b50a4a149c785811d00c61b04053845b026610ac213887f05fd07be15d86e10d0207ba10ac67f095d082e1d7800e840f427c19341d58d3e1aa453f415782ae46dc0ea41ff985e34040d58d9083eb12d47a541f1a1720c7a0f5c6530939078e2b7841483bf28845168a3f126628da0e6c51f07d506fe2b28a7c837b10b44b48a28836f4294263409f875637cc05f4055814a027c02a417f82fe44fa0d4c17d069505d64898855213501be121806e82d722ec43e4161878a003a0afcbf710961e7a0a4c89523a905161fa8f03173a029c448413d9bae175c2fe8e9723d9048634685231fc612541ea8894803f003c2bc8523003e162a08fc45d07ea09bc781410b928e25347ea894881f70f1c00740f786aa089c83040ed859e4942072c24d0dd2229c0f581f506d5035e006803e81870aa479e40bd85e211d205ac3df0a1d02a62cc865081070afc4dc407587861272038c4870d5215c4125406f876a3fcc76840578cba0eec42c40538ca61bcc03a403981da003a013c0a900c5008612686170b963b5c88d4015873214ea007cf291de600e400786bf089e3d742bb8015080a102c20183b10766109405986ad07fe0bf45f788f904061f4c090833d1dda0b2446f83e0802b003c22785770d7e3d7401c8f291de6008405e8027191a0054208806e804f003c35f8f5d0072009a00ac00f0d7e3ca405e80571eba113c2bb91cd0bd200e477986e5171e060404180150dda1bc4029847123a201a2029c61f02ce01c4072855700d21a6c329805315960adc15d84d9098a272c90f822f060501c65108a2d046228da029c65315c6014c5694015817a003c22785770d7e3ca402b818101063bcc6468411171e059c0108f5d239a187c00a8039018602d406b858f08e2039414592f700e2082c2a140e58466264a06bd1b70a8502d62f48583264602d48e8833701ae251448b82c110de416c4e540bd8042003c35f8f5d089e15dc8e6861f00723ca4779909301ca02f4061817101ae357a05ecef31e5200e400791cd089e1afc7ae85770042424c30f80bd0b06039437a86f100d2103c88380f712c628840dc8a2d146e0ffc0c98c3681ef01a4883817101ee266c4c3899303260ffc6aa40f782e20edc0348d530326441a072c40f00dd02f605e80e5147e266456d83b724c1039606181711abe06f45f640c392c628840dc8a2d264a28da05ec55f0dda1bd4378840f00de02f44b18a21037228b451b87c907fe1ab409088f8817b1f240b88121017a266c4c3899307fe1094356848b0216356c1b88918817b194c532406f947e2c0c4cc8adb03522c52034c5591302285c3298aa68043003c35f8f291de61b9486688271f8602ec05c909f0646) (ReplayFast.packedGroup 6 0x2a103d27b00150816871800a83f332b400541e78cbe002a0f2c6470015077e7c0800a83bb3c1400541cf8b76002a0e3c5c9001507162e3800a8383193c005416f8c96002a09ec649001504ee31b800a826f18d4005411f8c22002a08dc60f00150416305800a81fb18f431d40bb8552002a04bc47d00150256240800a80f70a9c00540078a662e4c01987190a961b6c082931d079a07744d580fd023e001c0b7807b01763f0c8cc407b842202cc61a83ad04ae470c308807a800f2afc0038cf080f702cc61a8c45006612a43678bd100f6476c3e485f11d6e07640eb85810322025c268407b816630d4598811b10aa18cc0b3818b031a0ee410b85a316d6285c1ec844100f6025208fc105079a06a2082c00f06320f1a07ec2071895033e1c9829680fb19f403e40618e32159403089bf09f626a4444888d019e4c741a28347024a1fbc3f9800f0fae1d8c5c983af0a660c3481580b307f604140e740618e32159401d800b0a961a148208b7708fa03f4007863700c22e4c1d78533027a047c55f40fd8076002c38c85650a961a148208b7708fa122c29b931d0e3621344fa830f0572413454886350afa036c87988850b0d03462a586f50e32122c2b280d1019e1fac7768f5f0a6503462b2854b0dde01b424580f900362ed496380d1263a1c6c61489f481f3152c1cd893706860c02068c54b0ab214dc3818605001e0ebc07d803521c614cc09d8b930e3218cc7d180b3100e20142ef87d10fae111c05787ed0e3218f429b80cf01a21c944fa885b0682372c78440d19e8a31dc2dd8be0819f26fc06889a880fb1a144df406d8a960afc1cb89d880b729fc98e871b0825014e06790f280630b3c1684027826e04e40368348801701f401386e5006214dc1f3800f003e0ebc029868d0a5a1acc8ee805b01f205841ab8275063a1264204800b20b2077c0348397057d01a60b880fc8017009c07c816107ce00c4378800b00d103e6013801f14fa00c41f389f302ee03e40134053804e007c0e280f9006215941f38027001e0ebc4bb8a65048a014a0dfc52d0b1e162c23f857d01470acc05141bb8ace1a220dcc573180505fe4e2836881070844041404d838e0132072c39d01c905ae315823082c7061c0dd415b8a9241ca0a5c49f080d04ce1cf81c082370f0c5e1410b847a058a07ec65506ee175c5cf40f38c0a183205ec14b11c501fe2b288a0804f009c54d405b837e00c2013c05b006215ac381802707ce017c93c80bd00fe4c244c8932f0a8101fe05e83e724f2016c013870300be14b483789bd0d0a1ae434686d906b60d64018856b065a0fb40b8839724463f1c547850d040a01fa05ec3e724f2016c013870300be14b483789bd006221443d480bd065a05c41cb820e817b0f9c93c805b004e1c0c02f852d0d721a3436c8895006214dc984857c80ff1d4c76440798c2a07e4079405b80f20f9c03f805a8147232423a811922f101fe05e927880b727cc1e080310e060f9c00586cf14fa29540928559079a3472018c05b07ce00c4551405b806213cc03e807f00b60c2408585770d7623642078a7d14ca45ec547407d804e29c2018c031004e046c02d807f15de009c02f802724262b2c051898e806300c408d805b0612464403e83cd069501f608d817d006300c402d811b0d6601fc013813300fa03f48c8811a826700c408d86b3004e042c4c740fd9596484c051c0fd014501f6013810b15dd00c602d830900fa046c373807f004e0f9c1e4805f065a1a3429686d111b604347f48aaf057a0f9c36d86b1024a346c68b8d1d167a0ff426e83ff0dea1bb441988310f56214c3c98f1f20523d9c719902d062a091c1248169121200c208dc12900fe2c0c08d8133147d046e56d802714de477419f800f075e01fc581805b024a1ac415e83150f2e205c42f85bd162901fe03f805b061200ca02dc05b0236009c1858a708237016c03fc02714de007c094405b950e01fc02d8a0907ce046c557405b80fe27cc08d83e71536299402d82c9107649e202dc4970dce0f9c51183ed24f220ec43a82b7059a0b2c02d865b13f5046e35f810b8aee3eb489f407f80f201fa051c63915e901fe0138afb15de15dc7fb8acb131e2bd42b780b307fe15348b98fc30822314a03cc02713a60f9a018c2230411009e1f38031153601e403f84870d52009c4f983c112a2155c4668a64804f01e40188a9b07ce254401883e7004e2a6c03f86a9109a26f41cd8235126a288c00d8977252a1432013c07f0062028c03c8ab315360f9c01389510d52121c3418557109a0e4c8378fb90a2a041c87684af097a3aec2ee87e3075e2e8a013c031004e2a6a03cc977006204340858031153601e403f83e707862f0c42887a920ee21543c28853090e091431880a30d0602cc14c820306da0f9c1e589bd023627cc2528125167a020208dd0c924f1042e0188a9b00f20db403f83e707862f0c42a82450c620f2c532850d0ab62d8c626407f80622a6c051899107cd01e60188a9b01460f9c4c8803100f205f4196407980622a6c1e18bc310a21cc442a87850c621b9c05183e700f21434743866d0cee19c4085886506960f3449a824114ca49e40598c630532080c19c835b06b201fa085c031065901e61f38c870726144451140318146046c01a8079006228fc522874d0a9a15dc0168ff70822)) (q (ReplayFast.packedGroup 6 0x157c1d781a107260f1c0b2831d0b7202a40228a6f1456026428940a98b1e070404f91f9171610f460f81ab19e5027e2c78c8d02b608f4047818101ea09f47a7876b0f161d9c3a3858f0382027c646815b047a023c0c080f500620eb412b83c702ca0c7428082a5018208845808c1480cf007400780910e1a04ec37280670b36165c8d0406781aa024403381a1040a0074646857f001e1c3409d86e504d241cc07080c901520eb434c85ad1f4a039c0858303078d038613183ad02de1a648d04067838a0354048800f0e1a0074372818d2506233c0808699003a003c2bf820523662e3c38680e10b9a073c03383c681c304ec11b40d5803a06240c588b30dca04ec0828b488123024407d400786c6001c2a7406b8d76032a026c04d00d50076103800f003a0b4a02cc05900c5031608b8eac8187075c009409b839a147c0f140918d7e077203ec0e1025d01360da804d17a206cc669406d883a11cc263406b82b220fa025d0f11f620c6c00c8c98809302f464d40318936407a004c009226e0e8c1268031006a431c0364031801244dc0bc927f049a0e8c75f83f10dd200ec06a800d01ee006c190818503060394075809b0b6615f41ae806a801300ec004804b02961cda004c8650096012400480910e6e05e4928857d0cde19dc03e80308123012400488650096428c2be4009807609341d180c301720124432804b00361ba406283090592451402e80eb061e0c1c7e783af08461554244812d01fe047c0778ec70012163c2be809103c9047e0d0934d023e049e0a38134823f30ec5e08c0905be270a07fc16700ba157c1178189026a15f40a384db18022f049738c25027e049c3ad8f4e818b00ec12683a3018602e4024855f10ca012c00d805d01d60c3c00383630aaa20447068b511862365440281ab1a0a4c7416c8e7b09f60b5c64e400982ba0022024c24d074600ec06186e9017201247e783510cde0b2427e858a809300ec12683a3018602e400d804b01d6219402e858b018a099403d80ff061e055c02440c583fa0e8c01d824d018602e406240ff8a5e088a062c04b10ca0e8c01d805d049a030c00d8135028e04c40318c570a5e1402025c03b003a077412683a3218e0d8c00380c301720fc410281390096153c0eb85830511012e12683a3218e0fc401d8205027200741b18007023e030c05c804b10ca04ec42e801b0dd2095c0bc838507b641cc1eb802d07be08c433c825d18ce07fc3de858f018a03fc2ce8bcd17763b7460241ff849a0e8c01d811f0096219400d801d20e60f7c09d86e910ba0e1433c859d0076070413240c58f7a163c0ff80ff0b3a031413c938d0516337c5dc8b79103d0a2e0d58edd1ad50976061822b83ae08a2107c4950a4e046480f414b823e3df403d82ea825b0b247e781670ad6497c746803b025a075484e8955093904b600d812c826f12cc22f84670aaa0d7a096c24d0746083c06182c9210a0ebc91192811f9e1c6c5488281026e14ac096825d029641ca107c49d15ca0c7a0a7cbff1af20a346c24019892e14bc00c822b0516053c111820f0b3e1a5c0c484d6829f14b401d40198b0214bc29680190a5e14b48ed85f10076053a00cc03b029e047c11185f31f860062145c18d045714bc296849723b63a1c217803b0be208940a791f082b3234c33a407381561874039845d07ea044c0fb8158844f34b47218ddf1b8e3b7465a41c99b3234840e441df803a00d40ee41c9a2b633420dac04d036a07245e240b5946a00ea048c0910d8a16fc11380970afe0f6c05a81de844f163c2959338828b287c2ab8a1a81f3172c3a9407986ae0e7c91a8e8b00f1036e44b80650226226c267407d8a460fcc267406d844e0a1a019c0070072001c19f803300061a2c8ea406194ba29b450d842500fd00ce0e28007800e152c0368061263a0b6438d84fb13ea0f0401986f501f214cc96588511dda3f440b387368067018498e854b0e3627d41e082d900da14dc01d803300fa14cc21292cb10aa214439880d101d6036c00d909f1726051c1e689371662283a068c60525e90186030801f006501b60308033003e01b498e82d9037a1ec43178532806700ec019820501a2018455240d18066034401d801d040d03460688abf0a960db467880df000d00ce55f854b263a1c6c1458145037a08ac55280330e310a2e2a5931d157e0a2c42680068517152c98e871b13ea13ec55f83930dea17642888aa481a32764678406181a201820a2cabf0a9633c406f89d8800f001c55240358c7a00d2005c1450015014e029800a807f00fc00540d781ae002a144c3d30015008631e8020815302a4005405180a2002a143c3550015030e061800a81b7036c00540f781ee002a140c2ef001504a631e8128808f011c005412b8256002a006c00d0015043631e810c84df18f42bd404b8096002a0a8c1510015035606a800a829f053c00540c98192002a136d259001509a6781800a84cb2374005425f8c7a235a12ecc5b001509668e1800a84a7321400542518c7a1502004c0090015092e31e8c2a8493282c005405f8c7a017a11ec643001508de391800a84672eac005423196de002a117d285001508a6448800a844b11a400542238946002a10fd1b10015087631e92ce8437464c00540138026002a10cd2e10015085e879800a841f4b440054209a5a6) (ReplayFast.packedGroup 6 0x10a48078e17017211fc147828480ef00ac56780310826026c3548623007601dc042835301021ba4099807900863f041d786d3077d01e61cf82c30826122c56786a900f20efc8eb8167017901e609980f900f102f60dd841c81730e9c77588ab05c101de0188413091600ac567809b0c4600ec1d28235085a02e400d8043084601dc3398677059213041df87e713aa14541a9868b0b96134c7ef882280ef3f3c8428167075e01dc8af40b9899202d60158acf0062104c20e80a9845a1272051c6b90d16172c13d811480eb3bd4226403180562b3c01880330ad60caa018c033065601d401884c90c0600ac5678623083a109405187850e6a215424e8707048216c2051d087093901d60158075159d00c60188033065500c6018801b010310742168109093900c60188043083a479c24e4031807614a429b86b700560d4c3468fe30db2028c0ec80a5024206fc76485eb0bee167c10e8282805700d401584c90c060202015c02b074a1c0c01a824f006100ae01a842d057600ac1a9809f0656003c040841d075e175c836922a80571c0c01a803100e600d42168085074a0aec04f832b09920eb428286030486000420e8625084a00aa04dc55f0ac60074195408f83721272045c1a7201900c604580310c4e106a018c08b006200cc1e8840d0086106c300865307d500c60458043006210341e7808e8063022c04d8415081a1b8426684df0086180418480a9075e106c122803107d60504210846b0fa61f6c3d483650e6a164c2ca8663205e0a6477790bf02da05a43974031848a1b8401883ea8153022c206808f008502467f39056811f1b8420d8245076e18041f5809b02821084239846b0fa60d945b08fa91661020604f80808117027c0218601010310b420e81eb0655010e048804307d2027c0038373006a285c047837480931ac415d9029062e1eac3d7878f091a02043b082e505ce123c0e581d1202e076c058928a8087024452d808b142e010c04189b1057602a405a8a53003e003c52883af0aca012464140b58122027c52d40a99362024452d808b142e293c06f8a53013f15dc00e4043813e00ec04f80850086279c0488a5b18ca41ba021ca4f013e024452d808b061226bc0548a530052010a054c9e70d06024452d808b142e4ac401c8a50813f02440038a5a811702440458a5a8133071400440918122131c38e81c481231c0c075408f82120e82045c035000d021e4df839b063d019e387800e809b16348db858e806715d400e4029805205f400e80290a8e15d40c1864d008a16042c185770dce00ec026826f021a017c7f48473030e00cc1e48875042238f465184b51c7d00ce0f08ca910de12d47254029808a00742c085830aee00a4026819103ae00a4022801d0b02160c2bb826f021a017c2398032809b09bc086805f08e62e5c0268cb10972395a026c4b5096232ba019c03b003a15d42bb8511006638c471e84b11c7d00ce373821103c241bc06993271a3203a472384b11c9500a67fc91d90aa1007600e81d903ae08a401d801d0b960baa00ec01d011645cc78386cd0b1a162c2958029025607cc0f34029816a007601486cd004a16348788351009a05f4019801d079500ce2c586cd004a1634878802906a205f40268003079500a636680291c4e162a018c56f1039009e0b8820080474c744fa871b0981001e0e2803102c20114143803303be08140048363004e021c00388c11cf63bdc09c858f041206640118814800f0a1c0b0800f03be157c1d78205003a001c0b3837f00ce1bd42608413063e0e94109832a810f04ec05c8ed90151009e6ca808718623f0c0138d4f03463412043c1a50356353c77b8d04809315645268a1700fe26c2018c031008b07641154031812200c4047819b07260664866800f0e1a157c1d78205003a04ec3728099042e027c12b826b04ee087c043841f1f2215fc2688255017a42a409c832f0b7202fc0f4851b008a293c53780f3143501160248044817f134428040bd803a066c09d81990dca021c1d3878d0e962f4c0e28007097229bc0a180cc813f1b9409d8031011e02640cc809f0153025411b409f842e04149064099833209cc96c408f806208148768099038a027c0e0858f02ba023c29a409f812200c410290ed01321e340e2801d0276085c666850102320474003855d0612153c04f815f032a0eb405f825704a6087c14080bd267215fc91d85c5029e1b243c4409f8a0a1bd412982810a350266048800f040a00c4386801d0dca433476c8fa9033a03241d681ed023a04446b0408f823204741118505075a057a033c03306c61ef2018c09100ce082400e858f040a0c6c10d800f0e1a04ec372813d2342168404c858f191a056c11e808f030203d433692910062293c0228a51142e1a64337823f0382059c27483af036e1f941bb818d013e1eac3d791f90e6607140bf8137057617040f781cf156d026600780910e1a1b9400e813b00ce163c09e91a10cda0824646815b047a023c0c080f5252200c42ce86990cf619bc2d082050812086c0b3855f0132063440a8257078e05940e2831d0b72146c05480830fca3f1c5374083872e020a054ca2b0fca156c2848261044d026600780910e1a1b9400e813b00ce163c09e91a10cda0824646815b047a023c0c080f5252200c434c866f0b420814204831b0436))) (q (q (ReplayFast.packedGroup 6 0x25f2020c007079100f600383ca8077001c54f4039800e15f201bc007145100d60038a828063001c535402f800e2b3a015c0071385009e003893a8043001c53b40058d2e2dcc06d81130009007e089811900b200ba003c003000d006e0ec80c2801f000c0e240098132000e007803500060024214817d035e1ba401d85bd0c2a03f42fd4009801e00d4004400f80561c7400f800f00360084189803b03c20f2c43091bb05da0eb46f540218076006c001801f201e11fc051401b803e00742af800f14d600cc54188d511a2000c00d802b0db607844fc808d094a0f240928d1d167a1bd43768d09004224ec807916f01560e9c2bf85831fd22dfc4e18d1b19a6345c0a680c7232e105c0fa80488043007c00781e10792000c01984a5150627e4092802b1a3a1bd468486ed167a1ac400d82bd0db6095c81883ad0f560214419848714ed007e0078009801204a2007c01b0012000c015809f0076003c1d78c65007229e400f8a6f004e24c40108083137200c494c897280630024001803b0056003c1d78c65007229e400f8a6f004e24c401089b9057629842b786b30f5a1eac9278a850c7211b44b94027804e26e434c906f23aa27bc19f82bd0f2a40c2013c2bb072a1eac9278040803f002401c8a7914c2096c00f8931072a1eb42de897e803f01cc001401b8012287c04f82948013002400d8031145200dc01d801f143a28647128026806f002400d8031145228642128537005617fc36d8145007600e450e9133100e1964013c5bd1441006e015871d0076006c1cf82c30006009c347813301ba1d4c294858f03b206141c18454803700d44e180350006006c49d802b0736009c2ff813114d63ff47da8a76804f00d429b8003005617fc2d9803114d6006c49d802713860e6c7fe8a770c2a0fd434b8b9d22ca21f43a980a7007609ec4654027800600d4018801b14d6109429b85b30056021453b85571ed61ccc0384009804e00dc004800300561b6c01e89b3001e1a1415d83af02e2037c7e28a5d00761eac00f82910d1a0fbc8ee8a5f0292122c0bb92190e1e27a4531831d00d500f6013803700120db43128425007a095c1d68001001e0ebc256403d807a109401585ff0ca6009c02780090056003c00f83af00fe25c2027c00300e6246a01ec037005617fc3298dd712dd009e01b8009005617fc042803d009e009c6eb892c804f00ac0048037010a00f402784250c4a15a41058026809f24ac52e824308ee003a01ec0090a6e00ec0018021874e008201bc00906da14dc001802b0726020c01d8021001200ac1b68083010a00ec3778399125a00e4632892f20de4ac449240218c3a02ac35986990dca0db463286f9004246848ea920b05ea067a010c36d001e02e41e3400980561c74001800906da008412785608043000c0158a6b001217fc6eb807300bd0026015836d0bfe00c449d831314d600246eb8a76801300ec001802b010a14b44e183f5006e1342001c02b0086002401a8003010a00842ac803d0106013c007801f075e26dc2b28068809f05c42ac868501a221044008e8f041624f201ec043005600842ac8003001200d44b1801f143a28641258bfc804301b455a8003010a0024372800f003e0a4453c803b0d661a348ee80550292097c18e8a8500ce09d424c80ca802f022c1ca4003801200d400b8003001e0ebc036802b009e00ec0108a6f14da01844da906f02ee27aa010c06d009e00ec010803d008316f4542403d80561a0c004806d006a005c001804f00761acc010800f075e140437280430bfe108c0b8803d01061a6483786d9254601046218a5e8083157c7e5880b1e461d8c40387d70fa217fc2118171007a0e4c7d084bf0c4a11cc22180af1ef210fc048844507ca01040588b01048e024c3a481030f6a1cac0e983a90246072a027c009006a01b402189631436287c8f38a188043005c0368043004229e452f8a6d23ce25c2010c04f0c421644004800f075e010c01585ff0d5a01540b8802102d6297202ac06d0086298421089d080431a0c21181710042483a027c6210b22002401a8017001e0ebc0368043005617fc239824b156a297452f817108461a0c90786ad004300f41b7921a802f013c004c02b0e3a010c0368a8d00ee29dc004802b0ab224ec04289c3207a21240158559127617fc4be88612376189c1208c88801301dc0368043005617fc0048031151a29dc5148559010a020c4e186850dee21044008e8f145205c40f0893c801301dc0158009010a1c7453b400980561c74004868b074601dc0368043151a29dc00b82c920fa0c1c01081f700c9005e01589c30d0a108c2ac86db13f20ae402a80090ce61a7435a86b71f9e2a5454181670b22122c7eb801680ab0e8c07680090b96185c02a82eb24ee0d840d0407180561c74038825080ef01b4094802b0086094438e8ac280e3189c01585ff0db6218449d91bb04822d2c3a1406d8066027c00e855f00561c74021803b150629ac03687d51dbe16f442f8a9480db29ac23580b312f900c638e802b807600ac2c885bd089900ae0368077065601e406783a5083a00ac56780310826188c038886501521322038c42d08a20aec03889fb1c9e0d4a036c41d00562b3c01884130d5201b203cc077065610740158acf0062104c354803b016a132403c806d808601b4210808e80f3) (ReplayFast.packedGroup 6 0xbdc133820880430554431400b8006002c00040058006001400f81c5015200840328071000e0af41da802300fe186c464806900e601bc02d40238d06155c3ec40218006007c1608001038a00140548537012e0214004808b0ad23ff430380210a2a163c02981d30df20ba448a4021800610942b48e75100a1f0424485570d06025c49184bb020e0f8c964826900a202ac05382ab0449002600182c1012e232408e80c3259214bc03180a707ea1152002c003003e14dc0e286e901320e7c143909f010202bc61d8c3d0aae024445880388003000c00f802305820004004839f050e00340ec803f1f9a058c1754001800a003c02e8001004a19f401084db0086001406040258042010c0008605003e0014007803b151228942b193511f46022c403861b017224dc0138a908043010c0008605000a003c00f8021007629fc54488c914e64d545334021801e02a4002800f004a0174000867d00861814002801f1192043c37b8841100200a47e5802080531c6c000402784860832012c0010e3600d2011c01f001e0264011802513da287402f8a7e804b003c00f8005013201ac03280010e3627d40bb8a248047003c002801f013201ac03280011192213403f4001803e00044648353000a00bc007831f0d3e0cac021929509390006209802f0136010c002832b0846003c18f869f003e015402b80a900120e7c26480010c12309c24e4005800a003c021801f105200cc0548085004600bc20984510c5e09c442a88510f52492c86884c902e600a400c40238086003c0428421003e20a405486e10066181401181d5077618bc38d8e3310a21cc493a8c870486022c05989368047010c302800f010a108400f882901521b8400e855f0066019401d80350d46008c045890d225e02cc027808f0a2a009c2c8862b048643443a187ad0fde3c9c27384eb08de19940e192448047000c01a8c87108e1fb47ed81cf011d007e002802b001e13ea00cc067007a38b200bc0a3015e311a00ac48b0a79001600182d5000a005c00c871b038a071c0428937010e0bac303801514fe00cc5449355005a29ca00ac003038a001400c871b039e2a44042885f10263b7c3988853002a09c41d781a91c4a2a2200cc003003e104c0e382eb005a000c0e7844d038e0bac00f84130066071402e801905aa022c2448025075e00c410481f909ee13d42d580228063000c00f8413038a022c2c8841d000a00cc02e8567063e1a7c00c862f05aa010c280881116ca201c15c8817000e16a43628203017900b600185230b1e2c1c08c81e6804b000c20e8005003e104c01981c500ba159c18f869f0c5e1c1c42a881710a6073c226859100321b744668b95000e428c05a8500803f000c00c8005083a18bc354856d003e0cac0d483af0e0e215440b885f017d007e0018005083a15b426d862f084a122c0e381cf05d6140c2268e81052614548464019802e132420e800505aa10b428280190826114497c4019800610b420e862f038a00cc18f805d0d3e1ec200bc003000a002400b842d083a0aec00c832b0ace071418f869f02e24c1c24e4019800a005c004842d05aa00cc067851f08261aa4200849c802f000c00480050e36005c0e28a66802f000c00a88411d1e00140e2871b01524d4c4bc40158006001438d868505aa07140e780a915220aec04186a7002a29fc0198a890ace03442e880431f6a022a00ac85f1dbe214c45c8270800b000c16a802f00621b6c342804900f200dc15d8015004e07140e381cf00760194175804f0b221a8400b8059006a217c3c18813011620c434b848b013e001400c8b73005a009410d801e80b3000c0178033013e03440218097041202ac14f852b0445005e00181cf009e071401d802f0db62124423881720ea217c01a8033013e12240458523041e086c11440158006003c01d804905aa095c1d68037057601e401786850062071c0e782eb009e1a8400a809f006600d4207808f10be366c40987a9002d0126001802f0db600c402c809f00660074432817d006a157c0138607001e00ec02486330482073c027808f0b22217c409881906ca1fc420f8fdb23b6022a02cc0c7000600bc29b8009004e0e6c30380310d0a1b1c0308059006a3ff4820808b0016010a030c0610d8e00bc00480270736181c6eb90a30115031e00181c50075030e00180970072161a060c059208102fe0e7844c817b0b2472891fb0669026600180988173000c0e740b580060b240e385a905d6080c10481f9050e462427b85be811b14dc27884890699012e866818d0391001600c8004805300a430d824f0a0100a600780b3016a00a4021801d0abe00cc93f83a7012202a4042855b00da108401e808d047205ec0258b31082600bc18f849d0d4606e421c8174816b000c12c40b3803244ba058c06b0ab201da00cc01d0afe0062011c3bf005d001e0038022815f001c093405b800e016a054c0070379028e00380d8813f001c5464099800e03da049c0070625024600382c6811f001c17d408d800e051a02ec00700b9022e003830e810b001c09a4081800e04c203fc007114501e6003856080ef001c28b4073800e2e32038c00705b101b6003850a80d7001c0784069800e247a033c00703c10196003931c80c3001c046405f800e206a02cc0070b65015600384e0809f001c54a4049800e)) (q (ReplayFast.packedGroup 5 0xbaa000c003038a007c0008393000a0024003800b131a0bac6ce400b8a2a0024002801f020e047408b808b0a6a00cc280805d110a000c00280430846001c000801f050e16340f8855f0429001e0018009003e02ec03d8007022e018a003c003001201ec0008393000e0bac0d040098006001c0008393003e0024005827f03f6079c17592dc8017000c00083930012001c005800d00360682006c003003e025408b80128017000c0008393003e002400681f10126002c38d80768017000c0008393003e002404a82c11dd6002a004c00300020e4c0038233045e007c00482c301260b040078b0f00ed002600181c50006007c00083930362001c00482eb050e0044073819d0342022408e88b300663262008c1b100c6042c0624009803e00041c981b105d6163a003c0010726007c0038eeb001222ac05280628013000c004809d003e00041c980071dd608a2004c003000a007c05681d9050e00f40018005102a02b40ec858f003e0a1c860800700ce002408881890b1a46ac3e440098006007c160800107261a647dc8863060a167c0a8800900661b1419e84f7002d00268fa838109ad001e007801f00ca026403b8969003e0264004806b00ca01c403b8005008602c4008805b119201fc2448809000d0046002804308461c6c2b18015144a1ccc42b909b12f10026001801f013201dc000839300660114866804118be02da002c0030002007c0e2800500ca026403b800901562c3a004c003000a046c04b80a1038a00041c9801f0492115421386570b3e065a002c003012e07140008393003e1a641608eeb000a00240088249273608a4023822500fa3ad410d4011803e00041c98eeb0582029c005c15300410016001801f00020e4c775826d043206b405383828003000c002802f0002046c04b80a1038a007c34c841d0016004492b824908aa4e6c1958427008e089432b823b05d60a1c10480770a2a13bc75a80090d86104c04680748023000c00580050002071400f80a7031a06140c48287004201da005c001003e002c001811b012e02840e28699049211549cd8427008e089432b823b05d608240cc8eb50021002e0018005005e1074317800b065600040e2831f0d3e007c05580a700321ec4216401980060e7c06b8fcc8017000c0028001003e1a64414826d085a1074866803d00da127401192aa800b000c0008097038a007c002800b004a017404588290066007413690cd007a009c4a78581031e006403380e2804f0614026804a804b000c0028001012e071408d8025031a495c4c2809e804b000c00f839f038a1a6401e805d0047000c373803304da3a1c0ca81930ce2) (ReplayFast.packedGroup 0 0x4800518360024000858f0476))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28569 : (runProg 6 (evenMask 217) (s28569,get4 s28569 0) p28569).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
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
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6053 := (m.poolC false [6, 23] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6065 := (m.poolC false [6, 30] [48] 0 0 (by decide))
  have Z6069 := (m.poolC false [6, 33] [48] 0 0 (by decide))
  have Z6085 := (m.poolC false [6, 45] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h15 h32 h64 h78 h87 h96 h100 h103 h110 h112 h114 h116
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u48 := (R u112 Z2454 112)
  have u50 := (R u114 Z2560 114)
  have u52 := (R u116 Z2666 116)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s28569 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3733,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z911,Z5452,Z911,Z911⟩,⟨Z1787,(R Z6942 u110 110),Z1787,Z1787⟩,⟨(R u53 Z2756 53),(R Z7674 u110 110),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4236 u87 87),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1124,(R (R Z5623 u32 32) u96 96),Z1124,Z1124⟩,⟨(R u112 Z2076 112),Z7087,(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u65 Z430 65),Z4696,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1337,Z5788,Z1337,Z1337⟩,⟨Z2230,Z7242,Z2230,Z2230⟩,(R Z3209 u110 110)⟩,⟨⟨(R Z651 u79 79),(R Z5254 u87 87),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1479,(R Z6760 u110 110),Z1479,Z1479⟩,⟨(R u112 Z2487 112),Z7425,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3538⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3806,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z976 4),(R (R Z5516 u32 32) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1874 53),Z6975,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2807 53),(R Z7719 u110 110),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u78 Z263 78),(R (R Z4372 u32 32) u96 96),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1198,(R (R Z5652 u32 32) u96 96),Z1198,Z1198⟩,⟨(R u121 Z2125 121),Z7129,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z3001 57)⟩,⟨⟨Z493,Z5080,Z493,Z493⟩,⟨Z1374,Z5864,Z1374,Z1374⟩,⟨(R Z2268 u48 48),Z7265,(R Z2268 u48 48),(R Z2268 u48 48)⟩,(R u64 Z3275 64)⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R Z5309 u87 87),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1533,(R Z6835 u110 110),Z1533,Z1533⟩,⟨(R u114 (R Z2611 u113 113) 114),(R Z7457 u110 110),(R u114 (R Z2611 u113 113) 114),(R u114 (R Z2611 u113 113) 114)⟩,Z3585⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3873,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1027 53),Z5564,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1944,Z7002,Z1944,Z1944⟩,⟨(R Z2882 u52 52),Z7756,(R Z2882 u52 52),(R Z2882 u52 52)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4454 u32 32) u96 96),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1265 121),Z5703,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2164,Z7179,Z2164,Z2164⟩,(R u121 Z3039 121)⟩,⟨⟨(R u4 Z554 4),Z5130,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1396,Z6309,Z1396,Z1396⟩,⟨Z2319,Z7332,Z2319,Z2319⟩,Z3357⟩,⟨⟨(R u15 Z721 15),(R (R Z5350 u32 32) u96 96),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u15 Z1572 15),(R Z6897 u110 110),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u116 Z2697 116),Z7525,(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3641⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4138 u32 32) u96 96),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1103,(R (R (R Z5600 u32 32) u96 96) u103 103),Z1103,Z1103⟩,⟨Z1984,Z7047,Z1984,Z1984⟩,⟨(R u57 Z2926 57),(R Z7823 u110 110),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4524 u103 103),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1308,(R Z5731 u103 103),Z1308,Z1308⟩,⟨Z2196,Z7205,Z2196,Z2196⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u68 Z590 68),(R Z5220 u87 87),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1441 u96 96),Z6577,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2412,Z7367,Z2412,Z2412⟩,Z3465⟩,⟨⟨(R u65 Z849 65),Z5428,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1706 u113 113),Z6921,(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨(R u53 Z2731 53),(R Z7627 u110 110),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3739,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z940,Z5477,Z940,Z940⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z6955 u110 110),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u53 Z2763 53),Z7688,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4261 u32 32) u96 96),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1128,(R (R Z5629 u32 32) u96 96),Z1128,Z1128⟩,⟨(R u57 Z2089 57),Z7107,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z2973 121)⟩,⟨⟨(R Z461 u14 14),Z4717,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1341,Z5807,Z1341,Z1341⟩,⟨Z2236,Z7248,Z2236,Z2236⟩,Z3254⟩,⟨⟨(R u78 Z683 78),(R (R Z5265 u87 87) u103 103),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1495,Z6780,Z1495,Z1495⟩,⟨(R u112 (R Z2502 u110 110) 112),Z7431,(R u112 (R Z2502 u110 110) 112),(R u112 (R Z2502 u110 110) 112)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3827,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z987 4),(R (R Z5520 u32 32) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1905 117),Z6982,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2817 53),(R Z7727 u110 110),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z270,(R (R Z4422 u32 32) u96 96),Z270,Z270⟩,⟨Z1224,(R Z5661 u103 103),Z1224,Z1224⟩,⟨Z2136,Z7138,Z2136,Z2136⟩,(R u57 Z3011 57)⟩,⟨⟨Z522,(R (R Z5115 u32 32) u96 96),Z522,Z522⟩,⟨Z1378,Z5989,Z1378,Z1378⟩,⟨(R u112 Z2274 112),(R Z7279 u110 110),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3319⟩,⟨⟨(R u15 Z709 15),(R (R Z5314 u32 32) u96 96),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u78 Z1545 78),Z6856,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R Z2635 u52 52),(R Z7464 u110 110),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3591⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3877,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1043 53),Z5585,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1954,Z7009,Z1954,Z1954⟩,⟨(R u116 Z2897 116),(R Z7778 u110 110),(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4461 u32 32) u96 96),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1274 121),Z5707,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2177,(R Z7184 u110 110),Z2177,Z2177⟩,(R u64 Z3071 64)⟩,⟨⟨(R u4 Z561 4),Z5161,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1409,Z6456,Z1409,Z1409⟩,⟨Z2336,Z7337,Z2336,Z2336⟩,Z3375⟩,⟨⟨(R u15 Z725 15),Z5361,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R (R Z1602 u79 79) u96 96),Z6904,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R u116 (R u114 Z2705 114) 116),(R Z7561 u110 110),(R u116 (R u114 Z2705 114) 116),(R u116 (R u114 Z2705 114) 116)⟩,Z3647⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4156,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1108,(R (R (R Z5606 u32 32) u96 96) u103 103),Z1108,Z1108⟩,⟨Z1998,Z7062,Z1998,Z1998⟩,⟨(R u121 Z2930 121),(R Z7843 u110 110),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z387,(R Z4548 u103 103),Z387,Z387⟩,⟨Z1315,(R Z5749 u103 103),Z1315,Z1315⟩,⟨Z2212,Z7220,Z2212,Z2212⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u15 Z611 15),(R Z5232 u87 87),(R u15 Z611 15),(R u15 Z611 15)⟩,⟨(R Z1445 u96 96),Z6719,(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R u15 Z2416 15),Z7399,(R u15 Z2416 15),(R u15 Z2416 15)⟩,Z3471⟩,⟨⟨Z885,(R (R (R Z5432 u32 32) u96 96) u103 103),Z885,Z885⟩,⟨(R Z1735 u50 50),Z6925,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u117 Z2737 117),Z7640,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3763,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z958,Z5486,Z958,Z958⟩,⟨(R Z1817 u103 103),Z6964,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u117 Z2783 117),Z7699,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4318 u32 32) u96 96),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1146,(R (R Z5644 u32 32) u96 96),Z1146,Z1146⟩,⟨(R u57 Z2100 57),Z7112,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u121 (R u114 Z2977 114) 121)⟩,⟨⟨(R u78 Z472 78),Z4731,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1358,Z5815,Z1358,Z1358⟩,⟨Z2240,(R Z7253 u110 110),Z2240,Z2240⟩,(R Z3258 u128 128)⟩,⟨⟨(R u78 Z690 78),(R Z5277 u87 87),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1499,(R Z6789 u110 110),Z1499,Z1499⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7438,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3568⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3835,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u116 (R u68 Z1006 68) 116),(R Z5540 u103 103),(R u116 (R u68 Z1006 68) 116),(R u116 (R u68 Z1006 68) 116)⟩,⟨(R Z1919 u103 103),(R Z6988 u110 110),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u53 Z2821 53),Z7742,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u15 Z296 15),(R (R Z4430 u32 32) u96 96),(R u15 Z296 15),(R u15 Z296 15)⟩,⟨(R (R Z1232 u87 87) u96 96),Z5669,(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨Z2147,Z7158,Z2147,Z2147⟩,(R u57 Z3015 57)⟩,⟨⟨(R Z540 u79 79),(R (R Z5119 u32 32) u96 96),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1387,Z6065,Z1387,Z1387⟩,⟨Z2284,Z7295,Z2284,Z2284⟩,Z3331⟩,⟨⟨(R u15 Z713 15),(R (R Z5340 u32 32) u96 96),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1564,(R Z6878 u110 110),Z1564,Z1564⟩,⟨(R u116 Z2647 116),(R Z7479 u110 110),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3596⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3882,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u117 Z1067 117),(R (R Z5589 u32 32) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1969,(R Z7018 u110 110),Z1969,Z1969⟩,⟨(R Z2909 u128 128),Z7797,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4465 u32 32) u96 96),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1280 121),(R Z5720 u103 103),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2184 u110 110),Z7192,(R Z2184 u110 110),(R Z2184 u110 110)⟩,(R u116 Z3092 116)⟩,⟨⟨(R u68 Z574 68),(R (R Z5197 u87 87) u103 103),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1420 u32 32),(R Z6517 u110 110),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R Z2346 u110 110),Z7350,(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3417⟩,⟨⟨(R u15 Z731 15),Z5388,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1659,Z6908,Z1659,Z1659⟩,⟨(R u53 Z2722 53),Z7580,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3675⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4182,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1115,(R (R Z5613 u32 32) u96 96),Z1115,Z1115⟩,⟨Z2030,Z7071,Z2030,Z2030⟩,(R u121 Z2937 121)⟩,⟨⟨(R u1 Z402 1),Z4608,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1322,Z5759,Z1322,Z1322⟩,⟨Z2219,Z7229,Z2219,Z2219⟩,(R u64 Z3172 64)⟩,⟨⟨(R u15 Z615 15),(R (R (R Z5238 u32 32) u87 87) u96 96),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1458,(R Z6727 u110 110),Z1458,Z1458⟩,⟨(R u15 Z2420 15),Z7412,(R u15 Z2420 15),(R u15 Z2420 15)⟩,Z3489⟩,⟨⟨Z892,(R (R Z5438 u32 32) u96 96),Z892,Z892⟩,⟨(R u114 Z1744 114),Z6933,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R u117 Z2744 117),Z7646,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3791,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z968 u87 87),(R (R (R Z5510 u32 32) u96 96) u103 103),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R u4 Z1831 4),Z6971,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2787 117),(R Z7708 u110 110),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z251,Z4340,Z251,Z251⟩,⟨Z1155,(R (R Z5648 u32 32) u96 96),Z1155,Z1155⟩,⟨(R u121 Z2117 121),Z7122,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 (R u114 Z2981 114) 121)⟩,⟨⟨(R u78 Z479 78),(R Z5070 u87 87),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1368,Z5833,Z1368,Z1368⟩,⟨Z2252,Z7259,Z2252,Z2252⟩,Z3263⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z5288 u87 87),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1509,Z6823,Z1509,Z1509⟩,⟨(R u116 (R u114 Z2599 114) 116),Z7444,(R u116 (R u114 Z2599 114) 116),(R u116 (R u114 Z2599 114) 116)⟩,Z3578⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3854,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1013 68),Z5556,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1938,Z6995,Z1938,Z1938⟩,⟨(R u117 Z2843 117),Z7749,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),(R (R Z4440 u32 32) u96 96),(R (R (R Z332 u79 79) u87 87) u103 103),(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨(R u57 Z1239 57),Z5684,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2154,Z7173,Z2154,Z2154⟩,(R u121 Z3029 121)⟩,⟨⟨(R Z545 u79 79),(R (R Z5125 u32 32) u96 96),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1391,Z6133,Z1391,Z1391⟩,⟨Z2299,Z7299,Z2299,Z2299⟩,Z3351⟩,⟨⟨(R u15 Z717 15),(R (R Z5344 u32 32) u96 96),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1568,Z6889,Z1568,Z1568⟩,⟨(R Z2665 u113 113),Z7506,(R Z2665 u113 113),(R Z2665 u113 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3886,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1087,(R (R Z5596 u32 32) u96 96),Z1087,Z1087⟩,⟨(R Z1974 u110 110),Z7037,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z2919 57),(R Z7804 u110 110),(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4472 u103 103),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1299,(R Z5727 u103 103),Z1299,Z1299⟩,⟨(R Z2188 u110 110),Z7197,(R Z2188 u110 110),(R Z2188 u110 110)⟩,(R Z3101 u128 128)⟩,⟨⟨(R u68 Z583 68),(R Z5204 u87 87),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1429,Z6545,Z1429,Z1429⟩,⟨Z2356,Z7359,Z2356,Z2356⟩,Z3424⟩,⟨⟨(R u112 (R u78 Z799 78) 112),(R (R Z5418 u32 32) u96 96),(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨(R u65 Z1694 65),(R Z6913 u110 110),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2726 53),Z7599,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3686⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4208 u87 87),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1120,(R (R Z5617 u32 32) u96 96),Z1120,Z1120⟩,⟨(R Z2052 u48 48),Z7076,(R Z2052 u48 48),(R Z2052 u48 48)⟩,(R u121 (R Z2945 u113 113) 121)⟩,⟨⟨(R u65 Z422 65),Z4634,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1330,Z5784,Z1330,Z1330⟩,⟨Z2223,Z7235,Z2223,Z2223⟩,(R (R Z3205 u110 110) u128 128)⟩,⟨⟨(R u78 Z633 78),(R (R (R Z5244 u32 32) u87 87) u96 96),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1472,Z6750,Z1472,Z1472⟩,⟨(R u112 Z2433 112),Z7418,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3500⟩,⟨⟨(R u114 Z899 114),(R (R Z5442 u32 32) u96 96),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨Z1765,Z6937,Z1765,Z1765⟩,⟨(R u117 Z2751 117),(R Z7656 u110 110),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3735,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z917,(R Z5455 u103 103),Z917,Z917⟩,⟨Z1789,Z6943,Z1789,Z1789⟩,⟨(R u53 Z2757 53),Z7675,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4240 u87 87),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1125,(R (R Z5624 u32 32) u96 96),Z1125,Z1125⟩,⟨(R (R Z2079 u100 100) u103 103),Z7089,(R (R Z2079 u100 100) u103 103),(R (R Z2079 u100 100) u103 103)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u65 Z431 65),Z4700,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1338,Z5792,Z1338,Z1338⟩,⟨Z2232,Z7243,Z2232,Z2232⟩,Z3211⟩,⟨⟨(R u78 Z679 78),(R Z5256 u87 87),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1481,Z6761,Z1481,Z1481⟩,⟨(R u112 Z2489 112),Z7428,(R u112 Z2489 112),(R u112 Z2489 112)⟩,Z3539⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3808,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z978 4),(R (R Z5517 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1879 53),Z6976,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2808 53),Z7720,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z264,Z4388,Z264,Z264⟩,⟨(R Z1203 u32 32),(R Z5653 u103 103),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 Z2126 121),Z7131,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z3002 57)⟩,⟨⟨(R u15 Z506 15),Z5083,(R u15 Z506 15),(R u15 Z506 15)⟩,⟨Z1375,Z5866,Z1375,Z1375⟩,⟨(R u112 Z2269 112),Z7273,(R u112 Z2269 112),(R u112 Z2269 112)⟩,(R u64 (R (R Z3287 u32 32) u48 48) 64)⟩,⟨⟨(R u15 Z706 15),(R Z5310 u87 87),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u78 Z1534 78),Z6842,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2613,Z7458,Z2613,Z2613⟩,Z3586⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3874,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1032 53),Z5582,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1945,Z7003,Z1945,Z1945⟩,⟨(R u116 Z2891 116),(R Z7759 u110 110),(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4456 u32 32) u96 96),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1268 121),Z5704,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2166,Z7180,Z2166,Z2166⟩,(R u121 Z3040 121)⟩,⟨⟨(R u4 Z555 4),Z5133,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1398,Z6361,Z1398,Z1398⟩,⟨Z2320,Z7333,Z2320,Z2320⟩,Z3359⟩,⟨⟨(R u15 Z722 15),(R (R Z5351 u32 32) u96 96),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u15 Z1573 15),Z6901,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u116 Z2699 116),(R Z7527 u110 110),(R u116 Z2699 116),(R u116 Z2699 116)⟩,Z3642⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4140 u32 32) u96 96),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1104,(R (R (R Z5603 u32 32) u96 96) u103 103),Z1104,Z1104⟩,⟨Z1986,Z7048,Z1986,Z1986⟩,⟨(R u57 Z2927 57),(R Z7827 u110 110),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4536 u103 103),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1310,(R Z5743 u103 103),Z1310,Z1310⟩,⟨Z2198,(R Z7211 u110 110),Z2198,Z2198⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u68 Z592 68),(R (R (R Z5222 u32 32) u87 87) u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1442 u96 96),(R Z6585 u110 110),(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨Z2413,Z7380,Z2413,Z2413⟩,Z3467⟩,⟨⟨(R u65 Z851 65),Z5429,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1712,Z6922,Z1712,Z1712⟩,⟨(R u53 Z2732 53),Z7633,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3741,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z941,Z5478,Z941,Z941⟩,⟨(R (R Z1814 u100 100) u103 103),Z6959,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u117 (R u114 Z2780 114) 117),Z7691,(R u117 (R u114 Z2780 114) 117),(R u117 (R u114 Z2780 114) 117)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4262 u32 32) u96 96),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1134,(R (R Z5630 u32 32) u96 96),Z1134,Z1134⟩,⟨(R u57 Z2095 57),Z7108,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 (R u114 Z2974 114) 121)⟩,⟨⟨(R Z462 u14 14),Z4724,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1346,Z5809,Z1346,Z1346⟩,⟨Z2237,Z7250,Z2237,Z2237⟩,Z3255⟩,⟨⟨(R u78 Z684 78),(R (R Z5266 u87 87) u103 103),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1496,Z6781,Z1496,Z1496⟩,⟨(R (R u112 (R Z2503 u110 110) 112) u128 128),Z7434,(R (R u112 (R Z2503 u110 110) 112) u128 128),(R (R u112 (R Z2503 u110 110) 112) u128 128)⟩,Z3548⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3828,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z999 68),(R Z5532 u103 103),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1907 117),Z6983,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2818 53),Z7736,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u78 Z274 78),(R (R Z4424 u32 32) u96 96),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R (R Z1229 u87 87) u96 96),Z5663,(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨Z2137,Z7139,Z2137,Z2137⟩,(R u57 Z3012 57)⟩,⟨⟨Z523,(R (R (R Z5116 u32 32) u96 96) u103 103),Z523,Z523⟩,⟨Z1379,Z6033,Z1379,Z1379⟩,⟨(R u112 Z2275 112),Z7280,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3321⟩,⟨⟨(R u15 Z710 15),Z5326,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u78 Z1546 78),Z6860,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2639,(R Z7470 u110 110),Z2639,Z2639⟩,Z3593⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3879,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1056 117),Z5586,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1957,Z7010,Z1957,Z1957⟩,⟨(R u116 Z2898 116),Z7782,(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4462 u32 32) u96 96),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1276 121),(R Z5713 u103 103),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2178,Z7185,Z2178,Z2178⟩,(R u116 Z3086 116)⟩,⟨⟨(R u4 Z563 4),Z5163,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1415 u32 32),(R Z6477 u110 110),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2342 u110 110),(R Z7339 u110 110),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3376⟩,⟨⟨(R u15 Z728 15),(R Z5369 u103 103),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),Z6905,(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,⟨(R u116 (R u114 Z2707 114) 116),Z7568,(R u116 (R u114 Z2707 114) 116),(R u116 (R u114 Z2707 114) 116)⟩,Z3649⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4160,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1110,(R (R (R Z5607 u32 32) u96 96) u103 103),Z1110,Z1110⟩,⟨Z2001,Z7068,Z2001,Z2001⟩,(R u121 Z2931 121)⟩,⟨⟨(R u1 Z389 1),Z4592,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1316,(R Z5750 u103 103),Z1316,Z1316⟩,⟨Z2214,Z7221,Z2214,Z2214⟩,Z3158⟩,⟨⟨(R u15 Z612 15),(R (R (R Z5235 u32 32) u87 87) u96 96),(R u15 Z612 15),(R u15 Z612 15)⟩,⟨(R Z1446 u96 96),Z6722,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u15 Z2417 15),Z7400,(R u15 Z2417 15),(R u15 Z2417 15)⟩,Z3472⟩,⟨⟨(R Z887 u50 50),(R (R Z5433 u32 32) u96 96),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R Z1736 u50 50),Z6926,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u117 Z2739 117),Z7643,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3786,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z964 u87 87),Z5506,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u4 Z1822 4),Z6965,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 (R u114 Z2784 114) 117),(R Z7701 u110 110),(R u117 (R u114 Z2784 114) 117),(R u117 (R u114 Z2784 114) 117)⟩⟩,⟨⟨Z228,(R (R Z4320 u32 32) u96 96),Z228,Z228⟩,⟨Z1151,(R (R Z5645 u32 32) u96 96),Z1151,Z1151⟩,⟨(R u57 Z2102 57),(R Z7114 u110 110),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u78 Z473 78),(R Z5057 u87 87),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1363,Z5816,Z1363,Z1363⟩,⟨Z2241,Z7254,Z2241,Z2241⟩,(R Z3259 u128 128)⟩,⟨⟨(R u78 Z692 78),(R Z5281 u87 87),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1500,Z6800,Z1500,Z1500⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7439,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3574⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3837,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1008 68),Z5542,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1924,Z6989,Z1924,Z1924⟩,⟨(R u53 Z2822 53),Z7743,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u15 Z301 15),(R (R Z4432 u32 32) u96 96),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R (R Z1233 u87 87) u96 96),Z5672,(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨Z2148,(R Z7159 u110 110),Z2148,Z2148⟩,(R u121 Z3026 121)⟩,⟨⟨(R Z541 u79 79),(R (R Z5122 u32 32) u96 96),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1388,Z6069,Z1388,Z1388⟩,⟨(R u112 Z2287 112),Z7296,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3337⟩,⟨⟨(R u15 Z714 15),(R (R (R Z5341 u32 32) u96 96) u103 103),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u15 Z1565 15),Z6884,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u116 Z2648 116),(R Z7483 u110 110),(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3613⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3883,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u117 Z1069 117),(R (R Z5590 u32 32) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1971 u110 110),Z7019,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u57 Z2916 57),(R Z7799 u110 110),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4466 u32 32) u96 96),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1282,(R Z5721 u103 103),Z1282,Z1282⟩,⟨(R Z2185 u110 110),Z7193,(R Z2185 u110 110),(R Z2185 u110 110)⟩,(R u116 Z3093 116)⟩,⟨⟨(R u68 Z577 68),(R Z5199 u87 87),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1422,Z6533,Z1422,Z1422⟩,⟨Z2347,Z7353,Z2347,Z2347⟩,Z3418⟩,⟨⟨Z758,Z5395,Z758,Z758⟩,⟨(R u1 Z1663 1),Z6909,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2723 53),Z7582,(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3682⟩⟩,⟨⟨⟨(R (R u68 Z174 68) u100 100),Z4184,(R (R u68 Z174 68) u100 100),(R (R u68 Z174 68) u100 100)⟩,⟨Z1116,(R (R Z5614 u32 32) u96 96),Z1116,Z1116⟩,⟨Z2033,Z7072,Z2033,Z2033⟩,(R u121 Z2938 121)⟩,⟨⟨(R u65 Z415 65),Z4612,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1325,Z5766,Z1325,Z1325⟩,⟨Z2220,Z7230,Z2220,Z2220⟩,(R u64 Z3173 64)⟩,⟨⟨Z619,(R (R (R Z5239 u32 32) u87 87) u96 96),Z619,Z619⟩,⟨Z1469,Z6728,Z1469,Z1469⟩,⟨(R u15 Z2421 15),Z7414,(R u15 Z2421 15),(R u15 Z2421 15)⟩,Z3493⟩,⟨⟨(R u114 Z894 114),(R (R Z5439 u32 32) u96 96),(R u114 Z894 114),(R u114 Z894 114)⟩,⟨(R u114 Z1746 114),Z6934,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R u117 Z2745 117),Z7647,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3801,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z969 u87 87),(R (R Z5511 u32 32) u96 96),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u4 Z1833 4),Z6972,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2788 117),Z7712,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z254 u14 14),Z4352,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1182,(R (R Z5649 u32 32) u96 96),Z1182,Z1182⟩,⟨(R u121 Z2119 121),Z7123,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z2982 121)⟩,⟨⟨Z482,(R (R Z5075 u32 32) u96 96),Z482,Z482⟩,⟨Z1370,Z5834,Z1370,Z1370⟩,⟨(R Z2264 u48 48),Z7260,(R Z2264 u48 48),(R Z2264 u48 48)⟩,(R u64 Z3265 64)⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R Z5303 u87 87),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1518,(R Z6825 u110 110),Z1518,Z1518⟩,⟨(R u116 (R u114 Z2600 114) 116),Z7446,(R u116 (R u114 Z2600 114) 116),(R u116 (R u114 Z2600 114) 116)⟩,Z3579⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3861,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u116 (R u68 Z1015 68) 116),Z5557,(R u116 (R u68 Z1015 68) 116),(R u116 (R u68 Z1015 68) 116)⟩,⟨Z1939,(R Z6997 u110 110),Z1939,Z1939⟩,⟨(R (R Z2857 u87 87) u103 103),Z7751,(R (R Z2857 u87 87) u103 103),(R (R Z2857 u87 87) u103 103)⟩⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),(R (R Z4450 u32 32) u96 96),(R (R (R Z333 u79 79) u87 87) u103 103),(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨(R u57 Z1242 57),Z5685,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2157,Z7176,Z2157,Z2157⟩,(R u121 Z3036 121)⟩,⟨⟨Z546,(R (R Z5126 u32 32) u96 96),Z546,Z546⟩,⟨Z1392,Z6193,Z1392,Z1392⟩,⟨Z2302,Z7301,Z2302,Z2302⟩,Z3352⟩,⟨⟨(R u15 Z718 15),(R (R Z5347 u32 32) u96 96),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u15 Z1569 15),Z6890,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u116 (R u114 Z2693 114) 116),(R Z7508 u110 110),(R u116 (R u114 Z2693 114) 116),(R u116 (R u114 Z2693 114) 116)⟩,Z3635⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3889,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1088,(R (R Z5597 u32 32) u96 96),Z1088,Z1088⟩,⟨(R Z1975 u110 110),Z7038,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z2920 57),Z7805,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z371 68),Z4484,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1300,(R Z5728 u103 103),Z1300,Z1300⟩,⟨Z2189,(R Z7198 u110 110),Z2189,Z2189⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u68 Z586 68),(R (R (R Z5209 u32 32) u87 87) u96 96),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1430,Z6549,Z1430,Z1430⟩,⟨Z2365,Z7363,Z2365,Z2365⟩,Z3425⟩,⟨⟨(R u1 Z814 1),(R Z5420 u103 103),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1698 65),Z6914,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2727 53),Z7600,(R u53 Z2727 53),(R u53 Z2727 53)⟩,Z3688⟩⟩,⟨⟨⟨(R u1 Z181 1),(R (R Z4212 u87 87) u103 103),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1121,(R (R Z5620 u32 32) u96 96),Z1121,Z1121⟩,⟨(R Z2056 u48 48),Z7077,(R Z2056 u48 48),(R Z2056 u48 48)⟩,Z2946⟩,⟨⟨(R u65 Z424 65),Z4640,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1331,Z5785,Z1331,Z1331⟩,⟨Z2224,Z7238,Z2224,Z2224⟩,(R Z3206 u128 128)⟩,⟨⟨(R u78 Z634 78),(R (R (R Z5245 u32 32) u87 87) u96 96),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1473,Z6752,Z1473,Z1473⟩,⟨Z2439,(R Z7419 u110 110),Z2439,Z2439⟩,Z3505⟩,⟨⟨Z901,Z5446,Z901,Z901⟩,⟨Z1770,Z6938,Z1770,Z1770⟩,⟨(R u117 (R Z2752 u113 113) 117),Z7661,(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3737,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z926,(R Z5461 u103 103),Z926,Z926⟩,⟨Z1791,Z6948,Z1791,Z1791⟩,⟨(R u53 Z2761 53),(R Z7678 u110 110),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4244 u87 87),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1126,(R (R Z5627 u32 32) u96 96),Z1126,Z1126⟩,⟨Z2083,Z7095,Z2083,Z2083⟩,(R u57 Z2953 57)⟩,⟨⟨Z436,Z4704,Z436,Z436⟩,⟨Z1339,Z5794,Z1339,Z1339⟩,⟨Z2233,(R Z7244 u110 110),Z2233,Z2233⟩,(R u64 Z3221 64)⟩,⟨⟨(R u78 Z680 78),(R (R Z5263 u87 87) u103 103),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1485,Z6767,Z1485,Z1485⟩,⟨(R u112 Z2498 112),Z7429,(R u112 Z2498 112),(R u112 Z2498 112)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3809,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z982 4),(R (R Z5518 u32 32) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 Z1885 53),(R Z6978 u110 110),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2809 53),(R Z7723 u110 110),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u78 Z268 78),Z4406,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R Z1208 u32 32),(R Z5655 u103 103),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u121 Z2128 121),Z7132,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z3003 57)⟩,⟨⟨(R u15 Z512 15),(R (R Z5089 u32 32) u96 96),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1376,Z5872,Z1376,Z1376⟩,⟨Z2271,(R Z7274 u110 110),Z2271,Z2271⟩,(R u64 (R (R Z3289 u32 32) u48 48) 64)⟩,⟨⟨(R u15 Z707 15),(R Z5311 u87 87),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u78 Z1536 78),Z6845,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2633,Z7462,Z2633,Z2633⟩,Z3587⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3875,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1038 53),Z5583,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1948,(R Z7005 u110 110),Z1948,Z1948⟩,⟨(R u116 Z2892 116),Z7760,(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4458 u32 32) u96 96),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 Z1270 121),Z5705,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2171,Z7181,Z2171,Z2171⟩,(R u121 Z3041 121)⟩,⟨⟨(R u4 Z557 4),Z5134,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1403,Z6409,Z1403,Z1403⟩,⟨Z2321,Z7334,Z2321,Z2321⟩,Z3372⟩,⟨⟨(R u15 Z723 15),Z5353,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1592,Z6902,Z1592,Z1592⟩,⟨(R u116 Z2701 116),(R Z7553 u110 110),(R u116 Z2701 116),(R u116 Z2701 116)⟩,Z3644⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4144,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1105,(R (R (R Z5604 u32 32) u96 96) u103 103),Z1105,Z1105⟩,⟨Z1988,Z7053,Z1988,Z1988⟩,⟨(R u57 Z2928 57),(R Z7833 u110 110),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4540 u103 103),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1311,(R Z5745 u103 103),Z1311,Z1311⟩,⟨Z2207,Z7216,Z2207,Z2207⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z595,(R (R Z5224 u87 87) u103 103),Z595,Z595⟩,⟨(R Z1443 u96 96),Z6589,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u15 Z2414 15),(R Z7384 u110 110),(R u15 Z2414 15),(R u15 Z2414 15)⟩,Z3469⟩,⟨⟨(R Z859 u113 113),Z5430,(R Z859 u113 113),(R Z859 u113 113)⟩,⟨Z1717,Z6923,Z1717,Z1717⟩,⟨(R u53 Z2735 53),Z7637,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3745,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z943,Z5479,Z943,Z943⟩,⟨(R Z1815 u100 100),Z6960,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u117 Z2781 117),(R Z7693 u110 110),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4263 u32 32) u96 96),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1135,(R (R Z5631 u32 32) u96 96),Z1135,Z1135⟩,⟨(R u57 Z2097 57),Z7109,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u121 Z2975 121)⟩,⟨⟨Z464,Z4728,Z464,Z464⟩,⟨Z1347,Z5812,Z1347,Z1347⟩,⟨Z2238,Z7251,Z2238,Z2238⟩,Z3256⟩,⟨⟨(R u78 Z686 78),(R (R Z5267 u87 87) u103 103),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1497,Z6782,Z1497,Z1497⟩,⟨(R (R u112 (R Z2504 u110 110) 112) u128 128),Z7435,(R (R u112 (R Z2504 u110 110) 112) u128 128),(R (R u112 (R Z2504 u110 110) 112) u128 128)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3830,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1002 68),(R Z5538 u103 103),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1914 117),Z6985,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2819 53),(R Z7737 u110 110),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z277,(R (R (R Z4426 u32 32) u96 96) u103 103),Z277,Z277⟩,⟨(R (R Z1230 u87 87) u96 96),Z5664,(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,⟨Z2143,Z7142,Z2143,Z2143⟩,(R u57 Z3013 57)⟩,⟨⟨Z529,(R (R Z5117 u32 32) u96 96),Z529,Z529⟩,⟨Z1381,Z6053,Z1381,Z1381⟩,⟨(R u112 Z2280 112),(R Z7283 u110 110),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3323⟩,⟨⟨(R u15 Z711 15),(R (R Z5327 u32 32) u96 96),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R Z1548 u96 96),(R Z6865 u110 110),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u116 Z2645 116),Z7471,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3594⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3880,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1058 117),(R (R (R Z5587 u32 32) u96 96) u103 103),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1963,Z7013,Z1963,Z1963⟩,⟨Z2901,(R Z7783 u110 110),Z2901,Z2901⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4463 u32 32) u96 96),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1277 121),(R Z5715 u103 103),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2182,Z7190,Z2182,Z2182⟩,(R u116 Z3087 116)⟩,⟨⟨(R u4 Z564 4),Z5183,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1418,Z6493,Z1418,Z1418⟩,⟨(R Z2344 u110 110),Z7343,(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3412⟩,⟨⟨(R u15 Z729 15),(R Z5371 u103 103),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u96 96),Z6906,(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96)⟩,⟨(R u116 Z2710 116),(R Z7574 u110 110),(R u116 Z2710 116),(R u116 Z2710 116)⟩,Z3651⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4172,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1113,(R (R Z5608 u32 32) u96 96),Z1113,Z1113⟩,⟨Z2002,Z7069,Z2002,Z2002⟩,(R u121 Z2933 121)⟩,⟨⟨(R u1 Z392 1),Z4604,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1317,(R Z5752 u103 103),Z1317,Z1317⟩,⟨Z2215,(R Z7223 u110 110),Z2215,Z2215⟩,(R u64 Z3170 64)⟩,⟨⟨(R u15 Z613 15),(R (R (R (R Z5236 u32 32) u87 87) u96 96) u103 103),(R u15 Z613 15),(R u15 Z613 15)⟩,⟨Z1447,Z6724,Z1447,Z1447⟩,⟨Z2418,Z7401,Z2418,Z2418⟩,Z3473⟩,⟨⟨(R Z888 u50 50),(R (R Z5434 u32 32) u96 96),(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R Z1738 u50 50),(R Z6928 u110 110),(R Z1738 u50 50),(R Z1738 u50 50)⟩,⟨(R u117 Z2740 117),Z7644,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3787,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z966 u87 87),Z5508,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u4 Z1825 4),(R Z6967 u110 110),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 (R u114 Z2785 114) 117),Z7706,(R u117 (R u114 Z2785 114) 117),(R u117 (R u114 Z2785 114) 117)⟩⟩,⟨⟨(R Z249 u14 14),Z4324,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1153,(R (R Z5646 u32 32) u96 96),Z1153,Z1153⟩,⟨(R u121 Z2112 121),Z7115,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 Z2979 121)⟩,⟨⟨Z476,(R (R (R Z5060 u32 32) u87 87) u96 96),Z476,Z476⟩,⟨Z1364,Z5828,Z1364,Z1364⟩,⟨Z2242,Z7257,Z2242,Z2242⟩,(R Z3260 u128 128)⟩,⟨⟨(R u78 Z695 78),(R Z5282 u87 87),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1505,Z6819,Z1505,Z1505⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7440 u110 110),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3575⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3839,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1010 68),Z5543,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1935,Z6992,Z1935,Z1935⟩,⟨(R u117 Z2833 117),(R Z7744 u110 110),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),(R (R Z4434 u32 32) u96 96),(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨(R Z1234 u96 96),Z5678,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2149,(R Z7163 u110 110),Z2149,Z2149⟩,(R u121 Z3027 121)⟩,⟨⟨Z543,(R (R Z5123 u32 32) u96 96),Z543,Z543⟩,⟨Z1389,(R Z6085 u110 110),Z1389,Z1389⟩,⟨(R Z2292 u100 100),Z7297,(R Z2292 u100 100),(R Z2292 u100 100)⟩,Z3339⟩,⟨⟨(R u15 Z715 15),(R (R Z5342 u32 32) u96 96),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨Z1566,Z6885,Z1566,Z1566⟩,⟨(R u116 Z2649 116),Z7501,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3620⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3884,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R Z1070 u87 87),(R (R Z5594 u32 32) u96 96),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R Z1972 u110 110),(R Z7023 u110 110),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z2917 57),Z7800,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4467 u32 32) u96 96),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1288,(R Z5723 u103 103),Z1288,Z1288⟩,⟨Z2186,Z7194,Z2186,Z2186⟩,Z3094⟩,⟨⟨(R u68 Z580 68),(R Z5200 u87 87),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1423,Z6537,Z1423,Z1423⟩,⟨Z2353,Z7355,Z2353,Z2353⟩,Z3420⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),Z5408,(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨(R u65 Z1689 65),Z6910,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2724 53),(R Z7584 u110 110),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3683⟩⟩,⟨⟨⟨Z175,(R (R (R Z4202 u32 32) u87 87) u96 96),Z175,Z175⟩,⟨Z1117,(R (R Z5615 u32 32) u96 96),Z1117,Z1117⟩,⟨Z2034,Z7074,Z2034,Z2034⟩,(R u121 Z2940 121)⟩,⟨⟨(R u65 Z418 65),Z4616,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1328,Z5779,Z1328,Z1328⟩,⟨Z2221,Z7232,Z2221,Z2221⟩,(R u64 Z3174 64)⟩,⟨⟨(R u78 Z631 78),(R (R (R Z5242 u32 32) u87 87) u96 96),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1470,Z6733,Z1470,Z1470⟩,⟨(R u112 Z2428 112),Z7415,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3495⟩,⟨⟨Z895,(R (R Z5440 u32 32) u96 96),Z895,Z895⟩,⟨(R u114 Z1755 114),Z6935,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R u117 Z2749 117),(R Z7648 u110 110),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3803,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z970,(R (R Z5512 u32 32) u96 96),Z970,Z970⟩,⟨(R u4 Z1836 4),Z6973,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2789 117),Z7713,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u78 Z256 78),Z4364,(R u78 Z256 78),(R u78 Z256 78)⟩,⟨Z1186,(R (R Z5650 u32 32) u96 96),Z1186,Z1186⟩,⟨(R u121 Z2121 121),(R Z7124 u110 110),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z2999⟩,⟨⟨(R u78 Z485 78),(R Z5077 u103 103),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1372,Z5835,Z1372,Z1372⟩,⟨Z2266,(R Z7261 u110 110),Z2266,Z2266⟩,(R u64 Z3266 64)⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z5305 u87 87),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1531,Z6831,Z1531,Z1531⟩,⟨(R u116 (R u114 Z2601 114) 116),(R Z7449 u110 110),(R u116 (R u114 Z2601 114) 116),(R u116 (R u114 Z2601 114) 116)⟩,Z3582⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3866,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u116 (R u68 Z1016 68) 116),Z5558,(R u116 (R u68 Z1016 68) 116),(R u116 (R u68 Z1016 68) 116)⟩,⟨Z1942,Z6998,Z1942,Z1942⟩,⟨Z2859,Z7754,Z2859,Z2859⟩⟩,⟨⟨Z334,(R (R Z4452 u32 32) u96 96),Z334,Z334⟩,⟨(R u57 Z1248 57),Z5698,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2159,Z7177,Z2159,Z2159⟩,(R u121 Z3037 121)⟩,⟨⟨(R u4 Z548 4),(R Z5127 u103 103),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1393,Z6197,Z1393,Z1393⟩,⟨Z2316,(R Z7303 u110 110),Z2316,Z2316⟩,Z3353⟩,⟨⟨(R u15 Z719 15),(R (R Z5348 u32 32) u96 96),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u15 Z1570 15),Z6892,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R u116 (R u114 Z2694 114) 116),Z7516,(R u116 (R u114 Z2694 114) 116),(R u116 (R u114 Z2694 114) 116)⟩,Z3637⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3891,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1090,(R (R (R Z5598 u32 32) u96 96) u103 103),Z1090,Z1090⟩,⟨(R Z1976 u110 110),Z7042,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u57 Z2922 57),(R Z7812 u110 110),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4496,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1302,(R Z5729 u103 103),Z1302,Z1302⟩,⟨Z2191,Z7199,Z2191,Z2191⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u68 Z587 68),(R Z5210 u87 87),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1435,(R Z6553 u110 110),Z1435,Z1435⟩,⟨(R (R Z2370 u14 14) u48 48),Z7364,(R (R Z2370 u14 14) u48 48),(R (R Z2370 u14 14) u48 48)⟩,Z3427⟩,⟨⟨(R u65 Z840 65),Z5422,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1700 65),Z6917,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2728 53),(R Z7601 u110 110),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z182 1),(R Z4220 u87 87),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1122,(R (R Z5621 u32 32) u96 96),Z1122,Z1122⟩,⟨(R u112 Z2070 112),(R Z7078 u110 110),(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u65 Z427 65),Z4644,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1335,Z5786,Z1335,Z1335⟩,⟨Z2225,Z7239,Z2225,Z2225⟩,(R (R Z3207 u110 110) u128 128)⟩,⟨⟨(R u78 Z635 78),(R (R (R Z5246 u32 32) u87 87) u96 96),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1474,Z6753,Z1474,Z1474⟩,⟨(R (R Z2453 u79 79) u103 103),Z7423,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,Z3506⟩,⟨⟨(R u114 Z903 114),Z5449,(R u114 Z903 114),(R u114 Z903 114)⟩,⟨Z1776,Z6940,Z1776,Z1776⟩,⟨Z2753,(R Z7663 u110 110),Z2753,Z2753⟩,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3738,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z935,(R Z5462 u103 103),Z935,Z935⟩,⟨Z1805,Z6953,Z1805,Z1805⟩,⟨(R u53 Z2762 53),(R Z7682 u110 110),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4248 u87 87),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1127,(R (R Z5628 u32 32) u96 96),Z1127,Z1127⟩,⟨(R u57 Z2086 57),Z7096,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z2956 57)⟩,⟨⟨Z440,Z4714,Z440,Z440⟩,⟨Z1340,Z5795,Z1340,Z1340⟩,⟨Z2234,Z7245,Z2234,Z2234⟩,Z3237⟩,⟨⟨(R u78 Z681 78),(R (R Z5264 u87 87) u103 103),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1487,(R Z6775 u110 110),Z1487,Z1487⟩,⟨(R (R u112 (R Z2501 u110 110) 112) u128 128),(R Z7430 u110 110),(R (R u112 (R Z2501 u110 110) 112) u128 128),(R (R u112 (R Z2501 u110 110) 112) u128 128)⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3823,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z984 4),(R (R Z5519 u32 32) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1903 117),Z6979,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2810 53),Z7724,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u78 Z269 78),Z4408,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1221,(R Z5659 u103 103),Z1221,Z1221⟩,⟨Z2131,(R Z7133 u110 110),Z2131,Z2131⟩,(R u57 Z3010 57)⟩,⟨⟨Z517,(R (R Z5102 u32 32) u96 96),Z517,Z517⟩,⟨Z1377,Z5914,Z1377,Z1377⟩,⟨Z2272,Z7275,Z2272,Z2272⟩,Z3317⟩,⟨⟨(R u15 Z708 15),(R Z5312 u87 87),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u78 Z1543 78),Z6853,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R Z2634 u52 52),Z7463,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3589⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3876,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1041 53),Z5584,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1949,Z7006,Z1949,Z1949⟩,⟨Z2895,Z7770,Z2895,Z2895⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4460 u32 32) u96 96),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1271 121),Z5706,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2176,Z7182,Z2176,Z2176⟩,Z3052⟩,⟨⟨(R u4 Z560 4),(R Z5144 u103 103),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1404,Z6453,Z1404,Z1404⟩,⟨Z2334,Z7335,Z2334,Z2334⟩,Z3373⟩,⟨⟨(R u15 Z724 15),Z5355,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),Z6903,(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,⟨(R u116 (R u114 Z2703 114) 116),(R Z7557 u110 110),(R u116 (R u114 Z2703 114) 116),(R u116 (R u114 Z2703 114) 116)⟩,Z3645⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4148 u103 103),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1107,(R (R (R Z5605 u32 32) u96 96) u103 103),Z1107,Z1107⟩,⟨Z1995,Z7056,Z1995,Z1995⟩,⟨(R u57 Z2929 57),(R Z7837 u110 110),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z384,(R Z4544 u103 103),Z384,Z384⟩,⟨Z1313,(R Z5748 u103 103),Z1313,Z1313⟩,⟨Z2210,Z7218,Z2210,Z2210⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨Z599,(R Z5231 u87 87),Z599,Z599⟩,⟨Z1444,Z6716,Z1444,Z1444⟩,⟨Z2415,(R Z7392 u110 110),Z2415,Z2415⟩,Z3470⟩,⟨⟨Z864,(R (R Z5431 u32 32) u96 96),Z864,Z864⟩,⟨Z1734,Z6924,Z1734,Z1734⟩,⟨(R u53 Z2736 53),(R Z7639 u110 110),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3756,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z945,Z5480,Z945,Z945⟩,⟨(R (R Z1816 u100 100) u103 103),Z6962,(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨(R u117 Z2782 117),Z7694,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4264 u32 32) u96 96),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1137,(R (R Z5643 u32 32) u96 96),Z1137,Z1137⟩,⟨(R u57 Z2099 57),Z7110,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u121 Z2976 121)⟩,⟨⟨(R Z466 u14 14),Z4729,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1349,Z5813,Z1349,Z1349⟩,⟨Z2239,Z7252,Z2239,Z2239⟩,Z3257⟩,⟨⟨(R u78 Z689 78),(R Z5273 u87 87),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1498,Z6787,Z1498,Z1498⟩,⟨(R (R u112 (R Z2506 u110 110) 112) u128 128),Z7436,(R (R u112 (R Z2506 u110 110) 112) u128 128),(R (R u112 (R Z2506 u110 110) 112) u128 128)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3833,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1004 68),(R Z5539 u103 103),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1917 117),Z6986,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2820 53),Z7738,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u15 Z290 15),(R (R (R Z4428 u32 32) u96 96) u103 103),(R u15 Z290 15),(R u15 Z290 15)⟩,⟨(R Z1231 u87 87),Z5667,(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2145,Z7146,Z2145,Z2145⟩,(R u57 Z3014 57)⟩,⟨⟨Z535,(R (R Z5118 u32 32) u96 96),Z535,Z535⟩,⟨Z1384,Z6061,Z1384,Z1384⟩,⟨(R u112 Z2281 112),(R Z7287 u110 110),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3325⟩,⟨⟨(R u15 Z712 15),Z5339,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1553,Z6871,Z1553,Z1553⟩,⟨(R u116 Z2646 116),(R Z7475 u110 110),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3595⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3881,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1059 117),(R (R Z5588 u32 32) u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1966,Z7016,Z1966,Z1966⟩,⟨(R u116 Z2904 116),(R Z7791 u110 110),(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4464 u32 32) u96 96),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 Z1279 121),(R Z5717 u103 103),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2183 u110 110),Z7191,(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3088⟩,⟨⟨(R u4 Z566 4),(R (R (R Z5195 u32 32) u87 87) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1419 u32 32),Z6497,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R Z2345 u110 110),(R Z7349 u110 110),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3413⟩,⟨⟨(R u15 Z730 15),Z5386,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z1605 u79 79) u87 87),Z6907,(R (R Z1605 u79 79) u87 87),(R (R Z1605 u79 79) u87 87)⟩,⟨(R u116 (R Z2717 u100 100) 116),Z7579,(R u116 (R Z2717 u100 100) 116),(R u116 (R Z2717 u100 100) 116)⟩,Z3671⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4174,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1114,(R (R Z5609 u32 32) u96 96),Z1114,Z1114⟩,⟨Z2003,Z7070,Z2003,Z2003⟩,(R u121 Z2934 121)⟩,⟨⟨(R u1 Z398 1),Z4606,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1320,Z5757,Z1320,Z1320⟩,⟨Z2216,Z7228,Z2216,Z2216⟩,(R u64 Z3171 64)⟩,⟨⟨(R u15 Z614 15),(R (R (R Z5237 u32 32) u87 87) u96 96),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨Z1452,Z6725,Z1452,Z1452⟩,⟨(R u15 Z2419 15),Z7405,(R u15 Z2419 15),(R u15 Z2419 15)⟩,Z3488⟩,⟨⟨Z891,(R (R Z5435 u32 32) u96 96),Z891,Z891⟩,⟨Z1743,Z6929,Z1743,Z1743⟩,⟨(R u117 Z2741 117),Z7645,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3789,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z967,(R (R Z5509 u32 32) u96 96),Z967,Z967⟩,⟨(R u4 Z1827 4),Z6968,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 (R u114 Z2786 114) 117),Z7707,(R u117 (R u114 Z2786 114) 117),(R u117 (R u114 Z2786 114) 117)⟩⟩,⟨⟨(R Z250 u14 14),Z4336,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1154,(R (R Z5647 u32 32) u96 96),Z1154,Z1154⟩,⟨(R u121 Z2115 121),Z7120,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 (R u114 Z2980 114) 121)⟩,⟨⟨(R u78 Z478 78),(R Z5069 u87 87),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1367,Z5830,Z1367,Z1367⟩,⟨Z2245,Z7258,Z2245,Z2245⟩,(R Z3261 u128 128)⟩,⟨⟨(R u78 Z699 78),(R Z5283 u87 87),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1507,Z6821,Z1507,Z1507⟩,⟨(R u116 (R u114 Z2598 114) 116),Z7441,(R u116 (R u114 Z2598 114) 116),(R u116 (R u114 Z2598 114) 116)⟩,Z3577⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3840,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u116 (R u68 Z1012 68) 116),Z5555,(R u116 (R u68 Z1012 68) 116),(R u116 (R u68 Z1012 68) 116)⟩,⟨Z1937,Z6994,Z1937,Z1937⟩,⟨(R u117 Z2834 117),Z7745,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R (R Z4436 u32 32) u96 96),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1235,Z5682,Z1235,Z1235⟩,⟨Z2151,(R Z7167 u110 110),Z2151,Z2151⟩,(R u121 Z3028 121)⟩,⟨⟨(R Z544 u79 79),(R (R Z5124 u32 32) u96 96),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1390,Z6129,Z1390,Z1390⟩,⟨Z2295,Z7298,Z2295,Z2295⟩,Z3341⟩,⟨⟨(R u15 Z716 15),(R (R Z5343 u32 32) u96 96),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u15 Z1567 15),Z6886,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2659,Z7502,Z2659,Z2659⟩,Z3632⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3885,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1076,(R (R Z5595 u32 32) u96 96),Z1076,Z1076⟩,⟨Z1973,(R Z7031 u110 110),Z1973,Z1973⟩,⟨(R u57 Z2918 57),Z7803,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4468 u32 32) u96 96),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1294,(R Z5724 u103 103),Z1294,Z1294⟩,⟨(R Z2187 u110 110),Z7196,(R Z2187 u110 110),(R Z2187 u110 110)⟩,(R u116 Z3098 116)⟩,⟨⟨(R u68 Z581 68),(R Z5203 u87 87),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1424,Z6541,Z1424,Z1424⟩,⟨Z2354,Z7356,Z2354,Z2354⟩,Z3422⟩,⟨⟨(R u112 (R u78 Z797 78) 112),Z5410,(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,⟨(R u65 Z1692 65),Z6911,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2725 53),(R Z7593 u110 110),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R (R Z4204 u32 32) u87 87) u96 96),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1119,(R (R Z5616 u32 32) u96 96),Z1119,Z1119⟩,⟨Z2042,Z7075,Z2042,Z2042⟩,(R u121 Z2944 121)⟩,⟨⟨(R u65 Z421 65),Z4632,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1329,Z5781,Z1329,Z1329⟩,⟨Z2222,(R Z7234 u110 110),Z2222,Z2222⟩,Z3183⟩,⟨⟨(R u78 Z632 78),(R (R (R Z5243 u32 32) u87 87) u96 96),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1471,Z6740,Z1471,Z1471⟩,⟨(R u112 Z2430 112),Z7417,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3498⟩,⟨⟨(R u114 Z897 114),(R (R Z5441 u32 32) u96 96),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R Z1760 u100 100),Z6936,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u117 Z2750 117),Z7649,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3805,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z973 4),(R (R Z5513 u32 32) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1871,Z6974,Z1871,Z1871⟩,⟨Z2806,Z7715,Z2806,Z2806⟩⟩,⟨⟨(R u78 Z262 78),(R (R Z4370 u32 32) u96 96),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1192,(R (R Z5651 u32 32) u96 96),Z1192,Z1192⟩,⟨(R u121 Z2123 121),Z7128,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z3000 57)⟩,⟨⟨Z490,Z5079,Z490,Z490⟩,⟨Z1373,Z5837,Z1373,Z1373⟩,⟨(R Z2267 u48 48),Z7262,(R Z2267 u48 48),(R Z2267 u48 48)⟩,(R u64 Z3269 64)⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z5308 u87 87),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u78 Z1532 78),Z6833,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u116 (R u114 Z2602 114) 116),Z7453,(R u116 (R u114 Z2602 114) 116),(R u116 (R u114 Z2602 114) 116)⟩,Z3583⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3868,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1023,Z5562,Z1023,Z1023⟩,⟨Z1943,Z7001,Z1943,Z1943⟩,⟨(R u64 Z2879 64),(R Z7755 u110 110),(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4453 u32 32) u96 96),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u57 Z1254 57),Z5700,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2161,Z7178,Z2161,Z2161⟩,(R u121 Z3038 121)⟩,⟨⟨(R u4 Z551 4),Z5129,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1394,Z6253,Z1394,Z1394⟩,⟨Z2318,Z7304,Z2318,Z2318⟩,Z3355⟩,⟨⟨(R u15 Z720 15),(R (R Z5349 u32 32) u96 96),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1571,Z6895,Z1571,Z1571⟩,⟨(R u116 (R u114 Z2696 114) 116),(R Z7518 u110 110),(R u116 (R u114 Z2696 114) 116),(R u116 (R u114 Z2696 114) 116)⟩,Z3639⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3892,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1101,(R (R (R Z5599 u32 32) u96 96) u103 103),Z1101,Z1101⟩,⟨Z1982,Z7044,Z1982,Z1982⟩,⟨(R u57 Z2925 57),(R Z7819 u110 110),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4520 u103 103),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1305,(R Z5730 u103 103),Z1305,Z1305⟩,⟨Z2194,Z7204,Z2194,Z2194⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u68 Z589 68),(R Z5219 u87 87),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1436,Z6557,Z1436,Z1436⟩,⟨Z2401,(R Z7366 u110 110),Z2401,Z2401⟩,Z3462⟩,⟨⟨(R u65 Z845 65),Z5423,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1703 65),Z6920,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2729 53),(R Z7623 u110 110),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4224 u87 87),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1123,(R (R Z5622 u32 32) u96 96),Z1123,Z1123⟩,⟨(R u112 Z2071 112),Z7083,(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R u57 Z2949 57)⟩,⟨⟨(R u65 Z428 65),Z4694,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1336,Z5787,Z1336,Z1336⟩,⟨Z2228,Z7241,Z2228,Z2228⟩,(R (R Z3208 u110 110) u128 128)⟩,⟨⟨Z645,(R Z5250 u87 87),Z645,Z645⟩,⟨Z1476,Z6755,Z1476,Z1476⟩,⟨(R u112 Z2485 112),Z7424,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3531⟩,⟨⟨(R u114 Z908 114),Z5451,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨Z1782,Z6941,Z1782,Z1782⟩,⟨(R u53 Z2755 53),(R Z7669 u110 110),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3732⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28569 ok28569)
