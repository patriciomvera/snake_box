import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s27492 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 3457357) (lf 855780692532379696) (lf 548871)) (node (lf 11879653541) (lf 11543412780) (lf 11879653541) (lf 11879653541)) (node (lf 8486466154191170060422) (lf 1008923970718318676) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108203214782563847118798918) (lf 720652912501719052) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 10403045515) (lf 1089564) (lf 990900775981645894) (lf 10403045515)) (node (lf 8781505959783715618958) (lf 125358150811726) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 44535523106831) (lf 1144050653250650224) (lf 44535523106831) (lf 44535523106831)) (node (lf 1957999) (lf 7231871352502177021966) (lf 1957999) (lf 1957999))) (node (node (lf 14161240211) (lf 113258624057422) (lf 14161240211) (lf 14161240211)) (node (lf 8120639543) (lf 1116987273641623596) (lf 8120639543) (lf 8120639543)) (node (lf 118761685926086) (lf 1022408385615937568) (lf 118761685926086) (lf 118761685926086)) (node (lf 136905641107641) (lf 7305631313796454940698) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1318945) (lf 1144013269854748700) (lf 1318945) (lf 1318945)) (node (lf 8523341879) (lf 1026920777310175286) (lf 8523341879) (lf 8523341879)) (node (lf 138553297944780) (lf 1022425980218163268) (lf 138553297944780) (lf 138553297944780)) (node (lf 3244303) (lf 8117396142730743578656) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597579) (lf 3391835) (lf 1044931877553291312) (lf 1597579)) (node (lf 11745452171) (lf 138550143057966) (lf 11745452171) (lf 11745452171)) (node (lf 14564270279) (lf 1117018059967332436) (lf 14564270279) (lf 14564270279)) (node (lf 136904835916005) (lf 6936804511016068513804) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 774698310208405636) (lf 12214919222) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3959857203) (lf 125358687682646) (lf 3959857203) (lf 3959857203)) (node (lf 1071970524325265550) (lf 1022435872064864268) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 7584211049) (lf 7969876223440722624526) (lf 7584211049) (lf 7584211049))) (node (node (lf 7896026202252887867526) (lf 1144037459580928096) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 94905178124558541550665770) (lf 1008901980485746734) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 136904298930377) (lf 1022420480512458788) (lf 136904298930377) (lf 136904298930377)) (node (lf 114852565098911132447113276) (lf 8117360110635189665818) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1351717) (lf 1008919572671741980) (lf 1351717) (lf 1351717)) (node (lf 4228358177) (lf 1116994970223018042) (lf 4228358177) (lf 4228358177)) (node (lf 53332690051105) (lf 124809066037336) (lf 53332690051105) (lf 53332690051105)) (node (lf 3178785) (lf 8560172043696106668064) (lf 3178785) (lf 3178785)))) (node (node (node (lf 139271) (lf 3359079) (lf 7969885255928744820796) (lf 139271)) (node (lf 97318390243469) (lf 112162400469046) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698537163) (lf 9298185951520720978006) (lf 14698537163) (lf 14698537163)) (node (lf 109412288176133264657432618) (lf 8117450174931155845132) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 927837190414786694) (lf 17046757502) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 103916265447603) (lf 139653010145376) (lf 103916265447603) (lf 103916265447603)) (node (lf 1008921229322191048) (lf 1022438071222370318) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2007219) (lf 7305631311597431685142) (lf 2007219) (lf 2007219))) (node (node (lf 14563877015) (lf 1144050653720461432) (lf 14563877015) (lf 14563877015)) (node (lf 4094124085) (lf 9371765743541136310324) (lf 4094124085) (lf 4094124085)) (node (lf 1126020867820175514) (lf 124805710594086) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 1040509) (lf 882790195668746266) (lf 1040509) (lf 1040509))) (node (node (lf 8412526040113556504708) (lf 1117010363385823260) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 401441) (lf 1144026463994544204) (lf 401441) (lf 401441)) (node (lf 123709890961617) (lf 639588119208902668) (lf 123709890961617) (lf 123709890961617)) (node (lf 3457325) (lf 7674638258362913259556) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1384593) (lf 3424627) (lf 1044939574134685758) (lf 1384593)) (node (lf 34637770711055) (lf 136351925076026) (lf 34637770711055) (lf 34637770711055)) (node (lf 121510062301381) (lf 1144037459111051360) (lf 121510062301381) (lf 121510062301381)) (node (lf 7584194661) (lf 5903651735997144842254) (lf 7584194661) (lf 7584194661))) (node (node (lf 14026940559) (lf 98964972896308) (lf 14026940559) (lf 14026940559)) (node (lf 105015777091763) (lf 7527055302971760164908) (lf 105015777091763) (lf 105015777091763)) (node (lf 51133264076869) (lf 1022405086678351898) (lf 51133264076869) (lf 51133264076869)) (node (lf 16712114357) (lf 7969840199041750106134) (lf 16712114357) (lf 16712114357))) (node (node (lf 51129505521691) (lf 15435874332) (lf 51129505521691) (lf 51129505521691)) (node (lf 68723570810909) (lf 8265123228703135580212) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332555767837) (lf 1022424879901212728) (lf 53332555767837) (lf 53332555767837)) (node (lf 3195139) (lf 8560027928508030550048) (lf 3195139) (lf 3195139))) (node (node (lf 8486322024707295297670) (lf 126451354222620) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 11953940565911115726917) (lf 9372062994310682837068) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 1859747) (lf 7305604284502109274124) (lf 1859747) (lf 1859747)) (node (lf 3350935) (lf 8117414160427787976742) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 286739) (lf 3211601) (lf 7969876242132420296752) (lf 286739)) (node (lf 15637815465) (lf 126455380754476) (lf 15637815465) (lf 15637815465)) (node (lf 4899528773) (lf 1117010363385823316) (lf 4899528773) (lf 4899528773)) (node (lf 128108608413863) (lf 738667311011233804) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 13624369291) (lf 123154228576284) (lf 990906273539784784) (lf 13624369291)) (node (lf 62125695688749) (lf 138552290541646) (lf 62125695688749) (lf 62125695688749)) (node (lf 100949364644900102929465414) (lf 1022399588180606988) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8523735143) (lf 7305703364793423233038) (lf 8523735143) (lf 8523735143))) (node (node (lf 1243022086335823890) (lf 123154362794068) (lf 1243022086335823890) (lf 1243022086335823890)) (node (lf 136901614297257) (lf 9371954890327439704108) (lf 136901614297257) (lf 136901614297257)) (node (lf 118211594469526) (lf 1022420480244023328) (lf 118211594469526) (lf 118211594469526)) (node (lf 136905573990584) (lf 720660609083113498) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 10625756950164750401552) (lf 1116994970222805020) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 69823216705583) (lf 9371927874227233570870) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825498701915) (lf 124807723860036) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227925) (lf 7969840204539308245024) (lf 3227925) (lf 3227925)))) (node (node (node (lf 7158066364012550996100) (lf 3539291) (lf 846777891324133432) (lf 7158066364012550996100)) (node (lf 26941055131685) (lf 112162266251316) (lf 26941055131685) (lf 26941055131685)) (node (lf 15638012101) (lf 1117019159478976596) (lf 15638012101) (lf 15638012101)) (node (lf 1117020816129425608) (lf 7231970430594467725324) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 918828891648401540) (lf 14362402902) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12148170915) (lf 139652339056726) (lf 12148170915) (lf 12148170915)) (node (lf 62127843434569) (lf 1044959917515800588) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129454063665) (lf 8117504219226196017166) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 204823) (lf 1035953267681312868) (lf 204823) (lf 204823)) (node (lf 94905178124557991190806554) (lf 9298122879135705120814) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1117015867454570648) (lf 1022431475628900388) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 1139548161054703804) (lf 8117396139432208695322) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10773348923201055662114) (lf 1144027563506122780) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 4228259873) (lf 9298167921729048674362) (lf 4228259873) (lf 4228259873)) (node (lf 6510338129) (lf 127558583386206) (lf 6510338129) (lf 6510338129)) (node (lf 3178789) (lf 7969930276531855818784) (lf 3178789) (lf 3178789)))) (node (node (node (lf 335897) (lf 3211625) (lf 7969930291925018607676) (lf 335897)) (node (lf 130304812884133) (lf 12214730806) (lf 130304812884133) (lf 130304812884133)) (node (lf 1679437) (lf 1144031961552912470) (lf 1679437) (lf 1679437)) (node (lf 1941707) (lf 7969930265536739541004) (lf 1941707) (lf 1941707))) (node (node (lf 2214731791) (lf 94566926385196) (lf 2214731791) (lf 2214731791)) (node (lf 134702591025317) (lf 138553766936676) (lf 134702591025317) (lf 134702591025317)) (node (lf 1008921229322158224) (lf 1022407285433204758) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1859763) (lf 6936768487716607623190) (lf 1859763) (lf 1859763))) (node (node (lf 1269787) (lf 11543085084) (lf 1269787) (lf 1269787)) (node (lf 68723570860085) (lf 9150503893848021368884) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332555817045) (lf 1022421580829409328) (lf 53332555817045) (lf 53332555817045)) (node (lf 8523751521) (lf 7969930273233320935450) (lf 8523751521) (lf 8523751521))) (node (node (lf 56628540203047) (lf 1117012562409111580) (lf 56628540203047) (lf 56628540203047)) (node (lf 13624713411) (lf 9298140910026889052236) (lf 13624713411) (lf 13624713411)) (node (lf 123709823844560) (lf 6936651388628737638412) (lf 123709823844560) (lf 123709823844560)) (node (lf 3375413) (lf 7305739405685070168100) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1646761) (lf 3449251) (lf 7969930296323065118788) (lf 1646761)) (node (lf 97318524510351) (lf 13690896460) (lf 97318524510351) (lf 97318524510351)) (node (lf 130306155323533) (lf 9150621013826612281444) (lf 130306155323533) (lf 130306155323533)) (node (lf 8389501029) (lf 7231817309306648477710) (lf 8389501029) (lf 8389501029))) (node (node (lf 11879587985) (lf 100064484524086) (lf 11879587985) (lf 11879587985)) (node (lf 101717107859607) (lf 9297942734051098345516) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762974726248130400632900) (lf 1022420479841370138) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8121147447) (lf 882787996645490710) (lf 8121147447) (lf 8121147447))) (node (node (lf 33537051025421) (lf 17046683676) (lf 33537051025421) (lf 33537051025421)) (node (lf 139100906021037) (lf 8486511179185817124916) (lf 139100906021037) (lf 139100906021037)) (node (lf 68725718556749) (lf 1044959920468590648) (lf 68725718556749) (lf 68725718556749)) (node (lf 3482023) (lf 6789194540624220913696) (lf 3482023) (lf 3482023))) (node (node (lf 3825541159) (lf 136347495825436) (lf 3825541159) (lf 3825541159)) (node (lf 1026930679425286276) (lf 1026933971449708622) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 107598678076773038304280644) (lf 693631314737446924) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3227973) (lf 7010591507102250238000) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1204357) (lf 3490133) (lf 891809489551409200) (lf 1204357)) (node (lf 3959791659) (lf 98967723868206) (lf 3959791659) (lf 3959791659)) (node (lf 5436416069) (lf 119854284357716) (lf 5436416069) (lf 5436416069)) (node (lf 62129454243941) (lf 6936768482219049484300) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 42334217805837) (lf 136348368306204) (lf 8560280160873489334360) (lf 42334217805837)) (node (lf 97318524526737) (lf 15033172052) (lf 97318524526737) (lf 97318524526737)) (node (lf 131405666967695) (lf 1022408384273760268) (lf 131405666967695) (lf 131405666967695)) (node (lf 7449731119) (lf 7674692289463813898254) (lf 7449731119) (lf 7449731119))) (node (node (lf 10256632912558071889926) (lf 139646903238740) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 833265998702641304) (lf 1144008871808729132) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 66526963769429) (lf 1022431475360464928) (lf 66526963769429) (lf 66526963769429)) (node (lf 1040507) (lf 8117315074638915878938) (lf 1040507) (lf 1040507))) (node (node (lf 15033704592) (lf 981896874993221660) (lf 15033704592) (lf 15033704592)) (node (lf 140200551833775) (lf 9150620988537844842550) (lf 140200551833775) (lf 140200551833775)) (node (lf 52232909938767) (lf 1022438074980466758) (lf 52232909938767) (lf 52232909938767)) (node (lf 3211543) (lf 7674701306558673305632) (lf 3211543) (lf 3211543)))) (node (node (node (lf 122887) (lf 3342687) (lf 7969876246530466807864) (lf 122887)) (node (lf 33538124849165) (lf 123157382692916) (lf 33538124849165) (lf 33538124849165)) (node (lf 5302231115) (lf 139646433362004) (lf 5302231115) (lf 5302231115)) (node (lf 1117020816129196200) (lf 846753702068322316) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 81605370723237347941498886) (lf 15436144742) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12282388627) (lf 136354072559706) (lf 12282388627) (lf 12282388627)) (node (lf 62128917192777) (lf 1022407284896333838) (lf 62128917192777) (lf 62128917192777)) (node (lf 974947) (lf 1044913185855619086) (lf 974947) (lf 974947))) (node (node (lf 270361) (lf 1144039658604183652) (lf 270361) (lf 270361)) (node (lf 103916399583387) (lf 9298194936729743179822) (lf 103916399583387) (lf 103916399583387)) (node (lf 1794139) (lf 1044959919126413348) (lf 1794139) (lf 1794139)) (node (lf 2089087) (lf 7969840201240773361690) (lf 2089087) (lf 2089087))) (node (node (lf 125906229436579) (lf 125351037141020) (lf 125906229436579) (lf 125906229436579)) (node (lf 4094107681) (lf 927853680941187148) (lf 4094107681) (lf 4094107681)) (node (lf 6510321745) (lf 6124958620587021942796) (lf 6510321745) (lf 6510321745)) (node (lf 3162407) (lf 8117540257918819696672) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1253511) (lf 3539307) (lf 8560262131081817030716) (lf 1253511)) (node (lf 8707655931444491223180) (lf 112162668904506) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535388872717) (lf 1026940569324912730) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958091) (lf 8117540246923703418892) (lf 1958091) (lf 1958091))) (node (node (lf 3288473613) (lf 810743599364210734) (lf 3288473613) (lf 3288473613)) (node (lf 1098979476296319140) (lf 138553901154406) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 6107619411) (lf 1022418280549646358) (lf 6107619411) (lf 6107619411)) (node (lf 8389566565) (lf 7969786155846221561878) (lf 8389566565) (lf 8389566565))) (node (node (lf 102264984453258) (lf 12482723868) (lf 102264984453258) (lf 102264984453258)) (node (lf 4094074925) (lf 1026919677798547508) (lf 4094074925) (lf 4094074925)) (node (lf 51133398294605) (lf 1130517867491098672) (lf 51133398294605) (lf 51133398294605)) (node (lf 1024121) (lf 8117540254620284813338) (lf 1024121) (lf 1024121))) (node (node (lf 88859811120685952419553286) (lf 1035951066443415580) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8338874188302428700867) (lf 9371954907919625748556) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709555343520) (lf 5903651734897633214476) (lf 123709555343520) (lf 123709555343520)) (node (lf 3178809) (lf 846766896207855652) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1812045835) (lf 3391869) (lf 990899676470018116) (lf 1812045835)) (node (lf 131404458762415) (lf 13691125836) (lf 131404458762415) (lf 131404458762415)) (node (lf 8707854109071898132676) (lf 1144039658134306916) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8389500973) (lf 6125039686479826386958) (lf 8389500973) (lf 8389500973))) (node (node (lf 1204243) (lf 112159112200268) (lf 1204243) (lf 1204243)) (node (lf 855785096552530086) (lf 9371756731943835041836) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 52232775720983) (lf 1022431474957811738) (lf 52232775720983) (lf 52232775720983)) (node (lf 7986667575) (lf 8560226081394077073430) (lf 7986667575) (lf 7986667575))) (node (node (lf 6241394717) (lf 1008901980485435420) (lf 6241394717) (lf 6241394717)) (node (lf 138551150198956) (lf 9371972909123995729972) (lf 138551150198956) (lf 138551150198956)) (node (lf 123709890977997) (lf 1022435875286089788) (lf 123709890977997) (lf 123709890977997)) (node (lf 3227913) (lf 7305703374689027883040) (lf 3227913) (lf 3227913))) (node (node (lf 7046766629) (lf 1144050653250650140) (lf 7046766629) (lf 7046766629)) (node (lf 56630687948871) (lf 963883577471844430) (lf 56630687948871) (lf 56630687948871)) (node (lf 134705812644005) (lf 6493974566855176880140) (lf 134705812644005) (lf 134705812644005)) (node (lf 3162439) (lf 8560118009296671146032) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1204359) (lf 3227993) (lf 8560226095687728234544) (lf 1204359)) (node (lf 12550774955) (lf 119858445107246) (lf 12550774955) (lf 12550774955)) (node (lf 7047094345) (lf 123152819290196) (lf 7047094345) (lf 7047094345)) (node (lf 66528037642341) (lf 7674638245168773726220) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 9887797121271134814221) (lf 11678031918) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 97318457409680) (lf 16912449620) (lf 97318457409680) (lf 97318457409680)) (node (lf 936862535504150670) (lf 1022421578413490188) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 17114718415) (lf 8560136005003482988558) (lf 17114718415) (lf 17114718415))) (node (node (lf 118207768879251) (lf 1026943869403299936) (lf 118207768879251) (lf 118207768879251)) (node (lf 1116994424628641944) (lf 8265060175009817395246) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 123709622509769) (lf 1044959918857977888) (lf 123709622509769) (lf 123709622509769)) (node (lf 2089211) (lf 7231916395095520575514) (lf 2089211) (lf 2089211))) (node (node (lf 11208532131) (lf 1144026463994478620) (lf 11208532131) (lf 11208532131)) (node (lf 139650796044462) (lf 9372080996614564446262) (lf 139650796044462) (lf 139650796044462)) (node (lf 12913288357932669026390) (lf 1022438075651555408) (lf 12913288357932669026390) (lf 12913288357932669026390)) (node (lf 3326231) (lf 8560145022098342395936) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1171591) (lf 3391845) (lf 855787289602146364) (lf 1171591)) (node (lf 103915728511147) (lf 136351522422836) (lf 103915728511147) (lf 103915728511147)) (node (lf 13758980291) (lf 9298140915524447191126) (lf 13758980291) (lf 13758980291)) (node (lf 909355) (lf 7969849200743446724620) (lf 909355) (lf 909355))) (node (node (lf 113811198713999) (lf 16644104312) (lf 113811198713999) (lf 113811198713999)) (node (lf 4094107701) (lf 126458870415456) (lf 4094107701) (lf 4094107701)) (node (lf 123709085573325) (lf 1022424877082640398) (lf 123709085573325) (lf 123709085573325)) (node (lf 679987) (lf 693636812295585814) (lf 679987) (lf 679987))) (node (node (lf 5972959257) (lf 138547391594608) (lf 5972959257) (lf 5972959257)) (node (lf 9224227824150620029082) (lf 9372080992216517935150) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 104576584816600607743361050) (lf 1022424878693253158) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 140204511707326) (lf 8117423161029972967450) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 125906229502117) (lf 138546787287068) (lf 125906229502117) (lf 125906229502117)) (node (lf 499745) (lf 1008918473160163404) (lf 499745) (lf 499745)) (node (lf 53332287299617) (lf 7305550241306580729868) (lf 53332287299617) (lf 53332287299617)) (node (lf 3309863) (lf 1044923081460269088) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1253509) (lf 3457393) (lf 891817186132803646) (lf 1253509)) (node (lf 1433647) (lf 123157785346106) (lf 1433647) (lf 1433647)) (node (lf 100344827939109294114947084) (lf 1035951067114553440) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2056395) (lf 6493929531958414721038) (lf 2056395) (lf 2056395))) (node (node (lf 5436219409) (lf 95666438012974) (lf 5436219409) (lf 5436219409)) (node (lf 34638441930775) (lf 17046683760) (lf 34638441930775) (lf 34638441930775)) (node (lf 14698569923) (lf 1022435872735952918) (lf 14698569923) (lf 14698569923)) (node (lf 7852564533) (lf 6936804516513626652694) (lf 7852564533) (lf 7852564533))) (node (node (lf 981886983751221386) (lf 14362001436) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 8389107757) (lf 1144013269855010868) (lf 8389107757) (lf 8389107757)) (node (lf 51133398229021) (lf 1044959919931719728) (lf 51133398229021) (lf 51133398229021)) (node (lf 991345) (lf 1044919782925385754) (lf 991345) (lf 991345))) (node (node (lf 6715398561535624495238) (lf 1144037459110920220) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 55531042086981) (lf 9371981929517390020684) (lf 55531042086981) (lf 55531042086981)) (node (lf 843875) (lf 6789095450437302304780) (lf 843875) (lf 843875)) (node (lf 3440955) (lf 7674638259462424887334) (lf 3440955) (lf 3440955)))) (node (node (node (lf 9597722763) (lf 3383707) (lf 8117504250012521594950) (lf 9597722763)) (node (lf 7010555477762724118670) (lf 13825114190) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8707854107422429315212) (lf 1144040757645934694) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906676909) (lf 8117288046444081840142) (lf 15906676909) (lf 15906676909))) (node (node (lf 10403111059) (lf 1135019265209892940) (lf 10403111059) (lf 10403111059)) (node (lf 855784546461073558) (lf 9371864818334892130348) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 119311441748167) (lf 124804905287706) (lf 119311441748167) (lf 119311441748167)) (node (lf 8120901689) (lf 6789122479731647971354) (lf 8120901689) (lf 8120901689))) (node (node (lf 4093878285) (lf 1026919677798285340) (lf 4093878285) (lf 4093878285)) (node (lf 4228341815) (lf 9298276004821570879540) (lf 4228341815) (lf 4228341815)) (node (lf 1135030266232520908) (lf 1022431477373730878) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3195149) (lf 8560081971703559094304) (lf 3195149) (lf 3195149))) (node (node (lf 11342766245) (lf 100067101294636) (lf 11342766245) (lf 11342766245)) (node (lf 118211393151171) (lf 9371954909019137376334) (lf 118211393151171) (lf 118211393151171)) (node (lf 8707908163813707907236) (lf 7231844329804901122060) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3293511) (lf 8117414165925346115632) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 155659) (lf 3490125) (lf 8560145030894435418160) (lf 155659)) (node (lf 12416524453) (lf 119858310889516) (lf 12416524453) (lf 12416524453)) (node (lf 8486466157489772093574) (lf 1026938369496236116) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 108203214782563847118798886) (lf 8560009903114404757516) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 11476787339) (lf 1105948) (lf 1044943972181196870) (lf 11476787339)) (node (lf 8781505959233624260750) (lf 126457662455886) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 52232238784527) (lf 1144052852273938544) (lf 52232238784527) (lf 52232238784527)) (node (lf 7584211047) (lf 7305658328797149446158) (lf 7584211047) (lf 7584211047))) (node (node (lf 945853788618670227) (lf 113258758275150) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 8120639541) (lf 1144008871808499756) (lf 8120639541) (lf 8120639541)) (node (lf 118761685926038) (lf 1022413883174158368) (lf 118761685926038) (lf 118761685926038)) (node (lf 136904835801273) (lf 7674566195271317061658) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 2214830105) (lf 1008906378532012060) (lf 2214830105) (lf 2214830105)) (node (lf 8523341871) (lf 1035927976699134006) (lf 8523341871) (lf 8523341871)) (node (lf 138553499295948) (lf 1022431477776384068) (lf 138553499295948) (lf 138553499295948)) (node (lf 3260687) (lf 828750298675085344) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1335443) (lf 3440987) (lf 7674692312553558081592) (lf 1335443)) (node (lf 12550758563) (lf 139649654702126) (lf 12550758563) (lf 12550758563)) (node (lf 15638012103) (lf 1135032458745249876) (lf 15638012103) (lf 15638012103)) (node (lf 136904835915945) (lf 7010591487311040937996) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 918813498284261508) (lf 12483354682) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3959873587) (lf 14362214486) (lf 3959873587) (lf 3959873587)) (node (lf 1712209) (lf 1022438071088152588) (lf 1712209) (lf 1712209)) (node (lf 62129856716849) (lf 882783598598979598) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 963870386017198214) (lf 1144037459110920199) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 94905178124558541550665754) (lf 95665028497454) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 136904298930329) (lf 1022421580024102948) (lf 136904298930329) (lf 136904298930329)) (node (lf 139104664395965) (lf 792718203121172506) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 55528357437477) (lf 1026933971449659420) (lf 55528357437477) (lf 55528357437477)) (node (lf 4228325425) (lf 9298122885732774887482) (lf 4228325425) (lf 4228325425)) (node (lf 53332690018385) (lf 1044959922616074328) (lf 53332690018385) (lf 53332690018385)) (node (lf 3211553) (lf 7674737335355692335136) (lf 3211553) (lf 3211553)))) (node (node (node (lf 204817) (lf 3408231) (lf 8117459208518689669180) (lf 204817)) (node (lf 103915728511117) (lf 117659958689846) (lf 103915728511117) (lf 103915728511117)) (node (lf 13893197963) (lf 9150621006130030886998) (lf 13893197963) (lf 13893197963)) (node (lf 1958125) (lf 882782499087351820) (lf 1958125) (lf 1958125))) (node (node (lf 927837190347636870) (lf 783720902088310828) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 101716973740197) (lf 126459138850916) (lf 101716973740197) (lf 101716973740197)) (node (lf 8265082710607389065360) (lf 124804099981326) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2056419) (lf 720658410059857942) (lf 2056419) (lf 2056419))) (node (node (lf 12416458905) (lf 1144052852743716988) (lf 12416458905) (lf 12416458905)) (node (lf 4094124077) (lf 8264979113515059462196) (lf 4094124077) (lf 4094124077)) (node (lf 9224362949183415074970) (lf 1044959919260631078) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 8523817073) (lf 8117459189826991996954) (lf 8523817073) (lf 8523817073))) (node (node (lf 8412526040113757855876) (lf 1135024762163740700) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 11806195463340117327904) (lf 8486466156383682871372) (lf 11806195463340117327904) (lf 11806195463340117327904)) (node (lf 123709890961569) (lf 5682272791614206427148) (lf 123709890961569) (lf 123709890961569)) (node (lf 3506477) (lf 8117360116132747804708) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1646737) (lf 3473779) (lf 7674737355146901635140) (lf 1646737)) (node (lf 91277957943850287122169894) (lf 138550948364346) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912724033677) (lf 9372063005305799114848) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389533805) (lf 6125012664882062114830) (lf 8389533805) (lf 8389533805))) (node (node (lf 10805715085) (lf 1116991672560844852) (lf 10805715085) (lf 10805715085)) (node (lf 101717107957911) (lf 783720898799976492) (lf 101717107957911) (lf 101717107957911)) (node (lf 6241853525) (lf 1022407285701640218) (lf 6241853525) (lf 6241853525)) (node (lf 16980549861) (lf 846759199626461206) (lf 16980549861) (lf 16980549861))) (node (node (lf 1946378253) (lf 917532) (lf 1946378253) (lf 1946378253)) (node (lf 68723570745373) (lf 981883682330198068) (lf 68723570745373) (lf 68723570745373)) (node (lf 68725987057741) (lf 1022431476971077688) (lf 68725987057741) (lf 68725987057741)) (node (lf 3326211) (lf 6494001599448057430048) (lf 3326211) (lf 3326211))) (node (node (lf 1384489) (lf 1117019159478976540) (lf 1384489) (lf 1384489)) (node (lf 125907840311491) (lf 9372081008709192351820) (lf 125907840311491) (lf 125907840311491)) (node (lf 1876069) (lf 7674539165976971395084) (lf 1876069) (lf 1876069)) (node (lf 3375425) (lf 846767995719483430) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 548899) (lf 3244369) (lf 8117450194722365145136) (lf 548899)) (node (lf 15637881001) (lf 11543642156) (lf 15637881001) (lf 15637881001)) (node (lf 5436416071) (lf 1135024762163740756) (lf 5436416071) (lf 5436416071)) (node (lf 1071984270166999206) (lf 6494001588452941152268) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 7453250302387237781643) (lf 123154362794012) (lf 8560280156475442823248) (lf 7453250302387237781643)) (node (lf 7583703087) (lf 139651802185806) (lf 7583703087) (lf 7583703087)) (node (lf 114912858300559) (lf 1022401787203895308) (lf 114912858300559) (lf 114912858300559)) (node (lf 7449927759) (lf 7674638246268285353998) (lf 7449927759) (lf 7449927759))) (node (node (lf 1243039678521868306) (lf 126452763508820) (lf 1243039678521868306) (lf 1243039678521868306)) (node (lf 136901614297241) (lf 9371972904725949218860) (lf 136901614297241) (lf 136901614297241)) (node (lf 1777753) (lf 1022421579755667488) (lf 1777753) (lf 1777753)) (node (lf 1121530463204868280) (lf 8560009910810986151962) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 10805772432) (lf 1135009369000722460) (lf 10805772432) (lf 10805772432)) (node (lf 105015911309487) (lf 9371954895824997842998) (lf 105015911309487) (lf 105015911309487)) (node (lf 53332690001999) (lf 1044959921273897028) (lf 53332690001999) (lf 53332690001999)) (node (lf 3277077) (lf 8117414157129253093408) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1155205) (lf 3244383) (lf 8560136028093227171896) (lf 1155205)) (node (lf 33538393350181) (lf 113261777895476) (lf 33538393350181) (lf 33538393350181)) (node (lf 14564335817) (lf 1144040757645852756) (lf 14564335817) (lf 14564335817)) (node (lf 1117020816129425576) (lf 7674692288364302270476) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 43433863553039) (lf 14630838362) (lf 43433863553039) (lf 43433863553039)) (node (lf 12148170899) (lf 123159932829786) (lf 12148170899) (lf 12148170899)) (node (lf 62128917192783) (lf 1022399588314824718) (lf 62128917192783) (lf 62128917192783)) (node (lf 7583965233) (lf 8560226076996030562318) (lf 7583965233) (lf 7583965233))) (node (node (lf 2214797335) (lf 125353251962980) (lf 2214797335) (lf 2214797335)) (node (lf 105016045559987) (lf 981880383795314734) (lf 105016045559987) (lf 105016045559987)) (node (lf 1117012018962432152) (lf 1022435873675477028) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1139548161054572732) (lf 8560117997202043240474) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 10773348927599102173218) (lf 117653516222492) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 516145) (lf 9371954898024021098554) (lf 516145) (lf 516145)) (node (lf 6510338081) (lf 5534662810227242549260) (lf 6510338081) (lf 6510338081)) (node (lf 3195173) (lf 8117504229121800667168) (lf 3195173) (lf 3195173)))) (node (node (node (lf 598057) (lf 3309929) (lf 936852082894962748) (lf 598057)) (node (lf 130304812884109) (lf 136351656640566) (lf 130304812884109) (lf 130304812884109)) (node (lf 44535388921925) (lf 1008926170815397978) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941675) (lf 8117504218126684389388) (lf 1941675) (lf 1941675))) (node (node (lf 3288473615) (lf 1116987274514333740) (lf 3288473615) (lf 3288473615)) (node (lf 846777897163571364) (lf 139653278580836) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1008921229187940496) (lf 1022408384944848918) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1728691) (lf 7231916392896497319958) (lf 1728691) (lf 1728691))) (node (node (lf 50031738724379) (lf 11677319196) (lf 50031738724379) (lf 50031738724379)) (node (lf 33539064438813) (lf 9371864822732938641460) (lf 33539064438813) (lf 33539064438813)) (node (lf 53332555817037) (lf 1022424879364341808) (lf 53332555817037) (lf 53332555817037)) (node (lf 1040497) (lf 8117504225823265783834) (lf 1040497) (lf 1040497))) (node (node (lf 88858040197222780681601030) (lf 1135026961187029020) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14161584323) (lf 9371927886321861476428) (lf 14161584323) (lf 14161584323)) (node (lf 1013430876934635680) (lf 8117243009348296425484) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3473717) (lf 7674674287159932289060) (lf 3473717) (lf 3473717)))) (node (node (node (lf 7379454317793767374980) (lf 3187075) (lf 936856480941473860) (lf 7379454317793767374980)) (node (lf 105015240155303) (lf 117661435084876) (lf 105015240155303) (lf 105015240155303)) (node (lf 130306960629957) (lf 9371981942711529554020) (lf 130306960629957) (lf 130306960629957)) (node (lf 7315693645) (lf 8117261024846317568014) (lf 7315693645) (lf 7315693645))) (node (node (lf 14027071633) (lf 1144014369836744758) (lf 14027071633) (lf 14027071633)) (node (lf 105015642841255) (lf 9371729710346070769708) (lf 105015642841255) (lf 105015642841255)) (node (lf 1761367) (lf 1022421579353014298) (lf 1761367) (lf 1761367)) (node (lf 8523800663) (lf 891795195900248086) (lf 8523800663) (lf 8523800663))) (node (node (lf 51129237069837) (lf 810742494416699420) (lf 51129237069837) (lf 51129237069837)) (node (lf 139100905971885) (lf 9298167918430513791028) (lf 139100905971885) (lf 139100905971885)) (node (lf 51132995575837) (lf 1022424880169648188) (lf 51132995575837) (lf 51132995575837)) (node (lf 3383707) (lf 6936768493214165762080) (lf 3383707) (lf 3383707))) (node (node (lf 7046766631) (lf 138546787516444) (lf 7046766631) (lf 7046766631)) (node (lf 1026932878448541828) (lf 113257214541902) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 107598678076773038304280612) (lf 8559982881516640485388) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3260741) (lf 7231952435987167510576) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1335429) (lf 3424599) (lf 8560181059691454447664) (lf 1335429)) (node (lf 3959808043) (lf 102266258800686) (lf 3959808043) (lf 3959808043)) (node (lf 5973286981) (lf 1117012562409111636) (lf 5973286981) (lf 5973286981)) (node (lf 66527500755045) (lf 7010555458514021908492) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 9887652997286160605194) (lf 139646903238684) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 797232803100295312) (lf 15301640276) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 113813078204559) (lf 1022413881831981068) (lf 113813078204559) (lf 113813078204559)) (node (lf 17114718439) (lf 7969840194643703595022) (lf 17114718439) (lf 17114718439))) (node (node (lf 10256777027746147745798) (lf 1008923973335646294) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1116994424628740264) (lf 9372062976718496792620) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 103971162662587912732344344) (lf 1022435873407041568) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1007707) (lf 6789194537325686030362) (lf 1007707) (lf 1007707))) (node (node (lf 123156108083344) (lf 1008918473160097820) (lf 123156108083344) (lf 123156108083344)) (node (lf 105015844192430) (lf 9371981917422762115126) (lf 105015844192430) (lf 105015844192430)) (node (lf 69825364451415) (lf 124807858077766) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227927) (lf 7969849211738563002400) (lf 3227927) (lf 3227927)))) (node (node (node (lf 188423) (lf 3473761) (lf 8117450199120411656248) (lf 188423)) (node (lf 90673421238059478307651620) (lf 125356405981236) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6107537483) (lf 1144050653250650196) (lf 6107537483) (lf 6107537483)) (node (lf 1117020815994978472) (lf 8560136003903971360780) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 9961593105863934074886) (lf 1089648) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 12550824099) (lf 138553095848026) (lf 12550824099) (lf 12550824099)) (node (lf 101553310987325458780586000) (lf 1022408384407977998) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974899) (lf 5903651740395191353366) (lf 974899) (lf 974899))) (node (node (lf 466969) (lf 1144039658738401380) (lf 466969) (lf 466969)) (node (lf 105015911276699) (lf 1135002771931398190) (lf 105015911276699) (lf 105015911276699)) (node (lf 52233044189211) (lf 1022413883576811558) (lf 52233044189211) (lf 52233044189211)) (node (lf 8523604031) (lf 8117414153830718210074) (lf 8523604031) (lf 8523604031))) (node (node (lf 99517413531813) (lf 126450682986524) (lf 99517413531813) (lf 99517413531813)) (node (lf 499769) (lf 9371873843126332932172) (lf 499769) (lf 499769)) (node (lf 53332555735073) (lf 6493893502061884063756) (lf 53332555735073) (lf 53332555735073)) (node (lf 3211559) (lf 972865486751203360) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1384583) (lf 3285391) (lf 8560280145480326545468) (lf 1384583)) (node (lf 8707709976289488486540) (lf 113262180548666) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 51132727140365) (lf 8486529217773582450784) (lf 51132727140365) (lf 51132727140365)) (node (lf 1958059) (lf 972854491634925580) (lf 1958059) (lf 1958059))) (node (node (lf 5435957261) (lf 918829990421299246) (lf 5435957261) (lf 5435957261)) (node (lf 1098981675319574692) (lf 139653412798566) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 14698602707) (lf 1022424877619511318) (lf 14698602707) (lf 14698602707)) (node (lf 8389566549) (lf 8117360108436166410262) (lf 8389566549) (lf 8389566549))) (node (node (lf 119857170497674) (lf 13690830876) (lf 119857170497674) (lf 119857170497674)) (node (lf 4094074909) (lf 98963563380788) (lf 4094074909) (lf 4094074909)) (node (lf 68725718605909) (lf 1022435874480783408) (lf 68725718605909) (lf 68725718605909)) (node (lf 8389533793) (lf 972862188216320026) (lf 8389533793) (lf 8389533793))) (node (node (lf 100617059360931) (lf 123152819290140) (lf 100617059360931) (lf 100617059360931)) (node (lf 1613893) (lf 9371972922318135263308) (lf 1613893) (lf 1613893)) (node (lf 1013430876934635680) (lf 6051225687487578062860) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3277113) (lf 855774095462613028) (lf 3277113) (lf 3277113)))) (node (node (node (lf 2885787659) (lf 3416479) (lf 8560280149878373056580) (lf 2885787659)) (node (lf 131403519221903) (lf 136353133035596) (lf 131403519221903) (lf 131403519221903)) (node (lf 8117504253868195217548) (lf 9298276031209849946212) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315497005) (lf 6493974567954688507918) (lf 7315497005) (lf 7315497005))) (node (node (lf 188435) (lf 1008918475777507404) (lf 188435) (lf 188435)) (node (lf 855785096552530070) (lf 9371765739143089799212) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 48934106488855) (lf 1022435873004388378) (lf 48934106488855) (lf 48934106488855)) (node (lf 2039929) (lf 6051252716781923729434) (lf 2039929) (lf 2039929))) (node (node (lf 33537319477261) (lf 837768490630152220) (lf 33537319477261) (lf 33537319477261)) (node (lf 1135011022429913260) (lf 9298194940028278063156) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 139103322218715) (lf 1022438074309378108) (lf 139103322218715) (lf 139103322218715)) (node (lf 3260681) (lf 7674638256163890004000) (lf 3260681) (lf 3260681))) (node (node (lf 3825606697) (lf 1144052852273938460) (lf 3825606697) (lf 3825606697)) (node (lf 98530627489893313900199942) (lf 9298122896727891165262) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108474179749) (lf 6789122472035066576908) (lf 128108474179749) (lf 128108474179749)) (node (lf 3211591) (lf 7305757426680649449520) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1597575) (lf 3277145) (lf 8117540266714912718896) (lf 1597575)) (node (lf 11611234443) (lf 123156980039726) (lf 11611234443) (lf 11611234443)) (node (lf 7047159881) (lf 1135030259721961556) (lf 7047159881) (lf 7047159881)) (node (lf 62129454227497) (lf 8117360102938608271372) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 112709673787531) (lf 11678048302) (lf 112709673787531) (lf 112709673787531)) (node (lf 97318457376912) (lf 17046683732) (lf 97318457376912) (lf 97318457376912)) (node (lf 8781587041621250719886) (lf 1022424876948422668) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 17114718383) (lf 855762000834707470) (lf 17114718383) (lf 17114718383))) (node (node (lf 118209782145171) (lf 1035951068658057312) (lf 118209782145171) (lf 118209782145171)) (node (lf 1116994424494424216) (lf 918829989012013102) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 136904298930391) (lf 1022408385884373028) (lf 136904298930391) (lf 136904298930391)) (node (lf 2056411) (lf 7305703371390492999706) (lf 2056411) (lf 2056411))) (node (node (lf 11476967587) (lf 113255335444508) (lf 11476967587) (lf 11476967587)) (node (lf 139650796011694) (lf 9371864826031473524794) (lf 139650796011694) (lf 139650796011694)) (node (lf 12913288357932668993614) (lf 124808529166416) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 3375389) (lf 7305793446681575456800) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1237127) (lf 3424613) (lf 7674728343549600366652) (lf 1237127)) (node (lf 103915460059301) (lf 138550545711156) (lf 103915460059301) (lf 103915460059301)) (node (lf 14698520779) (lf 8412724221582542372950) (lf 14698520779) (lf 14698520779)) (node (lf 811083) (lf 8117423153333391573004) (lf 811083) (lf 811083))) (node (node (lf 783705509597364358) (lf 16912523388) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 3825639461) (lf 15033303136) (lf 3825639461) (lf 3825639461)) (node (lf 114912858316945) (lf 1022425976594284558) (lf 114912858316945) (lf 114912858316945)) (node (lf 111830139851395718072385586) (lf 6493974572352735019030) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5973155865) (lf 139646903238768) (lf 5973155865) (lf 5973155865)) (node (lf 9224218816401005428890) (lf 6863008549512073887796) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 121510733439131) (lf 1022425978204897318) (lf 121510733439131) (lf 121510733439131)) (node (lf 17114808510) (lf 855768597904474138) (lf 17114808510) (lf 17114808510))) (node (node (lf 6641602578041397330052) (lf 981902372551442460) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 3825606689) (lf 112157702914124) (lf 3825606689) (lf 3825606689)) (node (lf 6510288929) (lf 7674485122781442850828) (lf 6510288929) (lf 6510288929)) (node (lf 3375405) (lf 6789149506826970382372) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1384581) (lf 3482023) (lf 7969930293024530235454) (lf 1384581)) (node (lf 34637904994343) (lf 125356808634426) (lf 34637904994343) (lf 34637904994343)) (node (lf 100344827939107644646129676) (lf 9371981940512506298464) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1663147) (lf 6936651389728249266190) (lf 1663147) (lf 1663147))) (node (node (lf 9731956877) (lf 1116988374025961518) (lf 9731956877) (lf 9731956877)) (node (lf 31339772698647) (lf 138555109113976) (lf 31339772698647) (lf 31339772698647)) (node (lf 14698569875) (lf 1022438071759241238) (lf 14698569875) (lf 14698569875)) (node (lf 7852433461) (lf 7231970436092025864214) (lf 7852433461) (lf 7852433461))) (node (node (lf 981886983751221386) (lf 14630469660) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 8389107741) (lf 963869283820683316) (lf 8389107741) (lf 8389107741)) (node (lf 68725718605853) (lf 1130531061630828592) (lf 68725718605853) (lf 68725718605853)) (node (lf 991329) (lf 6493992592248802672672) (lf 991329) (lf 991329))) (node (node (lf 8486285992611741450374) (lf 125351842578460) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 11953868503918762827842) (lf 1117004865827897420) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 1876195) (lf 6936669403027247153164) (lf 1876195) (lf 1876195)) (node (lf 3473723) (lf 8560081975002093977638) (lf 3473723) (lf 3473723)))) (node (node (node (lf 10403029131) (lf 3473791) (lf 936857580453101638) (lf 10403029131)) (node (lf 8781505959783715651750) (lf 117661569302606) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8707854109071898083468) (lf 9298276032309361573990) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16980484301) (lf 720654012013346830) (lf 16980484301) (lf 16980484301))) (node (node (lf 12013723795) (lf 1144026464464650316) (lf 12013723795) (lf 12013723795)) (node (lf 1515577) (lf 981879282807242796) (lf 1515577) (lf 1515577)) (node (lf 119311441748119) (lf 137999044821018) (lf 119311441748119) (lf 119311441748119)) (node (lf 66527500640313) (lf 6936696432321592819738) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 6241361933) (lf 1035926877187244060) (lf 6241361933) (lf 6241361933)) (node (lf 4228341807) (lf 9372062981116543303732) (lf 4228341807) (lf 4228341807)) (node (lf 123160135155916) (lf 124807321206846) (lf 123160135155916) (lf 123160135155916)) (node (lf 3244301) (lf 6936804522011184791584) (lf 3244301) (lf 3244301))) (node (node (lf 11879653543) (lf 102266124582956) (lf 11879653543) (lf 11879653543)) (node (lf 127008023109831) (lf 1026933972255146062) (lf 127008023109831) (lf 127008023109831)) (node (lf 9003074083391570215076) (lf 7674566187574735667212) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3342663) (lf 846773493277622320) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 286731) (lf 3440975) (lf 7305793455477668479024) (lf 286731)) (node (lf 15637749925) (lf 123156845821996) (lf 15637749925) (lf 15637749925)) (node (lf 8486466157489704943750) (lf 1035945568885194836) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108203214782563297027211302) (lf 6493992581253686394892) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 13624270987) (lf 95666437472284) (lf 8117540284307098763344) (lf 13624270987)) (node (lf 1450033) (lf 13825343566) (lf 1450033) (lf 1450033)) (node (lf 43435743043599) (lf 9372081032898448162936) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584211023) (lf 6936768483318561112078) (lf 7584211023) (lf 7584211023))) (node (node (lf 5704491033) (lf 1135020364721520718) (lf 5704491033) (lf 5704491033)) (node (lf 94300641405253634983526424) (lf 963864885774172204) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 972895731106496662) (lf 1130500274231050272) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 136905574121688) (lf 7969714100451206758426) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 6509830173) (lf 1144014369366392860) (lf 6509830173) (lf 6509830173)) (node (lf 34638576148527) (lf 1116992771199762486) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332690034775) (lf 1022435875822960708) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178773) (lf 8560118000500578123808) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597587) (lf 3473755) (lf 7969840217733447778360) (lf 1597587)) (node (lf 12550758539) (lf 100067638165556) (lf 12550758539) (lf 12550758539)) (node (lf 14027399365) (lf 1144039658134208596) (lf 14027399365) (lf 14027399365)) (node (lf 136904835899593) (lf 8117396131735627300876) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 7527046280383705464964) (lf 13825531982) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12282405043) (lf 136353804124246) (lf 12282405043) (lf 12282405043)) (node (lf 53331750412365) (lf 1130524462145044492) (lf 53331750412365) (lf 53331750412365)) (node (lf 7584161873) (lf 8117459183229922230286) (lf 7584161873) (lf 7584161873))) (node (node (lf 963870385950048390) (lf 1144037459715145824) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 94905178124558541550600218) (lf 1116988373153251374) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1117015867454570696) (lf 1022424878559035428) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 139104127525053) (lf 8560081968405024210970) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 55528894341157) (lf 113257214492700) (lf 55528894341157) (lf 55528894341157)) (node (lf 4228325409) (lf 9298140900131284402234) (lf 4228325409) (lf 4228325409)) (node (lf 6510338137) (lf 124809334472796) (lf 6510338137) (lf 6510338137)) (node (lf 3244321) (lf 891800693458386976) (lf 3244321) (lf 3244321)))) (node (node (node (lf 335889) (lf 3424615) (lf 891816086621175868) (lf 335889)) (node (lf 130304812916909) (lf 123157516910646) (lf 130304812916909) (lf 130304812916909)) (node (lf 14698504387) (lf 9298194958719975735382) (lf 14698504387) (lf 14698504387)) (node (lf 1941731) (lf 8560172032700990390284) (lf 1941731) (lf 1941731))) (node (node (lf 1187857) (lf 819749699107340332) (lf 1187857) (lf 1187857)) (node (lf 103915996995749) (lf 15301738596) (lf 103915996995749) (lf 103915996995749)) (node (lf 941365585509941392) (lf 1044959917650018318) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2056403) (lf 8560009908611962896406) (lf 2056403) (lf 2056403))) (node (node (lf 14563942553) (lf 1144052852273938439) (lf 14563942553) (lf 14563942553)) (node (lf 4094124061) (lf 9297996781644673400884) (lf 4094124061) (lf 4094124061)) (node (lf 1126020317460381850) (lf 1022418282294476848) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 8523817057) (lf 891797394923503642) (lf 8523817057) (lf 8523817057))) (node (node (lf 1368103) (lf 1144031961552699420) (lf 1368103) (lf 1368103)) (node (lf 4765294659) (lf 9371909871923351961676) (lf 4765294659) (lf 4765294659)) (node (lf 123709890896033) (lf 5903633720499123699724) (lf 123709890896033) (lf 123709890896033)) (node (lf 3408175) (lf 792723700679311396) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1384601) (lf 3506547) (lf 891820484667686980) (lf 1384601)) (node (lf 91277957943849737030778894) (lf 139650460008506) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 130306960662733) (lf 9372081019704308629600) (lf 130306960662733) (lf 130306960662733)) (node (lf 7584194637) (lf 6493947546356924235790) (lf 7584194637) (lf 7584194637))) (node (node (lf 11879456909) (lf 1135006071070359604) (lf 11879456909) (lf 11879456909)) (node (lf 105015777091751) (lf 7895990184446622285868) (lf 105015777091751) (lf 105015777091751)) (node (lf 5973385285) (lf 1022408385213284378) (lf 5973385285) (lf 5973385285)) (node (lf 16980549813) (lf 855766398881218582) (lf 16980549813) (lf 16980549813))) (node (node (lf 4093878299) (lf 16643981340) (lf 4093878299) (lf 4093878299)) (node (lf 103916399665325) (lf 9298140896832749518900) (lf 103916399665325) (lf 103916399665325)) (node (lf 53332555702301) (lf 1022435875017654328) (lf 53332555702301) (lf 53332555702301)) (node (lf 3416479) (lf 6789149504627947126816) (lf 3416479) (lf 3416479))) (node (node (lf 2751782949) (lf 1135033558256893980) (lf 2751782949) (lf 2751782949)) (node (lf 918844288368394372) (lf 963883575726997582) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 57731139018789) (lf 7969687071156861091852) (lf 57731139018789) (lf 57731139018789)) (node (lf 3547567) (lf 7674737338654227218470) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 9518817198302440800262) (lf 3342673) (lf 8560172052492199690288) (lf 9518817198302440800262)) (node (lf 8560118009301034123428) (lf 136350985551916) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5973286983) (lf 1008926169741606996) (lf 5973286983) (lf 5973286983)) (node (lf 1071983720075411622) (lf 7010510422517748121612) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1155085) (lf 125353251864604) (lf 1044949469739335760) (lf 1155085)) (node (lf 7583703085) (lf 14362001492) (lf 7583703085) (lf 7583703085)) (node (lf 131405666967751) (lf 1022405085738827788) (lf 131405666967751) (lf 131405666967751)) (node (lf 7449927727) (lf 792711606051405838) (lf 7449927727) (lf 7449927727))) (node (node (lf 1243039680132481042) (lf 8926396500) (lf 1243039680132481042) (lf 1243039680132481042)) (node (lf 136901614280873) (lf 9371981911925203976236) (lf 136901614280873) (lf 136901614280873)) (node (lf 53332287348821) (lf 1022424878290599968) (lf 53332287348821) (lf 53332287348821)) (node (lf 136904768684216) (lf 8117306067439661121562) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 123156108083344) (lf 927853678659469340) (lf 123156108083344) (lf 123156108083344)) (node (lf 140200551866551) (lf 8486529194683838267446) (lf 140200551866551) (lf 140200551866551)) (node (lf 69825498701911) (lf 1022431477910601798) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326229) (lf 846764697184600096) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1351813) (lf 3277151) (lf 7674701319752812838968) (lf 1351813)) (node (lf 26941055082509) (lf 12080283700) (lf 26941055082509) (lf 26941055082509)) (node (lf 15638077641) (lf 136347495825492) (lf 15638077641) (lf 15638077641)) (node (lf 1049465172316979368) (lf 7969840193544191967244) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 9961448974183116652550) (lf 15033475168) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12550856883) (lf 125358956118106) (lf 12550856883) (lf 12550856883)) (node (lf 62128917192781) (lf 1022401787338113038) (lf 62128917192781) (lf 62128917192781)) (node (lf 111225344864161882050265136) (lf 972855591146553358) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 3825410071) (lf 1117018060839911524) (lf 3825410071) (lf 3825410071)) (node (lf 105016045559963) (lf 9298140893534214635566) (lf 105016045559963) (lf 105016045559963)) (node (lf 9150593986187843141784) (lf 1022438072698765348) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 1139548160517701820) (lf 7010609509406131847194) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 10773348927599370633253) (lf 119852807913500) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 516129) (lf 1144016568390123578) (lf 516129) (lf 516129)) (node (lf 6510321753) (lf 5682236762817187397644) (lf 6510321753) (lf 6510321753)) (node (lf 3260709) (lf 936836689732173856) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9740205152083657228294) (lf 3359083) (lf 8560226102284798001212) (lf 9740205152083657228294)) (node (lf 6936768500368374268044) (lf 138550679928886) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 42336231399437) (lf 9298167939321234718810) (lf 42336231399437) (lf 42336231399437)) (node (lf 1958115) (lf 936825694615896076) (lf 1958115) (lf 1958115))) (node (node (lf 5435957263) (lf 1135001673023848492) (lf 5435957263) (lf 5435957263)) (node (lf 9002857885867424759972) (lf 15435956326) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5839167571) (lf 1022413882503069718) (lf 5839167571) (lf 5839167571)) (node (lf 1126034062429536434) (lf 7305703369191469744150) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 120409073868947) (lf 12080021532) (lf 120409073868947) (lf 120409073868947)) (node (lf 68723570860077) (lf 8412643138097551884340) (lf 68723570860077) (lf 68723570860077)) (node (lf 68725987057755) (lf 1022425978875985968) (lf 68725987057755) (lf 68725987057755)) (node (lf 1040481) (lf 936833391197290522) (lf 1040481) (lf 1040481))) (node (node (lf 88859811084653856798556166) (lf 1144034160575987740) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14161600707) (lf 1008918474234003532) (lf 14161600707) (lf 14161600707)) (node (lf 123709823844512) (lf 675616916227932172) (lf 123709823844512) (lf 123709823844512)) (node (lf 3408183) (lf 7674692301558441803812) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1138699) (lf 3219847) (lf 8560226106682844512324) (lf 1138699)) (node (lf 97318524477583) (lf 119860458373196) (lf 97318524477583) (lf 97318524477583)) (node (lf 121509793800333) (lf 1117018059967430756) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315693613) (lf 693632414249074702) (lf 7315693613) (lf 7315693613))) (node (node (lf 14027202705) (lf 1144014369970962486) (lf 14027202705) (lf 14027202705)) (node (lf 105015642841239) (lf 810742498443296812) (lf 105015642841239) (lf 105015642841239)) (node (lf 48934106587207) (lf 1022424877887946778) (lf 48934106587207) (lf 48934106587207)) (node (lf 7986798679) (lf 7969930271034297679894) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214830093) (lf 837764092583575580) (lf 2214830093) (lf 2214830093)) (node (lf 103916332548268) (lf 9371954894725486215220) (lf 103916332548268) (lf 103916332548268)) (node (lf 68725718556701) (lf 1022425979681292348) (lf 68725718556701) (lf 68725718556701)) (node (lf 3178761) (lf 7010555469509138186272) (lf 3178761) (lf 3178761))) (node (node (lf 3288670245) (lf 139646433361948) (lf 3288670245) (lf 3288670245)) (node (lf 1026932878649892996) (lf 1135020364117213262) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 107598678076771388835266596) (lf 6051252709085342334988) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3293509) (lf 7674674293757002055728) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1597573) (lf 3178841) (lf 8117504237917893689392) (lf 1597573)) (node (lf 11745468587) (lf 113261375242286) (lf 11745468587) (lf 11745468587)) (node (lf 7047028805) (lf 1135026961187029076) (lf 7047028805) (lf 7047028805)) (node (lf 57731273498665) (lf 7231916387398939181068) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 9887797112474236461066) (lf 139647037456412) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 97318457409704) (lf 917588) (lf 97318457409704) (lf 97318457409704)) (node (lf 131405532684431) (lf 1022418279878557708) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040911055) (lf 8117414147233648443406) (lf 16040911055) (lf 16040911055))) (node (node (lf 84023517546404981246148614) (lf 119855693824090) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1116994424628740248) (lf 9372080991117006307372) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 103972048137830297584074776) (lf 1022438072430329888) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1007675) (lf 6936768489915630878746) (lf 1007675) (lf 1007675))) (node (node (lf 123156108083344) (lf 112157702848540) (lf 123156108083344) (lf 123156108083344)) (node (lf 1144019321196298414) (lf 1144014369366868022) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 69825364451407) (lf 1044959921408114758) (lf 69825364451407) (lf 69825364451407)) (node (lf 3277079) (lf 8117423164328507850784) (lf 3277079) (lf 3277079)))) (node (node (node (lf 319495) (lf 3514795) (lf 8560226100085774745656) (lf 319495)) (node (lf 90673421238059478307651596) (lf 126455917625396) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6107553867) (lf 1144052852273938516) (lf 6107553867) (lf 6107553867)) (node (lf 893027) (lf 7231979437793722482700) (lf 893027) (lf 893027))) (node (node (lf 96216999387275) (lf 1106032) (lf 96216999387275) (lf 96216999387275)) (node (lf 12550824083) (lf 139652607492186) (lf 12550824083) (lf 12550824083)) (node (lf 101553901350691461298454544) (lf 1022413881966198798) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 811091) (lf 7305604289999667413014) (lf 811091) (lf 811091))) (node (node (lf 729113) (lf 126452763590758) (lf 729113) (lf 729113)) (node (lf 105015911211163) (lf 1144009971320356910) (lf 105015911211163) (lf 105015911211163)) (node (lf 104576584825608357357961290) (lf 1022420480646676518) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 115457101795695841518534718) (lf 846761398649716762) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 125905692598437) (lf 7516880924) (lf 125905692598437) (lf 125905692598437)) (node (lf 4094042145) (lf 963882476215369804) (lf 4094042145) (lf 4094042145)) (node (lf 6510321697) (lf 7010402336126691033100) (lf 6510321697) (lf 6510321697)) (node (lf 3227943) (lf 990879885260718112) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1646727) (lf 3375473) (lf 8117450202418946539582) (lf 1646727)) (node (lf 8707709974640019669132) (lf 12482936890) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 51132458639373) (lf 1026943867859796064) (lf 51132458639373) (lf 51132458639373)) (node (lf 1859787) (lf 990868890144440332) (lf 1859787) (lf 1859787))) (node (node (lf 3288604689) (lf 95666437783598) (lf 3288604689) (lf 3288604689)) (node (lf 1098981675520925860) (lf 16643981424) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14430134467) (lf 1022425977131155478) (lf 14430134467) (lf 14430134467)) (node (lf 8389566517) (lf 792716004097916950) (lf 8389566517) (lf 8389566517))) (node (node (lf 119859250946194) (lf 13825064988) (lf 119859250946194) (lf 119859250946194)) (node (lf 8389107765) (lf 1116991671688134708) (lf 8389107765) (lf 8389107765)) (node (lf 51133398294557) (lf 1022438073504071728) (lf 51133398294557) (lf 51133398294557)) (node (lf 1024113) (lf 990876586725834778) (lf 1024113) (lf 1024113))) (node (node (lf 127005875298467) (lf 1117015860944044060) (lf 127005875298467) (lf 127005875298467)) (node (lf 55531042021443) (lf 1035940071998275660) (lf 55531042021443) (lf 55531042021443)) (node (lf 1859683) (lf 6125012663782550487052) (lf 1859683) (lf 1859683)) (node (lf 3359035) (lf 6789194543922755797030) (lf 3359035) (lf 3359035)))) (node (node (node (lf 5033271307) (lf 3441021) (lf 1044942872669569092) (lf 5033271307)) (node (lf 105015105904783) (lf 138552156323916) (lf 105015105904783) (lf 105015105904783)) (node (lf 8707800064226900869260) (lf 9372063007504822370404) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16980484325) (lf 7305631307199385174030) (lf 16980484325) (lf 16980484325))) (node (node (lf 221203) (lf 112159112429644) (lf 221203) (lf 221203)) (node (lf 828762948696850582) (lf 837764096207568940) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 52232641372183) (lf 1022438072027676698) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121032793) (lf 6125039693076896153626) (lf 8121032793) (lf 8121032793))) (node (node (lf 51129505521677) (lf 98961684070428) (lf 51129505521677) (lf 51129505521677)) (node (lf 138551150149804) (lf 9371981916323250487348) (lf 138551150149804) (lf 138551150149804)) (node (lf 139103053766861) (lf 1044959920737026108) (lf 139103053766861) (lf 139103053766861)) (node (lf 3293449) (lf 8117360113933724549152) (lf 3293449) (lf 3293449))) (node (node (lf 7046832169) (lf 95669054717996) (lf 7046832169) (lf 7046832169)) (node (lf 98531217785703672605851654) (lf 981897975981359182) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9003074085041039229124) (lf 6936696424625011425292) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3227975) (lf 7674692308155511570480) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1204363) (lf 3342681) (lf 990888681353740336) (lf 1204363)) (node (lf 11745452195) (lf 11677859886) (lf 11745452195) (lf 11745452195)) (node (lf 13490512069) (lf 1035953265466703956) (lf 13490512069) (lf 13490512069)) (node (lf 108807751456828358694338600) (lf 792710506539778060) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 112711552835723) (lf 12080701492) (lf 112711552835723) (lf 112711552835723)) (node (lf 97318323159184) (lf 119861129461846) (lf 97318323159184) (lf 97318323159184)) (node (lf 1071971074416656526) (lf 1022425976460066828) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 16040714415) (lf 7305793436785970806798) (lf 16040714415) (lf 16040714415))) (node (node (lf 819738705199775878) (lf 123154228707424) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1531963) (lf 8265069182209072152622) (lf 1531963) (lf 1531963)) (node (lf 136903762043081) (lf 1022413883442593828) (lf 136903762043081) (lf 136903762043081)) (node (lf 2056379) (lf 7674638252865355120666) (lf 2056379) (lf 2056379))) (node (node (lf 12013838499) (lf 963883575726948380) (lf 12013838499) (lf 12013838499)) (node (lf 1144019321196298414) (lf 9298086856935755857978) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1843297) (lf 1044959922079203408) (lf 1843297) (lf 1843297)) (node (lf 3490077) (lf 7674728328156437577760) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1368199) (lf 3457381) (lf 882808887366418492) (lf 1368199)) (node (lf 103915460059277) (lf 139650057355316) (lf 103915460059277) (lf 103915460059277)) (node (lf 13758980235) (lf 8486529212276024311894) (lf 13758980235) (lf 13758980235)) (node (lf 811051) (lf 855760901323079692) (lf 811051) (lf 811051))) (node (node (lf 927820697673220230) (lf 16912539772) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 4094074917) (lf 136354475212896) (lf 4094074917) (lf 4094074917)) (node (lf 123709085556937) (lf 1022431474152505358) (lf 123709085556937) (lf 123709085556937)) (node (lf 2007267) (lf 6789122477532624715798) (lf 2007267) (lf 2007267))) (node (node (lf 10805780631) (lf 139647037456496) (lf 10805780631) (lf 10805780631)) (node (lf 9224227823600260169882) (lf 819754093865517108) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1126020867820241098) (lf 1022431475763118118) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 140204511707326) (lf 7674728324857902694426) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 8412490009117514285188) (lf 1035945568885194780) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 466993) (lf 1117004865827668044) (lf 466993) (lf 466993)) (node (lf 6510223393) (lf 7969633027961332547596) (lf 6510223393) (lf 6510223393)) (node (lf 3391789) (lf 6789194542823244169252) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1646725) (lf 3359091) (lf 936853182406590526) (lf 1646725)) (node (lf 26941189316623) (lf 126456320278586) (lf 26941189316623) (lf 26941189316623)) (node (lf 121510062301387) (lf 1117015860944175200) (lf 121510062301387) (lf 121510062301387)) (node (lf 9224444023323630321834) (lf 7305586271203111387150) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10805715087) (lf 1135002772535476270) (lf 10805715087) (lf 10805715087)) (node (lf 34638307581975) (lf 139654620758136) (lf 34638307581975) (lf 34638307581975)) (node (lf 981902380672499858) (lf 124804636852246) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16980582645) (lf 7305757412386998288406) (lf 16980582645) (lf 16980582645))) (node (node (lf 2214830107) (lf 15033171996) (lf 2214830107) (lf 2214830107)) (node (lf 33538661785629) (lf 9150548929844295155764) (lf 33538661785629) (lf 33538661785629)) (node (lf 53332555767885) (lf 1022420481854636088) (lf 53332555767885) (lf 53332555767885)) (node (lf 925793) (lf 7674584212968361459744) (lf 925793) (lf 925793))) (node (node (lf 8486322021408760414342) (lf 1117018059967332380) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 11953940561512800755778) (lf 1135019264605814860) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1892579) (lf 7010456379322219577356) (lf 1892579) (lf 1892579)) (node (lf 3506491) (lf 8560118003799113007142) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11476770955) (lf 3506559) (lf 8560226107782356140102) (lf 11476770955)) (node (lf 8781442908838841073806) (lf 119860592590926) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1695823) (lf 9372063008604333998182) (lf 1695823) (lf 1695823)) (node (lf 16980484269) (lf 8560009904213916385294) (lf 16980484269) (lf 16980484269))) (node (node (lf 14161207443) (lf 113258623828046) (lf 14161207443) (lf 14161207443)) (node (lf 3825655861) (lf 1008900880974118956) (lf 3825655861) (lf 3825655861)) (node (lf 119311441649815) (lf 1044959918455324698) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905641238745) (lf 7010483408616565243930) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 6241624093) (lf 98963563118620) (lf 6241624093) (lf 6241624093)) (node (lf 8523341883) (lf 9372080995515052818484) (lf 8523341883) (lf 8523341883)) (node (lf 138553499295962) (lf 138001460740158) (lf 138553499295962) (lf 138553499295962)) (node (lf 3162383) (lf 7010591498306157215776) (lf 3162383) (lf 3162383))) (node (node (lf 12416524455) (lf 112161729380396) (lf 12416524455) (lf 12416524455)) (node (lf 7896134315035445444742) (lf 9372062995410194464846) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1892455) (lf 7969714092754625363980) (lf 1892455) (lf 1892455)) (node (lf 3375437) (lf 8560136023695180660784) (lf 3375437) (lf 3375437)))))) (node (node (node (node (node (lf 548875) (lf 3178833) (lf 7674728336952530599984) (lf 548875)) (node (lf 12416589993) (lf 125355869110316) (lf 12416589993) (lf 12416589993)) (node (lf 1646665) (lf 117655261069396) (lf 1646665) (lf 1646665)) (node (lf 131407277777095) (lf 8117306059743079727116) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 11476885643) (lf 95666571690012) (lf 972891875030270032) (lf 11476885643)) (node (lf 3288719405) (lf 136353267253326) (lf 3288719405) (lf 3288719405)) (node (lf 52232104501263) (lf 1022395190134030348) (lf 52232104501263) (lf 52232104501263)) (node (lf 7584210991) (lf 7231916388498450808846) (lf 7584210991) (lf 7584210991))) (node (node (lf 5704687645) (lf 117656670355540) (lf 5704687645) (lf 5704687645)) (node (lf 136901614297269) (lf 981879284283686956) (lf 136901614297269) (lf 136901614297269)) (node (lf 118761685827734) (lf 1022418281220735008) (lf 118761685827734) (lf 118761685827734)) (node (lf 136905574121656) (lf 8117288053041151606810) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 6509830161) (lf 102262098051100) (lf 6509830161) (lf 6509830161)) (node (lf 69823216705591) (lf 1144014369366638646) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332690034767) (lf 1022438074846249028) (lf 53332690034767) (lf 53332690034767)) (node (lf 3195157) (lf 7674692299359418548256) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597603) (lf 3490139) (lf 8117414170323392626744) (lf 1597603)) (node (lf 1417261) (lf 102266661453876) (lf 1417261) (lf 1417261)) (node (lf 14564270277) (lf 126451354222676) (lf 14564270277) (lf 14564270277)) (node (lf 136904835899561) (lf 7010609501709550452748) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 918828891447050372) (lf 1106004) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12550840499) (lf 138552827412566) (lf 12550840499) (lf 12550840499)) (node (lf 62127843434573) (lf 124803965763596) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584161841) (lf 7969930266636251168782) (lf 7584161841) (lf 7584161841))) (node (node (lf 1253401) (lf 1035953267547095140) (lf 1253401) (lf 1253401)) (node (lf 94905178115550791936065562) (lf 963865985285799982) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1008925627905540248) (lf 1022425978070679588) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1139548161054703836) (lf 7969822186842263846938) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10773132750418941878306) (lf 1135020364117164060) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 516153) (lf 1008908578629353530) (lf 516153) (lf 516153)) (node (lf 53332690018337) (lf 1044959922884509788) (lf 53332690018337) (lf 53332690018337)) (node (lf 3277089) (lf 8560181050895361425440) (lf 3277089) (lf 3277089)))) (node (node (node (lf 598033) (lf 3457383) (lf 8560181066288524214332) (lf 598033)) (node (lf 103915460010125) (lf 125356540198966) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698504331) (lf 1117010363386036310) (lf 14698504331) (lf 14698504331)) (node (lf 2056429) (lf 8117459182130410602508) (lf 2056429) (lf 2056429))) (node (node (lf 1140973581) (lf 1035922481221517356) (lf 1140973581) (lf 1140973581)) (node (lf 103916265447589) (lf 136354743648356) (lf 103916265447589) (lf 103916265447589)) (node (lf 1008921229322190992) (lf 1022405086409916438) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1859795) (lf 7305658333195195957270) (lf 1859795) (lf 1859795))) (node (node (lf 14564139161) (lf 1144052852877934716) (lf 14564139161) (lf 14564139161)) (node (lf 8389107771) (lf 918833287546896436) (lf 8389107771) (lf 8389107771)) (node (lf 1810525) (lf 1022420481317765168) (lf 1810525) (lf 1810525)) (node (lf 1040505) (lf 8560181047596826542106) (lf 1040505) (lf 1040505))) (node (node (lf 56628540153895) (lf 1008926169741606940) (lf 56628540153895) (lf 56628540153895)) (node (lf 13356277955) (lf 8265123241897275113548) (lf 13356277955) (lf 13356277955)) (node (lf 123709622460577) (lf 6493929530858903093260) (lf 123709622460577) (lf 123709622460577)) (node (lf 3457327) (lf 8560081973902582349860) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1646745) (lf 3252619) (lf 8560181070686570725444) (lf 1646745)) (node (lf 105015240155307) (lf 113263388508236) (lf 105015240155307) (lf 105015240155307)) (node (lf 121510062301325) (lf 1035953266137808996) (lf 121510062301325) (lf 121510062301325)) (node (lf 7584194605) (lf 7010456380421731205134) (lf 7584194605) (lf 7584194605))) (node (node (lf 14026940557) (lf 1144013270325116980) (lf 14026940557) (lf 14026940557)) (node (lf 105015777091735) (lf 8043564137036567134252) (lf 105015777091735) (lf 105015777091735)) (node (lf 6241820741) (lf 1022413882771505178) (lf 6241820741) (lf 6241820741)) (node (lf 16443547829) (lf 7674728322658879438870) (lf 16443547829) (lf 16443547829))) (node (node (lf 6241361947) (lf 16912449564) (lf 6241361947) (lf 6241361947)) (node (lf 139100906021045) (lf 8412724202890844700724) (lf 139100906021045) (lf 139100906021045)) (node (lf 68725987057693) (lf 1022438074040942648) (lf 68725987057693) (lf 68725987057693)) (node (lf 3449251) (lf 8560036935707285307424) (lf 3449251) (lf 3449251))) (node (node (lf 3288670247) (lf 1144040757645852700) (lf 3288670247) (lf 3288670247)) (node (lf 8412634141899923931268) (lf 981897974504915022) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 64328208785445) (lf 8117261023746805940236) (lf 64328208785445) (lf 64328208785445)) (node (lf 3195205) (lf 6936804530807277813808) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1138821) (lf 3424597) (lf 7674737344151785357360) (lf 1138821)) (node (lf 3154485291) (lf 139649520484396) (lf 3154485291) (lf 3154485291)) (node (lf 7047028807) (lf 1026940568519524436) (lf 7047028807) (lf 7047028807)) (node (lf 1908841) (lf 6789194529629104635916) (lf 1908841) (lf 1908841))) (node (node (lf 42333143965709) (lf 8926396444) (lf 990910671586295896) (lf 42333143965709)) (node (lf 97318524526761) (lf 14630469716) (lf 97318524526761) (lf 97318524526761)) (node (lf 114912858267791) (lf 1022407284762116108) (lf 114912858267791) (lf 114912858267791)) (node (lf 8523735119) (lf 8560081961807954444302) (lf 8523735119) (lf 8523735119))) (node (node (lf 1237015) (lf 136348368306260) (lf 1237015) (lf 1237015)) (node (lf 136901614280857) (lf 1135001672419770412) (lf 136901614280857) (lf 136901614280857)) (node (lf 66526426882133) (lf 1022425977802244128) (lf 66526426882133) (lf 66526426882133)) (node (lf 1024123) (lf 7010510430214329516058) (lf 1024123) (lf 1024123))) (node (node (lf 15033704600) (lf 112155823800348) (lf 15033704600) (lf 15033704600)) (node (lf 140200551866543) (lf 9371972910223507357750) (lf 140200551866543) (lf 140200551866543)) (node (lf 69825498701903) (lf 1022435875957178438) (lf 69825498701903) (lf 69825498701903)) (node (lf 3162391) (lf 8560136014899087638560) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1613957) (lf 3318163) (lf 855785090578890808) (lf 1613957)) (node (lf 33538393350157) (lf 119858847760436) (lf 33538393350157) (lf 33538393350157)) (node (lf 15638143177) (lf 138546787516500) (lf 15638143177) (lf 15638143177)) (node (lf 9150634525732254580904) (lf 8117414146134136815628) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 9961593089371192508422) (lf 15301910628) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 12282388643) (lf 14630649946) (lf 12282388643) (lf 12282388643)) (node (lf 62127843418129) (lf 1022405085873045518) (lf 62127843418129) (lf 62127843418129)) (node (lf 958563) (lf 990869989656068110) (lf 958563) (lf 958563))) (node (node (lf 5972893719) (lf 1135032459349426276) (lf 5972893719) (lf 5972893719)) (node (lf 103916399648923) (lf 1008901981559586862) (lf 103916399648923) (lf 103916399648923)) (node (lf 1117015867454455960) (lf 124805576376356) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 9335178535360133824700) (lf 7674692296060883664922) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 125905692565667) (lf 123151745450012) (lf 125905692565667) (lf 125905692565667)) (node (lf 4094107697) (lf 9372062984415078187066) (lf 4094107697) (lf 4094107697)) (node (lf 53332555800609) (lf 5903597691702104670220) (lf 53332555800609) (lf 53332555800609)) (node (lf 3309861) (lf 8560226086891635212320) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1187975) (lf 3457387) (lf 972880879913992252) (lf 1187975)) (node (lf 8707709976289488486564) (lf 139650191573046) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 51132727140421) (lf 8486529214475047567450) (lf 51132727140421) (lf 51132727140421)) (node (lf 2056431) (lf 8560226075896518934540) (lf 2056431) (lf 2056431))) (node (node (lf 2214731789) (lf 1144008872278605868) (lf 2214731789) (lf 2214731789)) (node (lf 1098981675520925874) (lf 136354877866086) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 6107603027) (lf 792716006044074006) (lf 6107603027) (lf 6107603027)) (node (lf 8121131093) (lf 7674638250666331865110) (lf 8121131093) (lf 8121131093))) (node (node (lf 120409073868939) (lf 12214255644) (lf 120409073868939) (lf 120409073868939)) (node (lf 68723570860061) (lf 9298086853637220974644) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332555816989) (lf 1022431476434206768) (lf 53332555816989) (lf 53332555816989)) (node (lf 8389599345) (lf 8560226083593100328986) (lf 8389599345) (lf 8389599345))) (node (node (lf 88859811120682653817520134) (lf 1026943867054456860) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14161633475) (lf 9298167931624653324364) (lf 14161633475) (lf 14161633475)) (node (lf 123709823778976) (lf 8559964867118130970636) (lf 123709823778976) (lf 123709823778976)) (node (lf 3473719) (lf 7969840206738331500580) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1006739467) (lf 3375485) (lf 8560262135479863541828) (lf 1006739467)) (node (lf 105015240155279) (lf 123158993305676) (lf 105015240155279) (lf 105015240155279)) (node (lf 130306960629901) (lf 1135032458745348196) (lf 130306960629901) (lf 130306960629901)) (node (lf 8389501005) (lf 8559982882616152113166) (lf 8389501005) (lf 8389501005))) (node (node (lf 7674638256168252850316) (lf 102263507779642) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 105015642742935) (lf 9297969755648862617644) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232775721031) (lf 1022425977399590938) (lf 52232775721031) (lf 52232775721031)) (node (lf 7986798647) (lf 936831192174034966) (lf 7986798647) (lf 7986798647))) (node (node (lf 4093911069) (lf 1144008871808172060) (lf 4093911069) (lf 4093911069)) (node (lf 138551150198964) (lf 9150611980239078457396) (lf 138551150198964) (lf 138551150198964)) (node (lf 68725718491165) (lf 1022431477239513148) (lf 68725718491165) (lf 68725718491165)) (node (lf 3211529) (lf 7231916398394055458848) (lf 3211529) (lf 3211529))) (node (node (lf 3825541157) (lf 1135043453861691420) (lf 3825541157) (lf 3825541157)) (node (lf 1630279) (lf 8265105228598277226574) (lf 1630279) (lf 1630279)) (node (lf 134705812644037) (lf 6125039685380314759180) (lf 134705812644037) (lf 134705812644037)) (node (lf 3342661) (lf 828759094768107568) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1138823) (lf 3211609) (lf 936845485825196080) (lf 1138823)) (node (lf 11611234467) (lf 11677630510) (lf 11611234467) (lf 11611234467)) (node (lf 5973352521) (lf 1144034160575987796) (lf 5973352521) (lf 5973352521)) (node (lf 66528037642343) (lf 7305703363693911605260) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 9887797121270329483274) (lf 11543830572) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 797232803100295312) (lf 16643981396) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1071971074416656582) (lf 1022420478901846028) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 16040911023) (lf 846754801579950094) (lf 16040911023) (lf 16040911023))) (node (node (lf 10256777044238822162438) (lf 1117012563281772634) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 9150418326558640242840) (lf 7600977388355065577518) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 103972048137830297449857048) (lf 124805307940896) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 2072827) (lf 7010555466210603302938) (lf 2072827) (lf 2072827))) (node (node (lf 2617548835) (lf 1135019264605519900) (lf 2617548835) (lf 2617548835)) (node (lf 139650796044470) (lf 9372062982216054931510) (lf 139650796044470) (lf 139650796044470)) (node (lf 69825364418639) (lf 1022435876628267088) (lf 69825364418639) (lf 69825364418639)) (node (lf 3293463) (lf 855771896439357472) (lf 3293463) (lf 3293463)))) (node (node (node (lf 581639) (lf 3375461) (lf 8117540271112959230008) (lf 581639)) (node (lf 90673421238057828838834188) (lf 12080513076) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13893214411) (lf 981902374027870294) (lf 13893214411) (lf 13893214411)) (node (lf 892971) (lf 7674701295563557027852) (lf 892971) (lf 892971))) (node (node (lf 113809185431691) (lf 16644087928) (lf 113809185431691) (lf 113809185431691)) (node (lf 1482805) (lf 125359358771296) (lf 1482805) (lf 1482805)) (node (lf 101553901350691461164236816) (lf 1022418280012775438) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 811059) (lf 8117261029244364079126) (lf 811059) (lf 811059))) (node (node (lf 3825475609) (lf 126452897808486) (lf 3825475609) (lf 3825475609)) (node (lf 9224227824150620029098) (lf 9372062977818008420398) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 104576584825608357357961242) (lf 1022421580158320678) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17114808558) (lf 8560136011600552755226) (lf 17114808558) (lf 17114808558))) (node (node (lf 125906229469349) (lf 136347495596060) (lf 125906229469349) (lf 125906229469349)) (node (lf 499761) (lf 981896874993287244) (lf 499761) (lf 499761)) (node (lf 6510288977) (lf 7231763265011608305676) (lf 6510288977) (lf 6510288977)) (node (lf 3260711) (lf 8560280130087163756576) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1187973) (lf 3441009) (lf 882809986878046270) (lf 1187973)) (node (lf 8707709976289488437388) (lf 119859250413626) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100344827939109294114947140) (lf 9371972933313251541088) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1859755) (lf 8560280119092047478796) (lf 1859755) (lf 1859755))) (node (node (lf 5436088337) (lf 981880385204600878) (lf 5436088337) (lf 5436088337)) (node (lf 1499191) (lf 16912449648) (lf 1499191) (lf 1499191)) (node (lf 14430134419) (lf 1022431474689376278) (lf 14430134419) (lf 14430134419)) (node (lf 7852564565) (lf 8560081966206000955414) (lf 7852564565) (lf 7852564565))) (node (node (lf 119859250946186) (lf 688156) (lf 119859250946186) (lf 119859250946186)) (node (lf 4094009373) (lf 1135006070466052148) (lf 4094009373) (lf 4094009373)) (node (lf 68725718605901) (lf 124806381682736) (lf 68725718605901) (lf 68725718605901)) (node (lf 1024097) (lf 8560280126788628873242) (lf 1024097) (lf 1024097))) (node (node (lf 127005875364007) (lf 1135030259721961500) (lf 127005875364007) (lf 127005875364007)) (node (lf 46734412161093) (lf 9150621000632472748108) (lf 46734412161093) (lf 46734412161093)) (node (lf 827491) (lf 6493947545257412608012) (lf 827491) (lf 827491)) (node (lf 3391803) (lf 6936768496512700645414) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1812062219) (lf 3539325) (lf 7969930297422576746566) (lf 1812062219)) (node (lf 105015105872015) (lf 139651667968076) (lf 105015105872015) (lf 105015105872015)) (node (lf 8707854109071898132620) (lf 9372081021903331885156) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906676941) (lf 7674566188674247294990) (lf 15906676941) (lf 15906676941))) (node (node (lf 1812127763) (lf 1117004866700378188) (lf 1812127763) (lf 1812127763)) (node (lf 855785096552431766) (lf 918828889500385324) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 103367511432038939215151174) (lf 1130524463084568602) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121032761) (lf 6493974574551758274586) (lf 8121032761) (lf 8121032761))) (node (node (lf 51131384602653) (lf 1008905279020367900) (lf 51131384602653) (lf 51131384602653)) (node (lf 1564735) (lf 1144013269855240244) (lf 1564735) (lf 1564735)) (node (lf 139103322218701) (lf 1022424880303865918) (lf 139103322218701) (lf 139103322218701)) (node (lf 3326217) (lf 792721501656055840) (lf 3326217) (lf 3326217))) (node (node (lf 7046897705) (lf 98967589650476) (lf 7046897705) (lf 7046897705)) (node (lf 98531217821732469624815622) (lf 9298140911126400680014) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9003074085041039229092) (lf 7010483400919983849484) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3260743) (lf 7969840213335401267248) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1335435) (lf 3359067) (lf 8560280138883256778800) (lf 1335435)) (node (lf 12550791339) (lf 136351119769646) (lf 12550791339) (lf 12550791339)) (node (lf 14027399367) (lf 125351842578516) (lf 14027399367) (lf 14027399367)) (node (lf 108807751488355205353373736) (lf 8560081960708442816524) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 112711552868493) (lf 12214902838) (lf 112711552868493) (lf 112711552868493)) (node (lf 3691421747) (lf 123159664394326) (lf 3691421747) (lf 3691421747)) (node (lf 1071971074416623758) (lf 1022431474018287628) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 1144045712428351662) (lf 7674728318260832927758) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 963853893275631750) (lf 123154362925152) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 34638710399003) (lf 9298086850338686091310) (lf 34638710399003) (lf 34638710399003)) (node (lf 136903762043033) (lf 1022418281489170468) (lf 136903762043033) (lf 136903762043033)) (node (lf 2072701) (lf 7969786158045244817434) (lf 2072701) (lf 2072701))) (node (node (lf 8338730055520019054755) (lf 981897974504865820) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4228358193) (lf 102262098264122) (lf 4228358193) (lf 4228358193)) (node (lf 6510338141) (lf 1022438076188426328) (lf 6510338141) (lf 6510338141)) (node (lf 3522845) (lf 8117450185926272122912) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1630343) (lf 3506533) (lf 7674737350748855124028) (lf 1630343)) (node (lf 103915728511141) (lf 102266795671606) (lf 103915728511141) (lf 103915728511141)) (node (lf 13893198019) (lf 9150611998930776129622) (lf 13893198019) (lf 13893198019)) (node (lf 614443) (lf 8560145011103226118156) (lf 614443) (lf 614443))) (node (node (lf 7600842263877932630150) (lf 17046741118) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 93091568025198314593337380) (lf 138553498501216) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123709085556881) (lf 1022435872199081998) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007251) (lf 6936696430122569564182) (lf 2007251) (lf 2007251))) (node (node (lf 12416393367) (lf 1135043454465704056) (lf 12416393367) (lf 12416393367)) (node (lf 1548349) (lf 9150404814656219037748) (lf 1548349) (lf 1548349)) (node (lf 1126020867820241050) (lf 1022435873809694758) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 8523849841) (lf 8117450182627737239578) (lf 8523849841) (lf 8523849841))) (node (node (lf 8412526037914533249156) (lf 117655261069340) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 466977) (lf 1135019264605585484) (lf 466977) (lf 466977)) (node (lf 106389051217826615441096736) (lf 8117206980551277395980) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3440941) (lf 6936768495413189017636) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1253521) (lf 3391859) (lf 972881979425620030) (lf 1253521)) (node (lf 34637904994319) (lf 12483166266) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912724082829) (lf 1135030259722092640) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941613) (lf 675618015739559950) (lf 1941613) (lf 1941613))) (node (node (lf 11879456911) (lf 1144009971790233646) (lf 11879456911) (lf 11879456911)) (node (lf 93696104730989123407855654) (lf 139654889193596) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5704933445) (lf 1044959918186889238) (lf 5704933445) (lf 5704933445)) (node (lf 16712114405) (lf 7674692293861860409366) (lf 16712114405) (lf 16712114405))) (node (node (lf 18143888236557) (lf 15301640220) (lf 18143888236557) (lf 18143888236557)) (node (lf 68723570810925) (lf 9298122882434240004148) (lf 68723570810925) (lf 68723570810925)) (node (lf 68725987057749) (lf 1022421581366280248) (lf 68725987057749) (lf 68725987057749)) (node (lf 14167666970339759226976) (lf 8117306070738196004896) (lf 14167666970339759226976) (lf 14167666970339759226976))) (node (node (lf 8486322024707362447494) (lf 1144039658134208540) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 11953940565910847266882) (lf 1144026463994773580) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1859779) (lf 7231817308207136849932) (lf 1859779) (lf 1859779)) (node (lf 3522875) (lf 7674692302657953431590) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13624254603) (lf 3211649) (lf 972886377472131142) (lf 13624254603)) (node (lf 8781505959783715651726) (lf 123159127523406) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 52232238784583) (lf 9372081023002843512934) (lf 52232238784583) (lf 52232238784583)) (node (lf 15906480301) (lf 7674584203072756809742) (lf 15906480301) (lf 15906480301))) (node (node (lf 12013756563) (lf 1008919575289135182) (lf 12013756563) (lf 12013756563)) (node (lf 66524279136309) (lf 94565516869676) (lf 66524279136309) (lf 66524279136309)) (node (lf 118211661586583) (lf 1022407286104293408) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905641238713) (lf 7231844337501482516506) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 85837127663781805736280076) (lf 1135006070465789980) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4228309039) (lf 9371864823832450269238) (lf 4228309039) (lf 4228309039)) (node (lf 1135030266232520908) (lf 1044959920871243838) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3211535) (lf 7674674284960909033504) (lf 3211535) (lf 3211535))) (node (node (lf 15637749927) (lf 113261241024556) (lf 15637749927) (lf 15637749927)) (node (lf 8486430125394151096454) (lf 981902372551442516) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 57731273252903) (lf 8117288045344570212364) (lf 57731273252903) (lf 57731273252903)) (node (lf 3440973) (lf 7674701315354766327856) (lf 3440973) (lf 3440973)))))))
set_option maxRecDepth 524288 in
private def p27492 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5740b68de6a32b050409f8708a3271b048c8c7050e0e051c188518f861201aa8c6cdf702f63e5282cce9b20ba120482c518b807600f417c51899cc2058c6d74e6d8ad60f648c14dc19cda058c6e05187802e00640a95185a30a15ac2ac8c14a30b26e42a889caa3073cfc0b18e408c07176434686ef0392180a8c0c6bf09f61c223e0c85b0f81425621a9094a2ff058c670517d87e2364a8bdcef702c637c2132c68d0dde072413250fd842643f284cc213213145de77a81631bdd3e6611c865c9c7f38fc0b68f98a2e745846fa81631df545860ae816d1bb5213e27291608fab13e436647cb834a1f2a3dfc1a50f7d1b66015844d993205b4685444b8cd61b642eb871504260a8419087d50fb621e442d8837109e17a4320844d0896327a899c6e122e520f689991768f9719b42eb86d906a20a7c17e85eb057e20f442d87caa2f308441a190fc8f7f1b642eb866d050e083c1a885eb046620ec43487bea2ef0a7c17e82dea2eb1f1c3ed463f8c7e1aea8b9c02d054a0c1c168517183ca350a8aed15d009945be026915d013145b602b805b052545ae32982508fc7131c3f14845908a21a4402482790b620f23b8c8670ee2013225ac4b5104e013289ec04d227a069a43ac83b10d221d28b4c26b03b5459e40a878f90d61e3a8b2c52300d5458e4238824a28f050c8a3485f90e6217c35d514d831245343c951618a2e042c8afc8170f0f21b43c345178826145a8aed14b0edd2ee62a68bb8a2b730342b48bc69773155c2a98bb8a2b300e401f84a0a2af03cc0895153a2a645568aa8bcf0aa2306a8aac5490a962efa8a9cc4d1792157460a50eb828204723bcd0eb0ef1454620084a095df0d4c1ab8aee90c321a443086baa29f1e843bec86b0ef9453643387a497e745345f98c38a29b164c2cb8bf6901320248a5c86d0ef145260a2914781d201aa8a2c42b0e09450e075806aa2831c0c2e8513f828e1c1a89ec7ab0edd24ce16390f090fb145c3b9c04d0ee6206a413c8270ee1206625b8819104f219c40546eb926224cc035463981c201aa29bc14700d5055e375859309a214dc41388350fba21f419286390e6905560ab801d02a944ee28d850297e716545f9434d84220d34192513989a60f341fe513785f20bc407c813f023d1f7e3ef87e510511ce638c86930e71204e43488128d731c540a585590d7144d63f287dea2671f3c423c85b108d44c6263886ea1fb1c541bc90fca2531c7489451018bb24402897c0df017944b632a86c70a8544ae1f88600a2530cdc3608728a157159433980912155449e3159125840e0c6a891c43708e14486214806aa23f1dcc026511d909e1902885c5730e561afc29e42b58e3a1b2c15982b522161512438c4d900511d963b28870a237087c32e5119a2121972292c71d071e149240fc879103d42a638e814f088e42a438e8225029e0cea294c06300ce0632292c69b0e790a6629280670a510a5614c80610529445e221843f005144562ee869507f61832889c3910e7121362ee85e103b51dae3b5884d0c814446390910f8c8221bc43c884c8f87200c41a87c2904321cc410510d888e442e2228028a21310f421c8028a20f00940a943cf81120f3c0808028a20b0da433e824ea1af184430150a18bbe1784014480190b620023ebc57721411da633384a70862024422c46058cfe435a242c4cf0aa214d2132c5d90fae1f6c3b287690f8a210c42782650c0a1214320510390d22112880c3f10c0943fe072829aa1fb0a8c19050fb899a13da87cc6ab0d4a40823e3c85b0f8d43de01e81d90d2e42ca3b9c8530ee543d615886cd01fa0bca879c3c707fd43c601681f9033206fa16ac2e706210b2e16586c105a943be0748194a1db00f40fd826b03b102860158243014143ae43687a2a1d3134c29f50e7854e0cda872c6cb0a01438e8718f6903ee3de2871c1f303ea3e12868c60908464342870c1990379437e2ed85df07cd436e86d8fa108223eba7cdcf9b081610247ce4f9b9f4610447cd50dda1ba3e9c2048fa0a1bb103c20a8f9aa1b7106420a8f9ca1b3107420f8470a1af1c7410c865ca19b085486650d1807a434286ac03d03fa01aa869c3930d360e5a868c1dd004e1002867c1430315433634b827ca19700fc211806aa1931a9c3558faea18f090c14e50c58e321b32861c247216d430618c83110dc20b4a85fc2c7062142f685b80a30cfe093a85dc32d02a142e6071818aa16f00ac05047ab90da1eaa859c1f9216542d60a18192a16700f40cc81dc8fe321ac3f850b1897a01aa35cc3270d7214e284ec1a506ba08da3ffc7170cea1b8c3944767885a01aa31ac6350e4221bc3b587d510ba0c8431e86ba8c6b18d431b86bb064218fe43088690fb117b638d909c846f15ac1ec86d70122175c2f6883b0ece1efc3ff82370c7e116a857c05f0a4d42b634e84a0898f21e43ea44c18982018c26350ab894a10c422c50a98d9615120c8c1910a89429e1fc8028846f19cc11b50a5854e0b4a2fac5db0be9428e3c988670f01428633d872ca13f1c6c269909d888214f284bc71b212d426e43987d6846f024411b509985420c82403c77d10d6201a84bc441062b134c2a24313862a019418950958e26133c2a98534a1270f1c20e86df07d1064626c84db0051063e0c7805f032118ae02f8065053918a631480690c55) (q (ReplayFast.packedGroup 6 0x4916372872890cf1a6c43352438dba1c22920c3070e1118de31b8720a47f085413f523d842a197291dc75718c148e63b28720a46f0cbc3665235886e480634a9200a4671b9c2fa523180f200a20abc14b02ad0d8636a8360a45f0724131486f886a10cc5d847758eea21ba916c06900ca14ba915c65b04a548a626884cf180d489e1518322a44b0504091522383fa077a910c6430e79487e03183e6a43b051429780630325486e0a18318a4330a9c1675217865a0552124c2490cb9485609e811ca42719e42fd521186ce1cba907c343241b0844192520b8d3a1972904c219066d481e15386cca40b0cec10f839aa40701f485b5161887645823cec79d02fd48061fd8496a3ff0f2c1f251fd8d2646c28fdc7e5101547e641385e8a3ef183c38251f5833a06ea8f9c0e104fd47c61e383fca3df15dc8e251ed831617421b0c3610e4147ae1ed87ef009947a633a86e30e4d479e21084230e09471e33a91c6a39f0f648e751e5810202ea8f1c6dd228e10bc38451e186ce0e4a888c4312221477e09f811ca3bb442c01283fea3b7051c29751d9841618b28ebc1b90c5947561038310a3a7087c19b51d18102030a84fc573213d20163358804a39f15444078484a39b19c439051cb8dc20b3a8e4c1150f1e1d8a8e3c6e30be942fe032851f0e1a42fc38451c58cf61c9a8e1c081017947063248726a37f12e421b8496a37b1a6c39e51bb8d3646c28dcc5e909d2204441f51b78af61c9a8dac67b0aea1c9a8d2c4410ae614f28cbc0e1018145a633d8728a2c315c429e51578ca246c2888c70f04260d3c88851478dba1c1a89bc2090c5944ae267911d886a14d2407c4e9101e208a889c0f90239442e283850109ae0472863c4d30a7942fe36f862c900b0f642f444f7900a204c27b50bd81be030224cc651093142ee1e38400a1331a648d8448588661212587c037161d18d63878634810b00e404248798bb64692221c01708851ae621986b890e7462c89b41578e2a055a0c8c71b032121b601590bc90d71bb489548698e36442a11bc673046d219e38c911290cb05c48cb486382de458242ec7152131216e019915690b300f48b44853840e451a1a6c71506990b5609f82d4890b1c4c2424851840642fa420c07b217520e607290c6864b1c5419245e98bae17a2300c5d90c0104560198114822700cc08941178066045a088c033022102b601880ac816300c405840af806202ba059c0310165073601a81cc839f00d40e741cb806a072a0e8c03503a10fd601b83f487ef00dc1fb43f3806e0fca3dec8730f7920d643988388eeb21e43ba47f790f221023f5c8530fd51ede42987b68f5b214c3d6478390a61e0a3fac8530fed1fa643387e88f6b219c3da479390ce1e4a3c4c8670f111f9643387f48f3f1f943cf4811906a2042401c83510051e7641a879c9097216c88e483b90b62162407c869101d20c6434883a8fc31f8441847ef8fc21fba40ec7e1103920363f0880c8ff71f843fd482f905e212a3dcc82f0f711ebe41787ae8ec321b43b047e790da1f9a3d8c86b0f611aee43286ba8eef218c35d477590ba1aea320c8510c8101363bb804c8edf1dd4026476d8ede01323b1c76d009900363b1800c8ec31d8400650d78d06176486b43218e2a0c82194c71506510c8e38a8322864f1c5419347218e1e1c8239ac7110e6914d638985348a731c4c29c45eb8bae17aa84ec673213943ae01d90eaa25f00e48975139807e44e287bc1f921ed028607280a0a1e700fc8795105843244123ebc7170fad0c5638d8314a1d31c6c87450e78e3a439a870c1f921c143460ff90d0a36701ec86141d9807a07620edc03d03b5077601e81dc83c300f40f04401807e1002202c03f08090ffe01f83fe87fb00fc1fe4403807e100a39dc7190e751cf638c873c83bf00f40ef41bd805a06f22a0c71b0a8114fe38d853e867b1c7419e45458e36151229ec71b0a79150e38d85428e571c5c39540a78056029a051c02b0145067e2f0819e87a3177c1e840bf807202fa061c039018518362ee860c823f00ec08f412180760482092c03b0249048e01d8122818300e406040bb807202ea05ec0390179029601580a4815300ac054411d807604722fbc5db0bed182e2ee860a837700b40dd41c3805a070a0dfc02d037d070601681c087cf00bc1f343e5805e0f921f5c02f07d50fa601783e887db00bc1f643378e3a0cda19cc71d06710cee38e833a8bf3176c2fc45fb8bb617ea397c7170e5d1cb638b872c8e531c5c39447278e2e1c9a8d5c039235544b638d912c909b00f442650df805e437a849c02f21251cde32386430e6d46c638c8736961f102c25a40858176020c042865c95d32c3c145828d15d12c3e5998287161d46be20085df079a1b32821cdc502c63aca7f3c657044a088c3668fc989aa135c014484f826a213a7bdcfc91ef60ef47b54fc9877e0f047f34fbba08617fc7f047cb85fa1f2c0d28fc90bfe3eea8d5c0e1091646aa8d6c6bd0e0946ae04280bca3531b7c2ed85f70e0e080c8c842338cda0694119519da33a469e01f8506a34b178432b81bf04a1468e1de83c11f05463e185918ea3430efc1e08e0f02be3c4a8cfc50322a31afc38444438042110c8a8519d8a0e140c1e683fea33738ec0b68f94a33305140ca51658a4245924cbd185132e2efc2aa8bc8a32f) (ReplayFast.packedGroup 6 0x1d2c4e9488991124d740d386d906d6195c33e914512e2246c1be8d0b077e357a48dc14700d6081c48d49718db217742f086bd235a1c24105918f03b60df48be8d3713a225c40e48982a2fb0df49b051458d7a4d7c66ed1990e111b6602b8059032a1b62444c1a726ba0dac36485db0bba1af433e8cdd051e0a4489b87052322462c44491990db1337632686570bb60944878827a9113176c2ee8291231e44dc8a346d991120df436c491b84060942202c1db05e9069e1bb935d06d6193432a88ff26da018c033806923c6065416a831105ae0b9420281a70d121ec424b844b26e209bc14d47b18d7a10b48a246898d7a479a0d3c64d0caa069c24e841f09411016363851d0a05069e2ed85e100d206fc0318067032a101c2ee85df080a112c68b8d2f19ba350466192df034e04ac0cb81e5039e03243d8876288972a7c2cb8a7e834f1a242ed85e100d206fc0318067032a101c19f82271a2e34bc9b88cdd1a82330c6c992df048604ac0cb81e5019217fc65387630ee21dbc6d4806f0efa1dec3d7842d015a025c0d3844b035123fe32686550d8e177401d8039007e246c28484a1122645f447f536d8cfa1cc41b4836b0bb617741cc839726da176c2f082e5061206fc9bb8291231e1d2c48e53778c9a195c128827d0056036c8c75375840606fa9b9c46701ce132a9b8cd170782355a9b7c5db0bba47629b6d1470c5a1af4384914700c208248cc9368a6d7341c15d8cfea6d34d949b3cd07077a340a9b2c3bf078235129b1cd931b4213cc66e535d86d24d729b0d35f1a160f046a4824302da32629afd35321694d763a58ba6a6b7082c188535982e2369a9abc5db0bba4d5603380650c594d4e03080e901c621e29a8cc6315814d3e35e872698c719348d84c5d98c631728bec59722f9318e32691b10e96318a9a6c42d269703b426453498dc61cba9a3c6990e791dce3b98512a68b190c325827ea68719e42fa5341878e0fa227fc4ff0d994cfe3d1878702114cf60fe81dca67718243825339833206ea99bc0e5216d4cd62fd82050be92c5e25684ab162d4cce33f82549fa338c47e8822d1ff54cc607280ed08e94cbe21d85710a810ad636582b48447196c111822503214cb60749198a657080c0e153298dba4952922c367248921ae2ec886aa64f04f408f53258dba46d2991cf731f220e8c7bf5321827e048a15ac545088e0ad298fc4d30a014c7621d8314a6370ab419b53198ed61eea41fd1ff07ca0f1c2804827904e2092401c803107d4c5e10281c2a62b1a048d853138e324c4615286cca61f06640ec51238972448a986c145261703ac0c953098c2217a2983d3010282047c87584fb05da4bfa981c5df26054c1626084cb01c21282981c4070bb6364c1f484091b114c0607d80fd25ff1bf436652fd8046007408c927c8243048497dc0fd01f61b3297cc07901b642dc051929d01764bde21b869d0fdd4bd606e818aa5e7190c3288474a5e31834316447b88f6192423952ef8566088c19d478d88120f14085878d07b54bb62ff81cc862f04fc0fe82e9062d4bae3d881cb04b202ea974c64b0cb611da973c16d01314b9621684caa5c703d40ae810aa5c31b9c2fd4b518ff61e6224fc2bb09ca0b445a844998932127a96fc03700663baa296c63100ca14b296ec42d085601a4033831906221b8438252db81da132a96cc05f0a594b5e23384caa5ab039c264525f80ca497a969c1110012072a968c29b040e082438652cf8846100a966c6430ca211da3f7c67f24791e363f7878c9887184462152cb82862142964c06900c21322963c61107b94b162078770a54301bc95080aea58703b426492c180d20a6a178c2a505e14afe33e86e50e5d117e22f84690cb94af60f78033025a447a95dc13501e613cc08a40ff81fe01ec1978158a57303fc36652b7833a06fa95ac5f1037d4ace084800301254ac6304862ca55f13ac29352ad85c61b32955c5f307d14a869508096a55301ec05145ef8bde424c31952a7810e054a952c3c7217618841f452a380de02bc04a92a1a2961dfa94fc05f098949a60849269022502c603780b09edb3df41de8f6ca53b01e406d80bca5371b2417a5299840206fa94bc203037944860179120a52b17cc1f6529389a6140a948c4dd0d994a3e06580c91ee54a3603b80aea517035c0668e72a013105c2089008a513105c6ce52879b1e34fc2ff8da2a50b138c08552838f5e1dba940c2e7024549fe3b7882f0c3d49f67e48502a177107485d527b832e069a93cc241037925b61a0835106a625b293bc26f01be0a4a939c21924e6495293ac74d13d9491e38e9246a4e71b0419d525d855a4972938c0e3015149be09e8122a4db0374060526b821249a63c38790a4cf036c05452658dca0d9c15387290c960cea603c2ad05e52d6e4df8c07020e2d6a931c1f1223d32063a6875b190147361b191cca4c31a6492651cd8da64732925c2ad071a492c926432385420d041914af5868a0d5c57a525f80be0a6a92ec38b043e0cf222dc43308b5496e080925989ba00840a952578dba1c1292ac67d06d21ca2404c0d3096e202404b52538e8227b2928c0f9023d48ee3a0923aa49f055477e51cb860e472a926c38d0e79492e329833ca49319f43945247855a1b328fbc50b23ed490637092408e6b041c4f646b38d661cd28e5c2a52395))) (q (q (ReplayFast.packedGroup 6 0x1bcc8d885db0c3e1dbc5ad8d9d1b1a179435389a31a9e121c1218207197a327c01c80df02da22348b24b5b8d4a23fc6ca824308fe32a422889c08edf36a43528d9a8c3f04c43268655092e2d6c6288da92606364c6cd81f10bca187c01b80d70edd31462ed8c510bca36745d8847f1b292ec65d883d917d53146628859117f52fa62f2847f0d4a2fea18bcb4d0db2069c18b86bd0e0a176c2ee85d10f631ec48ec4bb382ba03d4427431786d61b640d385db0bbe1af48f783eb169a4e149bb831719fe344c68c8d0d0bca1bd42728c20862f0dac36c8c5926ee069c2ed85df0d7a47bc1f5859d062e2ecc4be8da319be362c07984e5109e1d644da4bb382da2ecc9548ca117d232a25d9c15d02da2ecc5f48cfc98b3018402f831a97d3176c2ef83eb0dea30b41e084e51936090c6a5431786d61b649bb83130cfa069c35e91ef270a193432b813f062e0b9c18d8061040e094413d80a300f601e45f2815d075a33aa5f2c97d1296350c6ac825d19892ece6d18cf302ba25f25aec06700d20c6a354cd990d5235525a6c67d06d62d7486786d8969311fc4f0c4ef17c927065d8874b1765268e5a68be9020e268a36cc1a70d7a19f436c89c10b861c9a4e0cb490cfa1af40d386d91742365c4f0836906d61c9c8f7857313812e862e287269693278436c81a706d20dac32685db0bbe1af433e872723de1c242b983eb236227046c283bd1aa6090c11f8ca11a56114415d8b4b0e8e2d224e0c1550bb6177c1f586bd0e122d745d089c10df22a5c62c8c6d827a062a62cc4e519a52d7602b935293831af438486c7021e140c27886f9138230240838b5c9743362467c86f909ca26dc609814b1741314e2998cda985b176c2ee8c2d185330843088c2896df044c8b3851293c31b640d385db0bbe1af433e872723de170c2e283eb0e12358c6b093811ad24d843528c2d18da0f645ed46d98db2341c4f09365048605b464a49e18bb617744f0862923c6319a4f0c6bd1ad21c1c4bec97d0eb227825b4c15f16d11b6662986d9034e0dac35e91ef0e0e176c2ef83eb0dee4da41df823f19fe34349b585e516dd314e36c83bf1a312da606780710ef3024c3bc81888db31b6463349dd88fe2c3a36cd1e3085210bc1b591e7077e344c9b586f9137e2d520d3c5db0bba069c3798c590db227740c78d071a322da4317842f0df2344a5b4cc590db227740c78d1904124d9a5b3c40b0ed9277636c8c5926be069c1b5867d0c1e2d9c68389dd26a646649b04b678bb617745b4861306062d9a5b4c30316d11b6662c935f034e1bcc1b585db0bba19f436c93771a324e0c6295387884a45129c1cc590cfa0dac36c81a70de64ddc68c935f27054dde2ed85dd041618bc033831a98b34d7c0d385db18b24dda9c2c5db0bc24dd29c1c5db27094dde9c3938326be069c1b5867d19524e249bb86f3040e0c6c033814702da368c8a28d8b09ca26ba9c4c6570bb61784128937512e14e1e9c1935f034e090c9c383c11ab14e1e2ed8c598bba4e14629cc530c3231629c2c6130c2e31523e4c4c70f914e0e0d386f32703176c2ee8628a6ff0074051537d8bca34329bdc12b02254de63f58794a6ef0efc6b44c05806e00cc66a4c038bb61774602861318054db63638502a6c34d8437a86f71ac94d866b486f91b454d7e3ad81a693c3176c2ee89e10c26276a96bc18512c516be2d785b90b66367a2d7cd990b5e365a443c88725ad479e2ed85e1040a06fa8dcc20504a145f633583d9237126fe686893789ca344a0d3c1a706d6176c2f0867d126e018c030805726a6319c0df8879137e45148f3935126ba45f42de8d82a6bb16f46ce517d8bb645f29a8c5bd1a51479e2ed8d1919fe34348bec75d0bca276a8a2c5db0bbe0fa24dfc879030a26fa43cc05700c2039c0768878937f015c9a99350926f19f41b581a722fa479c8a2893718ce1ec421789bf030a4b5e68885b71a2526fe633836b137d319e2ed85dd23b244dc9b449bf8c9a49d439e875d26ae1b1c03491e30d121ec4217831105aa141443389bf136a4b4428692d71a2524de8a2893718cd49d63ae9274a5af0f042de8d4e98cf19343ae874d236227b249bc6bd0e0a1c1c32b81850eba1d349ae8d030756342c49b806900a6016c48d92d726a11dbe417876e926f346435e87070e0a051c32b85db0bba17840df919119fe0944172802b1a02319c035803f126e17fc6874c678bb6177434484271a1e34342ff85e518cd4d7668c86bd0e0e1c140a385db047e081c67f829b2322219c49d8c71127a179403584271a194d4668885a91a2d45164ee9144910f16ec2de8d96907b1bbc1bf8603039220f2442c885110e01aa96fc461084a0f9a8f3c1a718c632063ae8c80a2fb1af433e872698bb0b6c66349e39a620aec6b449dd80ae01640ca497d8bb617744ee89e90c22278a4bdc5db0bba26d44d98611136125e62ed85dd12fa25ec30889789857176c2ee8c251862184461549d18bb6177402a80530c59069e62e81a726a1260e0b8816d194525c66b483bb1ab1222668f85e51ac11b669af814300ae06520d3c36b0cfa4d740d386d91112090c1be8d49077a0f046af935f1a1523fe6ce86ab1ab122269ae81a70cfa0dac444897123c522260d3935d06d619f44c188ff1111260e36c85db0bba1af40308879226e1c1c4b8c6d922fa) (ReplayFast.packedGroup 6 0x473293cc20124f14a3e066928ea51703649455281827e4a0242dc12910b521660fd88589073081c41c515380f2454a0fcc1f9261d4d0620e93408c3f036c30f5435884e45128f8c41d23e143de0cc90f6a1e7107487950e1805a4382a19c38d263550261559408a2bf04d48af49e1890e278229bc2070a6d217e100824105391f3642f87cd05bd06a61f281a907d150c620b80d90ec550be07380a8a85b10ac295542b89e603dc08a54298d3a02eaa13c4ef08fe0fca919c1bb246606f2a12c0692847018c14e54218dbe17daa0fc6490939507628d8506a52b10a494a528581ea04d40b39284827707dc09d87708b4713bc2d18514a837039460d4807900e12caa0cc6530cb61282a0bc0e708ce4aa2986c5c726195056113829c8037006c1f2541384125046076829c935b15344e389ad0abe272a3b3c2090ecd503e04480870cb9503622493c2a817181c24683fea8130aa40145407832205340145143827a450a903c71d240d501621884568eeb1b748f7436186c20a7c3ba54038a0e46042805401883e0ffa9bccaa91516164455a52d9a51a03dc9bc428180c64b6213cc2810ca609e29ffc43b0cf614f435f872ea69319d49a453fda1ce1b94325872e88d31c6c234807b225a01f29f8d3f108e14fee0d7819e88e711cc23b86772681474e15691d2a613198498453f981ba470a9fbc021004a13640a88542a7eb1b0417953f381c6306e03d90b68a9b306c2a4854f0a9a26e2606c9c7181a15b4626507f813a086c0454ead9d5a421c240907ea7e319fc85b847aa7df1afc38253ed834a3efa60dcc1b13ae154c4d74c1b8ab6155460d53eb827e0b9c08e53e9a23e206c28a47d1860a1f443c78110a7cb01bc9f253e788fa02f29f2c0c7012906a633b85f68017002c0d453bb878a4eea9f1c06500c2062a9f0c45f01454f7e210806aa7bb1e8c0c453db891e02f29ecc41f091e0ff29ebd11f0f4e06226b6c0e71ad94f560ae8188a573058c03880d322ba4efa080c1012571095e0a393a8849b09343258256a7a704549e8cb5107ed4de68518110a57713941e292bb26f20f7a9e7c60903b94cfe99f8188a77b058c9de53cd88520fa29e5c42308014d0e0dd9343037d12de35284b6a79311b405153c781c6028a9e2c0e3216d4f0e1e3841d07c94f062138526a77f034c2288094a77b01c404a53bb88160fca9dcc53315554536095914d02254ede105806aa76b01bc06380aea7674bec08f53b185da1b329d7c07901b6028a9d6c2e10d994eae10290ca9183230445f806aa753082c18d53a780f621b2962c03725894e96008801900d50b26007801700d50b0e16482c30d994e8e205847f09652ec68a58bb0a743017c031852ea73f017c03082e105820c429cec42b01d6130a9cdc46d07c947ae01b83c523d54e6616181bea72f082c317460b8d2a182a971c13125c501f603e807f0cb94aae21492aaa67307e499c50ed85de43b2052c06100d2029401083e4a72b0f142ff83f4a727091414a52bf80de114404b515b828249428a9c0db216d2ede01580e300d5122e24584910cb90f6e20483c507e60f6c3f387f290bb0d041bd885c932f0dac95f4495892a454c8ad855f0ac62eda24acbb922a5124e4cb8493092a15b42b48990892b124c4d6856f176d124e2ad85530aae263a139c493092a1972134c26904e619729c8c4f302254e3e11680968be317c4878538d8f72073a9c5c06300c20fa401381bea71304bc019841b24c54e0e07a8167026a138c8afc10b22be144a9c0c0f921d542be03190aea6ef007c05d41ab83ca065c0d5476781da1d9a9b3c413223d4d9603b80aca6bf1b9437181be834f19f435e81a70e514d4e127825501ca028a981c4f319bd351e2f5883510850ec61d88d4707763572973c0cf25cd0ec61d883b51a894ace04090a0a2e30f646c54c1d8cae3072690c307270930b66908d1f057a3572613c0c91979307612a8c4704a52f6e30b8c1c97af04a4079811097ab17745ea8c2d07b22f6c3088bd697ab18643098bd507b2309a679ccf31b1610446ce4cf999f245c46985299857a49ea941c0db00f202ea8f3c0cf227b01c40494c478bb6178494c4c4381b2032c65e4c3f8bb617746238c43187d348615c82bb1a4135b623380a299f307c40f58d1a835b4a0c0d64cf3883210546c14c95832e44f2628c5ff1ad92fee0b7815d19d12fa606780d7193d2f963b8876d0ef62ec63c392b296b711b41f54b4d980630225a4c16f02da325a4eec2e5247d246e00b804f01451dbe36385010c9a195424b8d111a1e344c4df8b491a2d1b666ce85b91b45187e03c80be862f1e5408941a78db20c5c0a38b4d06d6069c32686550cae176c2ee85df0d7a19f439391ef0ae617041f591b10c3e4ddc5ae8c590636014c02d820703fa246c95480a300f2127413e83ff17ca22344d1876f1a2e057467c49a39a1a0574676488d9a220574678476f8bb62d6c5628bb108fe120c65d461fa70a176c2ef83eb0c9a19542ee85210a361c0c20084970c3e33fc68c8d0d1a2e34445f48d0e8c3f04c42ef85dd0a36148420087030bb60fac9c2859d0c3e362c6928d891b0636040f880d70d4a277230fc64d0caa177c2ee851b0a42100424b8703270a176c30f8d311a5e34a469386a508fe2ec45fd461f8c9a19542ef85dd0a36148420084970e06)) (q (ReplayFast.packedGroup 6 0x52c91351f98ab251d23bbc7770dea47e28e0c53f0a821afc8e047dd842a09f23cec79d0fb9546607685ce89d3175c1ec84e886bb0d74107828904690c5618a91b0aa2f02447145131842644c291ec69d247954560a58aaaa9bb53743935131864244c439043f987f20f42a89c02f005611e2a88c02302a1543e97d8124aa1b134c2a290e90876160aa59c56d069e52ca348c2130d21539e21d94e6a1cf0d9c873864b248952461a582110cce5242a85d0e105e94f1e03d93c6aa130db43ff550789a6491aa82d40f02a1540e372872a8d231a44218876aaa03194c12943e387c60f42a7fc593153d53f621d90c6a9470abca5154fb8dca19f41b58728a9f31cec8d8832d062b194418a54f78eb22aeaa7ac73b29e7434c8d854f193260f644e7510f8bb21a2c88754ef858a1b32a76c425092d48be1078287245d53ae8ab90c6a9d300b416954e38dca4c428dbc7370e512ea637291b69687538c5a1835517510ca61a286cf099e052c19454df8876537aa73c575218d53963ac8c60a9c70d1c1a08b6aa9c32b04555859514fd025e03780c7012d088628185070d8a1b1c26b84d5007e088288dc7190d36446aa6fc575236a537635f853ca9b7053c0a690a0a583018c96054d9871a1ceaa6bc67b24890ca62aa832892ef0d6c1aa8976a987530c19e422184421972935c42507d9200e079812924d50ca638a86e906f20a8c1948802a9ab05e46e8512b8a9244aa91ec67d034e48f2a69c42707d9534637186750bf5533e017802d0bf544ae2c3912aa39f133c8e751db96ba476a99fc15d267d53361bd8a229c7338e40b68f92a997046c26b8102a993083c1438234979715a42a98bcaa98f195436654b385461b4ca5954c588364fa2a61c21906e95246a488326a21b0aa488654c18c7a1adc19054b3899a52ca84ac591212952fe2f283dca97b1b7c99a54bb88321dc2a5cc6bf0a8552de0b18dfea80b0f64a0248e7820e239aa5acb0b0c222c32888c66f0d224442a59c6f10c69183601e803f0c191ede32d82508397072c3db8794a9630dfc50e54af94160a1c50e549d899e5272373c6e7240d49ae9358110a67f03d4098933ea95b19dc2fc543d855e50f2907c4410a810886110821d005118fe38a82a322f21bc431f4811868a084411a83450122483c1d4817e90070de4913445b9006116a35dc34506f6084ca5544e989d2204435d54ab829651dca54c7df0649529e26986cc88b7154422d54a5804e0f8c99a54a3856200a2a3bc14b28ed1f660eb82f48c770574794432986521f6429c863b10c152860a58ab486531c54411882910c244d431e8328a93f109c1f254778aa251daa4ec4350a7151fe21b947ea93700b4015824ca93300840128150a92f0f2c21483e4a92b12e421b8476a92700940ad54918d6e212aa47cc59219d08d6048867304693c5e78b81631c255236717816d1f15522e1038292a89b05e40bd8f8aa063513427184e72061522656b828b1441521e16d8f62a90b0d4c51d548384320a9c1b2833aa903018402f8318a8ff12e424e547d84460ad419d547b9e42058c70d54798bb21bbc0e487cca8ef133ca3ac4330a714d4e9a9807b04a917a62a885e8a8e7039405454718c86194423843c987920faaa37c207063151b621383e8a8d719ec89145e98dae198430c84cf07b210cc2f488270a71514e1ab835315e1466ea2981712335474e1c591d2a88f4cd4a2383e4a20f00848835205a40a0ce2a34c06328cf019c0c5519b82ce3bda8c6d19b02e24632a29cf7502ba3c82575d45315d62c42a32cf2902c638925a0cb4116f60bf45cb53ed86a24fb2a31c1fd03b551860738c1aa8bf184463f545d8282047aa2dce8f090e404aa2cc62b28af03a40c5545584120a72a29c28d050e2cd2a28c61718d5513e0808152a89b40dc272903296830c0c1808b40a8971cd45bb4aeb85162baa875c6cb065e150a438c71d067a1b34080814f10e1439687290eb0a1151260e98278a88f4cd40348429037617daa22c02109b9510e06f829ca66b17ec99a81baa8830ab492e84d3029e136443981d30051406e80d84e5201519062198641109644d441286b88f9f01ec05347c7854e42940de8203059d0b7e16f82630f8e1f3aa1fd1d10186020c19d543d843a074c0cf510d8d960aac8868544a8771364222853ca16312fc858424f8432093a977d42725dd50e65cf89b502963042a1bc67d15fd50ce9268653286550ae2699160a84f007c011815290d31cb43248868a2530a2410793190469351e33e82192251180e33086111a8e18443014bdb8c322f6a8f5c40923d51f4609687d09fcf1c747f351af807e46ba09dc41b0275168e20685a2a29b03dc8a652bb881a4aea9eac12b27a94bf602c92fc8a5b10bc29645ef883e17ba8e7c6d7239d42fe03390bea81704bca1553ff881a509a8a1c03b22854ff62ba93fe88d3119c234538f81a24e3a9cac41527294e460979390a57f033495f53f7888a4fda94cc1e525312da60958b68a547031c95152ed83d64bb2952c429254948ee3aa923a90bf039442f53cf8846502a95ac36727f941fe10292b4887b10f483f539984064e629cec1ff279d4e6e213939aa61f171c9ce527b83ca49ea43cc64510f130763228c1ca3cf057c8f342f1860e0bc2435c68b10d549ce1b492728163031c05851cd8ada) (ReplayFast.packedGroup 6 0xcb4324872ca47315cc95a90e5946e258c0838a94a14f00ec01f85089207240c48080288567439401f82b3214e439289dcaa30b1a2aea7f0c2b50de11d16551859715091bc63a08ad88ce30abc366466f8e8a2b5215aca5f21321cec3378a85116a22cc56b83291576063c4b193a325ae134ca738a71098215942528fab1a220ad419683331f0e417c1a98637146d0ad6a3e82b50e464502337c73b150a0e341c78a1d0ce20c5445a88b328fa0cfc52493a315462aec9978a710cde47f48d88acd0ca207242a09101152a151c42186d3247119c61c78a1d071a0ddc196833322762a8c52486f112c60d6c45a814f11660534850870f0e362a548fe84cd0dca15b42ec81c90ce228dc31b90a50d9a42cc29d8fe0a27705341c6936522761d5c55d513ba3fa134c89d93eb217e04729d1c58b15454d963a88ad4a5a700fc9ef520d8cb6192ca8951fb9562162456e479d869602443ce9163869648323e6d163220119c614f86db05fa1f32131c68d04c50d8e33883630e4146f634c84a0a2eb107c20051018dda44028a0c71b298e151231ac6b50d5e1ac435b8634870b17742ed862e84c70e1487e81c922ea098a888c205037944063459100a13702440d28e06a0c301ec014505f8e36529a82ec28d13e91b968fe8acc8c6f18dc3a886e493ab00d44ea46e58c6e1b94a9550598ace26b282bc74f152940e621183fe9fa71a3430046918e2a1a4279dc43b0ae211c2772c09108b53a565478593151921ee2a3911c90971444a7b47d39ff23a5412e8fe08e230554954821904a51ace07292a88d1f0f64a8b43218e221a3c218884b0fb621ec35983208f5b1eb43e9486ba77647ec9d146e18c2221aa31bc6e50dc218dc56d4e9b8ade444243ac0ed098918de3aa86e115a915a62b4877710ea1c82192d09b0eca18dc1924c6f88761512614c74318dd2f6e5ed8c289c7b355c3558d9a9afb125c6bdc42108013256324853c82b702040ad4b69885a4eda4f4c51b2132547a4eac1e519291ed63c987b525a5225603780ac8ef31b34080853b02b112d61d683c120020efc8178207096a1d342dd85bd27aa417c82e842b01da23048dd829a896b0eb41e09001077240e41df902f040e1de425a862b075a0efc81783c120020ee481c82070ef212d409f8ee5044e090c71e8b691e7654c407993d50e8e1d040a3805f00ce259c82f884f20ae06049b2836913aa0554a4c86dd236a0f923bcc0cf2a6e090c71e44b5875a0f0480083bf205e0ee481c9531040e12d418d873b0ef21d2c3aa914113b2225444989f301da1d9c8b292568ef30eb41e09001077e40bc10384b506360c441dc90392a6206043bc837506da27a4392829d2a32274a4f4cd7b040e1b74a2192470e4e0a546be8d7b24ba040429d910702a6503ca12869d0d2e0a744d283ff01da41623bcc3bf075a40bc1e09001040e12d418d83b9207254c40988d7d1af606041138243048a38f43bc8e9b0072037c4f482692356223c83089d293d3037c14d477980de1de225ac3ad077e40bc1dc9039078240041039531096a53ec4f480ed237a3f4c14d51bd8e961d5414d91bd13e527a64f4873b228127a639d83ad077240e41e090012a6227a2929c74113d541868b285d09fa746f44f4d25313d512d61d683b920720efc81782c71fa60f0480082072a6204c40c0829d10720a5407680df1c7a46f48a089ed13a612d43a385d120c21c0c4f45141875a41741e09001077e40bc1dc90392a6206043a587590d4a27644f8914120c112d674d806f006241740f884190ee212d43bd9059277e4f94a069056aa6f031414e5535a5f60472a99c6dd0e4d54c60ae816d1e7638f4a71c24328354f561d683c12002497c1d683bf205e06048de94e2a6cb417c2e685770ae61c8c3928155284e441c95490e70dd2511c1f48e3d20ae05b4427514f81924f548a79364a9c70eb40a3905f0b76019c1dc903915821734a6e8577153625a4272810702ba415c51e8f3b07ca0d9ca4c54dd95be1d5456c410d8f160432a64c7cf28e649c48cd54bf81ca0a72a52c17b1be5116e3bb83d908b551363a8952ca7330d9ca81520b814e1f3c112833a843f087c905511d89a2164488e52fd8e2e538a819c3572991351e20a94be989305b4a2648618cee5292402c05125f91b9e2ed86e68eef1b5c40246e986d2351a367c19d2731127e17d849e86c31b541b0463d8c2631c2274c7510547218415143298ae61cdc8ab94dc85470ca431e87470dd20a8c38a952d2a661ddc3ad856b29ee15cc8f4943b07d61b3c1ec84e9099a40cc37287270c92431c3ac8c48a0671bcc16b8301062640ca194c3290eb22aba194c3292a611dde3ac89ec8d9f1d6463844e98d9e175c27483d90cd61ddaa99c75917bd18f6430863caa631d644b1463d8c7a1d1c3ac87348c7b18f44308747147918f6a9787510c7a218618e82d729e918f63a3952715bd0c9e411882910c244d431e8326aa5f1d6ca7b552d8eb2320aa95c75915ad30e661c8555138554a637291c4a53f019c94f55278dca47baa92c675299d548e02d802d00b20c6416555218c1e471a934c0f324d15476a8e8b06aa3f1744283841f23395476a7d8b62857f0d0415f5227868a489a4bfc345068225fa1e3c3c707cd2dbe0978b6eaa37194423c523d8e2e48f2434c57310d151d634e923ea44f)))) (q (q (q (ReplayFast.packedGroup 6 0x27b2257cd7109ca35aa0e3c1a10d7a191439483b10bb617746418c7718fe2e6433086d70dde17ac41b88310fee215c86b81c7095e217c4a386ab18c912be2ee8c7f0d06176c63b8661128a089c32a86570c8a094c23a828517c61ab41ec937d095e361464d813502f22f920d1c20b07624d5c18882b70bb617748ec842d080e274493d91210c5e1c0c2f081dd0c1e1954322833f058e068c14e8839044e069c23a84ed137e1a243aa94b517c526fe6388c8317be1b5c8f546898bb61d5463b8be307b236146c185db18ee2f8c25783d91a7204d44ea44eda76e30d20d1c9d124f6082c9ab91210c5e13b41d88311058e176c2ee91d90d1210b438186bd137e31943558d53128e4edc6128c350346069c8f780a898cb365c6c18d4f09ca4edca9d81a7186926fe4e8927b04164d5c890862f0e0630c44a3862f1862183c1e089bf175749ec8674b1198e22c445bb492387823432276c5db0bba476421684072a92248493d820b26ae432c492912118c20ec45c58c5718b6248c31787030de617840ee85d50c8a0c44632911116120a741468d4b1a9a34cc6a78d1d1aa642d42f381c70eaa340c905813901ae49149f48bab09da18fa632d549034e48ec632554b827e4e949f555498c5e1c0c2ee85db2a92550c44355498bb617748ec80632169551e91d920aaa8b176c2ee9543885a4762317c5dd0bb6082c1d8862f00ce0c62aa0c2c9216d54f63ad89f0a2ff05b48bf438584120e12a98c5db0bc254c2a5acd29191e114469253ab9936114c6c1537d992e35ac2288d6ea3d719a42b45171837a0b1c1294e3d83fe076a68dc1fb109930ae35e870897b334742f28d4a96eb118c1f34b718bba177c27e8400962b346c2f28d3893cf1b242ee85e105e6216494d49dfa6fa33fa43cd45f18ed10a62ed85dd13ce18444ef43b195b21d5456c83b10bba176c43c86290e06082c93d830723b210b45b893ab076217742ed88790c522b6471e9357041649ec8ec842d084610a458a8d21034e1dd414e80a90316068c68883c11a9d068e3558d4d1a3a352c6498af9026a13940698451034647aa5b8cd970d564eac6a981a705392d666c68d8108a2327258ac8790762176c2ee91d9085218a493d820b0e062b642ed8b1516971d5463b4b158bb630940d38b0b053a0a344a3d53d1aa521e671e83b115b2176c8b88309060e34843aa887916e2309408389de90f346b4a1a86550c8a2dd46988d8b10f2089c14681a51ab22d6414e933107b22d2a43cd1ad286a362c32a864515f2251c4a18c35162a45941ec88792a822f8a57cc1a70eea2c0c1ec8af896eb17743088c2b16ea31fc0d38775296a2f6484e89e6a2e338f456c8be1aa72176c2ef86bd0eb2321463a91ef18660fac8b88be0aa834cc447f553d89ca352aa53cd9d1a9e0a34a5a4e3d95b21d741d885dd0bb638f43148d21060e49ec1058ad918ae2db43aa920b034e4f7c14e828d034a347271ec3b115b2176c2ee8e3d18ae316c30887550eb2482c55e81a7060e34849ef8b6d034a34c271ec75d15b10ec656c85db0bba1af41d8862926ae54f493d8709085e38f40c98c669c7b17742ef85db0c521af4384851b279610bcaa094a70c9a1954363853d092e4de471e55418bb6177431486bd0e1210bc2e38c66aa7f1d545f154a78b86319a93dc5db0bba1eb603194a6860b0c143d6927aa07317742ef9038aa7b17742ed83b10c521af4a7343b195b21af41d887072a7235a4a9e862b077e515c68c55398bba54e2a9ecd69077a3562a9dc28d160552d62ed85dd296954e6a2886190c2231f2a28c5db0bba5142a61d4c319095146a288c7487631af438381a719090ebe1d88d091a0e0ebc68155378bb6178411f9531840206f2a96c64d0cae0e6497a827c8d531aa46d3552b8b86063a588c1a51621547e3848628aa3334b42f28d86aa2f11dc1f555139072081c2ed8c710bba31e43148ad50c26544c65481a7053a03a468c816d13d9544e56a87511905539e384842f226d4ace07c92b2a9cb13f424b54c7885e18b2a61c6bd0e0d529e030862ca9474e84a45c42b09915136a728abca8971d1c55e541f830a25a24dfc5db0bbe346438193cd137d239e4738892a81b512c61853df8eba2c229dfc42d070942169df85bd0b7642129eac75b0eba2b529dfcfb10b6e3eaa9ddc51b24ad4ede3aa8c30a7572df44f98107186932169d1952d19094e8e3aa9364a6934d243a3944ca6934d243aa8ad4a693321482cc74b15a926b6074948a8c7310ac31c47c5a0b215344d6856118291ef63de87c4a56b31c43ae8c56a41731943ae8c828673530c19c41d5804e07541ff51c58c86507a8dec755127544ee14d8250a1d30a1c14688d895f7153c57d50a7a9461b32840c6bf214d3abe8448eaf090242027f0c4b90931317e26990a6906711048de468f8d3210dc25045bf906616fa306c6930c1919be36e91c4856b10842158496856700b49d5414d856a297c7f0814d15b22b5c15993fd0e8a258c89d8a71234a15cc54a86bf0d9613649a4872f07d619f49058a0b158a0d5c34742b386ce43920a6cad909a61c6c87492b5212e05340a78c5f15ae425c0a688b3029e22d485084d30e360acc3374c5f923a247c62f90a129ee2b54159c6dd248e0acc36652b5a1d22aec2c78a84a4731d1c56a50e995ae15cc91c90e9218e) (ReplayFast.packedGroup 6 0x4f438582d125360aec59f49f38bb6177489b82fb0bb6177435e842f2a3d27b62ed85dd226d1bae20386eb081e2dc46c049df8d921af4a9b82cf188d25164a286f3070a10bc37c8d8493a331b466949bf84860a524c2d537076635aa4b7c079266d251637b8d8a91db01e40504173aa6e54c46b5822702e6024a475cd77106f1934368cd890e7a1a0e39981a28ad3032406a8cb487631d046148c7286a3184c3088ad484f700e401e8282834715a41a8837f1446068c1a883770762193432b86d10d0609ea368c945034715a41a881a30c7b0de453241a3834e0d441bb85db0bc2439c0e08a3d0ad2068c31e8837141d18f62ed8aca8ad30ec452743518346191435e863d0ad24da4476872711d61b441a8870924f646621a8c8ed07620d444758b8b0eb62e5a476c3b106a22e641d883510eaa2e5231ec3b106a2191435e833f0e5218f45cc456986a20ec432286bd0ad22e640d3872713be1b42475c6450d7a1c9c368860f0762176c1a88b8f034e2bcc336857323de2e245bf8b871dca2612368c3b106a217745c985db171e068c35e8707172e184c9b08d690eb60efc5c585c31a3115a61d8835103461af42b487070ea22e5a2b4c3b10bb60d445c786d10cd223ac47681a30caa19142ef86bd0c1e08243ab875117162e5c3849165170e4f34998856916fd18f61ad898486a318f41a889458346321443cc5db0bba1af4a738706908f17742f081fb03b920ee43c8d069063507c5604683928a1a0a3edc6570c9a177485989d08d07068ca61463d86a2068ca61927b26ae062c9b4449b865a0dba1cad4a112d10d461a883b1034e26fc1b3849b072a2bac14a8d488937126c1a889bf06ce068c1d8863d0d0625148a346838762193432b89d08c7b069c0d189df228d126e4b78351137e0d9c0d388310c9a19542ed85dd0c5218f41808d7f166e31d45d78b1318fa2b5433691790dde1a0c14687db1ab2211c41d826f0c021ab466283ef0902128c24d8bfc92df0d444df81a31abe0d9c4b749bf937e27b44f981a70bb62c2c2ee8b0d034617840e08d1f0c8a1af458886111ad218a439393690e12170c9ef49f3834e176c58585dd161a068c2f081c11a3e2c4430889df1ad127b64df85db034e068c2f081c11a3e2c441468d4513be068c6b491472a71277e93d9454937f191435e872705fa0c040d186bd16f6478c8a387092a56319a4c0c16d191d25162ee85e103fe07721a8c3510346357417e81a3128a28f24b7c3b1072d0d464df89df034e514c4c0835112dd277e4ef8b7d06a627ca4efc35b06aa26024eacccb19be17fc66a49d1872e09ea4dfc1a3128b1b2435e82ce90f33174680483785fa069468f48318bba17841d8825903c220c41cd8d36906317740e48ad28633019c03483108547176c2ef86bd23de0faa0d1c2a3228a0a8c1d881a30d7a019c03484270e0a0c6239ac7351a1d18f6a9c85db0bba2b5431e8c78883720c420d84191b2d20c69448da28fef176c2ef92de8e6b34042ff8d188dd7105420d8d848c7f17742f0933c8c5f0ffc6c045eb9b02179469345e789ca34aa2eacc9b09ca3282214c6bd23220c4a151c1a30762193432a86c90d86176c2ee85e10d7a0a8c8599385058e080c0de81a7190a551c8d685210a3613b48d784291b1635d46ca84e71b4e17042e18d9d1a3236a424b85e6885317742ea842918a234d22eacc790eaa31fa214c4290baa0d6c64145d58eaa1752214c42913d9179e0b7847f135117562ed85dd10f1137e10394108547068c32a85db0c8a17ac15182070baa24ec49e85e70c5e35d4a8991ad09be459438f93b7266226fa317c5db18e224f449d85dd18f20ec42f081dd0caa1b2436186450d7a2c5430985ff15aa46b48b285210a3603b40729331235e2d645ef45e78baa31842ed8c710546068c9ea91ad028e43bc93a81850d1117561518207034619542ed86450bba1af42ea87550eba4ad49058c5b034e1ca4308829d27be20e49988ca913b202445e845d58d921af415181a317c246b429086c30bba146c8d781470762178410381dd0bb61d5426f86a50baa34f46948d8d1b0617fc2f28c6a8bab176c32285dd0d7a03b42e086eb0e4e517a26fc1a3235a0ec435e82a3040e46442f586550d8e19146988d751072137c2e087271b4e11e429e918517c5137e6548d8b235a146c1d886550baa176c32284751b3a11445bf8be317a62f045e2924515f2179c26f863f17350a8e0d183b10c8a1af431787050626321464092450e3e51345f08b9515aa2eb41518c308c5f1cd40d187f7078217ac32a86c70bb619143178c710d1220c4641923b0b86171c238853d09da26fc5e595189063191435e952b0e4d18be32286bd0d561d74317828d294e1c9c2e08b088fef176c32286bd1ab22f6463892b528a21d5435291ad18ee353c2e087268e6b068c2ed81a7190a46b439a8d5917b22d2c6384735828e069c64286570c8a09440d185db078218bc49e8c71190648ec29084ed0e6a2ddc1868bb70d13277c68c462f87821d5435586a7241636742e38d188bd7068c1d886c90d7a0cfc1698313235a46440a38061040e062c1db83b91a0512bea9f8bde838f09f41cd41a38d7a18bc32281a30e52082c1d8935706220adc2ed85dd23b210b420389d124f6448438185e10c1e1b2486081bd09da071c257875506b6)) (q (ReplayFast.packedGroup 6 0x176c2ee83b10e822fcc6d08da90dea0d4463d4b4b8dea2b5259fc6bd0e0a25f259bc47d0b1e5382589c64d0caa1272588c0eb03152c2e2ed85dd0d7a171c31491d90e112be6174863e95a7367c2798cda8eff50d441b877e8dd71b1c2828d910dd6367a4e8c5db0bbe0faa4d6c5db0bbe10945ba49a3828a42e24c2d1b1034525e66d28d9109ea336a368c6d11b3612046c9496fa6c625bc27784f119a925be6c784f519b1251609e92509247176c2ef807b08da487c9e448eb807603e405e48599a2a05ec64648378bb6177c9e6477f9a32344c68886bd0c5d1bae6d38cdb0dea13cc61f46d18906121c6c6462f8e0a168e37a86a515a915fe01c92308acf119c2c14429977245521cfc467285d0a4e2b28567179109b6322934e83cb069c2bf41c58bba177c8ba40bd8bc2177c0159060816707ec136884c8127024c05e8d0c812702cc6b085dd0bc207146a580b3077a3582038c07101a2024a0e2c1c51a72216447540bd81660efc6b040b3817a352c49180b302e703ac86740bd816603b405e8af902e602cc0b681711936505c6c340bd816655146c581730d92176c2f086bd017a326c93c94e31a4a35ac16982bd12f102f605980ed017a033c57c40bd816603b40b980bd229619340f2809300de32e46c491b103461ccc6bb828584de47920f2c293016505ce05981732a8a10a46c5417382e6343405e914b19da0a1464d816303ca352c0a180f501661e1c0848135073e3612214c0bd229633b41428c9b02c607942148d4a83cb03440f2913c885305cc68682b70c1e02cc0a19125028646b41cfc5c721dd0a4e11384de82e733b41428c9b02c603d405980bd0f0e452c09891e70526042411381e51ad60adc6a5820701da55140b9428599da0a1405980e7017a1e1c85a85c70b8a36149428d86852703d405e878702ca042415b82bd270a3492142c0b301ce33b407a80bd0f0e34344d1813102120adc9c28d25057a35ac4918d4b040e55141218173852610a492e836c816705cc6a5892311d6050c0b980b30c9a0a1486780e31936058c0bc8ced1ad60cb48d8952c850b050c0b98d4b017a1eac0598d39073e452c14290b91935101e07190ce850b0794049806f1972037486741e58bb61784113822d252e34920b9cad3080e32e42d18c9b00de02f43d580b31a720e7c01a82851b06452c098817302da34949f281e50ee21e943c080af094a06222d1c4071972081c05e87ab016634e41cf8035050a176c2f0927901ca34940f285a30486538c1498ced04b201dc8678d0d02621dc43c080ac8b4717842ed92791a4a101c10380b31a7202f43d587870c9a195c36486bd1ad60b4c15e9299044e4cdc03d8ced01ea059408481310252343466989ad05aa0a0a203c0bd0f5602cc69c839f0f0e00e42038d2513e6343409885a3005601e485080f111da35ac15e816f0211168e0598d39017a1eac1cf84071a4a0794142803513e6343409887710f4a452c32a8645193611d40b685a3044e069c97393ab1b0e160c2ce81888b47037c103829c880f00e410380bd2296176c2f0802d270a06f493c82c7056e089c64d8d6b02f22ec489e812919da4acc669439f9b06176c2f080d9019a034c6a58cb9193623b493c896f1ad63494113929881670a146c181fd109a02cc06c80cd1a9609b465c4285880e0a12059c0b30c7e0ba4669812905ca35dc2d1911f0f2a27444a240b383fa213412c85db0bc218bc3ca8783073e352c1368cb9112a02cc64d847d090249e46c08d25207207c46c5439f8c7e0b946bb85db03da349487882c7073e35aa05ec791017a18be4c2863e8567082c38193be850b176c2ee8b131b0502f605e8cd3025203cc3c88b0b022502f6368877f027e20dc6bb8b11017a352c142862f19360acc65c826f0176007408e462f817a352c103813f0da21b242ed85e124f220e486042b38efe20dc6bb8b11017a352c3178407027e1b44a378d39006a031c091851d1b0a04d4159462f850a081caa542858bba177c03180df01da039465c8d83193602c423e84810c5d02f609f86d11a7200d432686570bba177c14281e7166e09f4091811d003a2cfc05e80630172037407083ff1a1a360c6c0813116cd02f6368813f0cae19341428b3704fa048c08e801d167e34e40f38035017a343409886eb0ed902f609f86d10cae19341428b3704fa047400e80bd02462cfc69c81e7006a064c5a58d85221604d4247876d082e360a5a5c64d0caa171ca724b3f818a036406a80bd1b06343424781930b8e442a375c5db0bba101c37591d91b152cde41b8d770da219348d8839a9627105c6798d850e064e5a588c8371aee1b446318259073525161d58d4a906f0ddc41b42b385661db2368c64d128a0b9c3688d76961b034c3b642b38bb617840f281e703d634946a58d8b2a6e49e4aa282b31935251616b879112892c2e6c484eb0bba177c27884f51b0a35ec6c04af9a19e3432569cd0d13e7050ca2b49d1840e17742f081dd130b0ba416b894597ae334a2d1c035006634e41748cd2856735ac1598207011a0ee468680e90b46307414e45a38bb6177418386288567360c10388171ad61b241dc8d0d028603a4860946f05661bcc3818d811b0a168c6c441c581d2071416d89d0838b251407481c5130a27cc569818a95e71d340d14ad39a4a0bec36486bd028a) (ReplayFast.packedGroup 6 0x1240e58cc50bc2176c93c8cb10bca107c5b88cbf198a012427285db0bba307c8d68bda823300ac36385db1956140c29b89e7196e211c65982db148d042e085810f891e0462085c645026e043ca7186bd282e1cbc01c86c70caa14f4475802b00f2428407880b3039617842ed92790086079423e82a3021605dc66d410b8086011c02485db09ce05c408587850f161fc43f58389181e308c2ab83e0871301241e985eb272a2c52151ccdf1a6236a46ba93591b2a13d415e926883cb04dc03c912e83a301241e985eb0bfe2c52087c079026e043c89741198bba177ca00410f80f204dc0e585e10bb649e4062864d091e0794087841b0e7a1a0c6bf410f8bc204dc2ed927900f211f424780c5021e02cc024864d0cae1b242ee8ce519c633bc9ca8197083617fc3fc873d067a33ac52e87b903460e24976410f8bc204dc2ed9279039601e4087847d091e079436486bd0d8e45040598045018a01241e9864d0cae1774151841b0e7a0cf40d180bb04b2046458a85e50bd64e5469185ff0ff229743dc838703a104662478039005601e485086c70bb62ab42c9858915422adc2808119097218e41479266883709bc05d42a38092176c2ee8cc913aa35b42f28c53189d079609b80b30092176c2ee8d411a5e364c6d485e50bfe2b0a0e5c42d13d904e609c8112830f0f141f9410f80f200e401590a10d8e1b2408781028223072c0884177821e010c023804908fa123c4bc8d9102260f1409cc7950fea0fca09bc0d501ae15a45bf8d4f00f204dc6b68d54826f0124273854701aa15a45bf80d71a9e04dc087804907a61b1c322818715224a742f69123091e2a3c9338a691aae35342848557034e13d460541378d8e1b2435e8ccd11d6339c8a08d57026e04e46aa8533151d04e623393ae826f333447586c90d7a1b1c8a0804907a6139c4a38d5508ce17040f292668127102c88f406d881e447a024c093286a024c2ed85df279a0a8c2ed85e1026e01b40248da3027207d40f881eb1aa634fc93c8789096618fa024c09302ee176c2ef8b5b00da106c0f58137012605dc3fb82a30b4634f42dc80488b470a8c036841b03e204dc0f181f50db21e240228af90b451e265a4953713011b6632b85db0c8a178468e91712709168e2ee85e103b6096431f82d7016612cc6478cc9196222548518bd6896734844be4049809201140f185db0bc2324467c9385037a0adc113816d0b45106e0368049008a078c09b809302ee1fdc15185db0bc21b6420d9385037a0adc16382271aea05bc2598ca90b472ec49ee44b781be0a12259c2a302ee04dc03680930fee1b6420d9385058e35d42ed85e124f20ed46ac441b808a0a8c0498cf9109a34c431f825903da0b5c1748d5919be02cc5eb8cc50f2a453c3c18cfd112a248c65441399b4607c4695406d80da12cc6c781370b5e0a8c04981770fee365c06b8da30836176c2ef8131258a1db43bd878707d611242368789194101b604981770fee0a8c0c088870126176c2ef806d08920faa036c09302ee1fdc15185a302ee024c3fb841b026e01b425985af054604e42ed85df0eda01348a58787101a1e245ad80930fee12dc64f4789826e0a8c04986bd02da02540018109056e45143828b5c8b5f2df457c8c048b4703145bd8be900f24f22259c5a3012501b604985db26820a8c04981770fee367406b86d90272106c2ed85df1b2a00dc2d78ca910161db4026914b101a45141f58063089202549f284b300da4f9c66245af812605dc2ed85df16b504de04981770bb6177c41b85af026e2d6c6544137812605dc41b85af054604dc3fb841b0bb6177c1f59341089211b464e8ca1193e00dc2dc80d70f1120de41b81f503ee07c46a289df1a3d20de6b481f303de35644ef8d308b5f0a8c09b809302ee1fdc20d85af10160a8c06780930bb6177c8a283eb2682018c03484491b2a00dc8b7941512e1202e0b682a28f13013440684b68b5f0a8c35e870b02da25f22d1c5db268105de049938702ed07f632686570bba17840fe81db03ba435417280ed23e505de04985db0bbe19140bb86552a2d05de15180930d92176c2f086bd135a168c06b80d516f636646cb8d4f00f249e40508d291ade05dc16984e3057a25d22d1c2a3012626b42d785db0bba20dc20d89d1089245149a080550b462b4c6d18da71b3a365427189b3167e2cec1f888eb096633f4405878925c52cfe271915f270603c405e8cfc95a720dc59f85a38126451403185db268220dc4d682a326b2168c0b8861582ba33d22d1cb8902621b1c20d85af0bb617744758c1b0a0a30140d38ad3170e168c2b68c41188a185430993e895a705c45694b8982e2367a5c3c6bd18061c146044837906e024a5bfc0d5019e324a5bec037006a34ea569cad31b2104de09c81371ac921360f1884d19f12dee06b8c2696ef1b242ee85e103b6077413b82f29677368c9818d948f5330e42b6855313751dfe0288194866f342c67f80b31a02065c078807901b61b1c32b86c90d7a331c08182f905ba538c9758d0905a60cdc3c287a9057a4a64084834b16750a8e04982a3270e1dfa5bac6a716b31bdc56a42a381260a8c29491448547024c5ac94350c9a195436385db0bbe0a8c8d881a3106e46b41f5934122c2140424b835096cf1a9447f45a3a35a36646d385a31b3d2d669c3809286a3))) (q (q (ReplayFast.packedGroup 6 0x345427383d30bb6538c0e58d090d1205f44d841378012042c0218045018a176c2f08176823300240858043008a03142ed85e1023204dc6888177819a03646578d03011e49e41428336826f002406281191836069c085804907a61b242ed86bd282e34542738137184626e40be8d09048e1a2415982d126d62d5a08cc009021601241e985db0c8a178435e811902ee023c65780cb1a0649e40e58689039e069ca1784670e4d073e2ed8ac882ef1b1c3648102826f0124689936d09c2071460584f31a1d046608580090d8e1b24059cd11019a32bc081808f805617842ef857e801304640688177039e4db40e280091a9a33340688d5309e603440638cb5018a01241e989471356058c0478ce707b611f48e14009839e05dc9b681c5026e0464063810b018a17740e581d100120b5c42390b5198e32bc6898d010e6a343c16e84f31a1609bc8f2917f137900260e881370232031c08580c5001202cc85a8cae801307440e781cb02ee4db40e281370216010c0238045018a01240f290b51a26340439a8d0f078a13cc1fb93d30ff200249c641e583a204dc08580c5216a331a0e8c1cf02ee279c42381cb26da277c0e281d10546012436485db0d7a336466f8cc919a2079424f42a38d7a1c2c15182b5059a350c16d8d68859b25bc5a642a39aca0b6c69f41d18092176c2ee81d10bce0ad494382a31b45074636486bd05a2176c2ee8b8117062cf40e889e2856b139402441cf82ee04dc08c80d1018e034c08580c500921b2435e8d1119ae32f46a78d97016634f485a8d6313ce0b6c4ef82d109ca34a415d8b3c82ef073c08c80d3021605dc68842a38bca2e320bbc13702ed073e06281372332073a0bbc14502ed079602483d30bca2c5444482db1991073e215811901a2031c08580c500920f4c2ed85dd195e340c01c810f039602cc6808735039e14dc0168689124d073e68c8cc70bba1af468389e70e0e0b6c37b8b90826f046406880c701a6042c02483d30caa19142ee8137039e07942e381c50b82331c6578d031a1e345468b81cb016613d422a873508f22f0a0f2c0d1018e034c062864d0caa32f46a780390166366c8d881a30e6635e413780bb217a0e6c00782b50a6e4a6a0e7c04907a6195432281e508ea073a0f2c6c70b8e32bc0878508839f146428d80490c9a176c32286bd1a22353c2e1838523621c9c6ce82a3034504de363850302320344063810b009204dc0e782ff063e0b3466385c512de079466d431f809217746898cbf1aa617140e580b312de367c943845517850bfe02483d30c9a19543228479097215dc2e285711a0646c40e581a3235a0d42166c59d01a2031c0858043008e01242ed85dd059a32bc6818d0f039602cc1e284f30e6a0fdc5e18c3d0fe20f6440a8512859b012432686550d8e17144b791b10a7a068c0f28da50092139474a41cf826e167408c80c701a601241e9864d0caa191423a8cd7197a365c6cd8497039d079622a84e11769073e02380c5039e470c67841378232034c02485dd0bbe07149e58cd71b2e36746cd84f109ca2e1a08cc10b191a046464e8137032a327c06681e5190d06562e3819483cb046464e81370216323402483d30c9a19542ed86450bba177c35e810f08ea327c06c8c9303ca10842e1840123621c9c28d81a3070a32a4151cbd50761079602483d3194e322436385dd0bbe328428184f1279632a42ea8b86839f13c402485db01ee2dbc55083d914d506569b681c482ef03140ca4137823232740858c8d018a1b1c09b91990a0504de36486c30bba1af429491ae8233322402486c707de0f140798ca709ea142408c813702ee321c243813882ef13d402483c5018a470c23e8138826f13d402483c50d8e1b2435e914102722a7c2c38a9c8233042c64680490c9a195436381190b8646c429e8ca30346139c74a411989ea01241e985d51519042e02380cf019204dc0858be9190e072c0598ca91922043c64e85ff023205dc64441ab96a24dea0bbc049021e32741e28ca709ea4f4442d4119819e042c09b8be9039632a40648c87016632440878c9d0bfe05dc01c92b3023105de02485db0bba00b449385e5191d0466067810b026e032464380b319222fa40e58ca9021e32742ff80c50092176c2ee81192a6e323c2f28ac28233322c0ae86570d921af464b833b02ee007408c8c9927d6277c1668c2d129905de20d8c9902330c7c4a8410b826e035c062810b16f623b403c8d6f08360e846bc410b8bc204dc2ed92790192012435e81cb0216331465885e5023205dc65f81ab039e2be43858cb70df62b1a0e7ccbf19761b1c2ed8cab0a0a13cc55041ab8192042c0bb8cbf023232ec0248137039633142f085db24f232c42f285dd0d7a32cc2ff81ab0e0a31a20d5c1cb0dea33120bbc0c90216046465d8049026e072c66285e10bb649e465885e5005603142ee842b035632ac0bb8cb30bfe24a429b89e7196e0b6c5c641ab8856079402480c90216046465d83c5026e072c66285e10bb649e465885e50056031401d81410a6e01ac65b81fb196617fc0d587ed1a8e112426241ab832e011c02287b90f5e20bc0e781ab05fe18720f2c10b0232193432a84a082ef00f4423853713cd04e60218047027104660248137039603240858cc50bc2176c93c8cb10bca031401f81c5083e046406481370216) (ReplayFast.packedGroup 6 0x73c22484c503a2003c05f8015005e083c8fe83ff001a0d7c2a68287202e155e243900e8a9b00ac0168dbb1cfe08b4745435f8ce610c42898221094e113c49c89350e1e1b541af910f0e41150e0e8849fa362190c24f45338cb611d20f2c60f0d59073e0e7909903c914a63ac893e8a330aec7ad451391c208843aa88e4857f0a8442e87c9057d141611488c3118a098c4634501a5e615ea259c16d02ba375a24fc22900ae00ac016805b0ca644ea234c7270cfa0db222dc7370e4d098e1098262883b1d649ea8abc859b3e141e08ff08443088416643c7805645ea166c8ad0eba22ca141c1c9220100360068e9f1d4611fc74e4221878e08843ba8283039e015c00a805b00ba0b3448888f1121a42648fe88fd098a242c1ff862d094e18449dd907d07e2241a166c3c704421dd40e7822900ae016c20e88df11f624ec449845b119e0a5c14482cc88b7073c20e94fb11cd107611082830022005402d805d065247f431693bb09ba451c36e871723621cec321864d0e520fbe9d686cd0582464a1e3c283115d08861108283125a0a0c3ac892a844308a402c805700b6017411088db110a0f1c469952711aa041c46843c7845223640e788df0652235c46a86190cc217a40b1845a84430884448890f078e53ec08388e2878f088444881cf12820ca448b8ad5121e155402d805d050618cc1148057005a00bc14b88cb05120b3447b8577078e402c2f28fc2859b00ac01782cc844308a402b805b05360884145828707dd106e389864087df223c46494fb11c2041c486422187de15dc1108759121a0f6447a422187de15cc141802b0022003c0178e150eb2106c110836702b23c640b1888e883700bc02c805b00ba0c6c20d863320190fbe14183ee883700b401786f71fd617947de43ef839e016c02e86330eb224ec44783c70c260f868fe8934878f00ac70f817b203d08ce33682328787114c80343b18c6e42921d0c6dd0e510e16016802f29590c7e1148057005600b402d867f043244ea11bc92b11ea1b7c016802f0cee17ea114c31f0e821d2c49c831f0e961d341c282290eea2472114c31f0e960e8411488c929f6223c08388e084530e8418f874b11ea0ec402b805b044e0a74447828312560f64015802f213a15ac1ab8091046e23847148e411c2a0d9c2b983ab045223bca55891487430e8448643b18e9a24721d0c74b063d0e161c29059063d0e2601991c8870b1d1c18f422f845e3f121a8c65f0cd2198ca67892a866f37f40b18f0484430884a914323868e25fa18fd1bb03c90bfea5b8f0683cb24440f288e685bb19fc12841e59222015c015802f00b6079414194fb1262233c449893b053a1d7414689212a4e23ec166c3d90122385215ac3f121f508ce2eb876b0f7608ca159c6d722f90a8e1ff8508850b00b40178677299e17e436f863085071b8ca9242218c6e0a94a7441e5a37a250a0e8c8bf039f1d2c45941cd8e9648e20e2c03d0072196c3288282832f0f0c3f18322832b22a42cb88a4831b1d0c45c404d878a01343fd92af07e5002e2f2800b1a8d05de0ff8423256104de20e83c682330b9c86991b1072d02ee84c91fd0805023e1588102808b023c0228988811f1b744c58755130d01163ac89868087160c637857c801b0034835848120c90036243848320c50026004810b001a063c6634009821600346638009018a195436380450086337c04781950b8a171c9b6896f0a7a336c3d48b86811f003406280090216331c022804319be01241e986550c8a1af466b80cd19564ebc23885c30c5e3362022c04907a6195432286bd034e2e84054857708e1010e085800d198e01241e986550d8e191402185c30b8e336c238853d0925010e085800d198e002432686550d8e17742ef810f19ae033465585032796125c94e400d8caa1b1c32286bd001a010c0478045032a2e842e285c70a7a25bc05d810f885a2c2a05dc6bd0d8e1c24282936118121ea437540b38a7a02ae3e2854d1819023e055800c80870034004808f008602ae06290ce811f031402483d30caa1b1c322847124e24ebc95481a70a86124c6cc80cd1981010e0068009018a1954363804324e24aa40d380778a8a1602021c00d0012193436485db0bc21af4021927905a201142bb85c30e1246c40d18077185a1d043a38b7880ef090c1ba4045831e0032021c00d001200ac062864d0caa1b2436185dd0d7a010403c808f253a02ec021818d0a52051440291af092d010e32686550c8a17742ef85c30442125ca3384008083310c65a80cd1a9d0036004810b0d8e1b2402180b30216010c67080f702321b1c364810302163384004802b018a01241e985db0bc2023c65780cb00ee340c93c81cb19fe1a24020800d007e071420f936d0a6e279c41d8a46808317842ed927900920f4c0e5868919c200ac32685df007a211c68d802924ba296c4af834f02963424556824308d250ba006c0490216343c1e28d19008201146808735032e00343b087fb0f664e5405581cc80870024085804907a6176c2ee85e1026e344402180bd011e00f401f8caf0196340c93c81cb0d121cd44944043821604dc68880090bb617840218caf0196340c93c8176808701240858009026e3444a0b8d1509ce1b1c07880c52552112408c80430caa043c6878d170a7a14243c684f50ab62ffa0bbc049282e)) (q (ReplayFast.packedGroup 6 0x57479c48479f3a11546fd48459e1216f47a6483b8b5216ac78148378296297a417c39514c91f4616d87d08d473d242de8f048b0b2574a8a8a58845f16141178ac08ccf199c72a81671bd1199e0b1817b1ea90bde01d803d05ed14a60488667042210cca3b814b104a20a440087c1226a116411a86a30a51209e01e81ff00d504de09b94ed07d917a62ce85e8902b1b74395880da2d215ea118c6490c864562117d4ff155508ae7e8822f045608c470e422f845e3822405c5930b2a2672402c5bd0b76421a3fdcb2f094e2c723fcc4ad094a26923fbc9d31326129c4d047ed9c6205b47c647eba07a139482747e389e200b23efc7df0d561a9c7a747df9e3a1a9479247c78d4e405a2c6c34b0f8d06960d28a368b0b163455a8585155116362c68589153909ee325864304f507669bb81d88897112c2c7858d14f51f263e485bb0b7a416a3e4cf930b6e3e422f4c5e90b1229f2038c16300e101a603480650a4d1f1e108867308351f162f2841524fd09d613a91ab0cb90bc617890e10f150aa615481bc8f73134c86247b58186030400f806103b11ece31b83070e0d1ea636e91688f1b017c188478b854a0c1c14b4789840a082c14b40b981720a443ee4217842e4fea3c2c3cb07d11dae03e93e0805b04bc28a916700591d9e146828716351d862ed86df0d990b4616891f7239d044633c9420800b079c3da8781015a000c00281108ea31b7c3834743a9525272112c6770e3a1974302822510c200a239ecfbb20a51ce607384c48daf01ec0a8460384060c4227bc6d72611134636f870489131b5c301413f85b6200a017c13f005d01c606881e722ba01c2214c6ed07e21a2c2c8843509a213dc24441fd88520a4c626400f801e07f231cc00f0c711cbe00792d28e43003c85346f5801e51f2375c00f28811b6600790b08dab003c43846c5801e443234dc00f22851a0e00794088ce3003ca034537801e14da111c00f044519b600787668cd7003c93e4669801e3f22320c00f1fcd0f3e00783ce8c7f003c8c7463d801e4522317c00f10a5186600791168c27003c8844191801e0642014c00f005101ae007806a8c131c7438d8154878718241e1901508a2402a1e1c4550785182670d8e19089e3852300c05103150136204804c8437094c10d821902a117fe0ef922303fe1c322fcc6c70d8a1afca8745f18d361a4c0ed4505a6be1ca21a4c6870a09024e01b80928327050c0c9400b83e2002a150c2a1069117b63359404843f1c7410f45eb89462d9a149c54f052517a63988b3687030e0431e45e78bc219c22eac0e127b5061e204818687f313541fc45cb8aee51aa2dcc0c71129168e15894ca8aff18dc90c45698c6e481a2a6c63726250b4e31b82d2859f18dc16745438c6e41fa294c7152921144e31b87c68a0b199c89443618e1e0d8224fc5f307964f32242c4430c1246ba221c6370be1107e120941a8127035c0494317825203cc27a80af062d09861ad826087c3003ca6d912c878f1d3448f43858dba1cba1afcdff1f5611447cf435989e63ab21a8ceeb09023bba1a3c4811f490c7e8b0932f087650ac8f89139083e108486c847b0b9619fc9f942d1890a209c3bb42978c6e0b420c9cc5903250a1600790f52231099623e8b3729c2161c55a4263801e2da2130c35506b225aa057c7830fea02bc00383f2849b03cc9c84237878a10241ef422981f22102110c601108a12220e8c95b151e15b455941cf8b2e2a7205fc4110832419a02ec0810885016e010949280b319fc10d809d04a1015e5608a45070e2962017c2e705aa18dca9a402d825e044a015c67d049a094c0cd81be802b003c035853704121c1a009c00f01da1d9c29b87068023489c3ef91f8801f08a41af805b005e00b401581d1213247f402d802f0c6e0d4402b870f0022003c009801504260d1c1bd8059051623a4481893504ca43f202cc05b068e074424f850480af074402d802f06b20a1c3aa875100562b5489988e904c60f82015c05b0eaa23bc017805b005600b689988b70e9e22ca015c02f0c6e00b48528365005608a402b90e91185015e015802f0c6e00b4852836505160a1c464402b805e015c02c8637005a42940c5822906ca45b40158011001e220402e802f045218dc01690a506ca45b40158899113e0dfc0b68e13065a12ca02ecdf11a060f1c0bd920702a614ec7ba405b844222ea017c22111760a5c017875511e900be05f802f0eaa2322017c755017e00bc30783850452015c02d829b0a260884016892b21d20dd49f6402f852e144c1108543005e24e447a80bf11921efc11b9364805f150c017805b052e144c110805d0eaa23e405f88cd0f7e24bc14286210a5102fe114805700b60a6c110831f06de526a017c02f04421d5445d402f805e0ddc114805700b60a6c14b8513044200ac016893911ea0e1449586690f7e232418f867f04a223bc90682a10a8e0d22017c22904421534009805b0452074439c81db005e015c14d800f039e02fc2b4828b1d1e400c1308fda8ad308a402b805b05360a5c0e88513005600b447a892b0f7e232439e867f22d500be016802f244217e21a4c6d5069244c214bc1cf052e240411087551209153646e875511b10a5e14b854384520d7e46c822104521d5446e42978442150c14b88c90eaa233214bc0570452016c2a1829700ba) (ReplayFast.packedGroup 6 0x28fc1be8a4e926b0e3460347b78c921eda498c415081e418a15ed45b20410ae615c82bd05763f3228cc5191ed124be7d68e77090e3e8a15cc2b9057924b67bf82bb1eb924ae5a78b7316ca10a45af4929963e2ca459884291659249e52e8ba3173a10a45d242bd9f960af48114035806e00d40188e82924708fc14a49158cea4cd247cd343256e245206cc8f901b1248683e840920d9233601b88cc923f12b453748f981aa23e206cc8f901b203446fd46998eb22af205fc499084202fa200c28b20b902fe34c849d093210fc200409381ae06243d287a70ee2024c05f491180662442485c0d501ae4062474c0d511d109a6134829491af23a406c88d688331064485491d923a40342049012923b10542079004922f031426588f8922b17843664419882210648064911806e00d4763490f807a07ec035490d9d96114476748058b5620120fad0db03ea22b43b648af826604c40948ebc915b22bc456490ba032105480349079bf61a94701413f9fda3b3c09f8fd8920b1a9476b49038402081c16549019d161a9474748fd8a9a53d247dce1f0d4a386247cc8f9019e035c70c48f99be2034c7b948e391c639cc0638df08193032447d88f8895b12b42558a6691f7034c0668dae91f337ec0638e768193033c06b80c91b750e967f683a51ffd23de78586a51e0523d673b86a51cf901b680c806d201d23c63ae88ef8eaa2afa476c03901b601aa474d28f25163a2a473cf730d4a3de2472c201040e0a5a471c0cf019236ca470c75d1579237e146828b15cd191e323865908ed23761458ae091b70edc7bd48d98e96551a3fdcb170ff62c6246bc0cb1ced2356318860d00d5234e077806a91a308b404c48cf90ce4892466c0311cb9232e06580d11b5d01b601b806c918f1aac72745f58dbe17d2461c145278122fe20892b8916f191432a847483eb00d40188e70805f00bc38e8719072d079e45b88bf03ea079c7ee48bf916e3f540f58ff0916f07a40fb81f31fb522be0f581f71ec922b67b381e91f0921fe0fb94ba82730f1409c4845804e4cd21a1c96d12e60d0c4b5400584ba001241dc4fb2761206e6e18de11b5a377c6f48409102f121c18b480390762112182c95d0eba258a11bc64d0dba0d9c15f90d30e0e1e2c24f92fc823328c40c2894c817737bc6e28df31bda04a416d81e905760c12038c6dd000247bc0c74001831e42648dd873b24da1b7438b81190e12050c8d8864d0e0a082c01786430e5247f405d832905f6231c46182370002485c0c582bf0f5a4e7c45f8311115e178c45d81a105ae53641728227100601c46db8dab1b724aec6de407188a201c2401c9530ebe1aac40b40719d423a1c74e8e691d02105c09a803700e11d7e6d981631cc908de08c8236857f0c1c8f042378dba1c24382820b028608dc11391b10e76190c39488af060e233211bc6dd031e1c5c3af8709028646c432686430e5247f405d873b23760bec46388c30e0a0ca411b80010316485c3d6939f119e22ec16b9241249617ec0d088170d561b3c40189571296254436d82be902f28dc50e8a5f057e1b6c54a475f8dba170c22d46cf819a1b3c70b8e1d0e3f102c23f83168d9f058c78c8f231e3610443c245179c1e058c78942378dba08dc4658517216a337228bc6dd0b86231211bc6dd046e116a1efced31d9623246e34237846e03a4071806100c6000436e86f30e621c7c38b818f0b3a42642e191b10e761c24467864d005e4eb48ff83df0d563b2c2728ed087bf1d7c43f914b07be120c54243df9dd24afc6e642378dba46dc0008119031e018c36e87090e0a4dbc07480610e2e4264194873b23fa233c017921701760e3428382370d563b4476689e11da908dea1c8beb09063ae2000c001023354ac465400180021b7438281190c4202ee36e870508461c24105936f0e2e426439d80bb005e467208cc6dd0e0a108c38491fd23b1000646386dd116e46dc36e87090e0a082c38b82c7270a000436781bf0d9a009c011811905aa1cea08cc18f0652507426e400191a60da436e870902861c1410582c70622219c16b88d111861bcc2f186210be606bc0ed818f0b3a0ca42e281550e76433c08c80c501ba22b400090771c923a9c8438eed08121e12000c13509ca104c28b881710361f9c1ef823700023f9480781e726cd22b6834800d1e7a3b9c4568e9e91a71b7438482c702861c1410588af0e75234639391e90e5619f41639316918f038c46348b7918622da467c6dd0e121c140a1935b236e23361b394f491971b7422d48c989ce11540bd898e918f1b74462d0cf0e11230e36e89f30e1122fe36e870902861c141058311219e46c48fe94d90f5a190c32982512a1122eea4b86cc916f1b7438487050416050c8d8873b0c86194c3948251115e0c1c92290d28f0b121c3c248b3a00e418c0068ee71d3e41ac0658316915f0c441c6836c915b04d496c489f852e0db244cc28d15c5225628d85d0912718dc2ee93108c0b184c302489186d21f5a447c14301d6098a33cc2150bb619e432e47e98c6e53ba097c12f09e6145231cc0390c711e16063831687eb109c38086cf0f0a1b32139c3c50fca1fa496383f4847308e41228272835713cc0d593fe91134bec9934885828a149a440c637242106762ed85fb297a008c0ce929090e315cc8e048539dfa05b46ee484d9f2a))))) (q (q (q (ReplayFast.packedGroup 6 0x278405d81210ae647f484c850b166d037e5bf86ab1ec63da46f888bf1edd02ee5e289e1024217042e185212362193432191fd213209248dd873b0e322f2414a823f16b6089c93980c501be26241c980bb0e064eb459f91ff02ba05b440d40bb8de61c1c89b85fb11760bac05d8987877e1c7e0ae898681770eec8c490430176058c784871f1e012f264f081210b82170c0b44bc593c204842e085c30a4246c432885810a8a47fc8fe91b10c8646ec1b7837524962f140b48926978b148c8ea823f16b61c1c2fd87ac82d30eec3558b82824346c432891fd2132142c2a0812102d2218c59b4169a1324c3c09091b10c8654cc32885410926278429191fd0a16515c59b816914b52d6e291852116b504868d886432a6619442a08493213247f428581210d9f0bfc59b4121a362190ca9986510a82124c4f085230a4219348fe9099049246ec39d87190a164c3c936836f24960cac09086cd28ae47fc1efcb3714b61aac1ef86cf0ebd278684c84c103fa160c038891f060a0eee1dd89e11e050eee4f083ba83fb42bc8d886510c861504a99919903f92f0e1998154937b40fc4de8409207526764ce8f729773063c0fec1fd0ea52ed68dc806a9763149414a4ba588a6113c6fc41dd83ba219c0ed4ba39742239a5a6cb4d1d9d2e860b688c68ff7006438187010ff52e7635286ab1ff92e663b0946c972f4aa424980e515cd2e561e0841896bb2be458a83c294b3485c3ff49318e0e0b0c5ae47fb82022d3c47f45b38ff616cc57043ef87de1c1a490ca591f21024e04993d7126224825c9c75511792e4647a8fa709023eba496cf4f1cde12047a345198a321aac496417d82fa05c40b38efa859b0efc16648618cee21840ce4aa184862a8223bc47b0cf647a423b843907d1203e4b3895b12ae25644aa86d3212a133c2a9880e971f155454c48f791ee05947c786a51f0d2e3633f823d0cb92e1e7e386a51f812e0e259917a96fb15f45be4b8189ba1d82554c0d9153a1d7c55484b309023dc25bfc6ab1ded24fe23d92e90cfe24fc128953308724aac5bec0ab15cd2dee0b682bb1ba52de68c492a10175232e06a88ca96e705ec0be8dda96e3058c0b381651c5d2dbe33f825291d3190ca8d48d791d2235a5b4c24724250016065800496cf1b749244b65884e0fb429386df227d15e63ae933e80032214000842f092b15e424a4b1587822c525afc2b914752d7638393ad23210ece1dc83b31ed1005607290ff00a600525adc01500a60a6a5abc6dd0e5505a6355816884df09bc85e49ef8eb21d544f74ab7a3361aac4e8c9d1156d2d461a18f7a969f039400a49058d56241247dc75914e5231e47d86a7118d2d363538ef0967f241c0b188f683fb07f417f4b2d965a3eaa59dc7590eaa2b6a59bc95513c6256c4ac842912c12cc63aa8a74965f35543538da695f31aac1e14495892a2b9e57c8ae695c3130414583c315c12cb63558f74962b239c7b987031615274658a89d09653090ca394b1f94f2129c5344af98d562be258ec42b09952c6e36687070582464258cc5dd0bb6531c47f4b1787822c2a58ac171156d2c2e1de8f7e917f07a445f4af98d4a407a573d0150d4e422a571c0dd23312b863aa8bce95a7037c00a4ac398ce23fa554c8af155212cc28b9487208527ce1b382bf13e52a8614a852506e11b9e1ba83710dce15a415385dd15410bfe43282fe956f3d2c0ae8faa95571d744ae4aa989661d7c75d92d91ded2a8647f87890c592a7e3ef815d11cd23fe47f85eb0d4e353a54ecf1d02ba3dca546c3ad077e3fa252dce4b02c63d2a473d0c911cd0b1616291f494b305b471b4a3f947e3dac0bc8df082d3386c7fc81691e4124d6a1d910683f30dd41b882a7126a0e3c0fc8296948f04b44d94a3f82da05bc7084405836210124c5c42729a6527c8ff94210ec2262c37391f493e70e4c3c582a52a150ea6a1a82ce874b4c8c1d483a48a6709fc9a2853293db3a64240904693cf05bc79b49df82e205b472b493b927605c44ef49e392aa129c4a945578aae3a2a4f0c15d02da378a4efc16d1c350b3e322865508e10b2e322865508f10aa616782a905950a4e196837083fb0a4c0fe856f0ab62f1a4eac1651e0d27460b38f02937b3a44825903f102e3b7a4dcc05500a2149a48fc4ad123e129c53f49b385b60012135c26b0535233601988cc880b219c2024931812624c49eb49b1a84e05541b281be935b018c02f852a935710bc31880650a552696960925f0a55103e21383cb03510c5e8318ee7001a41ac74f906d081e0c5a4cec16d1c31262ea1d805a8be306642f8475392ba1d4c4b348b389ce22ca258d48b08e909161228f98895312a42588a7e931305044b8486390c645cc0b294d4930f05b46ec4981868a0d6c531497f830a29624bec16f02da38ca4bcc6430ca619343f4825082330aec08c4975a2fe25d464646838d9a08ec02c868292eb05b40ae8c8a92e737ec0bd8faa924f1d544b343558646249c1ad835512e524ee49d8f7492e31c649d9496da7e2028a4b5c6492455250e3219500928325ac4a1894092d705bc0b8948c928705f46248dfe928331246fa47f782ba3d5a210c7f70ff212ac4c642498842100a11dc23b04910eee0b18dfa87530eec1d4902c927f19fc23b42c981de0b2249dc17b1be124e60bd8e028337066c0e043818702) (q (ReplayFast.packedGroup 6 0xb0ca1040c38d4a0ee45c840c180b600048e5873b0afe53ca05dc7e907961d4202dd09923621cec326800100b612c421382a1237647f405d82950182148c3ba8371052653642b482a7265e0f2c26e946d0046006400e81e1018604fc36c80ef274904fe3c4830d036e0832060d1bb01760a5484c91b10e76193400086371312016c25882a1215e522c060823706e20a4ca6c834281bf1aac7b8840b116502ee84c91b10e76000402d84b1084e194c32191fd23760d9406f89230f160e4a02dc00123761cec02d8923052a1e2c1b2839280b700048d886530c861cec8fe805b0176148406f83710652485c09f41f98d562c520d9cf9b116504fe8d8864d000218dc05d852312e2016c8fe86430ca6148406f837100e24264a99893101b2167415b813f0c6e1c1c8d894f50f160a9417a82050be1037e31b8251058e06cc0dc862d0e0d02ee02d80012362193432180bb01be54cc5d4853b11f9037e05d90af233201a402d80012362194c32191fd06e2160c2d98251085e475a05dc0691372016c0008637236219348dd873b23fa07f42c1857b29f61b144c482bf29ea27cc202829680b7000431b82b72362193432891fd213209248dd873b0a1653642b4832d06ce0d944c4805b0b3a14848ff83df0176150449880d903f21ed448880df027f1c0c473933f0fbd037e06f8401027d037e45783bb01be1aac25941f981b20adc20081f90e06239c2bc87de83f307e4554813f93c604fa1efc001236219342b4852123fe18dc4c4865123fa426412491bb0a164c3c93685c30a82124c1ef405b80020d9c39d832d0b0607f2000c05b213246c400084b1084e0f4c15086530c8646ec285925f052a149c3ba883d2666080414d84bf27164b342f9857128660554431880e907b000484c91b10962109c02d91bb24be149c3ba873b07a60a84285849b265e20f4230880f05fe07443aa8b8e907b426402d873b000246c425884272376497c293877506de09bca6c91d523fa126c997892307a60a84124850b1186183c41e8755149920f63aa8a3b15a220f451048c3901e2cfc0ae871f02da2dec6f48de11b5a121c5154751a8da4aac3a8405b800246c4329864300b6094c3d49099054246ec4938779880228fa02dd0992362000425891bb00b61de48cb92cc8ef346ec84c873b0ef2230c857877506dd230e84c91bb01811de638c832b0182030c8578021003a15c45c0946c8963194432188e908ea17043bc405ba13246c400082a10ca2190c39d91bb23fa142c1e9805b09461184a99849b096122b646588e28be717cc8d44779a15e522a258c541101e0bac8cd405b896e00048d892cd00b612c225bc7190282047c01280fd01f62e6202dd1b10c9a1cec38c832d06de537c36e8bc300b61de4a3644b1a13246c400082a1259a109c329864323fa12c41b7836d0aee09441828527153e17cc9aa44b1a13246c400082a107a6193432986430e761c64285924b06560d0c9978775101e0dd454f8251093e4bfa1a1c4272362194c32191fd213209248dd8069060a149c0ef8a9f028e4d542f98aa904a21002150c6510c8607d485788c3096107d62e185c7259904864978b1f094e03260838a28800300041a1909915c246ec8ad91fd04924b0492f852723760a54960873b096e426449891b10c86194c4d980c90a8e19341bb8719024223d40fa815506520a8445f89bd1302249a0fad1b10ca646ec14a864304aa08042f887190e7619349608121044e497c25b9099126226cca6c8333265247542c0853b25fe22bc06488cd03ea22b449348f589360ca490b4121a3fe534ca4f81210ec25264195935282434a5409048ad92fa1a940b789bc83eb03244838f9b115a07d43b1914b0efa23d49da8097094e24ba570c343237642644ce89b3828a515a4ced2c124be21d42e785269263170426048859f3624bc35588b28d9f37cc6d78dc5136637ba1a1c3430e7600048d8864d0ca6190c8fe8719110a10bc38186fd0d9e24c4394832d06da0944102862d0ef22f0c194909909820c1448f8b1713391de608087610ef214eca2249318d9e22141a1873b000246c432686530c8646ec38c893087670ecc7bd49318e06126c2c082530a764bfc1998b51147e2ba41308f7a8d9f46c432195330d9d048621394d30dbe048438348b39eee3dc473988171d7516ce8ad91fd213209248dd90af09822d948f288e715ce1d742d98ae1172a22cc5904885800246c432686530c861cec38c88850dba54cc394914702020cb41b68251040624c44c5c53b24b122161a186cf0b0617044738ba1124d1b3e39d800109360d0c4a0892686870d0c21788850b8600048d8864d0e321bf4080909900e21cec32191bb261e126c10d8935293e10041e18b308687426498788c700024fe403881450e76456c8d886510ca6190c8fe82490e32063c0c5849b0b860184062825315ce262c249817b0a7a1afc8c8943311920d0c5ce83168177160424986ce800302ec36e91b10ca21afc2a280010b02124c17f8926892b130424a4001a362194405d86bf0dba151437e814528ae00024f0c4871d51000684c930f0002170c494c49315cd22fe2538b308543299c50a8a2b14a62a2433282a09037121c74542eb8eaa0a2c49441218e0647fca6993ad235102ee4f081210b8602ec43191b10c861ca449340bb978a) (ReplayFast.packedGroup 6 0x79e0f3835e846f08dc721844f1c9908de229845520d5079e5d2884681eb03d477b41e185160a3457241d181de2ed20bec1d102fa05bc4ea41d182fa3e2c0ae8f32836f06dc0b881671e1106de7aa815d1f6906d69ac8d1883630bfc432816702f6374209fc97302da05c47254111822206d412388d28243315c5848b8b18b61f2c5b640c38552070a05fcdbf02c639aa049c16716e5011607091e4806b1cdc396401593c241e2000d099002a233c02289a523fa000405f801502820ecc39d811f008a26ac012939b119e187c11b824911ae030c4738131244a4a0417781e7006a024c2ce829881fb167420e40c3808a005400083b322b602fc11b91fd13562a7a022c0bf000200540a083b30e76047c012939b01f603f400e802322b6233c30f823723fa092401d87190a1646c43b086510c9a064498089890c6e1b74380922529b20bbc0d880a124f204fc02280c3064604820d8c03511ae239c54f81e7026223c42ce8092827f030c1a441219f1e0efc81540c38d4a0ae205fc015119e02fc4d280c3017e00540a0803b000247f42859099237646c408f915b137e190c3288023003a1cb40c884b728e2128c0908755138627944d384291395048639d801522b6000405f91bb137e050408f802321da46c432689890e3203ec84c80c3096e51c400e850b23fa194c19d803b0ca20644321872d0c6e128c1aa9301049207443aa873d15a1030e00080bf01ca00540a0937f023d02fe00a8141027e50b405f813f002a050418b40bf802a050405f942d017e0ecc0d840bf802a05040008719213246c408f915b0c86194432695330a824c0424a85210e7224a200ac121237626940008015036e11bc09091bb0e7626fc1d091b10c9a47f42339283017e092407283b30e320784a0d82eb04820a6c4818207080a0a045c880c3077e40d2140c6a50eaa2d7a0f0c00102420a040008015036e11bc09091bb137e0e8447841b7824206dc0f0434991ee05744f341b78242000407292a9050246c43218001002a048459483a10b05005684c81b7002a0f7a0dbc3b3024207f42e78299002b000409081b7085642649a5852303fa128c8d886432a6646ec8fe850b002a1afc8b083488503148c8dd80e5052a0a6c1218207076106de00091bb024203941d985cf00d20a6a0d8c5cf0531048684c81b7024206c414c8577167506c60008121036226b495441b1800206dc11b828102420ecc8fe850b13562a7c0d8428182420ecc00091fd050214b418292a9153d06de84c83cb0856000409083b3036e13141efcb3b0eb254a451c8a97020e25921e5c121076647f42e7852d060a239c0b88ae6869310143aa8aa715a210a455942eb80f61bf408086d702a60ccc29d92fe824300048d8864d027e426411b812100f60bac1e5834908090f2e38c86dd0652513a1a4c001213204fc11b91fd04924a7409087190e760bac290852300f60ecc1a4857102a6485c3fd82a0869322fc49783c1201e206c80b42eb8e7642bc95488f10f52537c90b423788ce24c2090d09900024a748fe8249237604844b0895912aa252c1f8828b1d124044241900e82430f7c84c8001253a0ecc8d8864323fa09248dd873b011a2a7c37e82eb0eea0ca4394833f0242299c53e8a79142a2a0c38984330d7617641a48a53265227fa090c8d702420f2c44241218c861ca411b812107970f041fa42eb876647f41ef909900024a7409f82492376142c20282eb265e22fc1e542eb880a235c2c0846d110a0fd435582ea87eb0fd454e44058eaa2a221fac15d1e46120c73243dfa15e01a400083b3027e46c432686510c8647f438c8305153e10bc37e862d11e21ffc1ef94df0a8a02a4a4b8b6887bf15ec23685fb048e430c4308021003a13743f443cb962a2a721dcc75d14fd07460e885550ab62a62127c7f71f6d04fe8d886432a66194484c80010e760ecc1dc85230a42173c09f84c50796306c1ef853d09b61afc36b8841049e0fd438182a087eb1c1c1018b930db10f7e60d807b2362190c39d815302aa485c9d2824f04060a821e5c3b30772173c84c84a32362190ca99865123fa46ec28585410eaa0bac8cd8966877346c4321953311e10ece4d18000876346ec8d8852116b6194c48786c105ea0ceca7a434386e20dbc123829685730ae43aa892a8187030c4f643178a56109ca3891b0857f0a9c5f6855517ed0a9e4cd89a70aa6267a09fc13f215d0a8646d83b2836f0a0409fc0e70b9d000609f800103c104fe09f800123fa26ac0db81b91746170449d86a70527277c49c8fb6841b3ee473e84871f4d07f6215887483c346ec4d241b98eb225920dbc001053106c64f78329166d04fe0008145135a062a060d00d0d5641b202dc46906dd000638c9099237646c432986510c9a000431b805b23960304a7a856907620a9c19d8101027e0a8425881b707960fd414a877909ba06c485488830ce104fe00086372362193438c805b23960304a7a8653054e0cec08091bb213250fc1d881a10ad20c343818643131247f4124813f0bea06e414a9233004e137429d81e10ef2252c4b08957129e12244af41e1a61e433c4638ae7018a23240bd800d062e2be44c641b9a362190c38c864d000218dc02d91cb29ea194c153833b020246ec84c856904a626cc4c5899c836f4ccc0dc83f4827f1c0c21391ff29a6))) (q (q (ReplayFast.packedGroup 6 0x1340398e44809b00dc0264073a0ea01b62d5816d12b9006e1e292c707ed001e05d813100060bbc27e84fb0a3e147427585ab00da0f0400393af0af6160c46b89010e361b748a3872500621b3495682c11636006c03081e308324aa454f93d6800f0bbc2d5844908da01cc80c890b2026001c060407388921a946a8900f200e00dc1e2807325f2235a039c6a5026202540c48a9f075a08a47ff406d85de16ac5d1895c800f11fc43540038176147427580790006239c06a9373000e112423284610bea00cc473806d1ef204a47b7885b082a1e543fa8073018a22b4a45847d091e11a2039cf7924c6447c7ad90e303d60b1c8788f6280db10fc3538fa110b61e541aa87f51cfa0f7c23e848f030e3e9a001c06d017601e4003846508c217d428e937309d6000c1e08073018a033c456948b1c2a11f424780f30272385a039c07300ea05b470f4095882a1e8c3d287e70ee2186c1ee4075825600cc42d816d0f2a385420a9263223e38140f581f71c1624cc7074073825606243d0878f10b5001e260857b0b061c6c26986dd0e4a142408083b3091a5412001c33f02620f8c06783c11dae05b435081890f421e8c3be914b0f0e1f9c0018b1d0982038423e93b51cb1000e667844908c2025404c8ecb0006001c0398075082a042411983dc80db02ec1e8812b006601e428f851d09d6216c3cb87910f2a1e643c787af0fce1f841e080d900f601b406280d71216306c95491b3279210e2036c07b00da356c80c85bd075a1d2c16690030ff60cb40ac85310b320bba036c6a5084e012c20c83f900d9109e352876324c607ac0fb8b871fb23fb41638247267103661e884eb10b61e3c3d0812b01b22e8c0c443f988da4f0a03cc0bb0a3a13ac03c80d511ce4dcc1fc8df11dee216c3c8879522961e0c3fa8427018a22b448b948b08c211f42478f6f08d3061c7b84427a77a112458e84c101c211f49468e7287f30fe43538f0a87f310fc068842707f110fe3538e02884f1a9c0b18e0287f31a9c701885b0f221e548a58783277a44f42248289163a16e40708e7c81ab3b143538eba80f302ec28e807926e60fe203cc0bb09d60f4454f885b0f2e1e443d787e7084e031406a80d71216036446b93af22a601e49e490c308731124113900700162e1a213c3d109d6109c3ef43f995562e0c0b6815d07f1109e3ae914c87f31a9c6f543e39b8e1a9c6e741898eba06221e8c90516990e9627d84fd07a20bfa05dc0bb0839050638c814104d74bec41d811c84cb0994a7085e9151507ee0fd826a86930344468402f85ce00ba097c40d025d0c7e2b8831e839f16540e742578e06095a17bc43907c50bae21f83f8850b0bdc14240138856004a15cd1ef09890ace1c586ea84431a2c11041978682065a154cbf9094e2f420adc95b12d216244ae40ff8766055205dc8f101761c0413695330c9203fc82f90eb0582016a07fc0bb0cde09b4381815b0566268c07f82a88567056c05d870305d611bc573415b81761c0433795330c92190c13687170e061474265806102b61b3458d82c1248e016a125c75d0e962b020adc4f9260902ee15980bb057201ec0ad87cf2552092c0309533163211a407fc7cf049654cc48d860900f62e5c07f94270cd24bfa0adc6090cde53f40ad86fd16f90ae605d82b313462adc55542a995ce239c17787df0b424ee20adc3a929fa513a05dc0bb08d202ec2698c952a6504863a58120817702ec0ad8bb9084e05520adc0bb05661c5c1369533228e1b748f486430c920ae41a49201092e2b8c3d684f9055204041d9815a85730acc05d82b9031e055419683a4857354cc32191b123d2063c55b82b8874b247c1d240bba9fa02ea23dd2472a6902ee33782b308f6191c1d4851d127e1b9c1ba86cb01760a5a234d4eb11b10ace244851d092a1224159863706de0dd410c86df0a3e4c2c28e80a509924b24260867f04a24e2c23c843b136211a2159c4890a3a0acc24ac0a525a90ace24480a50982147c985848905661474264804f092a11a4213c32d084d12561b8805b092a1c6c269843b27ee25e4341449582aa11a2244c51d0cde132c26080e106910bfe28f82fe8233359c68a81191a590bfe01d953509f61c8203ec07d05fd11de38b851f2a6a13ec97e446f92ae256c2a4895c814b426446c401b8e2e437c1f686cd0bee006c05291f4862f193c32c84a0856750d416542a98a1606c418b8ae70c1e0aa44d789c71326273c26782b285532cb42d582a888d306c43a94455840a067a229cf4302c6391a214d46d26821354284411194b6120c05f401ba38e006c08844278e762362202c75d07f72af43a3944c8693451c8f495330cde190c324849d09424b941fd87ac85730d2415c43df81c2522a1e5c49916261f521d9c71d246d0ec67008e7b1d860d7e42d83558f221e548a58783012e0a242dc434986920d544d48589133d0d562c3858f13990d264ec89a10b2a271a191c25d1c190c5e05591e92a6619ec33e94d301522d744c789930a92264217fcb8d216d0bbe87c87c721190bae1758ae6857f47a4213847729a50a9e15382bf0ada156c5f342eb82f6231a15cd4d3046e1d2c4cc42a9a03a1aac8444237846e422472a845120e10a6614c880b133e165c4dd4299938a27342c889a885034a7494193af22a610dc91e42418bbe177432a864d1af9) (ReplayFast.packedGroup 6 0x22404c86dd2132147404d84d3062a47f403994990545026e0448099000601c484c91bb29ea297c5578a850b0e44ac04d8829060e44d450e885d146d026e8d18fef077e3dda04cc75700062b5a04bc37d0706284a04ac30d00d5022604480030e9a2aea044c00315b1020e0838a368103007ca88407594e212945424003800619348d88075000500de14b8374800700dc001406d8426106a009c2710731000e0018013011246ec202401381060204001801323764e4ca9940138106000c9968013012a2ca402c806d027d02563378080811751b4a3840838006020c04491bb01061012044d25f258214ba041c0810e461c5c00980030106451c41c8207049646ec8d8873b12460fbc269840f0a01020e28e80810e4a1c8c00180830af6417c12591bb23fa1cec18a8923226e0cac2fd949907c9020e0408723236a1c0c001851f0a3a020c9968013049646ec8d891fd0e7626fc97990f3242e0c141dc83bb130e46242418346810700e456940818102134ca8688d90e760cb447e849a810315f4001801311b246c439d8aa1242e4b345dc40798b523eaa009c00308564b6c9a5843700f21c5c33d8013092209141344013800610ac9a592db086e01e404180ed011210ac04080130a5d0226029803f215a0a6a043c26704e21972041c62b247a497a009c51f0025020636e852e80f3000c21580a52695000e001864d236201d63a581a280db1d2c3ae82a88007063c00140439e3a058c70c40038006107200dc3c11519001e4868dc68007000c37e80bb000e006c30480790af6160c0108089010e1c9432e804300e6092a02cc75d0e962762021c4d3085e142430383ff006f4264125401b800e02ec2bd83150495001e00186fd0e06147c21780bb0036010c23280590c5a01b4003860900f2503c303803709f64e0423d80ff1126026a01bc0370aea485c8fe807504ca12d47bb4007800610bc28f804300360164316806d01764dcc217862d0e06001c2ba8aab170601d68fe8265234501b688a84bb104d016605d80030dfa010c232801b0e06147c10292c9213201b4304807900b2503c246807509f64e0423d878b06d901d60ff82050c461424365878905ea1d74090406d8176010c23092c9000611f40ff820500c2014c37e845d08ca10bc9b984490e061bcc84b857d0e2e01d403688ad15562e0c8d0828d16f101d627e83a500ea506404540758916020c1d2404380061bf428f842f0086020400d8003085e010c31680bb0e06001c2ba8aab23fa48d404c82651f5a1aac7bb404380061bf4102807509f6010c03c938101fe0ecc02c878b236a0dca021c0030dfa01d427d820500a602ec28f80430e2e11dc980847b2a6a1b341b682af00b2184c1d2846d012d01d600181ff040a078c37e870300ea025455580990de614640fc8ebb01ea3da43e88f6281330f041df815d1e25025603d807880eb02ec00186fd0036025c03c842901124bcc23a91b10e4a236200dc0030dfa1c0c28f842f0176189c3108677003613ec27e807305ee026403a84610c7217ec04a860901fe0ecc3f4809ba36a0dba04cc51f007601ac476809b00f2025200dc6770006189c37e80bb003611842fd80990c1201e4010801f281e4f3c01b857514b2055487386e90375026604c80bb0aea19dc00186fd003611842fd86270a3e18e421793730c42112438184eb15562e0c1e09189208602bc41381990976077413283b0815f22bc456835f0d9d026600380ba810301e403d8080803719dc00186270dfa1c0c28f842f0176026423688ed0bf6091caa0809b00f2001c38b857515560b1436684f911ae0f2c00d81b301be2c2a00dc4eb003646ec1dc840107e9006e46b826507822a747468ed507ea4044254801a8133000c31386fd0a3e10bc040809782d22aaa04ac4fb0a3e010c38b847708f60bfc21e836c80eb147c01d806b09f6020407780430e2e0bfc05b8074810301e404082c880f31824080815302a20cbc82f407589f6147c135953505fe179c05a80830d3e0a12039c1410e7501b6248846105d6119421b90970afa1c5c245808501064bdc10f821d0cd200a41b682ab020501360b187de8007000c20e40378a12134c2be401b90b602bc3ca4003831e000a003d31d0af9000e28f851d017613ac00184fb09fa001c473803711ce4dcc224846508ba11842fa90dd003622b40368df11ef23ddc7b88f6f1ce60f1424383f307b609cc3f9877b0fce4f941ee81050c360132036c43f0d4e3e9c7d08e7d041a061c3f987e522961e0404b82890161006e47383df0c72124423e801b1a0a3de47b88f6f09160f140c387f30fce351c7ad87e90476066a00dc1e3087e03443538fa71f42061c1ed804d0fe604cc082914b1f0a0d241018f60800f000c27e84fb0176001c00d8037963a130403080e1062e160c36e9147255a2c6a00dc4490a3a02ec0039373000613f41e0806d0036387c067816d00e60af49518e8e803702ec00184fd0a3a001c9b98449078201b4230891d09d600dc4568131003638746d985ab090e02bc4168074803705b40c487a10f461fc48a587e727ca006c743403789fa247428f84eb07be18e423e81e300f204c401b40799c2a387413985ab105601d63a5859a806f00dc067911f0f4e05b40c4406d9c2e01b4808407388c214749b9851f07be18e423e81e30262)) (q (ReplayFast.packedGroup 6 0x1b1c2a2849319ea058c651434b86960d82265c055009e132a25bc401295d01d603a84b68a2b39440b18f508a0301241e987cf28c20b3a259d12d096508a61148a25060228e2179cb49191a05e468442ed85da0bca27dc347074e0e0c89383b089f3260c42c4125824a1a8a27ac6a7169513761cc83ab23191356a5c872689a7119c26044b7923e2aea25ac003000112ce05582aa8963340c0ae8ce6895b2e7482686a71fe912a62d48f76894b073457543f3882e20641f9402b8ffe00aa150c5770cf6525214dc29b05411256196836c891b146c92144898dba0e84039870888fb1d345a043fba7aa0fea23dc6f90a2911b61de8ff8884f11b40604337a68a109a0b6c16d066d11de28d919e87770eec2db85bd066d11be0ae8eb488db16ac2d2833682cf059c77f44699c4205ec813446581ce1daa138c2711e5110a6214917688c3141c01f866a88bf120c7fa445d8d7e140a22ace2f02c63cca1f7d09109ca41ca138ceb71cd63c841388f1085fb0bf41f78b54887f51940b3817b1bb1109e10a842704a108261218839041252fa21ec43d0ac2153c608443d98321554625443982ce3bf200ac01508fe120c752442f8df653120b6c16d02ba3792214c16d02ba3752213d23f21ee09e2204c4091d7d1086979853283f7120c23f8e88833f217c0fd819e87f30fe47c4441d850e2c1a20dc6210be9106601980311cb5105679881631c5909861308aee881f4754301886c87ef408c76f8ff507ee3a42204c16d1b91101679781631c550f8e0d383e287f305b471643f784e23f7a1e5c35307950fd620b877287e7105c28a43ef86022cf21f1c2190cfa250c4b5865c87bf413c2798ee287bb01843c643db9c22058c78a43d187a204c20a3c1470a4d0f461d58b82850b0ef414242fd85fa0c0c5c243cb868a0d6c5a2429f8dde0a7a1e2c04f0efd0a7e346829e86ab0d5460842b58dda0ad21dcc54f0ac2304a195c5e50c3901b6343806c82eb13bc27a8ee082d70cac618416182c216542c98bf082c32fd42cb8c3682bf05ac0af817502c2375a0afcf2102be386a0b5cef71eea05ac6f843b3876605c431d43b39df2059c7c043b187623e040b68e24876305c4a5243ad8ece2bda1d2c3ad1eed0e1e1438b04870724ec1d5834686ff237c595434783620cb48c642df8ce61764107868d068d0a7e0e4837f053e0bf416f437b8e962f720cec6df03390dae3a5814c86c3084411a87bb103e131c35c435f83021e721aec4330b1a0d2c16443278aaa0c9a1aac74b182d0d3e42184a3104221ec2e443498eb22eba1a3d31920650cae3ac8c32864f0d2c29442c58dba0b120d7c1af287902c62aa80b086470d743e1876885931abc164401182960042190c74b185d0c5e92f866c861f24843528e3e861b2ce43a58b32860b18dc182401186f2004209bc3c9026d0c1604a870885931ad435886b7059214e2161c34f0ade0b0a17fd045208213c476e42f7898e0deca60869085eb0de4a5942eb86fe0baa177d4f715790336066880725190bb6a3182f885d740cc3de922e859b165c190422187e20882164c715064d0b1602d8b56850b1c7c14242c38c6a3a6a15ec2fd053e0dfca3c42ab8c2a3452154cbfb1a110a8e14f82fd28f10a2668b816d194d04c6429816302ba37da08cc13102310a166f981631df109ce3f6817902de3802138c0cb148d09a6134902f077a4002135cf2302c63872134c3ab074e3fba133ce1d02f6407212fcf2d02c6389a12dc481161d013602688c6848b13c42778ec0847746ec968423380920f4c45b422986060bf452540c381860b0c0e141bb840606ea033c06700be1322104c2090e1501d6256807483d707ac114419d908a0672092c5bb024907ae40281ea845320147d985a91f51087e21291fe843b021c1cc420d8baa00849ec42059ff63a5c12e8fe283f303b497241f78dfe1b320f5c5b70b4a3eb2092c5b71e0503ee07d82ed0249077633183608367039ca17920308bd035621080d4830f061c56c419b8d3a19e20c4c0e72551061e524838714bd05a622a92f08283192c13e41398dba491a095c74b154504861be8a5e82130424842410392ee275c1a98b6a81eb03d40814095861e0252081c1030b4a16ac7d8411983e21f12084c5b10b6a16b47d440f58b3e03d2081d08f0b763ed207ac5ad0b6a3eca077c0ef0abe158c5dd40ef97ba157461740dfa2a6029ca17807f093903664db85491391035e79c81631c7503563fc89948183030470081631e11034672681631e99033e06780d104b6097c6d840d1864636d2067c163019e096c12f8e62819f399c12e8f0e818305b40ae8de88177012420a84091b2902de484891907b223ca039c00300e62aea05acc5507b22f32057c18f023102963819368813736642de8d1480e701cc3268099a3622bca044c039007e1262039c0990112026c1b48073052a149400180ae8137022404d94f90149026e0398003016a090c96b857d01564cb405280b70362485c9a3809b1f6902de3ab89ea816b02240398bb1014902c60a58742811302240588003016a0dac87240b580e646ec14a40b1811201cc001932d06de0dc412180b109a623f2058c57d02aa06c44b140af8e9a2b62052c74d2a8d01ce039809980062aea039c07301320d9c00190e481372abc2c38a8480e701cc0018a9480e7) (ReplayFast.packedGroup 6 0x26c04a951918a902be07780af18310296052800a81771d041bd40b58016003c03980090c9a1914a9980b52362029432a86c70a7a012405d84b9053236946d484e712f502ee0598493165d02d6007800b0a42002402483d3059e2b0c059c0490bb626d44ed83d9132901ce28d8072815f01242ed80b4801f02bc0078878815f4da4007c00b0176002c38180950012176c00780b7015e02cc4ed40af80920f4c34493510bca4d72007c00b0e06193404a80090de617742ef851b236235ec12081a30b5e02bc14c8573001d02ee2e080730856051a05bc00913a602ce25a8058815f012468b8d9b1b5234bc08586a50231002e0058c2a812b01241e986c70d86176c35e8203058e23e2005c0b7110e02bc00580bb012a0024364888b01ce08cc20f80bd28360b4c07881a7020602ca04ac00b001201241e989af1116039c04a894704660ed405e80f1016502ee057800b001201241e989af01ce025411994e30782251a057c8870176002c00486f300920f4c32a86570d92176c32285e101b60cec1d080af16860b4c93c847501cd036e05d800b0012036c073c0490bb653c44d740db8d7a082411940bb910e002c00486f300920f4c4d789d3012a251c3558d97176633c205bc5db0bba1af43d88704816700243798049109e35c2057c0491a1235c45d98ce881570e84004800e812b24dc024405d801e068a022c92712c5003e3a592528013003c004818e806f01cc293400f816e002432a86c70c8a003c1798165282e0e140598d7302de3452007c03704da003c00480b7085601cc01b814709f2039c36484b323660a5c02280ab015d01160078009016e10ac0398037028e1b2427c89b907c20d0a01bc00f001201cc05b842b0c9a02ec4ba8289006e46c40d181a70c9a195436485db0bba17842ef822f089601744dc8069028e19c40de889e806f02ec1448975001e002403980b70c9a46c4117864d2362068c2ee85df001e00240398d7b0856195436486bd22b6112c2508039008a038401b836f012a1c1c14b81cb0f121f6c5bb929a81a752c452440bb801202ec05bc00f00121b1c32b85dd0bbe02dc039851d0a3e0bcc0b288eb0a120ffc589928301b6454c476828f274e080c1d740b7801e00243268241016e0a242258984816f003c004864d2362068c2ee85df1af6090494e844b1986345c6cd86d10b7a29fa02bc46701ce246c131400f8d7a1c24007805700c64dbc8d64057801242d2007c00900921954363800f00ae14f427c851911d6140428181a70156369468a8cdb09ca169c2788c0080af176c35e87050bba1c243d880d305e6003c004804907a6193432a85db0c8a221c23a85830af602dc0d3803723620db49208057072e1132069c00f00121b1c2ee85df017623ac28180d3279646b2069c6c711d6140c443804907a6193432a85db0ede125c4b7929d1876244c6008bef07aa02f436880f1197a330c65d8cab035632fa007c0090d8e1b2435e89752282034c05d857d110e069c8a987051626003c81c86d114fd034e28c84f90012012435e912d0556059425984e1034e082421e84b1051a2bec57e40bb8ace069c1cf400f995a05746574009801201241e986550d8e19142ee85df001e14f423c84f90176146c2e38d7b2a660904249836127f2328c6d28d991b22251466080d3055102ee004800f09f21af42e4804181d62312007c0090c9a003c28d85c30b8246c412081a3051201042b9874b02c10106004800f0b860a2432691b10346146c2e0824100920f4c32a864508ea25d417985210d7a16040ca803700821c1c3a288ff0a6e0dbc1b8873305220c1c1ce830e80831484291870310f217042e186570d92176c32285dd24f618b48e1878903a20dca01bc6550bc2177c0a78670801f002c35e870917561c12005c5d10bb6177435e87050f621c22004c037021e01041538501034e089c2ee85df0a3635ec4758c05001201ec32a86c70a7a148429186f30092193432b86bd2362173c0d180e70312461c22486d903c6319c38380bb036a003c04a863f0406103c24d8407001621243b6832b03061cd2005c7ab0fce002a203cd2f0e66348a020c6550d8e00dc29e85dd0bbe043c28d8d7b0a42148c02483d30c8a1af407185c72a660b3c4b6891b275e124c00e8b4f198236646d28d9128ba0104154c411102e336a153c2ab036e1954363853d0a3601241e9864d0c8a46c4a9981a30926073c89182a6806f17742ef810f0a3635ec29085230c9a1b1c35e85c30b8246c412081a3006e0aa48b09187253a101c5a78ac315090aa6087851b006e19348d881a30b8209042e192a90d66018458c874526e100de087864d2362068c28d85c10482170c2ee85df1af61b1c36486bd2282059494e888d080e00dc38388390bd62a1201bc10f0d7a0aa48f785c302ca1c0c01b44078da2073c6614037a6d2090c01b42a9821e170c0b286c90d7a1b1c8a0864d2362068c28d85c10482160459485290962018458c81610782345a087c2a900f601241e986550d7a101c29680e312da043c382452d880e173228ccb891a25101e35e840701c62312203c2a9282e174201bc6c90bb61784888803685531af438484070d7a1b2436391410ba2146407384670a5216020b2c2a917f6059467045298eea069c05445198bb6177435e87050ba6550c38443618caa)))) (q (q (q (ReplayFast.packedGroup 6 0x2abc2c88a84848b2a8c2c98aae81ff496c07f41cfa6f20a9c9bc81cf0b2629ea0f2d0cd233906e646f841d06fd067638b8675033905be0b7899882eb1d9c46e83ac82d70a2c44c40ab839a05aa022c045015605d4036c57300da256c03685730aee29b403685730a8e2abc52b8a8f0cca0d14a7a909910ce29f450c86850862129c14582f70ffa215422b85ed0d5a0f4ca908aac80db15dc036895300da258c4a8866529ea4264433895512961a14253828b037225341a0875905ee259442a86dd03ca1c120dcd241037101b62bb806d14a229a40648a7129f627f410888fb068a42649208a6714820de4058406d8a8e01b4267824502961aeca3b8011104a20a408387c10f3e44d4408827329f628444338a2484e727e443389f4848b151c036824513f653ec0838a26848b10cc38991fd14ba0b7c8dd8a1280db10cc54a8a550cca052c1a282c9237601b450b423b851a0d2a0bac045015615cc2bb80f10a4a05d44a594d901de258c4a4894d129e1004107829f23fa258210fc759136d05d62b9857701e203bc0ba8a8f036b041c51741758ae615dc07880ef0a8e05d40da80c9020e10cc38991fd0a4a28d416f8a10836b133c38980f101de27dc36d91fd0a4a536439d8a0913ea27e41bb82a282eb2a545348a01145a42642928a790646285a08cc7591779034e3a389c8817b441ca139446815701140558119024604642b980d3023207342bb8119017a133c0ba8a7114be00440838a49248228da0bac74b023325a42b9857714ee2ad454d8ad914ca0c9c507810729f628f2055c0ab024604620b7c74b1329048e3a58962823f1d644f8411992d202ae02280ab0aee046453b40f186d203c208cc577021f1d2c53840ef86ce4bbc07740d38e962aba055c0ab008a034c0228367017a1d2c04140d381a60732078d2ef0cfa086493993530a0a0184100871081df1ffc28940d38ffe15cc99480f1017a1d2c5628a37213a282a05ec74b152902ae0228573156a151c2e880ab15ba1d6456c40ab894610cc9948a9b099e2b645078665012211643fe881f0a72052493281071479015e0a58a54808b01142e880b3056602ac2b880bd01a615c494f80db236253d432892410a8a0dbc35f915110c6015c38240d3a9b2034c37a40e782da091406040d3a53e034c06dc0db01dd034e8fe91b10c8619442a286bf22a2087c38292dd10a24d6c97091d8817b02ac2b882b30ba202cc8fe94170a76034c154940101ce02f207dc2ff02ea0f7a05ed31f0a76505c94f80bd130203ec39d816f093609cc1fc84091676048a07dc299021e2cec08f40e7a63e46c439d91bb04764a7c13a849b079609cc51f83f9128602f4165840881a7039ca6c8525063a4a7c889929301de03ec08781190a1e06d41968e390e9e034a0dac27316760532073c525063a46c439d81b50c86194c24d8273029a08ec3aa80e6847703b411d429994c62b6c54c84e9149902ae05580ef0b02174405991b10ca6190c8dd873b015612fc233823b01ce485ca448b8281cf094c07340ab81564e8a08ccb3b15a903ee1558aa481571744059873b236202ac0aa90d324820dbc2c0846710c502ae2e882b3016646ec8d886530e7647f438c94d90bfe160425f84bd08ce08ec18280ab13d20a642148755057102ae20180fb01560b3c0b680c10232091627884ef08de0912167d21716de09cc51f840907f20b2e200812389e22a8a07dc5f92642048c07d870d0ec24d5215cca49143a072456642b3a13202ca155c74f15450aa6a4c8026854f073c53e429981f2444c8ef90be8523052c531400980121192061c009018507de00481f6851f00249d8421d801208720d9c009036504e60048138810f0024043407d801201f207fc00901fd0a2600493b284eb002447e426d80121812131c009117500be004802e8483002413a423980122222119c0090f710896004823884130024112420380121c820f1c0092a0d0746004911a8397002436a41bd80124bda0dac0090ad106ae004848a8203002408041a780124eb20d1c00909fd065600492fa8323002497c418380121fba0b7c0090a990596004930682c300249234085801202120a7c0090cb9051e00486cc823f297c52482f5154504663aa8aa2821f415c54b410b90ce4934925838d055a1a4ca13887328c638f4386410382361182078d2ef0a2503be59d8ad681cf2ba451f40db96764d9206cc14b06b902cea6e874b0165009e0108027088a064205ec0f9263e047a05dcaa70b262aca05bca79150227fc84e8a2a816b0c0456a40b38de22b5a057c6c10e1102ae1ad9484814b0f64006409b8e820c8204cc0bb095d02561dc80d880bb1234244404988461212007c42b0571002e26d82b2801319348d881a3039a19348d881a300121914055400980160024986800e8013003c03980090c9a002c2e18099016d0026322953300920f4c16780090c9a46c412080a4801f46b435e87091756002e326864500161af4394800923620172005c095001e002c02483d30d7a026c1d482cb039620e4383406980d20a72052c6550d8e14f424982991b49026e007800b0c8a54cc03980090166000402e40958016025421580b500e61af405281470e0d025604a8645014a003c02483d3059e02d4a9988ff015d025605280b5001e1aa40078da700920f4c2ed86bd0e0e) (ReplayFast.packedGroup 6 0x2f41b480f10aee046454840bd81de0a640c1821f053202f417d80fd29b20bf207ec10b248620540398000817b0a6413680bd03061d6461040bd85321b8c33a82a101fa2a448f780bd24960c4c292829502d63c4c28b815d24e23da2150c2990307042c0c142998e962a6a136c74b15361d7454880ef021614942f1875916022c945aa87bf23fa2f6a085c775213201c410182f3008a042c9219257063209b2145c083152909ee2c4820e84db0f749ad84c50286174a118c54b0aa22a4208fc74b04d901f61be8a6080b311243a5807d00b2047ca6f827b04ca08c40c7897f02aa20bc784427b823e1dd44488348823f01f408f826d8eb22b7208fc775031e1b7441891b5063a09940aa83951e11016608f877500b101f6104807d002d027e1cc924e813b21340b8843880fb01f43ba81cc80fb19f438b82a1086e027c3eb807d0d2a02740508369097215dc3ba826d105e05543ef91e90c5109b62e5909f21760a62118d32907f502e634e80b88447050c867945701ba27743ee42098e9629da0eec03d2479064e90e8193206d04665b393d481c32eec070874b178103865dd811901c22eec00081dd177e01c43ae81c5152103860708a91177607745df8119040746c4321851b00e20114a9941dd8eaa2eea070c75d1775003e1aa8c11001e03820c1c75d152103863aa8c14801f003c60987591821003e608807101c2003c54840e18eba3042042c6530c96038404240b7824602dc533412383a2048c4b4403b8076060a0e8c9631556249c3ac8965039701c4007c2f30389002e007800a838b003c169418d801e0aa2022c00f0089009e007802682fb003c447415f801e0c5a0acc00f04d90546007820881eb003c10140e7801e1bd2044c00f039501b60078bb680d7003c1114055801e1902029c00f079d0146007863e809f003c31e403f801e18ba01ec00f0c3100ee00786128053003c0144039801e01aa00cc0f505dd005e3ae820e801f00e401f800f093222941b98017001e01440278019041e22d400091ec80330dcc00b803b0b1622d400080188077005c4544019801e00fc01c803b09560d441824017807e00ec283805100a6013c02a8017118222d401e851b0319005e45a803d001e220c028804f007e006400b803900a601543068c5f05fe235404488b10592054c45588b9114a185c4538555125a0d0c1a08015090611fc2e1815d1ce900f6036888306ba0f14028804f007a006400b805300aa22d410788a70ac2317c0a988ab099e0d6430681c503a222c444d88a10bb21bbc0e484292a824ca4a4188bd03ba2272036c019002e220c62f8159078a083c45588a30296200c007c151001e01b407382310b820b22073c00f0b8e0b22007c06d00a2013c0298055001e22d4460815101ce0d840c640e782a222a40368883007e006400b803b0b8a35b42e0857302a6039a0a8c05100a6013c02a800f118222d43a4820e80db003c13d88b4801f1cec0278055001e13241908358801f003c00c801702a20cb48c3804f007e00e402a806d098a20cc165406d916a4ff45c9400f86660dc41bc806d001e22d4441804f002e014c4cb90b7053a225c146815e80db1c5c1bc888300a2013c00b805300aa05f445a836d0cfa003c0d880a1047a00248cd90d30516226c1c8874b1181003e45a817d00a2013c02980550e461d2c3ae88c1041e4264007806c82fb220c431817d08ce246a1bcc04f00a60dc41bc927305390de693988b51106013c00b90b7112e0a345c1437380a2013c029805511821d2c45a435986b20f1c49e435d80a200fc01d80550a5e141a19dc369067508c62e6804f06c20d743938231001d07161c781c486e32e4c45a435d80a201541ae4361809e0154a998775046213121acc75d0e96249213dc051009e014c02a88c10e7e22f20e8c38d06b107160e2827b03a10d76840852a86b30ab48c5435186b241ea1a1c03f0072420c758848121190d0601f803920fa121c755432b86564042199c04f0c010656173819523bd005600a8eae86573a34240901686470e1c5934321807200fc044868f09950c5651d8967020e2a62187d1570a81092612492cf0e090bae3ae8b6285c728f44b482b9820e2a6a14fc74d289508ce1718502834f1b7439d8233062a0ccc0d3400b801604e206cc55901b1083e55d8699041e281415c9329053d0ae655d824b29ea2aeca7b8abd15220bac51882b911dd0bae083895c853f0c3c55f420f9576083c14f874b29ea2b0214fcabb05d60a7c34c42eb84962aea14fc20f1576089c47882b923620db432183a0841f2aec125820f0a4a286a107c30f157e1cec1c68a45041e47f455c420f95761a1c107828d12ba0bac14f8a6f29ae28c2187c75515750be607c92148347068c17c430d8e12424ca01410d81e64af415d810c860b0d4472f400d8b2a0032052ca8b014a2b2a17fc51b059109a61cd8268801b00342728eac85ef44e429f42f38a360002169c0450b990a268ca8288859f0da43eb80f0859721a405942c98076469a0d3c6cb0d821c648d8873b29ea190c0d3805c85730c1c92091b10002190c02e401b80360ae41d383ab1ed10ae600d8f6c848b091456c42b398b20ef41d940b5816a29220e0c1c1003e029a155c30d0e821d5459a42a7a1e612e49e142a394460a2c56c42999fc250a48df42759546)) (q (ReplayFast.packedGroup 6 0x4547008733153502a622485590ad6003c3e791c0814f02442ac856b001e47042b5818f0ab2003c19480a701be1254a3491e908920fb49389459015238d4709844f077a38dc0b98e2281530eac1d383c302e6383a053cb570155018e09785590ad604dc22480630f9e037c8f4894106da04541c183a70762137c0f383ed040e508a031c12f089247a40a881b1285e02a405389d100c6008422783e702cd05462ac856b026f063c0078329160604dc3a594372a6504ee08389f6826f2c043a38b02825f04bc04880df13ee041c500412f889204bc09b8dff285e53243558faa826f47a49389459031e4f8ca348e1b0d4e1aac72b8e4b0c66171c0be9242825f112406f91e9025e282c0d28ac4825f04bc93893e30386381a097cdff03823d7a06fd50306ce04b452f80df024604dc1be815102961cc4298812d2a060d9ca94899723d2055409d81cd025e2eec2aa8f3882a304dc1be87310246037c0a58531025a540c1b39529132e47a457b855902aa3ce409781cc8277052c04885590696379c05480e307823c1a06fc0df026f04b431b87270e6e2b6206fc12d2a5229c409686370e4e192406f90c7155d037e1be8731025a048ca8183672a52265c15b91e901be5474503943b07d62bfc2b583d9039a04bc82a40df825a47a456285d70422048c048950306fa04b431b87270cbe190c19f9529132e47a455182cd152a2a142b583d9026e037c720412d8e9618dc3938997025a1cdc507412d8c6e1c9c0968759027504b6146812d024618dc3939503067e0d9c4cb91e90e6e04bc1788a65042208d43dd8a4f098e45e209dc73715b904b60969529041104be38b839707320a9418387b32482478c0b287890fb218b2096c63708b5049e17081f7275104760f0832282330ca418a410d825a043204dc09b09d900aea7d802a822b0d1c4a04113a41e0bda07cc71d07c503a62e0811881af0ac401180f905d9031e072819e817f14ec92d40938126115200fc01f017e0644140871d0e321c6c019c82f0e8200ca05fc01f19ee0642056c6ab030d02162488241010a06aa032c837155d016e4fd814b1405011e039870880670a44559401f8cce06c406e818b028a14540c7859d219e10fc093801f017e016c07b803309e2044c023879914b6207423d840d0826114c8c1820d27860a9c186845d23de47f49a4405b82c6372a023c1b10316051428a8417031e1674867843f06020572019c01f03620374636818b219e063c0a2843f0b3a145437c81631b9600cc723940b22ce04ba019c1b101ba00cc06b801f02c632945b890cf087e4f8c0889277044a09ba019c1b10066050c1d3843e80674bd40d8401f836203740c581b1031e049c0d8813d1d6e379c05680f300b604543cc881d028a14540a1843f02f211540198047003d016e0d881450a2a04f40ed8eb6808f01940f981ef1e42031c78640338b3a011c23d401f824e06c409e8eb71bce02b407981150f2a03a42ce8033028a14540a1843f00ca05e422a8389085e4d9c20b840d1eae460c7a584530bde46ac24785d521e64d049e1805b232e007c00e869702a103a60d88143087e379c0bc845500ca03a478680c702230ef4a3d40e9836204f475b81450a2a050c6f380ad03420a5c36582a51eaa13c42818a42818f08fca2140ad811a058c0ec80ac817f037463640ad811a06c40b180bf04ee02b40178eb701d24ed40638515261a0442063c163011a06c40568277005e3adc08e8163011a06c40568277005e3adc079814302f2115416b88511e1a02fc063885b0f2a4e247ab817d0416296c90d84170de616dc016411d82c6076a074c12902c6023405682d7017e031c01887810f26216c07481db0a2903a604681b102f211540b1930d14b6433c074948128f61c0c0fc94bb1ead02b60b1808d087e06c413b811d18da3adc16d8f11017e01bc06382d727c6062c0a2851502761e04056825903be47f41cd413b82c60b6c78880c700620b5c04687930276216c12681fe823b023421f8133036205e422a8277017e01bc063803105ae058c07480eb054251ec52d859d03f20aa4788827104ba49bc2dc84eb0f0204743b88515081613f422942a9811a058c0bc845505ae07e452d8133017e031c01882c90f021df43b8887f055250c42058f571d6e145422984fd21a10b2604680bf276a04460888f54855304cc063803105ae058c04687930ee221fc42d840b03ff07fc7ab42a1811a0aa213bc277011a035c0d88143031602340d880e9075651ea13bc08d01ae06c421f827701d20e8ca3d4277811a06c40b1843f05b231b475b41d98362037416b93e30316433c09e843f1d6e0b6c16c8f1101ae09dc0ec411d811a06c49f19469026a058c09e802f023a1a6ca2b843f004a296ca3d81f3085e0a841fa8f57229613948c183e5255611249c78f0c8553063c0d841ff88a613ac86841f9836207cc0f6843f25963c320edc4f11ea9066e406857c80c347c485d9093254a4cec305402f805e0184867415f82be504c0fc81bd269901260cc81ff03b61b2c0df9339084601241e683ff09ae00f40cd42a1826a105c586429f885a12ec01c429d91ca0a7214cc20f030a048a136c29f2a7908862e485cd043f4a7c588416b80e205aa0c1c611044105ae179804482bb03dc3f141198b8a011207eca95017b02f41b4867d0e5a) (ReplayFast.packedGroup 6 0x492c33385c904ae146c0268244809f01c45ab88712a6617248e28073039d00361b783cb0125002e9f1831b00ae002c029818b01d651a40369457009e0032029c0730e0203fa027d107031e020419783310c1251a42e483e507d215dc23586df0ec20dd4128849f0e090036005942700ae063c9f1831b01020cb41989457031603ac05380dd28d201b4027952b001a15dc21092f306ea056433f82dd01ae106c0df400d865a1ceca1383310c12160436e80f1027203f448a87250e0a014c0a787ad0d2a181c17181b5001a02da027c5c900e61c04043400b80ae515c9f1831b014e51a4036818b01ba03ac0c7808106620cbc196800b0e7602ca005c18f0e7651a40c086dd265204e43ba8573001602240f184d9009e54cc8f4806310e647140ba8a6b1382075403c826681030554056836e80af029ca2b93e3063651a4036818b01d602ac02b8155010218240a4818f030202b405d809b0152049c12b853b0b9102ee4a1822323620e6204dc2fb0376026c43380b2815b15cc162409b86ee0e6408c809b15da041c57f409b845605341a6913510ee47345a98b23050e065a02bc0a728ae4f8c18d946900da062c06e80eb0156063c8e9838d00ae183c12b80a1013602cc50e8a3714161ffc3df8ac4813702cc1d087ff0eea2d5c321864907da15cc24e80bd01360d5c1a9874b15e1026e3f5809b0802117c05b409b9d0a1aac748405781d602a402b409982f6384202bc0dd01d602ac19a838d23a60c74172802f031e03149f19469015a02645b782610556015c28d8701040a053404340578556026c304859d0e0a4fbc36f80c3017615c421d847300ae1f4a05dd10707d24bcca3f820508ba073a04cc38d23a60c7406e818f015a026405082608133026c15580990ad61f4c2c0814d040902b609c8b57277602fa055c73b01561b7405940ab831e1cec05587052a562d5c05940ab84ae172437f873b01560b2c0aa40ab8c12040498d81610a764a9a054c8c702f212b2053d3e3062102961ed825f015a1012050c0a101f202ca03cc59700f1028e0a682448143250c8d8408b84ca0302043c15524b6058203fc0bb15bd01e654d80a514ed015e2718ee11d263f3c8209051209204a40f8825a809f527c1f284250b9100c61d583a4803700740118102801f003c0d8800f01be224433d872d0036008405090b70566466a00dc00f01be224438b867b0e4e1b0400291e900360cf40188651009e118c03f919b010e01e402b86290d261292043d25d0d2e0c4c31483b316ea015a03fc087052901e65ba83b30626497492584a480af093c0b884e71f41013e8f4808b022900c644887170366173a00dc67b23d21c5c329865b036611c4a368114801f19ec396889101be0cb400794e31836316400d400f9122037c33d84fb0e59001600480e129be037c00480e10cf61cb407e836d01be0024070866f001e03f402b81550cf61cb48f48005291e04bca3493e3087e090c4d18f131e4e18cc27a8f2a800b037c00480e10cde013c01880fd001e015c0aa87170362064473083bd07563be477e831305ca0b9c16b8ef51d6604a4002403182e200c2027c03102e20024070800f01fa015c0aa867b0e5a3bdc12181b0806303f4007805702aa0024070867b0e5a00c405583bf07823ca47908839036100c606f80fd02aa003c02b800901c219ec396866f23d24f8ca34948f1e5200c437b86331ead00c651c82bb077a3c3411f8f208013037c8f487170892029c33e872d2a660da402781910486091c0188009278e038ca34948f1346062c05183ed027a01fc26a800f0ab2015c7358f211e1a3cfc7948f511d6e032c209810c801302a4053867d2a66002408282ef0aca01e47da41058012173a055c1550156003a004c031014e19f4396804f047a02a41b484490e2e0624004865109aa003c2ac80ab80ae3c1a018c0a70cfa1cb4027824704861c5c0c880a92a66089c22491e90ad602ac73c8f751ebe04140838031019607b40848f9f24d6534c08ac5d3003104261ec83d7035902ae2b580a70cfa1cb402782432a66112406f91e928d2523c4d183ed20620ef480d404f814e19f4a9987270d7e02a439683690212055422491e929320fac0278449031e00640f3853d08564e8422084c2809f037c053867d0e5a0da4084808102aa54cc39391e90652013c08a893b09ba08540558250822b02a422480a70cfa47a43968369021252641f5811503cd013e053867d0e4e1afc3968369021205548d2844901024f8ca34935f043e172429e804f0f6d04268f480df014e19f4a9981b1291e10fc224946907da0424736812f945a0c0c54b4109958e0c0c51940a98152029c33e81812a66042409f85bd0b9e0bba084c0a910ca0604053867d2a66112408480ed022a2c7400c4115814e19f4396844906d2055439386bf234a07f4110410983020f0449d40ab8a864dd41498b75076102a6053867d2a6602a40c282ee8153029c33e872d0486060422480ab031202a2055c1810b9d02a61e0919a814f112403180a707825322053c0630302112406f91e9077e0ec49958171014e02a493594d30212174c10740a9827602440838e4107b228ca053ca01145a426c5494063825e15ac2b285591522003c19480630dba02aa031c12f0ad615942ac80630122029c548800f01be1cac1b683290152))) (q (q (ReplayFast.packedGroup 6 0x3bc41b800f065205548fe800901823c2457a8f3516520f0479140098b8649c4a2c80471ea609ac27a8f58800f002453840058042003c1948577000a1554013800702aa3d52003c577000a549c0078329000d009e2bb80052a4e003c1948026804300843ba95270aee00140088082804f001c41b40218042037c0138053005e003c19480492132080c13a404995aa297c0248a710d7629244338a1c80430a2c029801100420b12029c00f06520b3c077802f0106003c194810b002100be0178a948087003c98a80d8805f0014013c011004305ac007c1230042549ca7d800f0a62010c0138123005e283c53b823b15b100be5d6802f1735009e091800f0a62037c02180e90a8e549ca7d8027068a0df40a58157025607343a5889514e20d7c50540278e96297a007c027155e1d2c55a4007800e003a019c0d31399009e01394df024615cc004810e804f15cc06f82e28043009c3a590e4801706bc0ee40078016051400393e328d2015402982cf23d218cc01983e90042441c9e2843f0022073405a94d905c500ce818803300222d6202ac05301be00243ba80c880a7083c02980df020e0024337875d168d014e02a810700a60bbc9cc81851472063c7da851104f6161c7d88a3d1456476c93082291f01015608380df05d62d82029c0fd00aa014c2b085550ad6041c5e38b610cf6220202ac2ef0eb60252029c95d0a9215743378990809f06541449181051d01363a6882e80970cac0fd85568093297c2748a94803f474400f4047a8d24f8c31840118eb201244708b3b0652011c3428ab1086a07440258577152e29cc267804d020e298451c80d90d760044a7d8272809b47f4567832915621c4c1678525141a0b7c50f404b825a28e40838a96808f011c024c74b15b9011e84c8a8680870b3c077403387de138c273906e805f299455a8a0f064e2a6a016c0d512b9001e0a18006801b016c14680648017002c006811f039a5032006d3e328d2062c0759457001647f4318806d031e00340058b3b05150036194828b009a02a490b873a8017062ca3493e300da063c0039457001a01c4014952b23621cec0fa800b0936010c019400b861e002a014c7090e1a1b7c8fe87ac801b00bc014818b01d60374062946927c601b40039457001a00b49218042805b063c38680af0de616740278049008e012c029805520523b6427880f30059015602581f303de07a47428ffb1d9238447df8fd70f0a06649ce8ff280a73fdc0f99024809304cc09a9024808f063c057804f08ee1c340238049082e103481f90d107ed013e17c9205072e0292024c6f30b3a11dc20c93e910fa03ec03087eb09e2139476d40479fee0ef4812404384c202841e5400d831e062c075802f0b92001c01791510e1a515ca3493e3031601b4014800d24861c2436f826906de0dd410c80dd066e126c3d690cd08860b743db8076801b00bc003800d0086490c003802f0052062c07580dd28d24f8c036945706de0c74023807f0eaa028a023c36f06ea086438680af008e467ca01830d0dbe0be40bb858125e6071c19c4043831e00342b9804315be0dbc18e87550299010e1b7831d06d50036006802f831603ac06e946927c601b4a2b802e806711a423683bd013100be059818f0a3654aca348775057e47a45ab82c52a66002499486430c96471453589c1005e24d419683fd04fe01e40ba8266805f013c3334029831603ac06e946927c601b40c7800728ae02cc38b86dd0eea123438482392a562d5c1628009180e0e2c9948175065a013c135400d831603ac2e4818e801710fc2498110800f515ca34818f27c6062c18d80a700da002c006952b0052001c43880b2805351a4433873b249646c484c807123fa00bc321865306de0f2c8ce840304a60f6c07d811c800f063ca9580eb01ba0314a3480290b46014c0038057009200cc38b86dd0eea4eec021826300aa3c5c3998063a99a2992019c36f079600cc78a4049818a03740758007005213ac0c7952b0de6167402484490aee0dbc1e58405082a1aac09a83f280931604a9580dd01d600a402b80c5000e014c2d1818f28d21c5c36e93bb0086098c02a804880af1b2c11940498dba1c5c0a380490346033c24c82a3142a165450c4049a7761b7438b82e9283a05dc99d804929a1015636e827903ae5124174919d0f5a077448a40438dba0374a34802f05ca0e64021872906da02e40f240438c860502003c053005213ac0c7952b05ae167438e925d055a02cc36e877526524eec07e805504c60cf401784b70ebe010c80480071e3e139478c400789064a340668781000e1e4c07b811680a700a40c7952b0de651a413580d10d56014c92e80b3055a1c7436e877526524eec07e826302ea015c72184e51ca5015e048810715d9014e275859d00ca3d4c6f4813507e61124228883f1e8100a60c7952b0b3a00a41358dc101a21aac029806519f63d4c6f48179082e01bc79a836f06da1b743ba82270472202475c84511e824f0c7a284f31545014e355871d24ba0ab405986dd0eea4ca4382826301fa06e40ba819d05a22b12014c2450e96009e15c8a3c801b002c0c580eb01ba51a49f1806d014e0c6ca2b818f28d2199c027800d063a0ab419c82e500a601ac07380270a8214fc089814d06ea194422384db0052085c0b4804c80a7063c333804f001a) (ReplayFast.packedGroup 6 0x2874161821314e202c455791b1031a15c4997916123fa0c7c00f81490d7e136c5668015064a1b5c37683f1097a12fc421800b11d23f4c02887090ea2183c0d44007800e002a006c0050ada048a001c0050022000c00b400980361d545424003800e46c43408643237647f484c801d0042006c007800505e6000c0e280290032004c01580090c2219843708843220620d442b84f70eee1ab41e9800d09463cea015d1fd2132134436f8625259e1c24020803f009500a600282f3038a426400d8007003a47f400783f10b2200a400484d10dbe18949678709007e4042014c591086a1bb4370834f0305009e3aa8a0a804b0d6c09140078e76146c00340238f9a4472001c00324da0112003c0070389000600080b280430004a44401d80022a9a00dc001151100660008ab28027000454c400f80022b42006c00114e900260008ac8800f001c8fe9099237600341c9800b248251a49f18009233a0b54014400d800e47f484c94d928d200248ce805f23ba4852005c00101b50026a348c6d2339001e003851b26ca0012003c51b002100160008ad68007465c93685d280030004004805480030154a6b8005031e010c0aa800100aa18dc02180050336037a000c047001600040028295000646ec1fd40038002001400580070c5600dc0018055024600041dd805301da0a72005c00d0016010c002875d0092161477b400d8016048c0218005001a2e9c625814b05323bda006c05501be002c0918001030a2e0c1cf80268017002c02a81230002010c06f839f001e1aac1e0800d1e05003e046805501be151c091800100860edc1e083ab001a05fc007879b098e458c52f400b800a0a6400081230086003402a8dd10016004c1168ef3058e0a12009c005002e003e0008a0a801700040918043001a0edc77d40038dba0004a3980e528aa19ec8b488390e1a01740014009800a010c2bd80de800f0004a1240038002001402b40018cfa001c1d0800100860da40aa4001800a063c00080070006010c0029329045e012401840018086001ca7d8123000a000c84c932902aa012416280710af60024000806504ea3c22004c00729f6001499482c500e2002423381eb041d0026003804302460014994815500e203040b685a5041d000e09180030d82010c004925502a9002600186c12492000c0248005031e19f41b48009041e003c0059099000a1c5c9ea807300ba495c092820b00ce057c2168039273e0f42007c00300921b04004867d0e4e0da40059099000a083c0c784d31005002e002820f00861d7403240098d8219f43938369000a063c02180090486002c13284d31e123ddc7d686ab00c9002e0048281000a063c021800f28ea01aa004c005031e002400781310702002c017400f87320e5c005d23d055e0ac401e40098086001404540038012002c00294fb031e083c84c91bb000600d400781eb2592134c961802a801f001491691db27420a6a001c0050246002c004873b2132063c107804306d2485c00794a300060194401400f8032109c26981ea801700140c78009041e2d9c994807324ae426436e871729ea1cec8fe81eb009e10b48ce4009800a002c26b800f00120082007c71700b10026a7d80050016135c00e8023004a010c38b80090036046c07a8509245a476c9d0872f011e4d7c9fa8155220a485c8e9925e801300141778049031e010c38b831300263e0c007826523f60da490480fd10960e6c2b08009037a15ea009c00508fa0bba007c313072e003c7be400b8cfa010c00280610076004c2bd800b2a660014021857b0092063c0078f95013a00b2005c01300c200ec024839700160e62016c953046200ca005c215000a010c2bd818f0cfa1c5c396802d247a1a7400581dd079250f40e98247047e09f40d8808502b608dc0b7402d800a063c02182650059004e030803b009200140c780430e2e004c1cc81bd04ca00c60348f0880270184009804d00760124002818f0cfa010c38b83fb0dba0e8402e814700e60c2c18493ef006206f414f802f013e1f242c24031800a063c02182650062016a026c03b009200140c780430099016636e81468027018401d8049000a063c0218013009b0e5c1c0820f009a3bf201dc2190675004e0308005031e19f4021871700b249cc0318013043a0e6401d865b287a031c11f8863102a0082031d273009200140c780430e2e018c0de806b805e027c034c82f0e9a1612031c05b02422b62030c67d00860554a1392a702a60da403d821b04aa0804282405b808600140c7826505323e5a02bd0af00d1014e16080ae805b13040db802d1f59010e021800500a6001c99281a700aa53ec06f854702460a6410780750eba2a145058aa314e22a54855858b0a1a20042df4055800a083c091875d0515014e002820f0e9a00141258ad88093001414c4047800a083a021d09900862b64002874d041d010e84c8005049500be04b8062801f003c03e8adc804f12a47b9402184da2572007c0052a5d002600281931f01001e00293d505dd00160918005001e0ca40038aae800b0014003c0110396003a002c021001e00143ba80712132080c43780070a8e011491491fd0a1614d44118813159a2a5455182b51509001e0028775000d00160048005001e0ca407e80e1173e010c57f94fb0515002600280070042003c194808329f6)) (q (ReplayFast.packedGroup 2 0x2a540028757041e00140048741000e2b62004c123001a0004007800b1546001452482f52132002426686d30dca297c2928a1d21322a8c00280250e1e17f414183f1057a07244218a3700461d9431b8aaf06c609240a6802706ca4112007c0010e760ddc5518123000a009400686d329b242644338a5f0012) (ReplayFast.packedGroup 0 0xa000c00040058eaa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27492 : (runProg 6 (evenMask 217) (s27492,get4 s27492 0) p27492).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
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
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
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
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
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
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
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
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6187 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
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
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h10 h15 h32 h64 h78 h79 h96 h106 h111 h120 h123
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u74 := (R u10 Z440 10)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u2 := (R u10 (R u4 (R u1 Z37 1) 4) 10)
  have good : Claims4 f s27492 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z3675,(R Z7657 u111 111),(R u1 Z11 1)⟩,⟨(R u68 Z1008 68),(R (R (R Z4911 u15 15) u79 79) u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1815,(R Z5754 u106 106),Z1815,Z1815⟩,⟨Z2634,(R Z6790 u111 111),Z2634,Z2634⟩⟩,⟨⟨(R u65 Z212 65),(R (R (R Z3974 u15 15) u78 78) u79 79),(R Z7827 u111 111),(R u65 Z212 65)⟩,⟨Z1180,(R (R Z5006 u15 15) u79 79),Z1180,Z1180⟩,⟨Z1984,(R Z5870 u120 120),Z1984,Z1984⟩,⟨Z2806,Z6963,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z431 65),(R Z4538 u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u32 Z1401 32),(R Z5154 u106 106),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R (R Z2236 u111 111) u123 123),Z6298,(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,⟨Z3094,Z7300,Z3094,Z3094⟩⟩,⟨⟨Z758,(R Z4798 u78 78),Z758,Z758⟩,⟨(R u32 Z1560 32),(R Z5467 u106 106),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R (R Z2399 u78 78) u106 106),Z6602,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨Z3385,Z7440,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3735,(R Z7685 u111 111),(R u65 Z30 65)⟩,⟨(R u117 Z1065 117),(R (R Z4935 u15 15) u79 79),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1853 68),(R Z5776 u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2694,Z6829,Z2694,Z2694⟩⟩,⟨⟨(R Z275 u78 78),(R (R Z4064 u15 15) u79 79),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u57 Z1242 57),(R (R Z5023 u15 15) u79 79),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2029 u111 111),Z6010,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u64 Z2864 64),Z7011,(R u64 Z2864 64),(R u64 Z2864 64)⟩⟩,⟨⟨Z543,Z4670,Z543,Z543⟩,⟨Z1469,(R Z5270 u106 106),Z1469,Z1469⟩,⟨Z2285,Z6362,Z2285,Z2285⟩,⟨Z3183,Z7339,Z3183,Z3183⟩⟩,⟨⟨Z864,(R Z4852 u78 78),Z864,Z864⟩,⟨(R u32 Z1609 32),(R Z5548 u106 106),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2458,(R Z6678 u111 111),Z2458,Z2458⟩,⟨Z3469,Z7466,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3784,Z7749,(R u4 Z144 4)⟩,⟨Z1114,(R (R Z4954 u15 15) u79 79),Z1114,Z1114⟩,⟨(R u117 Z1911 117),Z5805,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2736 53),Z6859,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z332 u79 79),(R (R Z4120 u15 15) u79 79),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1315,(R (R Z5041 u15 15) u79 79),Z1315,Z1315⟩,⟨(R Z2077 u120 120),Z6086,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z2934 121),Z7195,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4726,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1501 32),Z5326,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R Z2345 u111 111),(R Z6438 u111 111),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u64 (R u32 Z3268 32) 64),(R Z7374 u111 111),(R u64 (R u32 Z3268 32) 64),(R u64 (R u32 Z3268 32) 64)⟩⟩,⟨⟨Z915,(R Z4873 u78 78),Z915,Z915⟩,⟨(R u64 (R u32 Z1626 32) 64),(R Z5671 u106 106),(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,⟨Z2491,(R Z6728 u111 111),Z2491,Z2491⟩,⟨Z3531,Z7506,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3837,(R Z7794 u111 111),(R u68 Z169 68)⟩,⟨Z1146,(R (R Z4976 u15 15) u79 79),Z1146,Z1146⟩,⟨Z1961,(R Z5849 u120 120),Z1961,Z1961⟩,⟨(R u53 Z2754 53),Z6917,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4298 u120 120),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1368,Z5061,Z1368,Z1368⟩,⟨Z2147,Z6234,Z2147,Z2147⟩,⟨(R u121 Z2976 121),Z7252,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z656,(R (R (R Z4746 u15 15) u78 78) u79 79),Z656,Z656⟩,⟨Z1519,Z5390,Z1519,Z1519⟩,⟨Z2361,Z6502,Z2361,Z2361⟩,⟨Z3319,Z7409,Z3319,Z3319⟩⟩,⟨⟨Z969,(R (R Z4894 u78 78) u120 120),Z969,Z969⟩,⟨(R Z1738 u2 2),Z5706,(R Z1738 u2 2),(R Z1738 u2 2)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6772,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3613,Z7593,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3690,Z7662,(R u1 Z15 1)⟩,⟨(R u68 Z1015 68),(R (R Z4916 u15 15) u79 79),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1822 4),(R Z5758 u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2649,(R Z6803 u111 111),Z2649,Z2649⟩⟩,⟨⟨(R u65 Z219 65),(R Z4022 u78 78),(R Z7837 u111 111),(R u65 Z219 65)⟩,⟨Z1186,(R (R Z5010 u15 15) u79 79),Z1186,Z1186⟩,⟨Z1998,Z5962,Z1998,Z1998⟩,⟨(R u53 Z2817 53),Z6975,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u10 (R Z461 u2 2) 10),(R Z4564 u106 106),(R u10 (R Z461 u2 2) 10),(R u10 (R Z461 u2 2) 10)⟩,⟨Z1429,Z5177,Z1429,Z1429⟩,⟨(R (R Z2241 u111 111) u123 123),Z6310,(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,⟨(R (R Z3101 u123 123) u128 128),(R Z7304 u111 111),(R (R Z3101 u123 123) u128 128),(R (R Z3101 u123 123) u128 128)⟩⟩,⟨⟨(R Z780 u15 15),(R Z4823 u78 78),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1568,Z5487,Z1568,Z1568⟩,⟨Z2404,(R Z6618 u111 111),Z2404,Z2404⟩,⟨Z3415,Z7448,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3741,(R Z7694 u111 111),(R u65 Z34 65)⟩,⟨Z1077,(R (R Z4940 u15 15) u79 79),Z1077,Z1077⟩,⟨(R u68 Z1860 68),(R Z5780 u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2713 u120 120),Z6840,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R Z280 u78 78),(R (R Z4088 u15 15) u79 79),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u121 Z1270 121),(R (R Z5028 u15 15) u79 79),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2036,Z6022,Z2036,Z2036⟩,⟨Z2878,Z7023,Z2878,Z2878⟩⟩,⟨⟨(R u10 (R u4 Z548 4) 10),Z4676,(R u10 (R u4 Z548 4) 10),(R u10 (R u4 Z548 4) 10)⟩,⟨Z1473,Z5283,Z1473,Z1473⟩,⟨(R Z2291 u106 106),Z6378,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R Z3206 u128 128),Z7349,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R Z887 u2 2),(R Z4858 u78 78),(R Z887 u2 2),(R Z887 u2 2)⟩,⟨(R u32 Z1614 32),Z5570,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u64 Z2462 64),(R Z6702 u111 111),(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3488,Z7474,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3794,Z7754,(R u4 Z155 4)⟩,⟨Z1120,(R (R (R Z4962 u15 15) u79 79) u120 120),Z1120,Z1120⟩,⟨Z1924,(R Z5813 u120 120),Z1924,Z1924⟩,⟨(R u117 Z2740 117),Z6869,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4174 u120 120),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1329,(R (R Z5045 u15 15) u79 79),Z1329,Z1329⟩,⟨(R Z2081 u120 120),Z6178,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z2943 121),Z7228,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z599,(R (R (R Z4733 u15 15) u78 78) u79 79),Z599,Z599⟩,⟨Z1507,Z5360,Z1507,Z1507⟩,⟨Z2349,Z6458,Z2349,Z2349⟩,⟨(R u64 Z3272 64),Z7383,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨Z935,(R Z4880 u78 78),Z935,Z935⟩,⟨(R u65 Z1692 65),Z5685,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2501 u111 111) u128 128),Z6754,(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,⟨Z3563,Z7515,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3861,Z7803,(R u68 Z173 68)⟩,⟨Z1158,(R (R (R Z4992 u15 15) u79 79) u106 106),Z1158,Z1158⟩,⟨Z1966,Z5854,Z1966,Z1966⟩,⟨(R u53 Z2758 53),Z6924,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4354 u120 120),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1375,Z5071,Z1375,Z1375⟩,⟨Z2157,Z6254,Z2157,Z2157⟩,⟨(R u57 Z3003 57),(R Z7269 u111 111),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z660,(R (R (R Z4750 u15 15) u78 78) u79 79),Z660,Z660⟩,⟨Z1535,Z5398,Z1535,Z1535⟩,⟨Z2365,Z6526,Z2365,Z2365⟩,⟨Z3335,Z7423,Z3335,Z3335⟩⟩,⟨⟨(R u4 Z978 4),(R (R Z4898 u78 78) u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1762 u106 106),(R Z5711 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2581,(R Z6776 u111 111),Z2581,Z2581⟩,⟨Z3635,Z7634,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3713,(R Z7670 u111 111),(R u65 Z21 65)⟩,⟨(R u53 Z1032 53),(R (R Z4921 u15 15) u79 79),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1831 4),(R (R Z5764 u106 106) u120 120),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2667,Z6819,Z2667,Z2667⟩⟩,⟨⟨Z248,(R Z4038 u78 78),Z7844,Z248⟩,⟨Z1211,(R (R (R Z5014 u15 15) u79 79) u106 106),Z1211,Z1211⟩,⟨Z2013,Z5978,Z2013,Z2013⟩,⟨(R u53 Z2822 53),Z6995,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4586 u106 106),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R Z1441 u96 96),(R Z5189 u120 120),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2254,Z6326,Z2254,Z2254⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7328,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),(R Z4841 u78 78),(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨Z1597,Z5500,Z1597,Z1597⟩,⟨Z2412,Z6638,Z2412,Z2412⟩,⟨Z3424,Z7455,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3757,Z7707,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1093,(R (R Z4945 u15 15) u79 79),Z1093,Z1093⟩,⟨(R u53 Z1874 53),(R (R Z5785 u106 106) u120 120),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R Z2717 u120 120),(R Z6845 u111 111),(R Z2717 u120 120),(R Z2717 u120 120)⟩⟩,⟨⟨Z304,(R (R Z4104 u15 15) u79 79),Z304,Z304⟩,⟨(R u121 Z1277 121),(R (R Z5033 u15 15) u79 79),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2047,Z6046,Z2047,Z2047⟩,⟨(R u57 Z2920 57),(R Z7034 u111 111),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u10 (R u4 Z557 4) 10),Z4690,(R u10 (R u4 Z557 4) 10),(R u10 (R u4 Z557 4) 10)⟩,⟨Z1481,Z5305,Z1481,Z1481⟩,⟨Z2295,Z6394,Z2295,Z2295⟩,⟨Z3211,Z7357,Z3211,Z3211⟩⟩,⟨⟨Z899,(R (R Z4862 u78 78) u106 106),Z899,Z899⟩,⟨(R u32 Z1618 32),(R Z5659 u120 120),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u64 Z2468 64),Z6718,(R u64 Z2468 64),(R u64 Z2468 64)⟩,⟨Z3498,Z7479,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3809,Z7761,(R u68 Z161 68)⟩,⟨Z1125,(R (R Z4967 u15 15) u79 79),Z1125,Z1125⟩,⟨Z1937,(R Z5824 u120 120),Z1937,Z1937⟩,⟨(R u117 Z2744 117),Z6874,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z346 4),Z4190,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1338 u74 74),(R (R Z5049 u15 15) u79 79),(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨(R u57 Z2095 57),Z6190,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2951 57),Z7233,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R (R Z4737 u15 15) u78 78) u79 79),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u32 Z1511 32),(R Z5376 u106 106),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2353,Z6472,Z2353,Z2353⟩,⟨(R u64 (R u32 Z3277 32) 64),Z7388,(R u64 (R u32 Z3277 32) 64),(R u64 (R u32 Z3277 32) 64)⟩⟩,⟨⟨Z942,(R Z4884 u78 78),Z942,Z942⟩,⟨Z1706,Z5692,Z1706,Z1706⟩,⟨(R (R Z2505 u111 111) u128 128),Z6764,(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,⟨Z3581,(R Z7528 u111 111),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3874,(R Z7812 u111 111),(R u1 Z180 1)⟩,⟨Z1164,(R (R (R Z4998 u15 15) u79 79) u120 120),Z1164,Z1164⟩,⟨Z1971,(R Z5859 u120 120),Z1971,Z1971⟩,⟨(R u53 Z2762 53),Z6933,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z387,(R Z4474 u106 106),Z387,Z387⟩,⟨(R Z1389 u123 123),Z5087,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2196,Z6270,Z2196,Z2196⟩,⟨(R u57 Z3015 57),Z7281,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u10 Z665 10),(R Z4777 u78 78),(R u10 Z665 10),(R u10 Z665 10)⟩,⟨(R (R Z1550 u78 78) u96 96),Z5407,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2376,Z6550,Z2376,Z2376⟩,⟨Z3353,Z7427,Z3353,Z3353⟩⟩,⟨⟨(R u4 Z986 4),(R Z4902 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1782,(R Z5721 u120 120),Z1782,Z1782⟩,⟨Z2601,Z6781,Z2601,Z2601⟩,⟨Z3642,Z7641,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3727,Z7676,(R u65 Z25 65)⟩,⟨(R u117 Z1058 117),(R (R Z4929 u15 15) u79 79),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1837 4),(R (R Z5770 u106 106) u120 120),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2677,Z6823,Z2677,Z2677⟩⟩,⟨⟨(R Z254 u2 2),(R (R Z4054 u15 15) u79 79),(R Z254 u2 2),(R Z254 u2 2)⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R (R Z5019 u15 15) u79 79) u106 106),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R Z2025 u111 111),Z5994,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u117 Z2846 117),Z6999,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z523,Z4652,Z523,Z523⟩,⟨(R Z1445 u96 96),Z5251,(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨Z2273,Z6342,Z2273,Z2273⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7335,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4848 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1603 u79 79) u96 96),Z5508,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R Z2424 u15 15),Z6658,(R Z2424 u15 15),(R Z2424 u15 15)⟩,⟨Z3430,Z7459,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3776,(R Z7738 u111 111),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1104,(R (R Z4949 u15 15) u79 79),Z1104,Z1104⟩,⟨(R u117 Z1903 117),Z5794,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2729 53),Z6851,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z317,(R (R Z4112 u15 15) u79 79),Z317,Z317⟩,⟨(R u10 Z1300 10),(R (R Z5037 u15 15) u79 79),(R u10 Z1300 10),(R u10 Z1300 10)⟩,⟨Z2058,Z6070,Z2058,Z2058⟩,⟨(R u57 Z2928 57),(R Z7185 u111 111),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4714 u120 120),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1496,Z5312,Z1496,Z1496⟩,⟨Z2320,Z6418,Z2320,Z2320⟩,⟨(R (R Z3259 u123 123) u128 128),Z7366,(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩,⟨⟨Z908,(R (R Z4866 u78 78) u106 106),Z908,Z908⟩,⟨(R u64 (R u32 Z1622 32) 64),(R Z5665 u106 106),(R u64 (R u32 Z1622 32) 64),(R u64 (R u32 Z1622 32) 64)⟩,⟨Z2472,Z6724,Z2472,Z2472⟩,⟨Z3505,(R Z7486 u111 111),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3829,(R Z7779 u111 111),(R u68 Z165 68)⟩,⟨Z1129,(R (R Z4972 u15 15) u79 79),Z1129,Z1129⟩,⟨Z1948,(R Z5843 u120 120),Z1948,Z1948⟩,⟨(R u117 Z2749 117),Z6905,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4238 u120 120),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1347,(R (R (R Z5053 u15 15) u79 79) u120 120),Z1347,Z1347⟩,⟨(R u121 Z2126 121),Z6214,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2955 57),Z7238,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z650 u78 78),(R (R (R Z4742 u15 15) u78 78) u79 79),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u32 Z1515 32),(R Z5381 u106 106),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2357,Z6486,Z2357,Z2357⟩,⟨(R u64 (R u32 Z3282 32) 64),(R Z7395 u111 111),(R u64 (R u32 Z3282 32) 64),(R u64 (R u32 Z3282 32) 64)⟩⟩,⟨⟨Z964,(R Z4888 u78 78),Z964,Z964⟩,⟨Z1729,Z5701,Z1729,Z1729⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6768,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3593,Z7572,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3881,Z7819,(R u65 Z202 65)⟩,⟨Z1176,(R (R (R Z5002 u15 15) u79 79) u106 106),Z1176,Z1176⟩,⟨Z1975,(R Z5865 u120 120),Z1975,Z1975⟩,⟨(R u117 Z2786 117),Z6942,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z424 65),Z4506,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1393 u123 123),Z5137,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2217,(R Z6282 u111 111),Z2217,Z2217⟩,⟨(R u64 Z3071 64),Z7296,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u10 Z669 10),(R Z4793 u78 78),(R u10 Z669 10),(R u10 Z669 10)⟩,⟨(R u32 Z1554 32),Z5415,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R Z2395 u106 106),Z6578,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3373,Z7432,Z3373,Z3373⟩⟩,⟨⟨(R u68 Z999 68),(R (R Z4906 u15 15) u79 79),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1802,Z5737,Z1802,Z1802⟩,⟨Z2609,Z6785,Z2609,Z2609⟩,⟨Z3649,Z7648,Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3677,Z7658,(R u1 Z12 1)⟩,⟨(R u68 Z1010 68),(R (R Z4913 u15 15) u79 79),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1816,(R Z5755 u106 106),Z1816,Z1816⟩,⟨Z2635,Z6791,Z2635,Z2635⟩⟩,⟨⟨(R u65 Z213 65),(R (R (R Z3976 u15 15) u78 78) u79 79),(R Z7830 u111 111),(R u65 Z213 65)⟩,⟨Z1181,(R (R Z5007 u15 15) u79 79),Z1181,Z1181⟩,⟨Z1986,(R Z5871 u120 120),Z1986,Z1986⟩,⟨(R u53 Z2807 53),Z6964,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z436 u74 74),(R Z4540 u120 120),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R u32 Z1407 32),(R Z5156 u106 106),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R (R Z2238 u111 111) u123 123),Z6302,(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,⟨Z3098,Z7301,Z3098,Z3098⟩⟩,⟨⟨(R u32 Z770 32),(R Z4806 u78 78),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u32 Z1562 32),(R Z5468 u106 106),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R (R Z2400 u78 78) u106 106),Z6606,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3386,(R Z7441 u111 111),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3737,Z7691,(R u65 Z31 65)⟩,⟨(R u117 Z1067 117),(R (R Z4936 u15 15) u79 79),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1854 68),(R Z5777 u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2701,Z6830,Z2701,Z2701⟩⟩,⟨⟨(R Z276 u78 78),(R (R Z4068 u15 15) u79 79),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u57 Z1248 57),(R (R (R Z5025 u15 15) u79 79) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2030,Z6014,Z2030,Z2030⟩,⟨Z2869,(R Z7013 u111 111),Z2869,Z2869⟩⟩,⟨⟨(R Z544 u79 79),Z4671,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1470,(R (R Z5273 u106 106) u120 120),Z1470,Z1470⟩,⟨Z2287,Z6366,Z2287,Z2287⟩,⟨Z3203,(R Z7340 u111 111),Z3203,Z3203⟩⟩,⟨⟨Z877,(R Z4853 u78 78),Z877,Z877⟩,⟨(R u32 Z1611 32),Z5557,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2459,Z6682,Z2459,Z2459⟩,⟨Z3470,Z7468,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3786,Z7750,(R u4 Z152 4)⟩,⟨Z1116,(R (R Z4957 u15 15) u79 79),Z1116,Z1116⟩,⟨(R u117 Z1913 117),Z5808,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2737 117),(R Z6860 u111 111),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z333 u79 79),Z4122,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1316,(R (R Z5042 u15 15) u79 79),Z1316,Z1316⟩,⟨Z2078,(R Z6090 u111 111),Z2078,Z2078⟩,⟨(R u121 Z2939 121),(R Z7199 u111 111),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4730,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 Z1502 32),Z5333,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2346,Z6442,Z2346,Z2346⟩,⟨(R u64 Z3269 64),Z7379,(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩,⟨⟨Z916,(R Z4874 u78 78),Z916,Z916⟩,⟨(R u32 Z1627 32),Z5675,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2493,Z6748,Z2493,Z2493⟩,⟨Z3533,Z7508,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3839,Z7797,(R u68 Z170 68)⟩,⟨Z1151,(R (R Z4977 u15 15) u79 79),Z1151,Z1151⟩,⟨Z1963,Z5851,Z1963,Z1963⟩,⟨(R u53 Z2755 53),Z6919,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z371 68),Z4302,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1370,(R Z5063 u106 106),Z1370,Z1370⟩,⟨(R u10 Z2149 10),Z6238,(R u10 Z2149 10),(R u10 Z2149 10)⟩,⟨(R u121 Z2977 121),(R Z7254 u111 111),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u10 Z657 10),(R (R (R (R Z4747 u15 15) u78 78) u79 79) u120 120),(R u10 Z657 10),(R u10 Z657 10)⟩,⟨Z1520,(R Z5393 u120 120),Z1520,Z1520⟩,⟨Z2362,Z6510,Z2362,Z2362⟩,⟨Z3327,Z7411,Z3327,Z3327⟩⟩,⟨⟨Z970,(R Z4895 u78 78),Z970,Z970⟩,⟨Z1744,Z5707,Z1744,Z1744⟩,⟨Z2560,Z6773,Z2560,Z2560⟩,⟨Z3614,(R Z7594 u111 111),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3691,Z7663,(R u1 Z17 1)⟩,⟨(R u68 Z1016 68),(R (R (R Z4917 u15 15) u79 79) u120 120),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1825 4),(R Z5759 u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2661 u123 123),Z6806,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨Z225,(R Z4024 u78 78),Z7838,Z225⟩,⟨(R u32 Z1191 32),(R (R Z5011 u15 15) u79 79),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2007,Z5966,Z2007,Z2007⟩,⟨(R u53 Z2818 53),Z6976,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u10 (R Z462 u2 2) 10),(R Z4570 u106 106),(R u10 (R Z462 u2 2) 10),(R u10 (R Z462 u2 2) 10)⟩,⟨Z1430,Z5182,Z1430,Z1430⟩,⟨Z2242,Z6314,Z2242,Z2242⟩,⟨(R Z3102 u123 123),Z7305,(R Z3102 u123 123),(R Z3102 u123 123)⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R Z4824 u78 78),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1590,Z5493,Z1590,Z1590⟩,⟨Z2406,Z6622,Z2406,Z2406⟩,⟨Z3417,Z7449,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3753,Z7695,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1087,(R (R Z4941 u15 15) u79 79),Z1087,Z1087⟩,⟨(R u68 Z1862 68),(R Z5782 u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2714 u120 120),Z6842,(R Z2714 u120 120),(R Z2714 u120 120)⟩⟩,⟨⟨Z291,(R (R Z4092 u15 15) u79 79),Z291,Z291⟩,⟨(R u121 Z1271 121),(R (R Z5029 u15 15) u79 79),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2038,Z6034,Z2038,Z2038⟩,⟨(R u64 Z2879 64),Z7025,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4678 u120 120),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1474,(R Z5288 u120 120),Z1474,Z1474⟩,⟨(R Z2292 u106 106),Z6382,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R Z3207 u128 128),Z7351,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R Z888 u2 2),(R (R Z4859 u78 78) u106 106),(R Z888 u2 2),(R Z888 u2 2)⟩,⟨(R u64 (R u32 Z1615 32) 64),Z5571,(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,⟨(R u64 Z2464 64),Z6714,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3489,Z7475,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3799,(R Z7756 u111 111),(R u4 Z157 4)⟩,⟨Z1122,(R (R Z4963 u15 15) u79 79),Z1122,Z1122⟩,⟨Z1925,(R Z5819 u120 120),Z1925,Z1925⟩,⟨(R u117 Z2741 117),Z6870,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4178,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1335 u74 74),(R (R Z5046 u15 15) u79 79),(R Z1335 u74 74),(R Z1335 u74 74)⟩,⟨(R Z2082 u120 120),Z6182,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z2944 121),Z7230,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z609,(R (R (R Z4734 u15 15) u78 78) u79 79),Z609,Z609⟩,⟨Z1508,Z5362,Z1508,Z1508⟩,⟨Z2350,Z6462,Z2350,Z2350⟩,⟨(R u64 (R u32 Z3273 32) 64),Z7384,(R u64 (R u32 Z3273 32) 64),(R u64 (R u32 Z3273 32) 64)⟩⟩,⟨⟨Z938,(R Z4881 u78 78),Z938,Z938⟩,⟨(R u65 Z1694 65),Z5686,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2502 u111 111),Z6760,(R Z2502 u111 111),(R Z2502 u111 111)⟩,⟨Z3568,Z7516,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3866,(R Z7805 u111 111),(R u68 Z174 68)⟩,⟨Z1160,(R (R Z4993 u15 15) u79 79),Z1160,Z1160⟩,⟨Z1967,Z5856,Z1967,Z1967⟩,⟨(R u53 Z2759 53),Z6928,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z378 68),Z4366,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1378,Z5072,Z1378,Z1378⟩,⟨Z2189,Z6258,Z2189,Z2189⟩,⟨(R u57 Z3011 57),(R Z7275 u111 111),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z661,(R Z4752 u78 78),Z661,Z661⟩,⟨Z1544,Z5401,Z1544,Z1544⟩,⟨Z2366,Z6538,Z2366,Z2366⟩,⟨Z3341,Z7424,Z3341,Z3341⟩⟩,⟨⟨(R u4 Z980 4),(R (R Z4899 u78 78) u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1763 u106 106),(R (R Z5713 u106 106) u120 120),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2582,Z6777,Z2582,Z2582⟩,⟨Z3637,Z7635,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3719,Z7671,(R u65 Z22 65)⟩,⟨(R u53 Z1038 53),(R (R Z4923 u15 15) u79 79),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1833 4),(R Z5765 u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2668,Z6820,Z2668,Z2668⟩⟩,⟨⟨(R Z249 u2 2),(R Z4046 u78 78),(R Z249 u2 2),(R Z249 u2 2)⟩,⟨(R Z1229 u96 96),(R (R (R Z5015 u15 15) u79 79) u106 106),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2016,Z5982,Z2016,Z2016⟩,⟨(R u117 Z2843 117),Z6996,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z515 u15 15),Z4596,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R Z1442 u96 96),Z5191,(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨Z2264,Z6330,Z2264,Z2264⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7332,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z4842 u78 78),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R (R Z1600 u79 79) u96 96),Z5502,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2413,(R Z6642 u111 111),Z2413,Z2413⟩,⟨Z3425,Z7456,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3761,Z7708,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1098,(R (R Z4946 u15 15) u79 79),Z1098,Z1098⟩,⟨(R u53 Z1879 53),(R Z5787 u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R Z2718 u120 120),Z6846,(R Z2718 u120 120),(R Z2718 u120 120)⟩⟩,⟨⟨(R Z306 u15 15),(R (R (R Z4106 u15 15) u79 79) u120 120),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R u121 Z1279 121),(R (R Z5034 u15 15) u79 79),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2052,Z6050,Z2052,Z2052⟩,⟨(R u57 Z2922 57),Z7173,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u10 (R u4 Z560 4) 10),Z4692,(R u10 (R u4 Z560 4) 10),(R u10 (R u4 Z560 4) 10)⟩,⟨Z1485,(R Z5308 u120 120),Z1485,Z1485⟩,⟨Z2299,Z6402,Z2299,Z2299⟩,⟨(R u64 Z3221 64),Z7358,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z901,(R (R Z4863 u78 78) u106 106),Z901,Z901⟩,⟨(R u64 (R u32 Z1619 32) 64),Z5662,(R u64 (R u32 Z1619 32) 64),(R u64 (R u32 Z1619 32) 64)⟩,⟨Z2469,Z6719,Z2469,Z2469⟩,⟨Z3500,(R Z7480 u111 111),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3823,Z7764,(R u68 Z162 68)⟩,⟨Z1126,(R (R Z4968 u15 15) u79 79),Z1126,Z1126⟩,⟨Z1939,Z5838,Z1939,Z1939⟩,⟨(R u117 Z2745 117),(R Z6875 u111 111),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z347 4),Z4206,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1339 u74 74),(R (R Z5050 u15 15) u79 79),(R Z1339 u74 74),(R Z1339 u74 74)⟩,⟨(R u121 Z2121 121),Z6202,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2952 57),Z7234,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R (R (R Z4739 u15 15) u78 78) u79 79),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R u32 Z1512 32),(R (R Z5378 u106 106) u120 120),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨Z2354,Z6474,Z2354,Z2354⟩,⟨(R u64 Z3278 64),(R Z7389 u111 111),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨Z954,(R (R Z4885 u78 78) u120 120),Z954,Z954⟩,⟨Z1712,Z5697,Z1712,Z1712⟩,⟨(R Z2506 u128 128),Z6765,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3585,(R Z7536 u111 111),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z181 1),Z3875,Z7813,(R u1 Z181 1)⟩,⟨Z1165,(R (R Z4999 u15 15) u79 79),Z1165,Z1165⟩,⟨Z1972,Z5860,Z1972,Z1972⟩,⟨(R u53 Z2763 53),Z6934,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u10 (R u1 Z389 1) 10),Z4488,(R u10 (R u1 Z389 1) 10),(R u10 (R u1 Z389 1) 10)⟩,⟨(R Z1390 u123 123),Z5101,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2198,Z6274,Z2198,Z2198⟩,⟨Z3052,Z7293,Z3052,Z3052⟩⟩,⟨⟨Z666,(R Z4785 u78 78),Z666,Z666⟩,⟨(R Z1551 u78 78),Z5410,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2377,Z6554,Z2377,Z2377⟩,⟨Z3355,Z7428,Z3355,Z3355⟩⟩,⟨⟨(R u4 Z987 4),(R Z4903 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1787,Z5723,Z1787,Z1787⟩,⟨Z2602,Z6782,Z2602,Z2602⟩,⟨Z3644,Z7645,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3729,Z7678,(R u65 Z27 65)⟩,⟨(R u117 Z1059 117),(R (R Z4930 u15 15) u79 79),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1838 4),(R Z5772 u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2679,Z6825,Z2679,Z2679⟩⟩,⟨⟨Z258,(R (R Z4056 u15 15) u79 79),Z258,Z258⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R (R Z5020 u15 15) u79 79) u106 106),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2026,Z5998,Z2026,Z2026⟩,⟨(R u117 Z2847 117),(R Z7006 u111 111),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z535,Z4656,Z535,Z535⟩,⟨(R Z1446 u96 96),(R Z5254 u120 120),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2274,Z6350,Z2274,Z2274⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7336,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4849 u78 78) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1604 u79 79) u96 96),Z5531,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R Z2426 u15 15),(R Z6662 u111 111),(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨Z3451,Z7461,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3778,Z7742,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1107,(R (R Z4950 u15 15) u79 79),Z1107,Z1107⟩,⟨(R u117 Z1905 117),Z5796,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2731 53),Z6852,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z328 u79 79),(R (R Z4114 u15 15) u79 79),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u10 Z1302 10),(R (R (R Z5038 u15 15) u79 79) u120 120),(R u10 Z1302 10),(R u10 Z1302 10)⟩,⟨Z2060,Z6074,Z2060,Z2060⟩,⟨(R u57 Z2929 57),Z7190,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4718 u120 120),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1498,Z5313,Z1498,Z1498⟩,⟨Z2328,Z6422,Z2328,Z2328⟩,⟨(R (R (R Z3260 u111 111) u123 123) u128 128),(R Z7367 u111 111),(R (R (R Z3260 u111 111) u123 123) u128 128),(R (R (R Z3260 u111 111) u123 123) u128 128)⟩⟩,⟨⟨Z911,(R Z4868 u78 78),Z911,Z911⟩,⟨(R u32 Z1623 32),(R (R Z5668 u106 106) u120 120),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u64 Z2473 64),Z6725,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3527,Z7490,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3830,Z7782,(R u68 Z166 68)⟩,⟨Z1134,(R (R Z4973 u15 15) u79 79),Z1134,Z1134⟩,⟨Z1949,Z5846,Z1949,Z1949⟩,⟨(R u117 Z2751 117),Z6907,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z361 68),Z4242,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1349,(R (R Z5054 u15 15) u79 79),Z1349,Z1349⟩,⟨(R u121 Z2128 121),Z6218,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2956 57),Z7249,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z651 u79 79),(R (R (R Z4743 u15 15) u78 78) u79 79),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u32 Z1516 32),(R Z5386 u120 120),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2358,Z6488,Z2358,Z2358⟩,⟨(R u64 (R u32 Z3283 32) 64),Z7399,(R u64 (R u32 Z3283 32) 64),(R u64 (R u32 Z3283 32) 64)⟩⟩,⟨⟨Z966,(R (R Z4890 u78 78) u120 120),Z966,Z966⟩,⟨(R Z1734 u2 2),(R Z5702 u120 120),(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6769,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3594,Z7576,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3884,(R Z7820 u111 111),(R u65 Z206 65)⟩,⟨Z1177,(R (R Z5003 u15 15) u79 79),Z1177,Z1177⟩,⟨Z1976,Z5866,Z1976,Z1976⟩,⟨(R u117 Z2787 117),(R Z6943 u111 111),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z427 65),Z4510,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1394,(R Z5149 u106 106),Z1394,Z1394⟩,⟨Z2219,(R Z6284 u111 111),Z2219,Z2219⟩,⟨Z3072,Z7297,Z3072,Z3072⟩⟩,⟨⟨(R u10 Z670 10),(R Z4794 u78 78),(R u10 Z670 10),(R u10 Z670 10)⟩,⟨(R u32 Z1555 32),Z5416,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R (R Z2396 u78 78) u106 106),(R Z6590 u111 111),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3375,Z7434,Z3375,Z3375⟩⟩,⟨⟨(R u68 Z1002 68),(R (R Z4907 u15 15) u79 79),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1808,(R Z5739 u120 120),Z1808,Z1808⟩,⟨Z2611,Z6787,Z2611,Z2611⟩,⟨Z3651,(R Z7649 u111 111),Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3683,Z7660,(R u1 Z13 1)⟩,⟨(R u68 Z1012 68),(R (R Z4914 u15 15) u79 79),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1817,(R Z5756 u106 106),Z1817,Z1817⟩,⟨Z2639,Z6794,Z2639,Z2639⟩⟩,⟨⟨(R u65 Z214 65),(R Z3982 u78 78),Z7833,(R u65 Z214 65)⟩,⟨Z1182,(R (R (R Z5008 u15 15) u79 79) u120 120),Z1182,Z1182⟩,⟨Z1990,Z5872,Z1990,Z1990⟩,⟨(R u53 Z2809 53),Z6972,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u10 Z453 10),Z4546,(R u10 Z453 10),(R u10 Z453 10)⟩,⟨Z1418,(R Z5161 u120 120),Z1418,Z1418⟩,⟨(R Z2239 u123 123),Z6304,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R (R Z3099 u123 123) u128 128),Z7302,(R (R Z3099 u123 123) u128 128),(R (R Z3099 u123 123) u128 128)⟩⟩,⟨⟨(R u32 Z774 32),(R Z4812 u78 78),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1564,(R Z5470 u106 106),Z1564,Z1564⟩,⟨Z2402,Z6610,Z2402,Z2402⟩,⟨Z3412,Z7442,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3738,Z7692,(R u65 Z32 65)⟩,⟨(R u117 Z1069 117),(R (R Z4937 u15 15) u79 79),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1857 68),(R Z5778 u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2706,Z6835,Z2706,Z2706⟩⟩,⟨⟨Z277,(R (R Z4080 u15 15) u79 79),Z277,Z277⟩,⟨(R u121 Z1265 121),(R (R Z5026 u15 15) u79 79),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2032,Z6016,Z2032,Z2032⟩,⟨(R u64 Z2876 64),Z7018,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R Z545 u79 79),Z4672,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1471,(R Z5274 u106 106),Z1471,Z1471⟩,⟨(R Z2289 u106 106),Z6370,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3204,Z7341,Z3204,Z3204⟩⟩,⟨⟨Z882,(R (R Z4855 u78 78) u120 120),Z882,Z882⟩,⟨(R u32 Z1612 32),Z5564,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u64 Z2460 64),(R Z6690 u111 111),(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3471,(R Z7471 u111 111),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3787,(R Z7751 u111 111),(R u4 Z153 4)⟩,⟨Z1117,(R (R Z4959 u15 15) u79 79),Z1117,Z1117⟩,⟨(R u117 Z1914 117),Z5809,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2738 117),Z6861,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z334,Z4130,Z334,Z334⟩,⟨Z1319,(R (R (R Z5043 u15 15) u79 79) u120 120),Z1319,Z1319⟩,⟨(R Z2079 u120 120),Z6094,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z2940 121),Z7200,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4731,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 Z1503 32),Z5338,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R Z2347 u111 111),Z6450,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u64 Z3270 64),(R Z7380 u111 111),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨Z917,(R Z4875 u78 78),Z917,Z917⟩,⟨(R u1 Z1663 1),Z5679,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2495,Z6749,Z2495,Z2495⟩,⟨Z3538,(R Z7509 u111 111),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3840,(R Z7800 u111 111),(R u68 Z171 68)⟩,⟨Z1155,(R (R Z4978 u15 15) u79 79),Z1155,Z1155⟩,⟨Z1964,Z5852,Z1964,Z1964⟩,⟨(R u53 Z2756 53),Z6920,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z372 68),Z4306,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1372,Z5064,Z1372,Z1372⟩,⟨(R u10 Z2151 10),Z6242,(R u10 Z2151 10),(R u10 Z2151 10)⟩,⟨(R u121 Z2979 121),(R Z7262 u111 111),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u10 Z658 10),(R (R (R Z4748 u15 15) u78 78) u79 79),(R u10 Z658 10),(R u10 Z658 10)⟩,⟨Z1531,Z5395,Z1531,Z1531⟩,⟨Z2363,Z6514,Z2363,Z2363⟩,⟨Z3331,Z7412,Z3331,Z3331⟩⟩,⟨⟨(R u4 Z973 4),(R Z4896 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1760 u106 106),(R Z5708 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2576,Z6774,Z2576,Z2576⟩,⟨Z3620,Z7612,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3696,Z7665,(R (R u1 Z18 1) u2 2)⟩,⟨Z1018,(R (R Z4918 u15 15) u79 79),Z1018,Z1018⟩,⟨(R u4 Z1827 4),(R Z5761 u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2665 u123 123),Z6809,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨Z228,(R Z4026 u78 78),(R Z7840 u111 111),Z228⟩,⟨(R u32 Z1197 32),(R (R (R Z5012 u15 15) u79 79) u106 106),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2009,Z5970,Z2009,Z2009⟩,⟨(R u53 Z2819 53),(R Z6979 u111 111),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u10 (R Z464 u2 2) 10),(R (R Z4574 u106 106) u120 120),(R u10 (R Z464 u2 2) 10),(R u10 (R Z464 u2 2) 10)⟩,⟨Z1435,Z5186,Z1435,Z1435⟩,⟨Z2243,Z6318,Z2243,Z2243⟩,⟨(R (R Z3103 u123 123) u128 128),Z7316,(R (R Z3103 u123 123) u128 128),(R (R Z3103 u123 123) u128 128)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z4838 u78 78),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1592,Z5494,Z1592,Z1592⟩,⟨Z2407,Z6630,Z2407,Z2407⟩,⟨Z3420,(R Z7450 u111 111),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3754,Z7699,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1088,(R (R (R Z4942 u15 15) u79 79) u106 106),Z1088,Z1088⟩,⟨(R u68 Z1863 68),(R (R Z5783 u106 106) u120 120),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2715 u120 120),Z6843,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R Z302 u15 15),(R (R Z4094 u15 15) u79 79),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u121 Z1274 121),(R (R Z5030 u15 15) u79 79),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2044,Z6038,Z2044,Z2044⟩,⟨Z2882,(R Z7028 u111 111),Z2882,Z2882⟩⟩,⟨⟨(R u4 Z554 4),Z4682,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1476,Z5290,Z1476,Z1476⟩,⟨Z2293,Z6386,Z2293,Z2293⟩,⟨(R Z3208 u128 128),Z7353,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R Z890 u2 2),(R (R Z4860 u78 78) u106 106),(R Z890 u2 2),(R Z890 u2 2)⟩,⟨(R u64 (R u32 Z1616 32) 64),(R Z5583 u120 120),(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,⟨(R u64 Z2466 64),Z6715,(R u64 Z2466 64),(R u64 Z2466 64)⟩,⟨Z3493,(R Z7476 u111 111),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 (R Z158 u2 2) 4),Z3801,Z7757,(R u4 (R Z158 u2 2) 4)⟩,⟨Z1123,(R (R Z4964 u15 15) u79 79),Z1123,Z1123⟩,⟨Z1931,Z5821,Z1931,Z1931⟩,⟨(R u117 Z2742 117),(R Z6871 u111 111),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z341 4),Z4182,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1336,(R (R (R Z5047 u15 15) u79 79) u120 120),Z1336,Z1336⟩,⟨(R u57 Z2086 57),Z6186,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R u121 Z2945 121) u123 123),Z7231,(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨Z644,(R (R (R Z4735 u15 15) u78 78) u79 79),Z644,Z644⟩,⟨Z1509,Z5367,Z1509,Z1509⟩,⟨Z2351,Z6466,Z2351,Z2351⟩,⟨(R u64 (R u32 Z3274 32) 64),(R Z7385 u111 111),(R u64 (R u32 Z3274 32) 64),(R u64 (R u32 Z3274 32) 64)⟩⟩,⟨⟨Z940,(R Z4882 u78 78),Z940,Z940⟩,⟨(R u65 Z1700 65),(R Z5689 u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2503 u111 111) u128 128),(R Z6761 u111 111),(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,⟨Z3574,Z7525,Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z175,Z3868,Z7806,Z175⟩,⟨Z1161,(R (R Z4994 u15 15) u79 79),Z1161,Z1161⟩,⟨Z1968,(R Z5857 u120 120),Z1968,Z1968⟩,⟨(R u53 Z2760 53),(R Z6929 u111 111),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z379 68),Z4368,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1379,(R Z5084 u120 120),Z1379,Z1379⟩,⟨Z2191,Z6262,Z2191,Z2191⟩,⟨(R u57 Z3013 57),Z7278,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u10 Z663 10),(R Z4754 u78 78),(R u10 Z663 10),(R u10 Z663 10)⟩,⟨(R (R Z1547 u78 78) u96 96),Z5402,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2367,Z6542,Z2367,Z2367⟩,⟨Z3351,Z7425,Z3351,Z3351⟩⟩,⟨⟨(R u4 Z982 4),(R (R Z4900 u78 78) u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1764 u106 106),(R Z5715 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2585,Z6779,Z2585,Z2585⟩,⟨Z3639,Z7637,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3725,Z7674,(R u65 Z23 65)⟩,⟨(R u117 Z1053 117),(R (R Z4926 u15 15) u79 79),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1834 4),(R Z5766 u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2670,Z6821,Z2670,Z2670⟩⟩,⟨⟨(R Z250 u2 2),(R Z4048 u78 78),(R Z250 u2 2),(R Z250 u2 2)⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R (R (R Z5017 u15 15) u79 79) u106 106) u120 120),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2022,Z5986,Z2022,Z2022⟩,⟨(R u117 Z2844 117),Z6997,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z517,(R Z4634 u120 120),Z517,Z517⟩,⟨(R Z1443 u96 96),Z5192,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2267,Z6334,Z2267,Z2267⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7333,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R Z4845 u78 78) u120 120),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R Z1601 u96 96),(R Z5505 u120 120),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2415,Z6646,Z2415,Z2415⟩,⟨Z3427,Z7457,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3763,Z7721,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1100,(R (R Z4947 u15 15) u79 79),Z1100,Z1100⟩,⟨(R u53 Z1885 53),(R Z5788 u106 106),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2722 53),Z6848,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z310,(R (R (R Z4108 u15 15) u79 79) u120 120),Z310,Z310⟩,⟨(R u121 Z1280 121),(R (R Z5035 u15 15) u79 79),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2055,Z6054,Z2055,Z2055⟩,⟨(R u57 Z2926 57),Z7181,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u10 (R u4 Z561 4) 10),(R Z4694 u120 120),(R u10 (R u4 Z561 4) 10),(R u10 (R u4 Z561 4) 10)⟩,⟨Z1487,(R Z5309 u120 120),Z1487,Z1487⟩,⟨Z2316,Z6410,Z2316,Z2316⟩,⟨Z3237,(R Z7359 u111 111),Z3237,Z3237⟩⟩,⟨⟨Z903,(R (R (R Z4864 u78 78) u106 106) u120 120),Z903,Z903⟩,⟨(R u32 Z1620 32),(R Z5663 u106 106),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u64 Z2470 64),Z6722,(R u64 Z2470 64),(R u64 Z2470 64)⟩,⟨Z3501,(R Z7483 u111 111),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3826,Z7772,(R u68 Z163 68)⟩,⟨Z1127,(R (R (R Z4969 u15 15) u79 79) u106 106),Z1127,Z1127⟩,⟨Z1942,(R Z5839 u120 120),Z1942,Z1942⟩,⟨(R u117 Z2747 117),(R Z6878 u111 111),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4214 u106 106),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1340 u74 74),(R (R (R Z5051 u15 15) u79 79) u120 120),(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨(R u121 Z2123 121),Z6206,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2953 57),(R Z7235 u111 111),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R (R (R Z4740 u15 15) u78 78) u79 79),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨(R u32 Z1513 32),(R Z5379 u106 106),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2355,Z6478,Z2355,Z2355⟩,⟨(R u64 (R u32 Z3279 32) 64),(R Z7392 u111 111),(R u64 (R u32 Z3279 32) 64),(R u64 (R u32 Z3279 32) 64)⟩⟩,⟨⟨Z958,(R Z4886 u78 78),Z958,Z958⟩,⟨Z1720,(R Z5698 u120 120),Z1720,Z1720⟩,⟨Z2507,Z6766,Z2507,Z2507⟩,⟨Z3589,Z7567,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z182 1),Z3876,(R Z7815 u111 111),(R u1 Z182 1)⟩,⟨Z1169,(R (R Z5000 u15 15) u79 79),Z1169,Z1169⟩,⟨Z1973,Z5861,Z1973,Z1973⟩,⟨(R u117 Z2784 117),Z6939,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u10 (R u1 Z392 1) 10),(R Z4498 u120 120),(R u10 (R u1 Z392 1) 10),(R u10 (R u1 Z392 1) 10)⟩,⟨(R Z1391 u123 123),(R Z5111 u120 120),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2207,Z6278,Z2207,Z2207⟩,⟨(R u64 Z3069 64),Z7294,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨Z667,(R (R Z4789 u78 78) u106 106),Z667,Z667⟩,⟨(R (R Z1552 u78 78) u96 96),Z5411,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2382,Z6562,Z2382,Z2382⟩,⟨Z3357,Z7430,Z3357,Z3357⟩⟩,⟨⟨(R u4 Z989 4),(R (R Z4904 u15 15) u79 79),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1788,(R Z5728 u120 120),Z1788,Z1788⟩,⟨Z2607,Z6783,Z2607,Z2607⟩,⟨Z3645,Z7646,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3732,(R Z7682 u111 111),(R u65 Z28 65)⟩,⟨(R u117 Z1062 117),(R (R (R Z4933 u15 15) u79 79) u120 120),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1848 68),(R Z5774 u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2690,(R Z6826 u111 111),Z2690,Z2690⟩⟩,⟨⟨Z264,(R (R Z4060 u15 15) u79 79),Z264,Z264⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R Z5021 u15 15) u79 79),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R Z2027 u111 111),Z6002,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u117 Z2848 117),Z7009,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R Z540 u79 79),(R Z4658 u120 120),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1447,Z5261,Z1447,Z1447⟩,⟨Z2276,Z6354,Z2276,Z2276⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7337,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4850 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1605 u79 79),Z5540,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨Z2454,Z6666,Z2454,Z2454⟩,⟨Z3456,Z7462,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3780,(R Z7745 u111 111),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1110,(R (R Z4951 u15 15) u79 79),Z1110,Z1110⟩,⟨(R u117 Z1907 117),Z5802,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2732 53),(R Z6853 u111 111),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z329 u79 79),(R (R Z4116 u15 15) u79 79),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u10 Z1305 10),(R (R Z5039 u15 15) u79 79),(R u10 Z1305 10),(R u10 Z1305 10)⟩,⟨Z2067,Z6078,Z2067,Z2067⟩,⟨(R u121 Z2932 121),Z7191,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4720 u120 120),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1499,(R Z5317 u106 106),Z1499,Z1499⟩,⟨(R Z2342 u111 111),Z6426,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R (R Z3263 u111 111) u123 123),Z7371,(R (R Z3263 u111 111) u123 123),(R (R Z3263 u111 111) u123 123)⟩⟩,⟨⟨Z913,(R Z4871 u78 78),Z913,Z913⟩,⟨(R u64 (R u32 Z1624 32) 64),(R Z5669 u106 106),(R u64 (R u32 Z1624 32) 64),(R u64 (R u32 Z1624 32) 64)⟩,⟨(R u64 Z2474 64),Z6726,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3528,Z7501,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3833,(R Z7784 u111 111),(R u68 Z167 68)⟩,⟨Z1135,(R (R Z4974 u15 15) u79 79),Z1135,Z1135⟩,⟨Z1952,(R Z5847 u120 120),Z1952,Z1952⟩,⟨(R u117 Z2752 117),Z6910,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z365 68),Z4246,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1358,(R (R Z5055 u15 15) u79 79),Z1358,Z1358⟩,⟨(R Z2131 u106 106),(R Z6222 u111 111),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2973 121),Z7250,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u10 Z653 10),(R (R (R Z4744 u15 15) u78 78) u79 79),(R u10 Z653 10),(R u10 Z653 10)⟩,⟨Z1517,Z5387,Z1517,Z1517⟩,⟨Z2359,Z6494,Z2359,Z2359⟩,⟨(R u64 (R u32 Z3284 32) 64),Z7405,(R u64 (R u32 Z3284 32) 64),(R u64 (R u32 Z3284 32) 64)⟩⟩,⟨⟨Z967,(R Z4891 u78 78),Z967,Z967⟩,⟨(R Z1735 u2 2),(R Z5703 u120 120),(R Z1735 u2 2),(R Z1735 u2 2)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6770,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3595,Z7586,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3885,Z7821,(R u65 Z207 65)⟩,⟨Z1178,(R (R Z5004 u15 15) u79 79),Z1178,Z1178⟩,⟨Z1977,Z5867,Z1977,Z1977⟩,⟨(R u117 Z2788 117),Z6944,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4514 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u32 Z1395 32),(R Z5150 u106 106),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2224,Z6286,Z2224,Z2224⟩,⟨Z3092,Z7298,Z3092,Z3092⟩⟩,⟨⟨(R u10 Z671 10),(R (R Z4795 u78 78) u120 120),(R u10 Z671 10),(R u10 Z671 10)⟩,⟨(R u32 Z1557 32),Z5417,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R (R Z2397 u78 78) u106 106),(R Z6592 u111 111),(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨Z3382,Z7435,Z3382,Z3382⟩⟩,⟨⟨(R u68 Z1004 68),(R (R Z4909 u15 15) u79 79),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1813,Z5751,Z1813,Z1813⟩,⟨Z2613,Z6788,Z2613,Z2613⟩,⟨Z3671,Z7650,Z3671,Z3671⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3689,Z7661,(R u1 Z14 1)⟩,⟨(R u68 Z1013 68),(R (R Z4915 u15 15) u79 79),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1818,(R (R Z5757 u106 106) u120 120),Z1818,Z1818⟩,⟨Z2645,Z6802,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z218 65),(R Z3984 u78 78),(R Z7834 u111 111),(R u65 Z218 65)⟩,⟨(R u32 Z1184 32),(R (R Z5009 u15 15) u79 79),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z1995,Z5954,Z1995,Z1995⟩,⟨(R u53 Z2810 53),Z6974,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u10 Z459 10),(R Z4554 u106 106),(R u10 Z459 10),(R u10 Z459 10)⟩,⟨Z1424,(R Z5168 u120 120),Z1424,Z1424⟩,⟨(R (R Z2240 u111 111) u123 123),Z6306,(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,⟨(R (R Z3100 u123 123) u128 128),Z7303,(R (R Z3100 u123 123) u128 128),(R (R Z3100 u123 123) u128 128)⟩⟩,⟨⟨(R u32 Z778 32),(R (R Z4822 u78 78) u120 120),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1566,(R Z5472 u106 106),Z1566,Z1566⟩,⟨Z2403,Z6614,Z2403,Z2403⟩,⟨Z3413,Z7447,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3739,Z7693,(R u65 Z33 65)⟩,⟨Z1076,(R (R Z4938 u15 15) u79 79),Z1076,Z1076⟩,⟨(R u68 Z1859 68),(R (R Z5779 u106 106) u120 120),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2707,Z6839,Z2707,Z2707⟩⟩,⟨⟨(R Z279 u78 78),(R (R (R Z4084 u15 15) u79 79) u106 106),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u121 Z1268 121),(R (R Z5027 u15 15) u79 79),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2033,(R Z6018 u111 111),Z2033,Z2033⟩,⟨(R u64 Z2877 64),Z7022,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨Z546,Z4674,Z546,Z546⟩,⟨Z1472,(R Z5281 u120 120),Z1472,Z1472⟩,⟨(R Z2290 u106 106),Z6374,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R Z3205 u128 128),Z7348,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R Z885 u2 2),(R Z4857 u78 78),(R Z885 u2 2),(R Z885 u2 2)⟩,⟨(R u64 (R u32 Z1613 32) 64),(R Z5568 u120 120),(R u64 (R u32 Z1613 32) 64),(R u64 (R u32 Z1613 32) 64)⟩,⟨Z2461,Z6694,Z2461,Z2461⟩,⟨Z3472,Z7472,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3789,Z7752,(R u4 Z154 4)⟩,⟨Z1119,(R (R Z4960 u15 15) u79 79),Z1119,Z1119⟩,⟨(R u117 Z1917 117),(R Z5811 u120 120),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2739 117),Z6865,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z335 4),Z4170,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1325,(R (R Z5044 u15 15) u79 79),Z1325,Z1325⟩,⟨(R Z2080 u120 120),Z6174,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 Z2942 121),Z7220,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4732,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1504 32),(R Z5359 u120 120),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2348,Z6454,Z2348,Z2348⟩,⟨(R u64 (R u32 Z3271 32) 64),Z7381,(R u64 (R u32 Z3271 32) 64),(R u64 (R u32 Z3271 32) 64)⟩⟩,⟨⟨Z926,(R Z4876 u78 78),Z926,Z926⟩,⟨(R u65 Z1689 65),Z5680,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2498,Z6752,Z2498,Z2498⟩,⟨Z3540,Z7510,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3854,Z7801,(R u68 Z172 68)⟩,⟨Z1157,(R (R Z4991 u15 15) u79 79),Z1157,Z1157⟩,⟨Z1965,(R Z5853 u120 120),Z1965,Z1965⟩,⟨(R u53 Z2757 53),Z6923,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z373 68),Z4310,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1373,Z5065,Z1373,Z1373⟩,⟨(R u10 Z2154 10),Z6246,(R u10 Z2154 10),(R u10 Z2154 10)⟩,⟨(R u121 Z2981 121),Z7266,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u10 Z659 10),(R (R (R Z4749 u15 15) u78 78) u79 79),(R u10 Z659 10),(R u10 Z659 10)⟩,⟨Z1533,Z5397,Z1533,Z1533⟩,⟨Z2364,Z6518,Z2364,Z2364⟩,⟨Z3333,Z7421,Z3333,Z3333⟩⟩,⟨⟨(R u4 Z976 4),(R Z4897 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1761,(R Z5709 u106 106),Z1761,Z1761⟩,⟨Z2580,Z6775,Z2580,Z2580⟩,⟨Z3633,Z7633,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3710,Z7667,(R u65 Z20 65)⟩,⟨(R u53 Z1027 53),(R (R Z4920 u15 15) u79 79),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1828 4),(R Z5762 u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2666,Z6818,Z2666,Z2666⟩⟩,⟨⟨Z243,(R (R Z4034 u78 78) u120 120),(R Z7843 u111 111),Z243⟩,⟨Z1209,(R (R (R Z5013 u15 15) u79 79) u106 106),Z1209,Z1209⟩,⟨Z2010,Z5974,Z2010,Z2010⟩,⟨(R u53 Z2820 53),Z6980,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z493,(R Z4578 u106 106),Z493,Z493⟩,⟨Z1436,(R Z5188 u120 120),Z1436,Z1436⟩,⟨Z2245,Z6322,Z2245,Z2245⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7323,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),(R (R Z4839 u78 78) u106 106),(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨Z1594,Z5498,Z1594,Z1594⟩,⟨Z2409,Z6634,Z2409,Z2409⟩,⟨Z3422,Z7451,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3756,(R Z7702 u111 111),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1090,(R (R Z4944 u15 15) u79 79),Z1090,Z1090⟩,⟨(R u68 Z1864 68),(R (R Z5784 u106 106) u120 120),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2716,Z6844,Z2716,Z2716⟩⟩,⟨⟨(R Z303 u15 15),(R (R Z4098 u15 15) u79 79),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u121 Z1276 121),(R (R (R Z5032 u15 15) u79 79) u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2046,Z6042,Z2046,Z2046⟩,⟨(R u57 Z2916 57),(R Z7031 u111 111),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4686,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1479,(R Z5294 u120 120),Z1479,Z1479⟩,⟨(R Z2294 u106 106),(R Z6390 u111 111),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3209,Z7356,Z3209,Z3209⟩⟩,⟨⟨Z897,(R (R Z4861 u78 78) u106 106),Z897,Z897⟩,⟨(R u32 Z1617 32),Z5585,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2467,Z6716,Z2467,Z2467⟩,⟨Z3495,Z7477,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3806,(R Z7760 u111 111),(R u68 Z160 68)⟩,⟨Z1124,(R (R Z4965 u15 15) u79 79),Z1124,Z1124⟩,⟨Z1935,Z5823,Z1935,Z1935⟩,⟨(R u117 Z2743 117),Z6872,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z345 4),Z4186,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1337 u74 74),(R (R Z5048 u15 15) u79 79),(R Z1337 u74 74),(R Z1337 u74 74)⟩,⟨(R u57 Z2089 57),Z6187,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2949 57),Z7232,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z645,(R (R (R Z4736 u15 15) u78 78) u79 79),Z645,Z645⟩,⟨Z1510,Z5371,Z1510,Z1510⟩,⟨Z2352,Z6470,Z2352,Z2352⟩,⟨(R u64 Z3275 64),Z7386,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩,⟨⟨Z941,(R Z4883 u78 78),Z941,Z941⟩,⟨(R u65 Z1703 65),Z5691,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2504 u111 111) u128 128),Z6762,(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩,⟨Z3577,Z7526,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3873,Z7810,(R u1 Z176 1)⟩,⟨Z1163,(R (R Z4995 u15 15) u79 79),Z1163,Z1163⟩,⟨Z1970,(R Z5858 u120 120),Z1970,Z1970⟩,⟨(R u53 Z2761 53),Z6930,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z384,(R Z4406 u120 120),Z384,Z384⟩,⟨Z1384,Z5086,Z1384,Z1384⟩,⟨Z2194,Z6266,Z2194,Z2194⟩,⟨(R u57 Z3014 57),(R Z7280 u111 111),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u10 Z664 10),(R Z4767 u78 78),(R u10 Z664 10),(R u10 Z664 10)⟩,⟨(R (R Z1549 u78 78) u96 96),Z5405,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2368,Z6546,Z2368,Z2368⟩,⟨Z3352,Z7426,Z3352,Z3352⟩⟩,⟨⟨(R u4 Z984 4),(R Z4901 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1765,Z5718,Z1765,Z1765⟩,⟨Z2600,Z6780,Z2600,Z2600⟩,⟨Z3641,(R Z7640 u111 111),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3726,(R Z7675 u111 111),(R u65 Z24 65)⟩,⟨(R u117 Z1056 117),(R (R (R Z4927 u15 15) u79 79) u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1836 4),(R Z5767 u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2671,Z6822,Z2671,Z2671⟩⟩,⟨⟨(R Z251 u2 2),(R (R Z4052 u15 15) u79 79),(R Z251 u2 2),(R Z251 u2 2)⟩,⟨(R Z1231 u120 120),(R (R (R Z5018 u15 15) u79 79) u106 106),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R Z2024 u111 111),Z5990,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u117 Z2845 117),(R Z6998 u111 111),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z519 u15 15),Z4638,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1444,Z5247,Z1444,Z1444⟩,⟨Z2268,(R Z6338 u111 111),Z2268,Z2268⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7334,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4847 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1602 u79 79) u96 96),Z5507,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2418,Z6654,Z2418,Z2418⟩,⟨Z3428,(R Z7458 u111 111),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3775,Z7723,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1101,(R (R (R Z4948 u15 15) u79 79) u120 120),Z1101,Z1101⟩,⟨(R u117 Z1900 117),(R Z5792 u120 120),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2725 53),Z6850,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z311,(R (R Z4110 u15 15) u79 79),Z311,Z311⟩,⟨Z1288,(R (R Z5036 u15 15) u79 79),Z1288,Z1288⟩,⟨Z2056,Z6058,Z2056,Z2056⟩,⟨(R u57 Z2927 57),Z7184,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4696 u120 120),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1495,Z5311,Z1495,Z1495⟩,⟨Z2318,Z6414,Z2318,Z2318⟩,⟨(R (R (R Z3258 u111 111) u123 123) u128 128),Z7360,(R (R (R Z3258 u111 111) u123 123) u128 128),(R (R (R Z3258 u111 111) u123 123) u128 128)⟩⟩,⟨⟨Z905,(R (R Z4865 u78 78) u106 106),Z905,Z905⟩,⟨(R u64 (R u32 Z1621 32) 64),(R Z5664 u106 106),(R u64 (R u32 Z1621 32) 64),(R u64 (R u32 Z1621 32) 64)⟩,⟨(R u64 Z2471 64),Z6723,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3503,Z7484,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3828,(R Z7773 u111 111),(R u68 Z164 68)⟩,⟨Z1128,(R (R Z4971 u15 15) u79 79),Z1128,Z1128⟩,⟨Z1945,Z5842,Z1945,Z1945⟩,⟨(R u117 Z2748 117),Z6879,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z352 4),Z4222,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1341,(R (R (R Z5052 u15 15) u79 79) u120 120),Z1341,Z1341⟩,⟨(R u121 Z2125 121),Z6210,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2954 57),Z7236,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R (R (R (R Z4741 u15 15) u78 78) u79 79) u106 106),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R u32 Z1514 32),(R Z5380 u106 106),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨Z2356,(R Z6482 u111 111),Z2356,Z2356⟩,⟨(R u64 (R u32 Z3280 32) 64),Z7393,(R u64 (R u32 Z3280 32) 64),(R u64 (R u32 Z3280 32) 64)⟩⟩,⟨⟨Z961,(R Z4887 u78 78),Z961,Z961⟩,⟨Z1723,Z5699,Z1723,Z1723⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6767,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3591,Z7568,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3879,Z7818,(R u1 Z186 1)⟩,⟨Z1172,(R (R Z5001 u15 15) u79 79),Z1172,Z1172⟩,⟨Z1974,Z5862,Z1974,Z1974⟩,⟨(R u117 Z2785 117),Z6940,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u1 Z398 1),Z4502,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1392 u123 123),(R Z5134 u120 120),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z2210,Z6280,Z2210,Z2210⟩,⟨(R u64 Z3070 64),Z7295,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z668,(R Z4792 u78 78),Z668,Z668⟩,⟨Z1553,(R Z5414 u120 120),Z1553,Z1553⟩,⟨Z2388,Z6570,Z2388,Z2388⟩,⟨Z3359,(R Z7431 u111 111),Z3359,Z3359⟩⟩,⟨⟨(R u4 Z990 4),(R (R Z4905 u15 15) u79 79),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1789,Z5730,Z1789,Z1789⟩,⟨Z2608,Z6784,Z2608,Z2608⟩,⟨Z3647,Z7647,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3733,Z7683,(R u65 Z29 65)⟩,⟨(R u117 Z1064 117),(R (R Z4934 u15 15) u79 79),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1851 68),(R (R Z5775 u106 106) u120 120),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2692,Z6827,Z2692,Z2692⟩⟩,⟨⟨Z270,(R (R Z4062 u15 15) u79 79),Z270,Z270⟩,⟨(R u57 Z1239 57),(R (R Z5022 u15 15) u79 79),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2028 u111 111),Z6006,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R Z2857 u120 120),Z7010,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4660 u120 120),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1450,Z5266,Z1450,Z1450⟩,⟨Z2278,Z6358,Z2278,Z2278⟩,⟨Z3158,Z7338,Z3158,Z3158⟩⟩,⟨⟨Z859,(R Z4851 u78 78),Z859,Z859⟩,⟨(R u32 Z1608 32),(R (R Z5547 u106 106) u120 120),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u64 Z2457 64),Z6674,(R u64 Z2457 64),(R u64 Z2457 64)⟩,⟨Z3458,Z7464,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3782,Z7748,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1113,(R (R Z4952 u15 15) u79 79),Z1113,Z1113⟩,⟨(R u117 Z1909 117),Z5804,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2735 53),Z6854,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z330,(R (R Z4118 u15 15) u79 79),Z330,Z330⟩,⟨Z1310,(R (R Z5040 u15 15) u79 79),Z1310,Z1310⟩,⟨Z2071,Z6082,Z2071,Z2071⟩,⟨(R u121 Z2933 121),Z7192,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4722,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1500,Z5324,Z1500,Z1500⟩,⟨(R Z2344 u111 111),Z6430,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u64 Z3266 64),Z7373,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨Z914,(R (R Z4872 u78 78) u120 120),Z914,Z914⟩,⟨(R u64 (R u32 Z1625 32) 64),(R Z5670 u106 106),(R u64 (R u32 Z1625 32) 64),(R u64 (R u32 Z1625 32) 64)⟩,⟨Z2476,Z6727,Z2476,Z2476⟩,⟨Z3530,Z7502,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3835,(R Z7788 u111 111),(R u68 Z168 68)⟩,⟨Z1137,(R (R (R Z4975 u15 15) u79 79) u120 120),Z1137,Z1137⟩,⟨Z1954,(R Z5848 u120 120),Z1954,Z1954⟩,⟨Z2753,(R Z6914 u111 111),Z2753,Z2753⟩⟩,⟨⟨(R u68 Z366 68),Z4250,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1363,(R (R Z5056 u15 15) u79 79),Z1363,Z1363⟩,⟨(R u10 Z2145 10),Z6226,(R u10 Z2145 10),(R u10 Z2145 10)⟩,⟨(R u121 Z2974 121),Z7251,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z654,(R (R (R Z4745 u15 15) u78 78) u79 79),Z654,Z654⟩,⟨Z1518,Z5388,Z1518,Z1518⟩,⟨Z2360,Z6498,Z2360,Z2360⟩,⟨(R u64 Z3285 64),Z7407,(R u64 Z3285 64),(R u64 Z3285 64)⟩⟩,⟨⟨Z968,(R Z4893 u78 78),Z968,Z968⟩,⟨(R Z1736 u2 2),(R Z5704 u120 120),(R Z1736 u2 2),(R Z1736 u2 2)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6771,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3596,Z7591,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3888,(R Z7824 u111 111),(R u65 Z208 65)⟩,⟨Z1179,(R (R Z5005 u15 15) u79 79),Z1179,Z1179⟩,⟨Z1982,Z5868,Z1982,Z1982⟩,⟨(R u117 Z2789 117),Z6953,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z430 65),Z4528,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1398,(R (R Z5153 u106 106) u120 120),Z1398,Z1398⟩,⟨Z2230,Z6294,Z2230,Z2230⟩,⟨Z3093,Z7299,Z3093,Z3093⟩⟩,⟨⟨Z676,(R Z4797 u78 78),Z676,Z676⟩,⟨(R u32 Z1558 32),Z5453,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R Z2398 u78 78),Z6594,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨Z3384,Z7438,Z3384,Z3384⟩⟩,⟨⟨(R u68 Z1006 68),(R (R Z4910 u15 15) u79 79),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1814,(R Z5753 u106 106),Z1814,Z1814⟩,⟨Z2623,Z6789,Z2623,Z2623⟩,⟨Z3674,Z7654,Z3674,Z3674⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27492 ok27492)
