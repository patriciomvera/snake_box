import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s22427 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1294426) (lf 155653) (lf 155653)) (node (lf 3288719405) (lf 124807187562532) (lf 3288719405) (lf 3288719405)) (lf 48934106587159) (lf 141304224719037)) (node (node (lf 774698310208405636) (lf 126455514972206) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 105016045559987) (lf 103365100011556) (lf 105016045559987) (lf 105016045559987)) (lf 139652943691934) (lf 3375425)) (node (node (lf 122606218076311) (lf 117660227125306) (lf 122606218076311) (lf 122606218076311)) (node (lf 125908377215173) (lf 8191210143922015158310) (lf 125908377215173) (lf 125908377215173)) (lf 1958059) (lf 3359103)) (node (node (lf 15637815465) (lf 139653412798566) (lf 15637815465) (lf 15637815465)) (lf 1062963875027648652) (lf 679987) (lf 1026922978548154426))) (node (node (node (lf 1597587) (lf 9371756731943835041836) (lf 1597587) (lf 1597587)) (node (lf 12148170915) (lf 140752723509296) (lf 12148170915) (lf 12148170915)) (lf 122609976631447) (lf 141304358887615)) (node (node (lf 9731956877) (lf 102266661453876) (lf 9731956877) (lf 9731956877)) (node (lf 139100906021037) (lf 747678911533727758) (lf 139100906021037) (lf 139100906021037)) (lf 9003074085041039229092) (lf 3260753)) (node (node (lf 11476983971) (lf 125358016593996) (lf 11476983971) (lf 11476983971)) (node (lf 7896134315035445444742) (lf 8560262128882793775160) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1941709) (lf 837764097616855084)) (node (node (lf 1417261) (lf 15235252364) (lf 1417261) (lf 1417261)) (lf 113813078204559) (lf 9224480056518695862450) (lf 117656804606038))) (node (node (node (lf 1237127) (lf 8412679162496524402732) (lf 1237127) (lf 1237127)) (node (lf 134702591025301) (lf 1022431477373730878) (lf 134702591025301) (lf 134702591025301)) (lf 1549304248486494280) (lf 3260681)) (node (node (lf 99516071190675) (lf 9371981916323250487348) (lf 99516071190675) (lf 99516071190675)) (node (lf 69823216705583) (lf 828759098391986224) (lf 69823216705583) (lf 69823216705583)) (lf 1908841) (lf 3391845)) (node (node (lf 8412526037914533249156) (lf 8486466160781729382484) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 14564270279) (lf 2089199) (lf 918829990421299246)) (node (node (lf 103915460010125) (lf 124806918996024) (lf 103915460010125) (lf 103915460010125)) (lf 114912858316945) (lf 1135041811574325428) (lf 17046741118))) (node (node (node (lf 1384601) (lf 1144009971319881774) (lf 1384601) (lf 1384601)) (node (lf 1515577) (lf 140753059471464) (lf 1515577) (lf 1515577)) (lf 696397) (lf 3309873)) (node (node (lf 963853893275631750) (lf 737334) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1597507) (lf 140749300777008) (lf 1597507) (lf 1597507)) (lf 893003) (lf 3539315)) (node (node (lf 3825541159) (lf 9298185951520720978006) (lf 3825541159) (lf 3825541159)) (lf 927853687049044106) (lf 17248886993) (lf 1035926879268028468)) (node (node (lf 97318524510351) (lf 140752723296278) (lf 97318524510351) (lf 97318524510351)) (lf 1744981) (lf 66528306077785) (lf 1144009973467955246)))) (node (node (node (node (lf 1138821) (lf 1294456) (lf 1138821) (lf 1138821)) (node (lf 11879702697) (lf 1022413883576811558) (lf 11879702697) (lf 11879702697)) (lf 52232641372183) (lf 1153060609606975676)) (node (node (lf 1171471) (lf 9298185929530488422446) (lf 1171471) (lf 1171471)) (node (lf 103916399648923) (lf 855785093665898552) (lf 103916399648923) (lf 103916399648923)) (lf 1876195) (lf 3547567)) (node (node (lf 105014031999119) (lf 125356808634426) (lf 105014031999119) (lf 105014031999119)) (node (lf 8412670170696942895236) (lf 855787295105073200) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 2056363) (lf 3473791)) (node (node (lf 3959791659) (lf 9371981942711529554020) (lf 3959791659) (lf 3959791659)) (lf 52232238784527) (lf 2007251) (lf 13691297868))) (node (node (node (lf 303109) (lf 1144008871808253996) (lf 303109) (lf 303109)) (node (lf 1482805) (lf 1022424879901212728) (lf 1482805) (lf 1482805)) (lf 135804116066455) (lf 9445881521099733975230)) (node (node (lf 14026940557) (lf 927840487338524724) (lf 14026940557) (lf 14026940557)) (node (lf 138551150198964) (lf 140750105985038) (lf 138551150198964) (lf 138551150198964)) (lf 108203214782563847118798918) (lf 3227993)) (node (node (lf 1351717) (lf 139651667968076) (lf 1351717) (lf 1351717)) (node (lf 8486466157489704943750) (lf 140751448539216) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 15906676909) (lf 11543085061)) (node (node (lf 1351139264859291684) (lf 124808529543248) (lf 1351139264859291684) (lf 1351139264859291684)) (lf 131406606491791) (lf 8121131093) (lf 737287))) (node (node (node (lf 1106053) (lf 94566053789740) (lf 1106053) (lf 1106053)) (node (lf 9002857885867424759956) (lf 1022439174357893188) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 977398781112287384) (lf 3162391)) (node (node (lf 810731505810817156) (lf 954865381221548086) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 140200551866527) (lf 103366442254392) (lf 140200551866527) (lf 140200551866527)) (lf 66527500738633) (lf 3408231)) (node (node (lf 56628540203047) (lf 125358553464916) (lf 56628540203047) (lf 56628540203047)) (lf 15638012101) (lf 16040911055) (lf 11678031918)) (node (node (lf 8707709976289488486564) (lf 124807858520134) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14027432081) (lf 8121147479) (lf 125353252028516))) (node (node (node (lf 9597722763) (lf 837765196256067630) (lf 9597722763) (lf 9597722763)) (node (lf 8120639541) (lf 12617678988) (lf 8120639541) (lf 8120639541)) (lf 52232909938767) (lf 3522869)) (node (node (lf 12416393365) (lf 983094) (lf 12416393365) (lf 12416393365)) (node (lf 13624729795) (lf 140749837647928) (lf 13624729795) (lf 13624729795)) (lf 909355) (lf 3424633)) (node (node (lf 7046766629) (lf 983130) (lf 7046766629) (lf 7046766629)) (lf 114912724082885) (lf 1153052362330144976) (lf 102263507337270)) (node (node (lf 131404458762415) (lf 124806919045176) (lf 131404458762415) (lf 131404458762415)) (lf 117112149942421) (lf 13872496543863466033208) (lf 1144013272002838580)))) (node (node (node (node (lf 1138823) (lf 1144040759793533030) (lf 1138823) (lf 1138823)) (node (lf 797232803100295312) (lf 1022424878693253158) (lf 797232803100295312) (lf 797232803100295312)) (lf 119311441748119) (lf 14093884496544902529118)) (node (node (lf 96217938911371) (lf 1144009971320422446) (lf 96217938911371) (lf 96217938911371)) (node (lf 105015911211163) (lf 140749837533240) (lf 105015911211163) (lf 105015911211163)) (lf 1876069) (lf 3162439)) (node (node (lf 855771350710796430) (lf 139650460008506) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 98530627489893313900199942) (lf 855787295641944120) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 8389501029) (lf 125353386082309)) (node (node (lf 12550774955) (lf 1144040757646000230) (lf 12550774955) (lf 12550774955)) (lf 122609573945547) (lf 2023635) (lf 963883579015348302))) (node (node (node (lf 1351813) (lf 9297996777246626889772) (lf 1351813) (lf 1351813)) (node (lf 101716973740197) (lf 972878682836893752) (lf 101716973740197) (lf 101716973740197)) (lf 9076770979996205891734) (lf 17249059068)) (node (node (lf 10134659219) (lf 12080332852) (lf 10134659219) (lf 10134659219)) (node (lf 4228341815) (lf 101165405732920) (lf 4228341815) (lf 4228341815)) (lf 135805324288199) (lf 3391835)) (node (node (lf 99517413499043) (lf 125358150811726) (lf 99517413499043) (lf 99517413499043)) (node (lf 5436416069) (lf 1153035867104346182) (lf 5436416069) (lf 5436416069)) (lf 1957999) (lf 1035922481221517356)) (node (node (lf 97318390292621) (lf 1022408384407977998) (lf 97318390292621) (lf 97318390292621)) (lf 8781650092566125297806) (lf 7852564533) (lf 15301927012))) (node (node (node (lf 1646727) (lf 139649520484396) (lf 1646727) (lf 1646727)) (node (lf 34638441930791) (lf 1022435875957178438) (lf 34638441930791) (lf 34638441930791)) (lf 6376087635) (lf 3162407)) (node (node (lf 1237015) (lf 13825065014) (lf 1237015) (lf 1237015)) (node (lf 139650796044446) (lf 1044936278552674360) (lf 139650796044446) (lf 139650796044446)) (lf 15638257865) (lf 3342697)) (node (node (lf 783718705347707014) (lf 139652204838996) (lf 783718705347707014) (lf 783718705347707014)) (lf 1663051) (lf 16040714415) (lf 98964972421172)) (node (node (lf 8707709976289488437388) (lf 17181925524) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 6107603027) (lf 8523800631) (lf 1144040758250029158))) (node (node (node (lf 10403045515) (lf 9298077843139431333934) (lf 10403045515) (lf 10403045515)) (node (lf 101716906541208) (lf 127553282080872) (lf 101716906541208) (lf 101716906541208)) (lf 1576329145188270158) (lf 3473719)) (node (node (lf 102815008776339) (lf 1144040757645852726) (lf 102815008776339) (lf 102815008776339)) (node (lf 1613893) (lf 7010555471708161441828) (lf 1613893) (lf 1613893)) (lf 109412288176133264657432618) (lf 3187075)) (node (node (lf 11342766245) (lf 1135033558256894042) (lf 11342766245) (lf 11342766245)) (lf 114912724033677) (lf 1153052362061512880) (lf 1089590)) (node (node (lf 131404458745999) (lf 124807858569286) (lf 131404458745999) (lf 131404458745999)) (lf 1098997070630109380) (lf 1040507) (lf 139648580960310)))) (node (node (node (node (lf 1204363) (lf 783720901215895596) (lf 1204363) (lf 1204363)) (node (lf 3557187603) (lf 124807187660848) (lf 3557187603) (lf 3557187603)) (lf 135804250415303) (lf 115457101795695841518534718)) (node (node (lf 6420178585566483398790) (lf 98962086740020) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 9224218816401005428890) (lf 999913475881549904) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 107598678076773038304280612) (lf 3457359)) (node (node (lf 999903581552427150) (lf 954875277229064268) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 118211393151171) (lf 140750106329144) (lf 118211393151171) (lf 118211393151171)) (lf 8389500973) (lf 139648581017726)) (node (node (lf 11745452171) (lf 15234973836) (lf 11745452171) (lf 11745452171)) (lf 131406606508239) (lf 2056371) (lf 1026937272199315540))) (node (node (node (lf 188423) (lf 9298077842039919706156) (lf 188423) (lf 188423)) (node (lf 103916265447589) (lf 127558584074344) (lf 103916265447589) (lf 103916265447589)) (lf 66526426882133) (lf 3383707)) (node (node (lf 10403111059) (lf 12080578612) (lf 10403111059) (lf 10403111059)) (node (lf 8523341879) (lf 17181130900) (lf 8523341879) (lf 8523341879)) (lf 9076870068535266394310) (lf 3539291)) (node (node (lf 125906229469349) (lf 139651802185806) (lf 125906229469349) (lf 125906229469349)) (lf 7047094345) (lf 8523735119) (lf 1144008872412823596)) (node (node (lf 97318390243469) (lf 1044959917650018318) (lf 97318390243469) (lf 97318390243469)) (lf 184723389923404) (lf 16980549813) (lf 1106040))) (node (node (node (lf 1646725) (lf 1135001672419835948) (lf 1646725) (lf 1646725)) (node (lf 93696104730989123407855654) (lf 1022435876628267088) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 745557) (lf 3457325)) (node (node (lf 118208171548823) (lf 1144030862041055286) (lf 118208171548823) (lf 118208171548823)) (node (lf 516153) (lf 846777895082197014) (lf 516153) (lf 516153)) (lf 1049465172316979368) (lf 3482023)) (node (node (lf 1035923583015338118) (lf 126458199326806) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 13758980291) (lf 17248919785) (lf 12080021509)) (node (node (lf 34637904994319) (lf 1022424877619511318) (lf 34637904994319) (lf 34637904994319)) (lf 14295916739) (lf 17114783975) (lf 1144008873956327468))) (node (node (node (lf 13624369291) (lf 963865985822670894) (lf 13624369291) (lf 13624369291)) (node (lf 11585104751532957909034) (lf 12617728140) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 140202699514015) (lf 3473723)) (node (node (lf 102265185853578) (lf 113262180548666) (lf 102265185853578) (lf 102265185853578)) (node (lf 125907840311491) (lf 846777896155938854) (lf 125907840311491) (lf 125907840311491)) (lf 1941707) (lf 3416479)) (node (node (lf 11879653541) (lf 138553766936676) (lf 11879653541) (lf 11879653541)) (lf 936861435992506508) (lf 958515) (lf 139646903238710)) (node (node (lf 8781505959783715651726) (lf 17181728922) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 1098995421161226388) (lf 2089211) (lf 13691502668))))) (node (node (node (node (node (lf 548869) (lf 138549069316186) (lf 548869) (lf 548869)) (node (lf 3288703017) (lf 1022425978070679588) (lf 3288703017) (lf 3288703017)) (lf 52232775721031) (lf 141304224653501)) (node (node (lf 918813498284261508) (lf 11677925422) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 105016045559979) (lf 828759097855115312) (lf 105016045559979) (lf 105016045559979)) (lf 1144036915261587614) (lf 3408193)) (node (node (lf 105014032031887) (lf 8412679170193105797178) (lf 105014032031887) (lf 105014032031887)) (node (lf 125908377247941) (lf 7010591507102250238000) (lf 125908377247941) (lf 125908377247941)) (lf 1859787) (lf 3383707)) (node (node (lf 15637881001) (lf 16912449656) (lf 15637881001) (lf 15637881001)) (lf 1695823) (lf 111830139851395718072385586) (lf 102263507845178))) (node (node (node (lf 1597603) (lf 918828887084285996) (lf 1597603) (lf 1597603)) (node (lf 12148170899) (lf 103366441852984) (lf 12148170899) (lf 12148170899)) (lf 118211661586583) (lf 141304358756543)) (node (node (lf 11879456911) (lf 9371783757939645825076) (lf 11879456911) (lf 11879456911)) (node (lf 139100905971885) (lf 828743704826544142) (lf 139100905971885) (lf 139100905971885)) (lf 8707908163813707907236) (lf 3342673)) (node (node (lf 12013854883) (lf 126457528238156) (lf 12013854883) (lf 12013854883)) (node (lf 8486430125394151096454) (lf 140750240579646) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1941677) (lf 918828890909671468)) (node (node (lf 1351106279510458404) (lf 124807321583678) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 122609439694991) (lf 2007157) (lf 1135024762163740677))) (node (node (node (lf 1368199) (lf 963864886311043116) (lf 1368199) (lf 1368199)) (node (lf 103915996881045) (lf 1044959920871243838) (lf 103915996881045) (lf 103915996881045)) (lf 119311441764553) (lf 3293449)) (node (node (lf 117108257235091) (lf 1135006070466347060) (lf 117108257235091) (lf 117108257235091)) (node (lf 69823216672815) (lf 103365905383472) (lf 69823216672815) (lf 69823216672815)) (lf 66527500755045) (lf 3424613)) (node (node (lf 8412526040113556504708) (lf 963886876543598676) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 15638012103) (lf 1958095) (lf 927837189676056622)) (node (node (lf 130303739076749) (lf 12617678947) (lf 130303739076749) (lf 130303739076749)) (lf 14027448521) (lf 2023543) (lf 17046683655))) (node (node (node (lf 1646745) (lf 7527109347266800336942) (lf 1646745) (lf 1646745)) (node (lf 3825655861) (lf 10335977612) (lf 3825655861) (lf 3825655861)) (lf 1024085) (lf 3375413)) (node (node (lf 10268893333) (lf 8053801014) (lf 10268893333) (lf 10268893333)) (node (lf 4765294659) (lf 855785094605422648) (lf 4765294659) (lf 4765294659)) (lf 892971) (lf 3252619)) (node (node (lf 7046766631) (lf 9298194958719975735382) (lf 7046766631) (lf 7046766631)) (lf 1679437) (lf 17248886961) (lf 98964972961844)) (node (node (lf 105015240155303) (lf 124805576867876) (lf 105015240155303) (lf 105015240155303)) (lf 48933972369477) (lf 66527500640313) (lf 98966650142772)))) (node (node (node (node (lf 1204357) (lf 16912728188) (lf 1204357) (lf 1204357)) (node (lf 11879702673) (lf 1022418281623388198) (lf 11879702673) (lf 11879702673)) (lf 103367511432038939215151174) (lf 1153060609606910140)) (node (node (lf 1216014781350232070) (lf 9371972905825460846638) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 103916399583387) (lf 936849886958714936) (lf 103916399583387) (lf 103916399583387)) (lf 1892579) (lf 3195205)) (node (node (lf 122606218043535) (lf 126456320278586) (lf 122606218043535) (lf 122606218043535)) (node (lf 8412670172895966150788) (lf 140750106263600) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1663147) (lf 3506559)) (node (node (lf 3959808043) (lf 1135032458745413732) (lf 3959808043) (lf 3959808043)) (lf 52232104501263) (lf 2007219) (lf 13690830855))) (node (node (node (lf 565253) (lf 7527109346167288709164) (lf 565253) (lf 565253)) (node (lf 11363716797751741530148) (lf 1022425979412856888) (lf 11363716797751741530148) (lf 11363716797751741530148)) (lf 9076798002144061571270) (lf 9445881521099197104318)) (node (node (lf 14027202705) (lf 116560312827956) (lf 14027202705) (lf 14027202705)) (node (lf 138551150198956) (lf 1153030365788028942) (lf 138551150198956) (lf 138551150198956)) (lf 108203214782563847118798886) (lf 3277145)) (node (node (lf 55528894341157) (lf 116562057658446) (lf 55528894341157) (lf 55528894341157)) (node (lf 1646665) (lf 140751985410136) (lf 1646665) (lf 1646665)) (lf 16980484301) (lf 11543814188)) (node (node (lf 1351139265060642852) (lf 124809066414168) (lf 1351139265060642852) (lf 1351139265060642852)) (lf 8781650092566125297862) (lf 8121131061) (lf 1106010))) (node (node (node (lf 1187975) (lf 125355869110316) (lf 1187975) (lf 1187975)) (node (lf 9002839869819446395028) (lf 1044959921273897028) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 119311374647448) (lf 3227927)) (node (node (lf 954846693886673028) (lf 12482723894) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 140200551768223) (lf 855785094202769464) (lf 140200551768223) (lf 140200551768223)) (lf 66527500738601) (lf 3424615)) (node (node (lf 88859811084653856798556166) (lf 126458065109076) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 14564335817) (lf 16040911023) (lf 1026916381478387758)) (node (node (lf 8707655931444491223180) (lf 124809066479704) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 941365585509941392) (lf 8121147447) (lf 1144039658604183652))) (node (node (node (lf 10403029131) (lf 9371783754641110941742) (lf 10403029131) (lf 10403029131)) (node (lf 101716906541208) (lf 104463537897534) (lf 101716906541208) (lf 101716906541208)) (lf 69825364451415) (lf 3359031)) (node (node (lf 14563877013) (lf 16912449590) (lf 14563877013) (lf 14563877013)) (node (lf 14161600707) (lf 17181409434) (lf 14161600707) (lf 14161600707)) (lf 811083) (lf 3449251)) (node (node (lf 3825606697) (lf 16912449626) (lf 3825606697) (lf 3825606697)) (lf 114912724082829) (lf 1153052362330144944) (lf 113258623778870)) (node (node (lf 131403519221903) (lf 15235252378) (lf 131403519221903) (lf 131403519221903)) (lf 119311307415701) (lf 13872496543862660726840) (lf 102265185058870)))) (node (node (node (node (lf 1204359) (lf 7822203208151649861676) (lf 1204359) (lf 1204359)) (node (lf 1466419) (lf 1044959919260631078) (lf 1466419) (lf 1466419)) (lf 122610110881991) (lf 14093884496544902529086)) (node (node (lf 113810124955787) (lf 9372080992216517935150) (lf 113810124955787) (lf 113810124955787)) (node (lf 9224227824150620029098) (lf 17181409420) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 64328477483045) (lf 3211591)) (node (node (lf 999886538786652302) (lf 9371972912422530613306) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 98531217821735768226848774) (lf 936852088934760504) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 7315693645) (lf 126452897726469)) (node (node (lf 11611234443) (lf 9372081023002843512934) (lf 11611234443) (lf 11611234443)) (lf 114912858300559) (lf 2023603) (lf 13825515598))) (node (node (node (lf 1613957) (lf 9371783753541599313964) (lf 1613957) (lf 1613957)) (node (lf 101716973740181) (lf 1044959920468590648) (lf 101716973740181) (lf 101716973740181)) (lf 9076798002144061472918) (lf 3416479)) (node (node (lf 10403094675) (lf 98964100300852) (lf 10403094675) (lf 10403094675)) (node (lf 4228341807) (lf 12617728148) (lf 4228341807) (lf 4228341807)) (lf 135805324288167) (lf 3440987)) (node (node (lf 125905692565667) (lf 126457662455886) (lf 125905692565667) (lf 125905692565667)) (node (lf 5973286981) (lf 1153043563685855302) (lf 5973286981) (lf 5973286981)) (lf 8523735143) (lf 94566926450732)) (node (node (lf 95119232770189) (lf 1022418280012775438) (lf 95119232770189) (lf 95119232770189)) (lf 8781650092566125265038) (lf 7852433461) (lf 15436128358))) (node (node (node (lf 1187973) (lf 9298185928430976794668) (lf 1187973) (lf 1187973)) (node (lf 34638441930775) (lf 1022439174492110918) (lf 34638441930775) (lf 34638441930775)) (lf 12765696389844703002698) (lf 3227943)) (node (node (lf 1252030384766599174) (lf 113257751363638) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 1144019321196232862) (lf 140749837598776) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 15638257833) (lf 3359083)) (node (node (lf 8486285992611741450374) (lf 1135023662652391508) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 6107537483) (lf 17248936145) (lf 837768495663366196)) (node (node (lf 1433647) (lf 124804905746454) (lf 1433647) (lf 1433647)) (lf 5704933395) (lf 7986798679) (lf 138547391594616))) (node (node (node (lf 11476787339) (lf 113261375242286) (lf 11476787339) (lf 11476787339)) (node (lf 12416516248) (lf 17181081740) (lf 12416516248) (lf 12416516248)) (lf 140202699579599) (lf 3359035)) (node (node (lf 102815008776331) (lf 138546787582006) (lf 102815008776331) (lf 102815008776331)) (node (lf 97926090784102505085681668) (lf 846777896021721124) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1958125) (lf 3219847)) (node (node (lf 11879653543) (lf 138546787582042) (lf 11879653543) (lf 11879653543)) (lf 130306155323533) (lf 1153051262549885104) (lf 125353251864630)) (node (node (lf 7010555477762724118670) (lf 124808529657936) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 972894631594852500) (lf 1007707) (lf 12483543098)))) (node (node (node (node (lf 1335435) (lf 9297942734051098345516) (lf 1335435) (lf 1335435)) (node (lf 3959873587) (lf 1022421580829409328) (lf 3959873587) (lf 3959873587)) (lf 119311441649815) (lf 141304358953183)) (node (node (lf 7600770206283894702214) (lf 12080037940) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 9224227823600260169882) (lf 140751448146000) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 134705812644005) (lf 3178833)) (node (node (lf 2617548835) (lf 116561923440716) (lf 2617548835) (lf 2617548835)) (node (lf 127007486173379) (lf 7969849224932702535736) (lf 127007486173379) (lf 127007486173379)) (lf 7315497005) (lf 783720902088310828)) (node (node (lf 12550758563) (lf 124805576753188) (lf 12550758563) (lf 12550758563)) (lf 122609573945487) (lf 1859795) (lf 1035944471454072916))) (node (node (node (lf 319495) (lf 113261241024556) (lf 319495) (lf 319495)) (node (lf 103916265447573) (lf 17181728956) (lf 103916265447573) (lf 103916265447573)) (lf 66526426865737) (lf 3178761)) (node (node (lf 12013756563) (lf 138550545711156) (lf 12013756563) (lf 12013756563)) (node (lf 8523341871) (lf 828752501322219556) (lf 8523341871) (lf 8523341871)) (lf 9076870068535266394278) (lf 3162463)) (node (node (lf 125906229502117) (lf 1144027563506466894) (lf 125906229502117) (lf 125906229502117)) (lf 7047159881) (lf 8523735087) (lf 810743599364210734)) (node (node (lf 130304007577765) (lf 124804637294614) (lf 130304007577765) (lf 130304007577765)) (lf 184723389923400) (lf 16443547861) (lf 16912523388))) (node (node (node (lf 1253521) (lf 98967723868206) (lf 1253521) (lf 1253521)) (node (lf 93696104730989123407855638) (lf 1022439175163199568) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 8389353549) (lf 3457327)) (node (node (lf 118208171532435) (lf 14362001462) (lf 118208171532435) (lf 118208171532435)) (node (lf 516145) (lf 855787293360242710) (lf 516145) (lf 516145)) (lf 909421) (lf 3359091)) (node (node (lf 1384489) (lf 14362280022) (lf 1384489) (lf 1384489)) (lf 13758980235) (lf 17248919761) (lf 12080685108)) (node (node (lf 91277957943850287122169894) (lf 1022425977131155478) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 14295916691) (lf 17114783959) (lf 95668115259438))) (node (node (node (lf 7453250302387237781643) (lf 11677679662) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1414197357364863026) (lf 122056126595166) (lf 1414197357364863026) (lf 1414197357364863026)) (lf 139652943757518) (lf 3506491)) (node (node (lf 102264984453258) (lf 9371873833230728282170) (lf 102264984453258) (lf 102264984453258)) (node (lf 125908377182403) (lf 7010591501604692099110) (lf 125908377182403) (lf 125908377182403)) (lf 1941675) (lf 3441021)) (node (node (lf 12416524453) (lf 139653278580836) (lf 12416524453) (lf 12416524453)) (lf 8707800064226900869260) (lf 974947) (lf 139647037456438)) (node (node (lf 8781505959783715618958) (lf 17181925530) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 1098997070629994644) (lf 2056379) (lf 1135019266887614540))))) (node (node (node (node (node (lf 155659) (lf 15302115428) (lf 155659) (lf 155659)) (node (lf 1369121227842879528) (lf 1044959919126413348) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 52232775720983) (lf 1153060609606975724)) (node (node (lf 918828891447050372) (lf 138550143057966) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 105016045559963) (lf 140749300662320) (lf 105016045559963) (lf 105016045559963)) (lf 827491) (lf 3473729)) (node (node (lf 122606218076303) (lf 12482986042) (lf 122606218076303) (lf 122606218076303)) (node (lf 7822338331541218279556) (lf 8191183127821809025072) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1859755) (lf 3408255)) (node (node (lf 1400875) (lf 17046683768) (lf 1400875) (lf 1400875)) (lf 52232238784583) (lf 2023669) (lf 1135009369605242938))) (node (node (node (lf 7158066364012550996100) (lf 11543167020) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550824099) (lf 124807187726392) (lf 12550824099) (lf 12550824099)) (lf 135804653068487) (lf 9445881521099734106334)) (node (node (lf 14026940559) (lf 112162266251316) (lf 14026940559) (lf 14026940559)) (node (lf 103916332548268) (lf 855765302590816270) (lf 103916332548268) (lf 103916332548268)) (lf 9003074083391570215076) (lf 3424599)) (node (node (lf 12013887651) (lf 13691191372) (lf 12013887651) (lf 12013887651)) (node (lf 8486466154191170060422) (lf 140750643232836) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16980484325) (lf 954857687928700972)) (node (node (lf 11068532859376786292772) (lf 124807724236868) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 122609439662223) (lf 8389599349) (lf 737285))) (node (node (node (lf 1630343) (lf 11543461932) (lf 1630343) (lf 1630343)) (node (lf 6936804533563976614036) (lf 1022425980218163268) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 119311441764505) (lf 3326217)) (node (node (lf 117110136283283) (lf 1144013269855305780) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015911243935) (lf 855780696156258352) (lf 105015911243935) (lf 105015911243935)) (lf 57731273498665) (lf 3457381)) (node (node (lf 8412526040113757855876) (lf 14227816532) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 14027399365) (lf 1958063) (lf 954858787440328750)) (node (node (lf 130304812884109) (lf 15235252372) (lf 130304812884109) (lf 130304812884109)) (lf 14027448465) (lf 8523817079) (lf 17046757502))) (node (node (node (lf 1646761) (lf 837765194242801710) (lf 1646761) (lf 1646761)) (node (lf 66524279136309) (lf 90169886736420) (lf 66524279136309) (lf 66524279136309)) (lf 1024077) (lf 3424565)) (node (node (lf 12416393367) (lf 15301640246) (lf 12416393367) (lf 12416393367)) (node (lf 13356277955) (lf 972878684917268536) (lf 13356277955) (lf 13356277955)) (lf 909411) (lf 3375481)) (node (node (lf 3288670245) (lf 15301640282) (lf 3288670245) (lf 3288670245)) (lf 5436448837) (lf 15638077617) (lf 1135006071070359604)) (node (node (lf 131403519221927) (lf 124805711085606) (lf 131403519221927) (lf 131403519221927)) (lf 5973385285) (lf 13872496543863466164312) (lf 12080889908)))) (node (node (node (node (lf 1335429) (lf 17046945918) (lf 1335429) (lf 1335429)) (node (lf 11879686313) (lf 124807187578918) (lf 11879686313) (lf 11879686313)) (lf 122610110882003) (lf 1139548161054703804)) (node (node (lf 1216014783430647814) (lf 9371981913024715604014) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 105015911276715) (lf 972878683977744440) (lf 105015911276715) (lf 105015911276715)) (lf 1859779) (lf 3260741)) (node (node (lf 122608365592727) (lf 12483231802) (lf 122608365592727) (lf 122608365592727)) (node (lf 1630279) (lf 8191210149419573297200) (lf 1630279) (lf 1630279)) (lf 9224444023323630321834) (lf 3539327)) (node (node (lf 11745468587) (lf 1144039658134372452) (lf 11745468587) (lf 11745468587)) (lf 100949364644899552838074382) (lf 2056439) (lf 13691314252))) (node (node (node (lf 1155205) (lf 837764094731173932) (lf 1155205) (lf 1155205)) (node (lf 1387172460663054386) (lf 1022431476971077688) (lf 1387172460663054386) (lf 1387172460663054386)) (lf 8191327264458147414166) (lf 9408965512754617893054)) (node (node (lf 1204243) (lf 954862085102796852) (lf 1204243) (lf 1204243)) (node (lf 138551150149804) (lf 1153035863346249742) (lf 138551150149804) (lf 138551150149804)) (lf 108203214782563297027211302) (lf 3342681)) (node (node (lf 88255274414891845003001860) (lf 117661569302606) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4899528773) (lf 140752388063326) (lf 4899528773) (lf 4899528773)) (lf 16980484269) (lf 11543085063)) (node (node (lf 97318390292645) (lf 127558583681128) (lf 97318390292645) (lf 97318390292645)) (lf 8191291231262545068174) (lf 8389566565) (lf 8926462042))) (node (node (node (lf 1253511) (lf 11543707692) (lf 1253511) (lf 1253511)) (node (lf 9002857884217955877012) (lf 140752723673156) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 119311374549144) (lf 3178789)) (node (node (lf 954862087049461892) (lf 1144016568389681206) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105015844126878) (lf 882806691967041592) (lf 105015844126878) (lf 105015844126878)) (lf 13282128667113555558440) (lf 3457383)) (node (node (lf 96218610196643) (lf 14228062292) (lf 96218610196643) (lf 96218610196643)) (lf 15638077641) (lf 17114718415) (lf 1144009971790233646)) (node (node (lf 8707709976289488486540) (lf 127558583746664) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 1728595) (lf 8523800679) (lf 126452763656294))) (node (node (node (lf 11476770955) (lf 112161863598126) (lf 11476770955) (lf 11476770955)) (node (lf 12416614568) (lf 114359142547536) (lf 12416614568) (lf 12416614568)) (lf 69825364451407) (lf 3408183)) (node (node (lf 14564139161) (lf 17046683702) (lf 14564139161) (lf 14564139161)) (node (lf 14161633475) (lf 6789149506826970382372) (lf 14161633475) (lf 14161633475)) (lf 811051) (lf 3473785)) (node (node (lf 7046832169) (lf 17046683738) (lf 7046832169) (lf 7046832169)) (lf 112713566560397) (lf 1071986469257216176) (lf 116557158711350)) (node (node (lf 96218744414351) (lf 16845865114) (lf 96218744414351) (lf 96218744414351)) (lf 134704738771093) (lf 13872496542763149099064) (lf 1294390)))) (node (node (node (node (lf 1335431) (lf 7895990184446622285868) (lf 1335431) (lf 1335431)) (node (lf 3691421747) (lf 140752723427366) (lf 3691421747) (lf 3691421747)) (lf 135804653084887) (lf 14093884496544902398014)) (node (node (lf 113811198697611) (lf 927840484519755828) (lf 113811198697611) (lf 113811198697611)) (node (lf 9224227824150620029082) (lf 999906878811783236) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 57731139018789) (lf 3260743)) (node (node (lf 999903581552459926) (lf 1144016568390189114) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 118211393167559) (lf 972880885953790008) (lf 118211393167559) (lf 118211393167559)) (lf 7315693613) (lf 1294469)) (node (node (lf 11745452195) (lf 15234924684) (lf 11745452195) (lf 11745452195)) (lf 122609573945543) (lf 2056419) (lf 14228168788))) (node (node (node (lf 1105927) (lf 112161729380396) (lf 1105927) (lf 1105927)) (node (lf 103915996995749) (lf 140752723574840) (lf 103915996995749) (lf 103915996995749)) (lf 9076798001593970114710) (lf 3514795)) (node (node (lf 12013707411) (lf 125356405981236) (lf 12013707411) (lf 12013707411)) (node (lf 8523341883) (lf 104463940616254) (lf 8523341883) (lf 8523341883)) (lf 128108608413863) (lf 3473755)) (node (node (lf 125906229436579) (lf 13825409102) (lf 125906229436579) (lf 125906229436579)) (node (lf 7047028805) (lf 1153043564356943952) (lf 7047028805) (lf 7047028805)) (lf 7449927759) (lf 1135001673023848492)) (node (node (lf 103915460059277) (lf 1022435872199081998) (lf 103915460059277) (lf 103915460059277)) (lf 8781650092016033906830) (lf 16980549861) (lf 15436144742))) (node (node (node (lf 1253509) (lf 9298194935630231552044) (lf 1253509) (lf 1253509)) (node (lf 31339772698647) (lf 1044959921408114758) (lf 31339772698647) (lf 31339772698647)) (lf 6107603021) (lf 3375405)) (node (node (lf 1252047976952643590) (lf 14227767350) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 139650795946142) (lf 17181409428) (lf 139650795946142) (lf 139650795946142)) (lf 15638241481) (lf 3457387)) (node (node (lf 1035920284480454790) (lf 14362034262) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 6107553867) (lf 17248936113) (lf 954862085975212084)) (node (node (lf 34637904994343) (lf 1022418280549646358) (lf 34637904994343) (lf 34637904994343)) (lf 6107619411) (lf 7986798647) (lf 139646903238776))) (node (node (node (lf 13624270987) (lf 116559910174766) (lf 13624270987) (lf 13624270987)) (node (lf 101716906541208) (lf 96767359156272) (lf 101716906541208) (lf 101716906541208)) (lf 122609976598687) (lf 3391803)) (node (node (lf 86871821664394) (lf 139646433427510) (lf 86871821664394) (lf 86871821664394)) (node (lf 97926681115943860034904068) (lf 7305739405685070168100) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 1941731) (lf 3375485)) (node (node (lf 12416524455) (lf 126459138850916) (lf 12416524455) (lf 12416524455)) (lf 130305886822541) (lf 974965) (lf 8926462006)) (node (node (lf 8781505959783715651750) (lf 124809066528856) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1098997070630109332) (lf 1007675) (lf 1144016570537721914)))) (node (node (node (node (lf 1597579) (lf 9371729710346070769708) (lf 1597579) (lf 1597579)) (node (lf 3691405347) (lf 1022424879364341808) (lf 3691405347) (lf 3691405347)) (lf 135804250415255) (lf 141304358953151)) (node (node (lf 7600842263877932630150) (lf 1135006070465806388) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 103916399665325) (lf 140752387670110) (lf 103916399665325) (lf 103916399665325)) (lf 128108474179749) (lf 3211601)) (node (node (lf 11208532131) (lf 117661435084876) (lf 11208532131) (lf 11208532131)) (node (lf 127008023044291) (lf 8191210153817619808312) (lf 127008023044291) (lf 127008023044291)) (lf 1941733) (lf 810742499852582956)) (node (node (lf 12550758539) (lf 124806382059568) (lf 12550758539) (lf 12550758539)) (lf 131405666967695) (lf 1859763) (lf 116557159006292))) (node (node (node (lf 581639) (lf 116559775957036) (lf 581639) (lf 581639)) (node (lf 101716973625493) (lf 17181925564) (lf 101716973625493) (lf 101716973625493)) (lf 1549287205854937160) (lf 3211529)) (node (node (lf 14161240211) (lf 139650057355316) (lf 14161240211) (lf 14161240211)) (node (lf 34638576148527) (lf 1044925283436396580) (lf 34638576148527) (lf 34638576148527)) (lf 8781695141208057757862) (lf 3318163)) (node (node (lf 6641602578041397330052) (lf 117661971955796) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 13490512069) (lf 7449731119) (lf 95666437537838)) (node (node (lf 103915728511117) (lf 15234973844) (lf 103915728511117) (lf 103915728511117)) (lf 184723389907016) (lf 16443547829) (lf 16912539772))) (node (node (node (lf 1384593) (lf 9371756733043346669614) (lf 1384593) (lf 1384593)) (node (lf 93696104730989123407757334) (lf 1044959922079203408) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 745549) (lf 3522863)) (node (node (lf 711652314142883974) (lf 1035945568885194806) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 466993) (lf 140750106050582) (lf 466993) (lf 466993)) (lf 893027) (lf 3391859)) (node (node (lf 2751782949) (lf 138552827412566) (lf 2751782949) (lf 2751782949)) (lf 13893198019) (lf 17248919729) (lf 12080021511)) (node (node (lf 97318524510375) (lf 1022431474689376278) (lf 97318524510375) (lf 97318524510375)) (lf 14430134467) (lf 16577781975) (lf 837765198806204462))) (node (node (node (lf 112711552835723) (lf 95665565417518) (lf 112711552835723) (lf 112711552835723)) (node (lf 1414197357364863018) (lf 17181130892) (lf 1414197357364863018) (lf 1414197357364863018)) (lf 122609909481630) (lf 3522875)) (node (node (lf 87421577519247) (lf 116560715481146) (lf 87421577519247) (lf 87421577519247)) (node (lf 117111747322053) (lf 855787294433984550) (lf 117111747322053) (lf 117111747322053)) (lf 1958115) (lf 3473789)) (node (node (lf 15637749925) (lf 15436021862) (lf 15637749925) (lf 15637749925)) (lf 1062963875027697804) (lf 974899) (lf 954865384510095418)) (node (node (lf 8781505959233624260750) (lf 1022408385884373028) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1761367) (lf 2072701) (lf 14228373588))))) (node (node (node (node (node (lf 286739) (lf 15436333158) (lf 286739) (lf 286739)) (node (lf 11879702701) (lf 140752723410980) (lf 11879702701) (lf 11879702701)) (lf 48934106488855) (lf 9445872513900345131196)) (node (node (lf 918828891648401540) (lf 139649654702126) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 103916399648939) (lf 103366442188856) (lf 103916399648939) (lf 103916399648939)) (lf 843875) (lf 3522881)) (node (node (lf 122608365592731) (lf 1135009369000984634) (lf 122608365592731) (lf 122608365592731)) (node (lf 8412634141899923931268) (lf 1153022671488221232) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 2056395) (lf 3441023)) (node (node (lf 3154485291) (lf 139654889193596) (lf 3154485291) (lf 3154485291)) (lf 44535523106831) (lf 2007267) (lf 954875280114745420))) (node (node (node (lf 1089541) (lf 1135001672419295276) (lf 1089541) (lf 1089541)) (node (lf 12550824083) (lf 1022421581366280248) (lf 12550824083) (lf 12550824083)) (lf 135804653068439) (lf 9445881521099734106302)) (node (node (lf 11879456909) (lf 113261777895476) (lf 11879456909) (lf 11879456909)) (node (lf 1135011022429913260) (lf 7305586271203111387150) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 57731273252903) (lf 3178841)) (node (node (lf 8338730055520019054755) (lf 138552156323916) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486466157489772093574) (lf 140750777450566) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 15906676941) (lf 963864887183458348)) (node (node (lf 1351139265060642858) (lf 124807858454598) (lf 1351139265060642858) (lf 1351139265060642858)) (lf 131405532684431) (lf 8121131109) (lf 1089626))) (node (node (node (lf 1188989886728814596) (lf 1035922479141044268) (lf 1188989886728814596) (lf 1188989886728814596)) (node (lf 9002857885867424759972) (lf 1022435875822960708) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 119311374647496) (lf 3162383)) (node (node (lf 117110136316053) (lf 9372080995515052818484) (lf 117110136316053) (lf 117110136316053)) (node (lf 140200551866543) (lf 140749300727856) (lf 140200551866543) (lf 140200551866543)) (lf 66527500754985) (lf 3359079)) (node (node (lf 1368103) (lf 116556286345300) (lf 1368103) (lf 1368103)) (lf 14564270277) (lf 17114718439) (lf 95666437832750)) (node (node (lf 6936768500368374268044) (lf 124807724302404) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 14027432137) (lf 8121147495) (lf 1035953267681312868))) (node (node (node (lf 7379454317793767374980) (lf 102266258800686) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8120639543) (lf 101165003014200) (lf 8120639543) (lf 8120639543)) (lf 1826911) (lf 3473717)) (node (node (lf 14563877015) (lf 15435874358) (lf 14563877015) (lf 14563877015)) (node (lf 13624713411) (lf 999900282681540664) (lf 13624713411) (lf 13624713411)) (lf 909387) (lf 3408249)) (node (node (lf 3825541157) (lf 15435874394) (lf 3825541157) (lf 3825541157)) (lf 12249124497688531386436) (lf 17248690353) (lf 1144013270325116980)) (node (node (lf 105015240155279) (lf 124806382174256) (lf 105015240155279) (lf 105015240155279)) (lf 119311307530389) (lf 13872496543863466164280) (lf 98966650683444)))) (node (node (node (node (lf 1597573) (lf 1144039660281905252) (lf 1597573) (lf 1597573)) (node (lf 11879686289) (lf 1022421580158320678) (lf 11879686289) (lf 11879686289)) (lf 119311441748167) (lf 2089087)) (node (node (lf 113810124972175) (lf 1135002771931463726) (lf 113810124972175) (lf 113810124972175)) (node (lf 105015911276699) (lf 999900281742016568) (lf 105015911276699) (lf 105015911276699)) (lf 1859747) (lf 3342661)) (node (node (lf 122608365592719) (lf 138550948364346) (lf 122608365592719) (lf 122608365592719)) (node (lf 56630687948871) (lf 1153025970023153712) (lf 56630687948871) (lf 56630687948871)) (lf 1941613) (lf 102263507337223)) (node (node (lf 11611234467) (lf 1135033558257041510) (lf 11611234467) (lf 11611234467)) (lf 114912858300615) (lf 2023651) (lf 1026932874152804428))) (node (node (node (lf 1220741) (lf 102266124582956) (lf 1220741) (lf 1220741)) (node (lf 103916265447603) (lf 972878681226281016) (lf 103916265447603) (lf 103916265447603)) (lf 9076798002144061571222) (lf 17249067261)) (node (node (lf 5570224147) (lf 117659824472116) (lf 5570224147) (lf 5570224147)) (node (lf 1564735) (lf 1153043559927758862) (lf 1564735) (lf 1564735)) (lf 131407277777063) (lf 3359067)) (node (node (lf 99517145063587) (lf 13825163342) (lf 99517145063587) (lf 99517145063587)) (node (lf 5973286983) (lf 140753059151976) (lf 5973286983) (lf 5973286983)) (lf 15906480301) (lf 1026915281966759980)) (node (node (lf 103915728511147) (lf 17181728908) (lf 103915728511147) (lf 103915728511147)) (lf 8781587041621250719886) (lf 8389566517) (lf 15301910628))) (node (node (node (lf 1384583) (lf 138550008840236) (lf 1384583) (lf 1384583)) (node (lf 9002857885867424645268) (lf 1022431477910601798) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 119311240331416) (lf 3195173)) (node (node (lf 954862087250813060) (lf 13690830902) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 139650796044462) (lf 972878684514615352) (lf 139650796044462) (lf 139650796044462)) (lf 15638257893) (lf 3539303)) (node (node (lf 127005338427555) (lf 138552693194836) (lf 127005338427555) (lf 127005338427555)) (lf 15638143177) (lf 17114718383) (lf 1144009971924451374)) (node (node (lf 8707709974640019669132) (lf 17181728916) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 5839167571) (lf 8523800663) (lf 1144040758115811430))) (node (node (node (lf 13624254603) (lf 918829989548884014) (lf 13624254603) (lf 13624254603)) (node (lf 12416614552) (lf 122055723941982) (lf 12416614552) (lf 12416614552)) (lf 69825364418639) (lf 3424567)) (node (node (lf 972878684850667668) (lf 1144039658134208566) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 8338874188302428700867) (lf 846773497975144484) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 614443) (lf 3539321)) (node (node (lf 7046897705) (lf 1135032458745249882) (lf 7046897705) (lf 7046897705)) (lf 130306155323589) (lf 1153052362329948336) (lf 8926216246)) (node (node (lf 105015105904783) (lf 124807724351556) (lf 105015105904783) (lf 105015105904783)) (lf 134704470204565) (lf 1024123) (lf 10604183606)))) (node (node (node (node (lf 1597575) (lf 95669054717996) (lf 1597575) (lf 1597575)) (node (lf 3959857203) (lf 1022418282294476848) (lf 3959857203) (lf 3959857203)) (lf 122610110881943) (lf 14093884496544365527102)) (node (node (lf 113811198828687) (lf 954862082686631988) (lf 113811198828687) (lf 113811198828687)) (node (lf 9224227824150619963546) (lf 140750642839620) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 107598678076773038304280644) (lf 3457357)) (node (node (lf 999903581552459918) (lf 113263388508236) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 127008023060679) (lf 999902483718062136) (lf 127008023060679) (lf 127008023060679)) (lf 8389501005) (lf 1294471)) (node (node (lf 12550791339) (lf 124804637229078) (lf 12550791339) (lf 12550791339)) (lf 114912858267791) (lf 2056403) (lf 14228185172))) (node (node (node (lf 122887) (lf 918828890037256236) (lf 122887) (lf 122887)) (node (lf 103915996995733) (lf 124807321976894) (lf 103915996995733) (lf 103915996995733)) (lf 1777753) (lf 3547567)) (node (node (lf 14161191059) (lf 126455917625396) (lf 14161191059) (lf 14161191059)) (node (lf 4228309039) (lf 122056126660702) (lf 4228309039) (lf 4228309039)) (lf 131407143297191) (lf 3490139)) (node (node (lf 99517413531813) (lf 138552290541646) (lf 99517413531813) (lf 99517413531813)) (lf 5973352521) (lf 7449927727) (lf 1144008872278605868)) (node (node (lf 103915728511141) (lf 1022439170734014478) (lf 103915728511141) (lf 103915728511141)) (lf 1513254010252525640) (lf 16980549845) (lf 1089656))) (node (node (node (lf 1384581) (lf 9371981911925203976236) (lf 1384581) (lf 1384581)) (node (lf 34638307581975) (lf 140752723689542) (lf 34638307581975) (lf 34638307581975)) (lf 8389353557) (lf 3391789)) (node (node (lf 118207768879251) (lf 116556286296118) (lf 118207768879251) (lf 118207768879251)) (node (lf 4228325425) (lf 846767999477399574) (lf 4228325425) (lf 4228325425)) (lf 15638241449) (lf 3285391)) (node (node (lf 1035923583082487942) (lf 125358687682646) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 13893214411) (lf 16040730801) (lf 98964972716084)) (node (node (lf 26941189316623) (lf 124807187447830) (lf 26941189316623) (lf 26941189316623)) (lf 14430150867) (lf 7986667575) (lf 11544018988))) (node (node (node (lf 11476885643) (lf 117659421818926) (lf 11476885643) (lf 11476885643)) (node (lf 1531963) (lf 101165405667384) (lf 1531963) (lf 1531963)) (lf 140202699579551) (lf 3440955)) (node (node (lf 102265185853586) (lf 112162668904506) (lf 102265185853586) (lf 102265185853586)) (node (lf 117111747289283) (lf 140750106165284) (lf 117111747289283) (lf 117111747289283)) (lf 2056429) (lf 3391869)) (node (node (lf 15637749927) (lf 15301804132) (lf 15637749927) (lf 15637749927)) (lf 1062963875027697860) (lf 958547) (lf 138547391594550)) (node (node (lf 8781442908838841073806) (lf 127558583795816) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 9002984002601856041108) (lf 2072827) (lf 112160789971020)))) (node (node (node (node (lf 1335443) (lf 98967589650476) (lf 1335443) (lf 1335443)) (node (lf 12550840499) (lf 1044959919931719728) (lf 12550840499) (lf 12550840499)) (lf 122609976631495) (lf 141304358887647)) (node (node (lf 7600842271574581174406) (lf 1144013269854765108) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 139100906021045) (lf 675621317495668750) (lf 139100906021045) (lf 139100906021045)) (lf 9003074085041039229124) (lf 3244369)) (node (node (lf 11476967587) (lf 13690945612) (lf 11476967587) (lf 11476967587)) (node (lf 127008023109831) (lf 1153025970560024632) (lf 127008023109831) (lf 127008023109831)) (lf 2072813) (lf 94566925910060)) (node (node (lf 6862972516324592599178) (lf 124806918930488) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 122609439695047) (lf 1728691) (lf 1135023663256404052))) (node (node (node (lf 1171591) (lf 117659287601196) (lf 1171591) (lf 1171591)) (node (lf 134702591025317) (lf 1022424880303865918) (lf 134702591025317) (lf 134702591025317)) (lf 1549304248486510664) (lf 3227913)) (node (node (lf 7748434236364146507923) (lf 9371972909123995729972) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 69823216705591) (lf 855775198598119462) (lf 69823216705591) (lf 69823216705591)) (lf 9076870067985174806694) (lf 3375461)) (node (node (lf 8412490009117514285188) (lf 8412679184486756958292) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 14027399367) (lf 1958119) (lf 837765197128482862)) (node (node (lf 130304007577741) (lf 124806382125104) (lf 130304007577741) (lf 130304007577741)) (lf 14027448525) (lf 16443416757) (lf 17046683653))) (node (node (node (lf 1646737) (lf 11677384750) (lf 1646737) (lf 1646737)) (node (lf 93696104730988573316399126) (lf 1044959922616074328) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 1024091) (lf 3244337)) (node (node (lf 7895918115861830975622) (lf 1135024762163740726) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 175926021652528) (lf 103365905432624) (lf 175926021652528) (lf 175926021652528)) (lf 1007725) (lf 3424627)) (node (node (lf 3288670247) (lf 139652339056726) (lf 3288670247) (lf 3288670247)) (lf 13893197963) (lf 15906513073) (lf 1026919680013271092)) (node (node (lf 105015240155307) (lf 1044959918186889238) (lf 105015240155307) (lf 105015240155307)) (lf 14430134419) (lf 139654554501334) (lf 11678236718))) (node (node (node (lf 112711552868493) (lf 1135002771931217966) (lf 112711552868493) (lf 112711552868493)) (node (lf 1414197357163462698) (lf 828752500785348644) (lf 1414197357163462698) (lf 1414197357163462698)) (lf 139652943757470) (lf 3350935)) (node (node (lf 105014032031895) (lf 9371900854828492554298) (lf 105014032031895) (lf 105014032031895)) (node (lf 125907840344261) (lf 140750106181670) (lf 125907840344261) (lf 125907840344261)) (lf 1958091) (lf 3539325)) (node (node (lf 12416589993) (lf 138553901154406) (lf 12416589993) (lf 12416589993)) (lf 1062962225558880396) (lf 811059) (lf 12483338298)) (node (node (lf 1450033) (lf 1022418281489170468) (lf 1450033) (lf 1450033)) (lf 52232775721043) (lf 1711436586065756268) (lf 14362591318))))))
set_option maxRecDepth 524288 in
private def p22427 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xca60228328864701141914321808a0c82193c045064d18a62fc86288c4f17e4313462b8bf218aa312c5f90c4918b62fc862c82af010c0ab413f806204fa14dc5fb053518262fb8608810b00b40424083805a020a093c48f024d0bbe24682ee819b00bc06640cb805e032a064c02f0191027601f809c897f122c25f40df8082037a070c04101c1027e01f809e813300fc04c409b807e026a043c02d010d037602080dc819f00bc06744a18912128225ec48b097912ee24584ba8973122c25c413d806204f20a2c031028905060188140828700c40a1430780660c1a182c03306090c2e019830a861300cc18442938bf60a4a14ac5fb05290a5e2fd8296853317ec14c4b478bde2d1a251c4890945129624484a48c1717dc30546078bee181a302c5f70c0930ee01f8c3a920f17bc4834c1d8a4630725bcc03316f1310e04c8c4180e601d603a850c987f0c9424682eb0b4130f6282819d0336168457ac3dd07be0092576cb1905ba2c2a333c2630cce04ac57a84a715d912ae29984aa987702941c98075013530e601f804303ed241e2f985f5120d30de28a812b034930d649b846d12d530ce2a18357076130c6008801301e930be2a183bf0add1afe59d86be9857121c29b85d5185530b60c58673858219ca615c149095519ce29d86138bde184a31cc6390ce530a62d685110bff17bc2ff46598db2196257dc14915f5309e0c58bd08c1b062c3064b838a7e15aa309c5ff1706184a34cc6d90d31309615d82b50e7d308e235861098431bfc34382de974f17bc5d385fe881f103c2d046678256199a362c2170455199e28a84850b620854131849904561b1436c8666983f06245e84c1d805a00c4103818d0395306e10a826304b13066280856e982f196c33c4b5796ae160a60ac12b1401304e0ae8a12982307840f3829a981f15043134c0d805a00c42b585010395302e29f84ba981311dc5de4c0796aa1a02602c6d90d89300e29984a8980317e42fd81e7059d2ffe1dd863f8c7e011a361c6c30dd61bea5fec0e500cd2fee35386498de2192236ec6f90dba160a5fcc45b08ae246a5fbcbf7127211a44af4bf788d611b44964bf5925e11bc4aa445592d6249c22a894e97e7261c4b5846b12b92fc610b821b113919be375866e97df16c436fc6eb0dbe160a323c6f10c8d2fa63d787b100cd12be02384af0d5518fe5f4863e97db0cdc2208beb877a1aa63548be98dc61a7a5f3c5fb05552f9601f81fc97c702940334b3d967a0b7a07cc0ed00cd03de07c801901ed2f861038bdf8a8a07e21fdc27d0cfa114a1f9c3f30b120fea5eec2eb05ca0fc25edc227044a2e7a369c5f90a9e1b4a33ec67d0d121ae25ecc5f90bb2151c3134bd78bea0afc5d846d58daa189a352c6eb0d492f56344867c970b19c4366c6d90d991c062fa82bf1709184e38086730be2184c2be827897a72d5437a4bd18bea0ac45c24bcf8bf6181c2c58292970f121c5c34bcd8b9a14cc3084bcb861e12a25e4c17f04e92f1e1df83ae978b12bc0234bc3869e019a5e0c5fb058e18aa31cc6390ca92efe29085688dab164c14944f18daa13c25dec5410c491bde2ed86248c6718cc37b4bbb832e14325dcc357012e0ec25dbc5fb032e0b1c2a782930b2618b2357c7030d5d185e2f88616976b15043154bb38dee1be43414bb18ba21852225c5b707e9111e223806308952ebe1ec83db004910ce2fd82c90c5910b6219859108592eb629d85f10ba20b0c3094bab8a8614325d4c35f06ba00925d3c65d174b17c42e685330c2512b624384ac97470d5c5c94ba18c5e189a369c2c70c4d1ade31c86d309e118d631a86b68d631be43584b9f86b60d640124b9d8b420bb603c82ed017a00925cdc2a10a5a0722365c6cb0e0d2e66246848f00492e5e2e7846f0c211a5e36c8696972b03c40798024972714bc5b84b918be2184a5c7c4890b6a14942504b8d812e065c16281f89717065c0fc4b89891214a45b8465d97061c0231bc6370cb91b2e37586ca970f0c3c2564b5196a218625c2c21b04f118462f8861097071c0c37a465b8db2196a320c04302a2152c5af44af8dae19020f2c2e50645054e02184af03ca054a127c03102e204740a04245848a162c12741e3808605cc0f18150810300b40de8080816f02dc05a85a09703087c1494b7f8a8a021c040852100de0664286440d881a10542d04b7d805e03a403344b7891612dc2864b7b823a04fa5bcc489091a0c1a5bbc17302e207221cfc39f05d20c825bac121033d2cde59b8b73064e0c941ca82e506ed2dce19e833f06ed2cde1cf8b3696e317ec0c8850c96df15241ab850c96db02cc0644b6b816603a4064441f884a107c2d04b69808a0d0c0334b678bf60b425b2c48b0bf217642d04b6383822d8601680808c9f1bcc3274b5f82e2010c08e815496bb010c0b981568d231bc43484b5b8bee14942da860696b31bd431c86730db609e4276858289bb1374271858304f22d5e36f86eb0ced2d56381867296a7146c0d44b51968a09f25a7c21f04992d3608a81e70225127e244849e8d0f18dc3434b4b82762d26244830309492d1e2d785190bfd2d1638286758df219d2306c21704f109be2fb860c84db09bc030826c9687169428b85fe968316ac13485e8967f080429d82bb05be184c59ec68116771c0c3804b398b6e183259bc2e90651) (ReplayFast.packedGroup 6 0x133c31885f719da14341be837704de01b41848283062a2d9e074823b04e90c561fa8baf032a0b3a135c10f0c4601f429083570a862d9a03ec3570a420efc24584891a12163c2ca848b091e161c1df852106ae339c2a1856d062a09ac01f80a303ce043c0498109075633e4680807c84d7150c1df85210ada0c54245817f0b1e0d5c13583ae862b0d5c18a837c9a170cdc52e43159a160c540bf83570762188c247848919e618c42ce858704da0b44139829f074b03a412643158b1e16542458357074a028c0f3831501321bcc034837a9a170d5c1d783ab03ce188c16a4d09830613641a4837696cf2d9c08786230a1a07bc16a4d0780c601941394d05930a130c4bd4ceb99d6136267bc05d19ed340e02e805b04e9340629083bf0a8618741368d0119e215b2680c6f3008a060c1a184d90b7a30fc11884a499ff171c2d285e70dda1b9c36686330952136c2ff4cfb81ca09ca67ccaf5085d16361ab8ceb076212240228ce704da09cc2de805b01ca03a467c83190b1a164c2cf842e8b1b33ec2c685910a1a01cc0f786eb059e040c0cd8cfd817e009267dc42f0b2e14340f78c3d059d33e613685bd0de60c941bd84a5003a04ec5b04ceb89120d5c31186310bee16d42868ceb08ea107c14682d099ef016c1394cf182fe0d5c2fc86230c3a0ec40f38ce9062a1bcc1bd81b100d2143404c826b84d633be03182728de70cf4379431582fe01141ab8ce706320c5403380e5085e16242cf859b07ae33bc678830906f533d628681df059e2dc41084cf3837204fa678c41f0a1a0ec40d88ce899df011424484a1083e14342d0811f076201cc57a4ced8b6e16d4184837699d71bcc1bb4ce983ce028c10848418a2214644204ce7806600b41bd407d82fe01141ab82cf05aa17ec03e826b0a1a2e4c14682830522084461f8053194d09ae246859b064a11d41d88109085d01f60bf804500b2017c031833d042209ac1bd8b7103220a7410f807d03722e6412680b30531338610f8c7b853231ec14a4cc7832233846634ce581d6033a671c191052d33862c5829899bf089c14c4cdd80d603d266dc12916a5336603880f48caf195c3414cd784c6335610a822c99a705a45e24cd1852a0a5c2c985010c4d333e10b827a999b065c14d4ccb8b8a1852664cc3d0525331e29682a10c0d037e05c80de998b098c661c21504b533062df85a0997f016c0654cbd8a92177418f84b89977085436f4cb98b72181a65bc18d03f132d60c6850c996704ac1154cb182760932657c41f075d32b613385e899570a242d04ca997521432621c5bd1885329e61e829898e3152463840dd81c60372652c13b0941328e0a481da8d971b2c6154ca18baa05246158b85970a096264fc21f052932760ce8296969716ec5a54c9b8c8a1bd264cc06500c2113a64bc21b04f53256334858299270d5c23e4b9d82ea055a310c6210c3a2e745b84c9184020b7a647c3d707e9323617b83f09917087c1244c89850a03da643c13b190b14a42524c83831209f2640c68f0ced31fe0c8829298fb087c2d04c7b832e0b5263cc191170131de0cd819d175d31d60368b6098e704c40e44c71863e0eaa312c5d90a8e1892637c5190bfd31b660284968cbb19742ff4c6b8a9612e2634c2e50641319e2ff8bd304f531962a385d906820d3c25c4c6387ae0fc2630c30707e1317e0bb815098bb0bcc33f804698b71bac1d746a18d421b9217fc52705fe127a62cc19703f930262928c0898af01c404c4c558c661b9a629c17b04e5314607280dc989f03b42264c4d8b4e130c2f34c4b83f207ec0ca8154989303a40644c47832e0a4a622c0b70191310e09d824698230c0c1f84c098b6a127a601c07101352f2e29385bb0606127a5d8c0a5013d2e862a686f696ff14ac3024b3f8a560df259bc5b50a4a1812381c54d0c491be6051809e875b13fc1d646f385ca0c92378c10701e90fee2fa83fa8dd700fc62144df805a2dfa26ec4df09b91ba62f88b3e8dc7174c5e546d58bf21b52370c045166d12ae24384aa8db717ec608460d8bea183236cc48718051b5e2fc8c088da317e45d046c78be22ec213ec5f504f9125e24284968953121c254412d805204b2179c02b05e5035601c80d481a700e4069408b806e022a046c0370119052e01d814a85eb00ac17a4311807a0c42189c03d062518562f886148caf1be432b46c18df21b02322c7030c891a8638186c68cd71c0c335468d8dae1a3234ac6d70d411a2636b86948ca71b8c329464b8dc6192a334c6890cd113c636c84f08d1f1bac37446658dd6199233fc67f0d1d1af633f86d08d5b19fc35646a38cfe1a8a330c6bd0cc11a2e379868a8d771bc435d46518de219422c1c6e10b05191636d8582808f191402346438c86011a31ec63d008d18ee31d804696a30b0429d85f103162d4213cc5f504f109ee2fa827a84ff17d413f4b438bde2d0a30cc5f10c31114e2f984528933121424c4c0f8bf2303a605c48b181530ce1df8c32985f14846174be1831a2f825dac5f917692ef62fc8bbc9783153c5e046f78bf21bda0a9c17302a519060b886408103029c0404b398bee2ce20f2c04503c92e6e0c88b9a971b15445c64b978a722e5a5c0c5fb17010e7e022839e96f705c45bd4b6b805e2daa5b6c02f16d90546021815082ab010c0aa415980860562192c0450649)) (q (ReplayFast.packedGroup 6 0xc401681ce9433289416e8a1881c7038c05880ca99df122c244818319de136245ac52d116a161c13743a584da0e9413949fd82d2058c4fe493f927e250a6cbc0110096020a6b3c23d1acd36560bf8272936300ec01b89b09b0f01a404e4a139b0e287c0af8a129b0f05b40b18a0893930d046c349bb9392101c4dd4d9380c6019413a4bfb81aa2fec21e4d91816603326c4c6ab088136065b6804d1ad535760718d5c9aff099c44d4d75868a362245ac2a304da22d26b3c489091e35d245acd671afe22d41518d791356178c4cf4d7f916a35fc4d648b59afe359c151852d038206f413688b49af7085c1168ccf16f32d5433148b589fa122c6c088b5098622dc1348d7b0ada35f40318b78916b122445a87b104d227046b589e89aff0a8c244848b0a5a35fc26c806304ea161c30285631af535fe0c0818300c20a8c6bdcd7f1af62db44f449db807a00e44ed4d8f8b36161c1f84b7986e22de24a0c019019124fe244848b1282130c49f43958b1e166c245848d086210bc1ca83229b1b023c1d84d8b8916123c0aa4d89891212341848b7f16f1361e245848d08260c926c2c345060d238e459826311c535ae0178d6a8cff03a406742f5808e19fc17a427b8e0a19d413d4d839ade27dc4e6804d16d935c615a8d709b0328cc16e8a1e9aff27046bdc2dd1af535f64ff8495145135ee4df8b6d13cd35e64cc8d4d132935de05483ca8ca3194431d4d7582f605025fac60f17ee2fd26b9ca3505ba28826b8c2b91195086610c822c9adf27dc4e689ad1ad702cc0358b989acf0a8415185870a5a22e44868d6708ce1814245897d0c5e26142e682b50a6635ac30c4d678542243415188b9091625f42c78d671ad226146b6cba51ad71c1433a8cce9ad318bc5de4d67856223a26b2c5b504dd32962de8ca49ac711ac48044af895e10f26b0c4f309f607e26afc529093d237e07388de9abb02c40644d5b85ca0c22346c68d0d55108e21184290b4135660ba81549aaf02c407180e09aab047409e4b7f8b6e2dfa6a9c0a716c13546112819b0525317e25f8c5f0971353e252817d093d35360758b6c9a97029c055837a8abf157c2ab850c98e30d5c1df8c7099f333e43724d498a3e351e14f8cf49a8b122c2ee8cc09a87147c14f8cb899830f5c6604c958cba18422b9c12b192915c62b984f30ae11b8e24386e29a83153423c843288570c7c2ee842a9847173c6114d3f80d60a5a5b7c48b16dd34f65ea870d17212d262dd8b489a7718bc30346c18a2a09a409586c09a7305e410846a18bca1a842544d37844602dc1264d358a3e182a699cb9109d209e2698c66504591b1613486c49a5f147c30246f78a821bda696c6b70ca932561468215192934ae10a86449a5318bc3024d2784ce0ac460f8c07980e0b7a692c18904f12d2e2978b4a9a470c0c29384a504860fe2690c24307e51b0624c86c10bcd347e1eb844c8d831b043734d1d83a207340988193004933e659d8610994b14a465240d7803e006406b8cf89a1f01a40508b61010615fc04c838186ae15446874379870213e41bc4d1b844a066c14c401583060052673c4fb0a160df25e1c01f003603ea00ac015001a03b45e143b38b7a12921d6c3ad076519862a3862c8c87190c3308204919b0aec15982b711991936673864c9a330194030844c9a2f0d0c1934d158b0a16441fa4d138a9e0b2c3154d1189e613fc1be4d0f8a5e32d2686c0ed04e5342627c850b039134062968cf58b7209ba1b9c36b06e61432678c397013933ae05d806b051203ea673c6510295326e22e87f898db12741844b45817616824c5c49b0281241e0b8815092070fac06548df88360382444c0b3019521e6035808290b301dc07a483180b611322bfc0690142026a2bdc57b0afe209e5c8858d968a09e218ac17b027d0a3610a8263045509ae19b8bfe80fb150c1df835704d60ec403e85fb0bf2078e167809705a101f61df85430a42078c2b6818319f60d5c13583ab068601141d8807d19ce143403981ef062a1364146858d06fa0ddc05086f3104e33e22c6c61d059d0a36022835719ce0a34136858d0b7a187461e8c3e862b150c1df835704d60ec4290807d0a1a0eac0f1856d0686060c2608045063e0c6c267837d062a0dda413c18f16c1195e2df8baf07ed0c5603981ef014202645be852119ce0bc418483150c622ce40da8b60879b11ac4b2431583de01cc0c282af04c218bc13682c90b7e0fd41e68baf031e0c5441388591316223c28a8656904f20c441388538b4e25e2413c5e70dde209c34388891922214a418c5cb0b92237a413c6ed0dce301433a84970a2a20c45e88826908319143724315920e0c54486884111d225dc2eb821b17a212142d68b56908321e442188410caf08040d3865705bd0c562d28315120617242f389090dda144463649039082240c2ff86c38d86125a600c57d04f10c562d283150b92179c37386750c6609e4614821b11c90c562d2883f11b6255c63785cb0436121464d41e38a860efc1ab826b07620eac03e85210ac605fc0518ce9062a14340c78cf503c6187425d8cf0862b150c1df835704d630041d8426b877e150c290826b0ada05fc311807d06ae09cc02d8cf50bee18c2135c3570a420efc2a1818304d60ebc1a18ceb077e0d5c2a1826b075e0d0c02281830c4601f42908ce70636) (q (ReplayFast.packedGroup 6 0x21a737c135004939b61628e509cd7130409484a09cc7398c462826311e939a6022831d0049399e0548dec98b71404282850b18b539960e68dbf03e5398e1348267113d32de0e68dbf196d3986020803f0231397e1128e31053539761bc837d00662e7a36ec5f307a21b7244ec2691139396e139824a9a9f12946a7813c9cb31b3425649438b8a173c4a14e57832e0b1414d4e5586ae1484619806906f9394e035808498e701e407a48ff8a4615ba46cc18f18e5232646482b505622362464c8ff05722322728c1971701023e04783ac9c9f174459d8b55172213a45e84e4d98521bd45aa8b3b0b5a1444633827d0afa13a45c84e1b8b96386a725c03100ae00bc02a827304890e961d282469c9300940228e0e9c8f04c40934d25832207225bcce311a351b160958d2516f21b12722c201030e30da721c26305622c42720c263056e2c4271fc18b18522f4c5e84e3d82922e1471dc4c3185538e62ff86f516aa0ad42e88bd109d238ba71bc545031a081c29181f5049e072265cc6f509d232e271ac18d0a461432719c343064138c600d801f01e934fe042806d1a7d2f3e2968191179d38be32e8b909a4b085c6924e2184ca172c2f34ca78bf6329a664c5fb19911a36199868c98bb0cb462e4003807a000a360c5b10d8133b62958cec987b17ec61e4c3f808a30fa69ec5d11a7937962e28de49ac7358c48240d780aa035a06ec0b101b9348e2de8d228af713942bd4e1f84363882707c5471c3d31362e38c4c81c3039c0704dd582fa37526d3c17d1c1d262e0be898a8caf031432b490381d6240a6d1c3491b4d12d60bb84b48dc714d43714cc78542331a679c17919e512ae2e684aa8db3173436c46d78bb61b5a368c5410da101a60348da29b3b028c6ce4d5b867a356a6c3c0a11b0d19862ec8660990f16f46434e2d8a562ce2634c33d18d1190608e864083cb0cf40f24b7b80622dea715c551012e07f269ec2bf1a7a1c02710c189057e09e270fc5d918bd37f61118dfc9c37099c2f346c58b561b126bdc62f16b5301e1598c071a0132e65aa827885ff135417f450f9c52143c65c88ab0b46388447e894d1c3e25442a085850da20abc1348d7a8a1f387c4a8862f0a1e181265cce1f12a2386c2878e23129e18bc1518cb89c4717f47144e219c52386c0c88e1f12a2143c150862f179e0b243fe4e1f9c4623f470f82b51c41388e7118e299bc62512711ce1b09b60a844a68e290b8a2e44383870d0cca1a1c1d38e23115538a615c88d49c47064428785ab04d20b7c0ff81c902520a3446a4e1b907a14644a78e230c5e25344a885c51c3621d43748e2784ce235270dc945107a14644a78e230c5e25444a685c50a2a252424485f70a36246c26d84e31c4a23f40cb8df7125611b470d87070e0a199435884e309b6171471288fd09c2114c2bb85811aca0a7c45582690459389615a8d3d04f9388e41e85151292146459b894e9c4338742e888d49c3f086c46a4e1b9c36184270ec4db09c6209a70dc46d128903e60bf80f89c33152c25e4e1782f204f2070c41d01c1385636e866d04b1090607480cf048208fa709c0a9010d37561a48dd487d30fa41f785a080eb028c04e8d9d00e938460bb84b309b1300e052839b020a300a707c49d02813836291856c9c17029c6f64e098a02142c1da4e0789e614040e44e05814a0272701c07900ee1432700c5bb168937fe03c836083a302a40e84dfd844200926fdc023027d241e08e89069bf302941e54df78a860d5c6fac5210a1937ce10b8d0116f208b2346c68d05e537c62ed8c0e98fb17ec63e46278a9e0b2c3134def84d230a462a8c4c8dd7078405186ea90630cfc19141fb80be20c20f9c1fb0a0207ca6b2c5251ac904ce09981268613123424483089bdb01ac5b04deb928a37a6231896a9bcf2524267894a9bcb169464a4de388be11644a74de1819635140644ddf978a1aac21f4b458a3a128205ec0bd16892d262938b489bbb06cc2864ddb86e6020a56fcac301662b7a6ecc34100cd07461b88082838f071c27d81d09baf039c20d844c8caf0064009800b003e195a6eac49d09b1374e28e849e9ba300645b0468d8d1a10f225ac4b502a9373e1a483089b9b0d0c1924dcb869e11326e4c2e5067a0c126e3c371079511261a384489b8b176c2398da09b870d041904dc1817203826dfc0690142020a6dec0b101c136ee2a6862a9b730d2c2264db78016004c0334db580120044033423f816e032a118c23f0462168206fc10101bd36ce173830698bb00f41718c5c9b63060c26c4daf847631226d6c0bd01f536ae11d8b6a9b5301b4037850c81bf105c06f4da7893a0c1a045c389011531b61a48c6c9aab05c46aa4c578206315a481c0b3120536962db860881bf039c06f4da381422d821cec3d708690e4e1c9839d0a191a4e19682e306220bcc34586929b4315343164d01856618325fcc2cb02a12e862d285fe923311cc5d044558ba20ae41318b3d17210e9e1518d00874311542318bf908ca24620f5c3a1074e14320f0c1e103d614320d5c10101bd068e0d184e30355126e24d824e99a700a401c833b19a51a260ae811b0259000e3448bc500060c426cfc3cb0a420dfa6cec07303c202726cdc02b06662f12609c1c9039e029c04149df880e277a502c071173127f64fe8c131409026603480989b33) (ReplayFast.packedGroup 6 0x1ca42d185a70a3e062469e82bf0436172c699866f07a6099c12c81470a6214cc29c8d2703fe1cb40dd8e1f17aa1c345eb825b0cf21964347846b080a17ac260856d077e0f3448f849f99b63a5a0ddc5390a663bb44998931099e127c18082fb03760c8470c472d9bce147c2b68949129624ac1df8dc88e530afc10d85cb1a66199478b8f190b960afc10d843b1a661a3c33783d30eb20a8c39687291e351d662e582bf043610ec699868f0cde0f4c3ae87591e37099c6568e1b04b6096419d8163080212ba78cce1f17aa1c345eb85cb057e086c21d8d330d1e19bc1e98267195a386c12d833b015f0ffc0578bfa9e2f09941164efd8a7211b430c446f8a7211bc30c454b84360afc77e44d1831a07da25ec4f909fe15aa0ddc5dd0a9612ea0d6c1ad0376143225cc53f09790c5e26885dd0a7e0c5c25c4cc384ca330a698c191042116f628e85bd1a613c5670e8e2e9e27154465a4f118a7e177426784b89e1f17ec14c859d1bed3bee29f8efa9e1b051c12c4e8b8a8e1764745422b8cca08aa66cc10519b13c2e18c82ee9e13010401f81109b9314742678dc89e0f0b0c77b4f05829219dc3378258879f0f441e789549b93372425e4f018c8a3c0277dc51d1df53c0e5af81f49e03198c1164eff9c0603ea413c2c10a76062c4134089811207f2275c4eb08a53bee267856a9d4b0d547524ef5812e0462779c50103990be617c82ee9dd7130c2554673831214643394ecf8b0e12245bd82468c83081c3204ea196562cbc2f18b189d2f16d42504e6f8bb61682694c51f1a51385665e895c9bd309a42e286e89a633a247374235846a1682695c5410c59328e0c38201194533d659d865499af146471c47a9976632423d2c0d1085d118615d8ef687a711841e946098b72182236ec4cf197916a604b81f287a70f4c767457b8a3e09ba21cc51f19e90f4e77f86dd1afe37a41e98efb0b8a0ae42d48ef5042a0a8421c8d310e0e1b1c5c88ba508ce14e472a892f17ee15ec49945a99df63bfc15c85c50be20f4c6f4852b0bee1b746bf826d0b5228945118ef51d421c1c5c8853b0a721e941e88d2b0cc6335a3d2c87b125e0d5c772457b8bba085415c85c50af634c4272870717211b761e98de90a56351a1e9c3d308b2241231dc543077e15b21e9cefb0b8a16a477f821b07a6116415a8955079e10ea1e9c3fd08b20f4a2bdc3d104ce17142f885a90dba385437381471dd6386a21dc5f11de50f4e10d8267056a17142f885a90f4a1ea474b857b1c9e1b946568e1b087605b431d86491a6619bc36f825b07a6035277fc45911c13bf670e8e389df710e422c896c9df3025c6194ef78a762e42682cd0513013ac61df8eb11d0d3bb629d8eec9dcf3b9c3f94ef588b222c2774c52b1dd134ce33b8d329de715ec2c186df17aa34ce3838d328af713b42bd467d8cfa114a778c2bb10cd3bbe08c811500e20272776c53910e53b9e15a880c9dcb15145dd4ee388da23e271ac5451c6937a61f08de31bd13b7e1a3844e98170acc4434b1b8bf2153c5dd462988ee18a2518cd310df528be2608c0b12fd10e677285411dc62c6c22c8d7f04da16a41f08edf11622384223895519ae0f3c21c8663145e28c46954b1b88b20f8440088b11dce1b5c13482cb088e255413688e108720ac458d4ee388c63b942908ee91dc53bae2608c0a9dd316e43024ee78b5221ec45882691be53b96231862f1dc70f846f1896a9d5b3ab414d4ee18516143276fc8011db6241272ac3bf1ca93b76267856c9db7176c23b84329d0f14841df8e869773150423c83bf17713b661df835706f53b5e088862302253b561658ed388f23682760c29f1d813b367668e989ccb380c7324e699cd2317a768c26711953b3e22c891e9d9b32046564ecb995a34ac3724ec9858e311a695c5cb1a5521062fa821b0b9621046564ec78a8e12e265ac52d116a32d275ec5db0a9e3af2762c4770c593b0e23c86609d7b11dc75e4e89806600c42524e6f9cde3a22760c2c71ca135fe1348d7e9d7f153c75ec2cb0c5932b62e58cac9d77012c0124eb98a3231bc1008187196e1bf2648c2b719213ade2a282d49d6b06e41224eb38b2e166c6fb4eb180d20eba741c18704023a0a757cda9010937266e4849e96b3099c70d82df098207fc2b644dd8bde0ac410d85d709ba2d642ff4ead83220ab2755c29b052e087c1564ea9843e395a753cbd318dd3a9629e84f0834b04a40d24ea38086011425f4ea1842a34c2328c0970759087612d825d043a00ec328814a816f02dc0664e9f8566062c13e4e9d8b7a0bfa24bc515092d3a6e5cf83769d330ac464b4e9784ce0ac416f86831d2b19d464b4e9389de09f2748c06b01f5399605e80fa996f19640d344eb89d61b7a320c18d1cca32dc32081c89c8f08847234e8f8a8e176425d4d318b5234c2723c18f1c8d0fee1aa83fa9d1b06540a78126838f00c401681c69d17051c25d4e89876612841a483049d0f0d5c1be4cb18b7a32c265dc5cb19753a162ee8c0a9d07146c0d34e8180c2016c1084e7f82fe0842173c2e706c12b3e56683e5159d39f607488889cf7064410f829d053131e614e8c7891e70d5422948c3913a230c13188f2913b099c44e437586da0dd42864ccd858e333273cc2a1032214b414c858b04dd39de6d480829ceb19ac3724e73982601ac0e74e71814e)))) (q (q (ReplayFast.packedGroup 6 0x23a44c288830d7e073c29d853f099e241c22a8b8918121c0474284b903fe0c0417d8321071e39aa35fc88311d225f40a486bf15f1124624882a11e39251e16289468923202479184911e3e22e4474826d04c6372473e8883058a38da73ecf231e3e22e473e85b10a5a23a44c28f1f1172182c5d681cf0e0e04a4332828c9e4723a42488f1f117209b440482c91c8238dc4414e7d9e463c7c45c8e7d1c5a18c4474826d04c62c62791cf1f117206443dc87b711d209b41318a251e462f6c1498f2585922022791c541172539f678f85fb1cfa162c2c9859d016e32c273ecf1f03220a646c88cb19e3e22e4474826d04c62b22621c29d1cf6087c6588c43169639f2790c06b00493c7e78d83a713053c764c18f1b88be25a230cc53b0576186278ac45d124938762e888e899730ad470e8f15197217fa78cc11500e204626c6c5b9006200bc12543c18782363272dc5b900ae00c401780551cb509062dc824704820932394c3570e513c4e1648d2a8d7f2ddc0ab45b98d7e16e2783c4c30dc51a862c084528b7f172418785350d4116e62df85b91c513c1629f8c5e9df7047c0cf46bf87a61afa772c50b06ed1a8626186a0980323f400388d487570c641d5495385721b1a4a3c883175a23a2274c6170c2a13a460046bf92a616fc2318946892f1afc24b4e4d89b215c2703c5231c0e15ba4b9c2b51c99254e4a985b912e5254e2dc85bf08b2117c4a9494788be251a76ec4790e051ea63d48c6e9db3148470f442b857210aa767c53908da1842766c3ab1d8f0d04192439987321432753c5bb177d3a6e13485ab0bcd3a562e286109ceb2cec2304e6b8ada15c428f863083bb05cc09081dd02a134860de8e0a977f16ac332868f051a39ac4984b9b8542385258fc2db163d1f0e20c83ac8f7f1484318856a8d2f0d5c1df83768d13087c2fd81971cda0a6470180f48c9f0214729819d053118f600c805b0191073e0c888b50542147c2fd8b9b1826073c275c5551b5112a616a8b8086cf148472b859d17b6387a115c22b0df5097e1df8543177d080e5a483031a41046e08d800704be261a08dc4eb0b4e16ac74a8e750a3e16dc13382b1000e086c2e587bf0f821f0c3e28851117a25ec0c48d27183e080c10086790cee1a5c32c86cd0cde1a3c12c8e971252146c5a981290d12046c5c784a50c9e1304178863d0bd60cbc19b836709513a5e28f8e2d16fe2f2c5a483031a46158409a83db1d3539d674a800709d616ac45e82a31c2913ae00384eb12d9097e2d282670562086c1e985cb1c9e2f4433686830dce097c12d825905be386c0af833b1cea3a5a275c2670562086c1e985f50b96325c33b867b1d9a19bc347863504be096c12c8e1b0676058c74b83d5080a13aa74bcbfb000212ba74ac0071d130f4c4a84e758802137272fcea7183d393e2d28cad0dce2f4633a863317a2138c2ff411b82ba046a710c59d1d9d387e2fd8ee499b7066c72f40d7809a035a65ac51d19b511be2e7846e8c53176c3144c358a423b625e7c5f7196918861508bce89cf17ec310436789ce0d9a5ebc4cf1795028e77780a3023125c610d8f05184d25be1a583ca90a7176476344ed80d21bcc76c427f8d661ae436f8bd509da09fa394c3bf075514962928e8889cb133c25143cd80b60f2a096c18b04f1001e1e984e5057e172c1e68b910a622e945eb821b04ce001c4a5894508d624f436e85dd063e32f44a484bf0982169c0a38e1b1cea0962003c00708a204b22c1c33b17f5139609683cd057e172c5c88539000e24ac228c5b70af504b639482bf0b960f345c884e5174a2f5c307821b0bea18c4096884f12fe25ac60f8d2717aa07fc2288efb10a6160a394c12d0b960f3478382bf174a2f5c3078631186a38842d3896f08d625fc394897892df25c443f8e1f12dd38861e68bd7057e172c10d8e2108a210ea710c12d12d5387e1038efa9c3307dc1674e158a5a2ce21e6c2bf0799379e0c781509b9318c458c4da785ca0c1a6afc5bb1abd34ce2a183ae99b714fc76e4ca98a8632a212fc03b0072097a32fc5bf07e20fd417e865e92eb04746d349318b563882440c68f1a651d762fb8f128eb30b3c08b472d868e0fe2394c4cf1c291c0629f8dc88cbf031c033465385e20fe2215c267163d001e00382bf0b96086c4138d33025a19bc44282671c9e0964340814705be07fc21589370aa2194c427818d0e5a202a215c2bf0855194e003827703420aaa326c26704b5152e0c68545040e07d224fcbd50e1a19ec31a83d508d61864102c4e708a506ee217814b8bba0792096c5cb0b4a152a08dc11b0c9a04b2003c1bb0e5216ac15f821b0b9634cc3378827093e150c3ac82a3102e099c727825b04b21a040a387d705be025c0ff815f03ee08140c2865f0e0234f4325865317aa14cc422870d02962f5c003846b01a91d662a185cb0436207c42d818d040e099c12c81470fca1cb604b81f6893f06ec15f85cb093e0a8c215883a893f1ca42d582bf0b96229c215c53917220f3674a870483770afc10d85cb1a6619bc1e987290b46169c1338259028e387c5ea870d17ae349c0ff84670cf219640c48d3d0a7214cc298851f0d1e209c39681bb079a1d64215856d197a0efc4ab849f123910ae26084cf0bd610dc215475992ce201c440809718661174491442b92ea255c1eb842a879b) (q (ReplayFast.packedGroup 6 0x5244c489930b5a1ea442b481184c604ac4ff47cf8e9e074c245848f02b227923a7c48b091e074c0ac874f141e0a14506474f83a6122c3a781490f9e37bc4084d8f83a619fc2458d8f0e9e05243e78e1d1bde0b5450d4e1d93ce122c0a4867f0402215c6ecce7b1182098c4f44d8f8916123c0e981591412122c24781d302b219fc16e8a0a99df35ac0258dec982f275c12a8a0c9323264447a8149112119fe683826d0cfe0c2460b8489091a0c1c7168cef09fa166c27a858704760fd4686817f0ada0dc44ca4c1799de13f427a8c170c6215a260bc489091a19fc60b8347060e1f140198cef09fa0f2407c87be982f19fc6778c1704e6341c6ec83089a17342c19d833914b1342e6858a5e9ab3122c2478d5894c313f428184f50792352c2b6467f99be19fa4e6c26f0c6119fe67784f50b0e298433f80ed04e60194318844f1c3a09ba3e8cdef1cad19fe6778a3919de363c33f89cc8e9f1dec3e881490e9d38762cd858707f208ec136467f847619fa503ca61149a12545034def81e203cc5cc4b95820e0a623a6c5050b3a123c246874d10c21d3c158886b172a0a6a6ecc59b0b0e03a41fa4dc99b6a2d826bdc34f1a0935d627e84f50ad615bc6b98d6d83062ab2682c1810c2534062b38d7499bf12242458d04999b12242478ae29963140c24484f5091a0df41834c5584d2301a610c05f078e020a60bc4fd09121234032817f0f7e0c1a604c4890916060c1a484d8911b1454449888d11222e8462a8c4c97c7123c2468bc780a63aea5c4c9e705ba27a25c3c5c71bdd2d6e2b18a34966b0d3c3094b3380ae014c1084b3180be017430944a79416129c5154b1b86e20c1a580c3eb16012c266108c28960701a40fb4b01868e0c2257dc489091e06dc571c179027d281605c8a049437289c16e8a1a955f3a240d14aad869a184a4c2c34b089d260e1a58be292fb0f4c0d149778a322e824b8cead052925a673a86e488970f5c225495b955a0e2c598494d966a2ccc1c38aae926b150c022803f06ae2f1a486c5391d2923ce02680510899237e2a385d91d45106e1a088df0836008419046c78a320aec77b8201030e1b1a21ac041008a10d2474c083010e148c6d448b985b62c8a441c0451bb11b260a484e90d9219d4613484d86ae0bdc78548098a5a09ba044c14701111c0668086391c891b4e5ce8b0083b714dc0ed46bf858216ce29d8578893f173c24f43d18be60f442d98f008ca30a84305454987aa23ca0d1c1a312d113a62e986d2892317544b841a38e02068c22f89831c5a3c520d1c1a3121a1afc4c282b509d2256c4bb897d0bba124445c8ccf0cee2f54337870d129a3bf449a831f0a9212fc0a38c1b11d112464bb897d0d7e261422f89830546213470e84e912b6068c48686bf130a0ad46418bd50e1a3bf449a8cbd063e16e422f89830a3e18142b0849108c2119c4048651110525de0d1890d0d7e261422f89830a6617344bb82a3109a0624712497791721afc4c281a3121a0ad46b6494d8d7e38744c2494786be024c1da44e98d7e2614274863503462434492c2b508d6173c1ea8453093e3a4a35fcf150d7e1c0622c894c8d7f117c4c186af8c5e2dfa309c48b091213622c6c5ad1c7115e630986af0af21632357cb910aea184a274c67b0346243474c88e88923068c48682b5092112ee31a870b0d722f5415a84e8897312fc25d82e91c65076e15e8c270292305c0ed429782fa04fa0e7c22503360a6a0d1c2971012068c16284b91cae087c13688e91172098c57141a3839e2134441820103461afc4c2853b11d21c0414f86ae8f7336a40404701930a174429d81cf109a08040c38297130614645c886c7996e1c2235fc1a30d7e0a7c78e46bf917209b447488090592073c426888304020a5c1318b030d7e17644be8b5d15f51afe13186d1130616bc3d441a39106073c4268201101212e414b88e903460b2414a8b09043e3a045e48e411171068e47481cf109a08044c2853b03461abe22a88b8834712e410f82950b72261440488e90ba2073c4268201128e1ba438482610cb2091c09481a2897325a425c89851e4a12e44c286af0b0a117c69489828d5f117c4c184b90da2261225cc4b908da24d423381cf08ba395449244b9852e124438387050cca1ac425c893506aa1164229894d08be11742bb858113062494716829f117223a4131822c8973073c2fd87b908be116422e8983129a249471685b706ae0a2c7598df70a863a1c72a8eb11ad627241fa44918d8e23a2102cb3b0d5e0f54235820518450a5e47482b9130a12444418969052e22e4760845f13050a5e4748809057226142488883052e073c114826d055a12e43178d128973202415c89850922220c14b81cf04520ab425c8ccd01e6098c2a78197055e04140fc8d530d7d1b4e29a8b868d7f18bc54844b98f721edc15c898512d2124444182970b261674369860316362f6c78a42978922220c0cb82af039e0a5c72888e904da22e413182b9130a20242a78bb701e604140fc8d53150d124615b88e8839f3c6c4c182a1039e23a42488977057235ec4c241cf839e3c7c45c826311d1073e78d898305423c7c0e7826d1621073e78d898305423c7c0c881cf124a38b4658838f819a364466f41cf9e3e0d8c136849112ee3c6c4c182a116b616d42948f1f1172064440482c9058a) (ReplayFast.packedGroup 6 0x178c0d1481183062df2407c4f509fa15a4682856e8feb29741c38a548fe3140c27a837c8fd3166c244848d0b0e0c2c3bdc77b060d1f8628885ad174d1f66497845f126d1f2e244848d068a2c6a38cc7190f43296c1c38a52894f010405c84a68ef70d1c1fa47798b361224246858707ea373a3a7c30900c6032a3a6c91708ba24ba38cc3890716293a249c58f0b3601040228430886b334c6c4440981d636e21dac1a3086a0ed45268623147e10242b184928813292c21a8a4d081218bc3a6449781622e6221ac7190346050c20483b50a06166c27a858708be117424b8de30e6e0fc41bb843503ca35b44ec8a1114520954475449789820ed42338503091213d42458587116a18142b083771242248c41a85a7092e2f3238cc1a30812292c38c874d8912122c22f897f0e73130c4bc473788be1cda38cc9a5116a13f438c8e711c2639aa38cc8b5138e13d42c3860504de140c1bb8a610e311cde22e89268e33159c5b08a1d00320b746d78a28886b037c4f74409938e102445a89ef19de2692204c7ab138e140c27a896b08ca247c1bf8d6b13dd0ed64f785030b3629244e3858f09fa02cc36d89a51ad601ac0208045186210d407d89d9076a10cc2048bf70f411b6e01f888c8cff10f41e9843e894f123c246802d1e41124e16d8a1c88130ff4245848d080a10245238ec714890b5e0fe898d03f107960bb8aac8287050c0f28857131a224a0f2c493055e13f428284a70db61f840fe873705ae1d3c33f859d03ca1c643f4829b04c628144ea825714151cde27e8505007e010c0fe46db89261d3c36d82d7028619fc15888a304c60aa451246db894e124c157874d05ae050c282859d05261f4460e82ac894f1d3c15b849285af1d3c24982b705ae124c157874d0fc10b5e24982af09fa141424582d716be07d41038ccc85af19fc0a18493055e13f428282d7040e07d442b88c110410b5e33f859d0b0e092c123814309260abc27e850505ae010c4c681f9111a0a6c15542d78cfe16742c3824b048e050c24982af09fa14140fa81fd007e1b6a0f2c2b10fe9050e0a1874f0926079412882d7142a263451041e5828619fc51a4143916a1d3c24982af0cfe1674244848b0ef21dec0a18d8d053e242c48982b70fea21ac39b81e515f602420f2c50509161ce44c685631c5628cc25381e51af91ce627e8505118e07e239bc779116a1dec0a1829f0e9e099c48a4143916a050c3a78493056e21720a1c7790cfe16740a188c511461f443f44143891e22d424481430ef21fc4282859d09260abc14d874f0cfe1f2c40887390fb21cdc6f747cb89121f2c3e8880e8fe31d3c33f848912262044419477b8e9e124c157867f0a0a1674244848f0526244c41982b710d61dec0a1881111451dee27e85050b3a161c7108247199a07d23bcc49305621d3e40e8493055e13f428287f1131a1de443081fd0ef619fc1038829199a224424488ef0cfe16742c382470e9d2246666859d0b0e264c2ce86db911a1b6c155481d8fe220742b187f1116a124c15784fd0a0a26343bc886103fa01a44d7481d903a1fc445a8493055e13f4282898d0ef221840fe80691359207624588f10912207447747f1891623c424488ef092619fc3f8881d104328cc16b8a1e8fe3124c15784fd0a0a215c0fa88610ef31de43bd8493055e14142ce88cd053637bc3f84493892623b240ec4c311e91d3e60a889e8927207424988210e9e24ec47d474f931223ec4c6874f0cfe28d44e78a1504ce00bc12a89911121264e12582ac932327843e880dc931b122c247817302a91f463e8804309fa14141628be50fa1262641086309277081c15548fb904219fc3188d72918f01a44cf47d18b3a1f42462cd8d0ecd230626088928123141427e8c390b361674245848f091a2d7c12181f703ea0b440488109020633f2449c63109fa13d42b5488d805e123c246807101660092445c285055120763a78893104220741338890903b2074244888b0916223242ec81d0912222c33f848f0286204442e489391261d3c249867f053a21741318a27050a27a2449c74f1042224c244888b0a2216b4435821b18cd208641088bf84ce068a410c49310420a7c33f84fd091213d451388bf118228cc2b5856915f634046be891302362632460c8bf053e215c167867f09fa140c28288c1136607dc2b28d05145a0d0c1d78a2b070e23ec08d893a9183079c6b948bf853e0b3c45a867f09fa141466f8a3310ae158c4624821891222d433f848f028620844ff874f117a22fc460867f19be28ca460c8b50cfe13f4282885711822316581899e918319fc5ad48bf911604ac40e482184c6208242bc48b091e1f3e0bb8154892719fc5128a370926161c45a867f0b3a398c42b8246892719fc512849304c619fc3e78a251043099c46247cf8b3a141414c8a251182122c2c38d8d048e09246f78b5f0f9d124e24989d705a203fc4f54493931219fc51285050b3a122427a848b091e161c12a8a0d02aa2d7c0bb8b77048e280451c8821117e231c45184931cbd262633f8263144923060208043182d215e6668a188f9f037460b474f8916123c0e981590e9e0b3c507867f1322289a3a7c67f09161d3c3e781491bb21d3c6c7859d0a0a0a6457d87cf0292122c244898903a619fc42b881111820a7c4c9899184ce26424c9c48b0912))) (q (ReplayFast.packedGroup 6 0xc4019830d07661cac725829d0b6a138c26d85110f0234f43b945b5808e1dfc35f818b0e9116ce0c585b284e3118c35e82711042146402386d9043e363413085b50e821e3c10082bb161116d6023802d006630d42da87490a761b7e6f281a28db31dfc28c81890d7f1afc36c4579858215e236cc047005a00cc3a08c25186a15e429c87428d8b1d2c39f873d0b5a335a138c5b90f0e09c43cc85ad008e1d1410082bb0ce62c243be8261043e363235ec463008e1af43a287550a76080422a876c8d7b1d6c41080470b5e1af43a58c6f02561bec332828d0e791af65a386f516762eb43c48b470dea2cec0168033186a068c3b585b51219144e3aa88210ebd1396023802d00663bdc5c887410a7230d43a14457806200cc272430d8a42148c3914271806200cc29384a484572cf430b40478f960c3413885130b4a1b1402384570eda001c3be84990eaa2d1c0958265042a08aa22bc6bd04e2115c3b746bd8a26099c289804704e21f2c61486fb0d1e17c42e286c5090a1af42d285e907c61b7c10986d91b1a115c3ab46d980aa015c13943e380aa00bc019805707c609cc56646bd968e099410a8a30899b0f4c3cc421d8a3a128a023c7cb04e2144c36285a518de1bfc34386fb0d1e19bc28c85c503a6009c36c82670572386c6568831174e0cec0b684cd043a1af401c80468db300c401987730a3a128c1d984c10f46179a362cc1d061a25f43924513861a12ae3ce84590f5909c6255897d0a4a0c343e58055005a00c402b879d0f321db4003877d09321d541388265183a1c940958a7e89e30ad436244ab861a1e7c1e987d2861b0c3438887888933087c72d430d8f4e1ebc28981a30b4e1f2c2e284850e2217c4004800f06a6217421b830d0b6a0d843c98539121a116c38487070f76151428f84f10d1e17dc0c285e50a1a130c24587b2861b015402c87af0346217422683d7086e144c2d387cb0b8a22342f286ed0dca30143668b3b0932116c3dd85b7061a1ecc24585dd0ee23074003872b0efe04ac63e875a861b1f2c5e68ba50db212ac23382af061a051c3a78714911b13042618cbd0f652176017803307e51ebe41087ae90630ae413382de8e231f2c60e81a3005a00cc61a883100622d243dd87110f2614e42da8de490630154017803300b216dc41847cb8e9a1f2c3e0483380aa00bc019805910630fcc68f83f8904300c401985bb0a3a129240ec48517dd1fd61558e4a8f971f2c38a47e987ae0fe23e5c055005e00cc02c8ebd089a0fca3e3c7a30ec6098c3ba47a384ce09a43a847a1805e00cc2dc8d8d0f2b167c1fc47918b0a16441fc477984d22b3a3a7c0971c1238aa3a6c97d0f291c4e3c085250f091c4628885190e5d1ade24286b70caa30da2dac7a708da1e4a292c5b50a491ab6021803f0a1613fc0fe46a3867a369a32fc0f1044e395a2f1c05d00c225045b044cb99ca16e411f44c58bee17ec15444a787ce0fb42d044939bc637aa220c29301f510d622f8964835735b40d543878b1e166c1c38430876b00d417883958a0613d41bf4387867e0e52195c48b091a20c2185c2e306210c264df8d6b13cd06ae2b08d72806b0ed401a8b01061206ac4df84f509fa0b744e08c090ad90c261da803516021f2c4ca41ab876a00d45808995035634844e241ab876a00d458089bc818712242478a1319e627f201ac59b0b0e0ed4061834506120fd401a8999134236ac4cf81ab0aca0b744ce41ab933e26ac40e89ac818700d44d583b50912123427a80350a060df4183833d06920cac032830b07c21fa40618489091e269c01e838710b9030e1da8489091a13d401a850306fa0c1c19e834906560194031805106160f843f480331ade030c0b781691336359c4cf40c387fa06ac244848f018620cc1c3c141048626820d5cdbd13b5030e5e286ab0882030c4f58b670bc5030e36d89a707fa13d4281837d080e100c06181ab132d030e28184fd075e26dc3d0874c806b0ed42cd8587006a0fd4184805f00a212246ad87790f9600cc6b789bd1396166c2c383f51a16163c244848b094e37b421889db116a030c49f846312c2258c3d184c50986377a061c9bb139500d60618779076a1f2c27e8503086a1b6c44484a71ad60f8402284931b2e0ebc1b18035137220843fa8790806b01142538d0b070e00d435186ad077a296452789dd080e10f201ac0350912132c26184c70e22011a265c0350912122c3e387130996011a1c3c0451a16197c35186ad088229644da8a51070e0eda32fc4fd008600d468584f50ada12242478cf31a4227f40238029140110d621a826d086a08ec4f544978082125a21ac4350ef20ed43e584fd0b3a122427a848f0b0e15b46798247010206f400c8e710e9e0d8c1f0888c886b1de406183b5019e032400c87cb006613f4282848909ea123c2b68435010233cc6a982fd182510d600c801309fa13d42b68d53014e083403340c3876a1f2c3bc8d0b0066166c244848f091a161c0318061009a016c18483070cbe0f841fa80c31aba31246c08141086922364fa89f30bc62fb221ac3b50066360c2f189f513c610d44e9486b866e0edc354843c8ef30ed41a487790c26013c0c181811ad62e22430c04f0c25217641989ad1356266c0b484ae906700a44cd48299296130c4a4482194be277c52a45e393ea27dc2f189e8903b) (q (ReplayFast.packedGroup 6 0xc2e196830a805b0d7c01643dd87ba2132272c5b91915138e2dc8c7c848f16e4123424d8b720932124c5b90491136e2dc85c089a716e44c544cd8b563b2a265ce030de112be1ab8eb0895713ec62d44a78baa38f2251c5f31d49126e2d58cba893300ac62e44918b7234da231c5b909350f8e0dc8e0a87970b6458c43b38b9e32e219dc7ab08ba1e32186c4f309f20eba166c3490606136204cc25f185e0efc29083570a86123424580351b9a0bc41d78c351a96026413ec20700d109e612f8c2f03020efc290854306ae3a1c1bb80a705e200d45d18e1f0421099615582ad0512092e2dc824a813f134c5c1409b9876027c04d83cb00e615146fa421d81d6129c26541c787d603ac76f412b8bf6087c6a24095812e15441628c5880b303ac1f384ca80af1a3c33785cb04ca24c412c84c11d150156004859917b62eea029c21504ca09c2023c01d004203ea019c2dd163d00c60528cf0805f16e4111824c805b066404a807a804f065c0fa400f801201045fe400d984e2f4c5a14009808e1d24006800f0062003c0068033001200bc3908c870f0200b461486ff0d0e1bec347866f0dea1e0c2d684850e1e17bc0138e5b0ed2084c2e582670c9a096470d8cad0c8a0b7c0af833b08020f8c257400f805a002402a803300ae0acc0078c8700a6396c1398213025a2f5437f8c290f421332029c00f0066002464387c9005a38fc3ba400f801a002400787f4805f003401782b300630adc3b4402f805e0804016800d00621e04584876904ce1e0a018c02f030e0804016851900622e8461487c88063002437a86ff16aa1a1c13c82df042609846c6402f806200cc004851d0765003624c8009805e1d8c007802f0eca169400480530df61a3c0064053805e003c3b28c2908c6144a006ce1b0ea100260178763005e130402c875f00121d9c023800d00ae130c1668760805f015402b827500a600243ea8269001e00bc3188ad280b300c4019821c80a700b43db85af04d2014c61486fb0cca1a3c02c84c10bce15f4116405984d2014c61486fb0d1e313418687b280a70154029805700b213943a6402d8f76003e0078d350c5e071a007c1c70c5e00b414f81c7008e003400780590256151c2ec862517b209f462f412b8256149402b805909b1115e1588490825700b402382a3166604ac0e3430d808e003402b82cd82a23a3a161c6050a5a0a9213ec2cd1dba11dc19041db8316076a016c1c70c5e015c02a82750f8e00b454842718b6232ca0e3c0090f8106a62c28d288257147c2a0856a8093145435b400b8b722d3a004c00b08ae0024100812b0b8a11843868687009220c43bb404988ae0aec005812b0b8a118438286750092002429281a90ebe392c14f8c830e2506a622b800b0256171423087090a2a061c1008cb68257012422b800b057600242da84610e0a19d43e987631c960a7c64187828093002c0d080471666115c10082bb030e14ec00485f1006237a402485cd0fa617dc292851f0f921f3428a87010256122c29f86b70f062bbc578835105061432024c457001637a400484610e12196472287d30a4a1f22005c4570012002c024851f1c9606a439581c71b3207fc0c882c28353002c22b8e4b03521c7439982170b8a209a0d4c00b038e392c0d481ff08ae002c72587c7180d012639a87d3038e148c0ff8d991c9606443b28c550f09002e004800b0e6a1f4c2918457001200b401885c500921e140c8829d03961d9415d846103fe09a459e40498b8a115c160818b1dee1c1433a827c8017015402c800b0e560a8402486011066113c138875b08ae085c41385c5095509c602b805504ea00bc01987830ea61de43be40498542115c02481ff04e20b0e3c187530b8a09a415d8b3d1ded09c622b853b031634f40d48217104e17143ba41a988ae062c29d82708093147c22b853b005a00c40e58c0d030a130402481a904e31d8c2e28e248353115c10b88270aea37cc01782dd158d012622b80090f061c4c3a985c50b4e09a44b485e68017115c29d82a3053e1c840c58d3d0e3d0026138851708c6011c00484e3001620843ce87450b8a14ec71782c30ed9002e00484a3008e002c39d871b0e9604ac2fe802d00620ab4540400b8946002c3978c290dea2cec5d6871e80170024231800b0a262d1c37a8b3b175a1dca005cc290dea2cec5d686fd0cb209c40c38517035204ac3a84009894609c41b1804700120c3400586c50e35002e251827106c6002418685170a76002c3978781030e15e2005c4a304e20d8c004830d0a2e16b40058c2d0e41002e2d6867318521bd459d8bad0ed10026024800b0012003c41085bc861b09c4023830d043e363413084db0e5e1ba42ba8eb889b70aec29d821f1b1a09842fd82710a2e118c2d687e1161238bc10085cf0e4a1cc46a28726894700bc01884a30b72136c14e8b4e89b7128c0198c8704e2145c02384db0e7e1e0429d82bb0b5a38bc2e8876889b700cc64382710a2e011c61285b30e96163439e44a388c6138c26d853b094609c428b8e2f0b8a16d62e8877489c716b42d7851289b709c4023830d88b61d1a138c46304e2136c18684a38576115e0238748861b0c3402380310066138c28887af0e8a1e64251845709821e6c5d287090d9a30ac3b644e590422fa2271c75b0b5e138c32e84e489c717140d144db84e2) (ReplayFast.packedGroup 6 0x31040ec49838dd60eba4b4c225044e0a1c35f49638a823b6a4b0c20d041e019a4adc119050a044a31dc5210c7504b6159812c8a9f09a43f241738a9e065c0b981fc83d3110c2228db483bf077c0f4850c91eb068c1e9891a9123068c1e987fc90631ecc10e45478b3a151a3d9c58b0f651e9e5ce88908b5b03c441841ed8a2216b203cc07901f501ce03981ec8e831e9c47a42d789fa0b5a394c17d0e811c46245871085f30d6417c44e78a861ca202cc59100b10a3e14784e68d6f177435b47eb856e0acc3f548039b52200a4a6c29f01ed250608c8e610172009249fc285059d24ee15180688e77161c39d486d90da117443d49318bb63b121cec4750bb63b4c084839c924b044420b8116922b0de404849138346145c55742d9820e00ce01982d9161d209e2fb82a1104d23ee1d6840f11eb140c27e83b0904f209c07d48f188ea0eb2477c415083a046246ec5fb1955234e2fd82890db21682466c87b08b221d2463c06b1bda0a8407d480390062d823d9c5990b3a1eca462c97f08be259a460c73310a107b60f68b748eeb07045b1805d027d07c63ba8b0505b62c720f7c2f1006a07c40f7837491471234245850309fa3b3244fc929123e11ac48e4893952a0d9454c450781c2044a27bc7c90f6613dc28383769123241c0ac8221048d22360598d4d043e03ea441c8031ccd199e4bd885111da260433388bc90bb1e4422347518ea2256c4a6485385560aa40e0824a909b21340768248909b0924629824c85870b0c2db82a885870b0c154483386960de23bdc77b0f2120c607982250049209e45a80bc900714bc0da850c85b30b6458347d18d9222122f6c58f0bd91be63e884650fa2117440141e783ce1be2410c1bd1ce11fee00e801b1b86383a3fbceab05551dbe143819d03361dba3fac357167d1f861558a6883b3076408947d586b601ea3e9c21f0c9d1f463fd845f0fed1f3668682488f97060c6864123897e383c0918b648f9313d428183768e9b16f43a682ee8eab354414a87548f8f0a1415542d78a0a0b5a3cfc5f9017a1e7c73240bf8b3a166c05f47c18cba09223ddcd0903920ec40c68c568b8f17242e585c711b9091612482450b3a070a3dbc0eb111100de01c80368f67087411b87928f5f2b0c16e8ac88f5b03b46c9844c8f4f27243a1417382e61cf23d1c0bd0f430a1477f41bf836206fc286479f859203d23cec06b016603ea279c4f31de51e6e2fc8e648f330d041934795868e0c1a3c9c0eb18891e3e330854f1e051e2613188d28bdb0dd43c845eb806a0d943c444b780d636b2190c5f91d1e214c19084b68aeb17ac2ba85ec8f1b370408c477585ba0b64586425795b22c4412b8af88387070c6ee42ef804a16d4177477381ce370201ec7750ee500de01e803681a7094c069478985ea266a3c3c02914c91e166bf81a28f07015c33b45798b0e15e23c0c58b0f291dfe27d8ee4817f02fc2d9477d9aaa357c127477987620eb41ae83248eef19842a78c4a8eeb0b7416d8aca8ee72b1416c8ac086430ba419042f58052125419a82f48ee31dc4568816915751dc60b3816f157904be097824a8edf16d41fc80bf0e991db601f80a100cd1b0e0bc817f049516b661485ad0d851dae0bd824c8ed317745af4037806e2a9a175c2eb07f1076675f809c83ab07540ec8aa08d2f148434b47318e6222f23b3c3411bad1d96073844c8ec717e423f47618c4618c23afc5510c611d6e2df84808a4f39c45b085271b511d5e0b981508eab3274012475395360d9454b4751929a0e241c28aaa8e9f02a4474474d85ee00923a5c5d90da11d262de8b928e8f35042a6858f174501562ce8054846b16e411a46cb8d962eb23a2c0b319b91bc601f86f0827b047c09e47438a0613f41d74741893a37ec6d1434981520d146e341ad823a054c0218349093a2dec0d685bd1b650ece10b85af07651cfe25d89248e7b048c0aa473b89ea1812399c73310891cde43b846b10f51cd610b821511951cce235883e8e6322c423588ae85830afc6058910857f3bc416082bf10bd1cb65fb872c8e5f36d46db80fa8e5b2fd44b6472b89823a6a393c5a107e21c9617880348e472d046408cce852b089c07882948e4305f40c1824a8e3f1cb41fa4133831e04ca38ec10d01b91c6e0c68de68e2b36a46ed40918e6e247c1b1846501211c4e14c8d1b0b3a089c35f444981d60fac224439782f2091a19fc33f072e37e2388c5f70a7e147c28644b389662d7a17dc2fb018a0092387c35905dd1c06010802305de16d40654529810a021c00c8cbe88df0ae4237413b8a52064414e8e7b0276310c73940918e6e25aa004c0090121125e00484968de300244c146ed80121f4236cc0091bdd1b16004888286cf00241b346bf801232a235ec0091d2d1ade0048e688ce70024724465d801237f207cc00901f1194e0048d6e8c9b002463b46458012329a2fec009199117560048af489cf002427345cd801230f2176c00905d917060048bda8b7f00245d445bd80122e7a2dac009175d16ce0048b988b6300245b4402580120092033c00900cd163600485231a3915f62a08eb68af3166c32980348aa317e47374547801216641138225032232a206cc0d9023114962d385be8a2f0f4c60045138b961932257c543095d12ae28484aa80b3165c02c44b989fe12e21e0c3570781))))) (q (q (q (ReplayFast.packedGroup 6 0x26cc4df846b0236236a069c047178623ec223818913ee147c2db81fb11e618142b380d31d0e3974059897281a7147c22385b70c0a158c2aa856713ee17dc0fd88f30e320e0c375810501be1d047018eff1b5a02b4059871f14d629b453880f905820ce40e983bb0d3e1a6c3258647011a2a7c0698aa28dd7011c5e1851f0bee1bac45182c11dfe02cc5354719808e17dc23d872d1b8629bc48180b3112603ec77f891700e21c644db46eb812e250477a8767128d18e674685de831323ec28f84470b6e17dc0fd81a3086e24a4157810702061bac2a18c33069e21e422680ed01d615e45378eff0f4626fc44f80bb0b861c8c39883a704962304094818916a618e464146eb91f6147c22385b703f624a408385f70e5a274c50889b514de06d44f986eb0bd9274e0fd8929020e1cb40d1887912de29bc48188930e2524a647d851f0bee111c0fd8bc3008e24a4508857912e6150c7438357100525ce2db85f708f61cb44da8a6f00d606d44f989410bda15146c3492991f6147c0fd887912e6150c1a7844d01d624a24b9c1fb10f2346423d872d14de2d9c0f84929834629ac6b884b491f712dc318828511f634844e989fe91f720cc627803289ff102422484fe8fa311ec3968ab68ea711ec3968a7a896f07ec31884b71bda0aac54944b78c62148c25b8ad50812240c6a680eb0ea6372c27c8376896f148c31884471a320aa42dc87530fa22d2c25b8d2114220fe41b888fb0add1d4e31881fb10f229cc20489030ea6321c49488f7124e25cc49049b588f61cb44da4a118812240c27fc0eb09fe0dda4ffc47b13fd1f465398335866a03ac22646c98d92241422f890e8d93280c36487d9118a117c3e888ea94033a7c50046c991c221ec4b386c9125d2816109812c8c3325542e786188c671c1430bc45f0c66281213dc2b504f6185a30cc91f108a21ec30c8cf51d05283e43d86c71089283624f8c82940b30a44b24a0392aa117c4ae4a019d32217a4ffc72d153927de69080a71c5a21e24fac9351b2d04c615482ab044204c412543cb87962c8a4f9c06b104e37b24f7ceb514d127a60348a688f1b1e3408b49e78336089409346eb8a8a0b3a27fcdcb0dd513e627c84ff0ad11fbe2df82ee8fd70b0459142eb9d8e1bcc17547db8fd61f6a3eec26904c61fba3edc7dd05621f6a4f2c64d0535278e2c3859d0b361c9a26bc4d709aa019a375c4f909fe15b21d4c3a90dd522e645c8b0a8c27017c30949df9016277622f8800938f16d46468024931316bc29d8c948e6f1cdc4434987927a25442358944929702cc01249439286068a21dc43b130d250e4c4843b08be241400388e08e2723dc4948007119d0e661b783988e2317244af46e58152384c63a8372827b355409e8e2a8cab16441f845e7815221e22e8c14f03f913ae2758d528b473bec0cf8125048d085e6108d76840b171467c85e680ab01542c384f504de166c2ce85950b1e1c9c249405580aa1c4c1028216879f0f541e7893c89e3173c2e888da840b08146b2851f0af62abc4be89431a8e168c2f88945127a22ac4a4883d07aa12142b988d4840b359440483a70322162c63f81a3155e25f44a182af128a24f4455894907aa081423582690dca1854626870512961ac44e3871089df11ac1ea82051846195438286b108a613bc1a98921186e229210bc45109e220241d385a3155e25f44a1894511fa24f445583d5042d2766482845d11ed13c66b2857b03462abc2dc83d311fa22ac4a484f110791c4e22880548a8f14e4499411f96be047c0f9819e89470f241e38066879b018c1e643b38bf6064429185470e26041c63f418588ce39543964055876602440c2843b0946148422f8955108a173c363887b0a8a015462382c51001128e2fd81911bee1cb423d863116590616048849312ba25ac4c385cf08d627640c28191032e066c0ce899d109e221418182f7040218644bc80250e12121428a8adf0946354c743893693b3261c4b5895d08d60f5404885fb08df37dc3ec835508a618d4475870b08dd275e2a9837293ab39ec0838c7893a709e404849c786a2114a4e2c65d049a0314063802512c2236221dc45f12d90ece21d83b29383117c482443b8c62124c56a80c515d63a445494217842e0ad421d43b38c620ecc596847f15d6041c59183cb05b62c2c5e480e915a90ece3988bf3137e117c4aa83b312d926fe6b189109313262448740a5814a25ba4dec523175526ee27c84ff0add0bd601a82f50932280a252c5b909b226ec0e38243094926ee2dc83f91baa092a4c1c543077e260c61749b980d20214709806f076126d65378ded156d26ce482811b11c104be110812e83cf079c5d8856e896b244408d88ec849f12d412749ab9b7e01ac4a0424f849e3c445af457f86e615ba04dc57f01360de24c4c989130d269e494845d12d926962ee8f04932f001c3f641d79dc624120eac1d5157e075c55248fb8a7e265a3e1c7c311f510d66148434933f234423688e08d9723ac4bf86cb11092676290850b033a1dfc1bf83c916c1265e4198e4c93270df42a9850c932300d41b289a89103171415a821711022d0204dc0a50135262e3f2880b100a2e1c40341ed930e07b44bd434f869e0d2c2b64833869e0d2c2b84335868e20ca196c035066a0cb452a489584ce09a444a4989800e23aa0ecc5f91dae) (q (ReplayFast.packedGroup 6 0x24444a988ca81cf039c4a182450346001c13f8e2d0546238446d8d71141a209213fc1a3000e2384132c45d0e2509160d1800711c2236c6b8889b093e333a113c5f504fd089643d81d990ee152443941c98a4230cc27684e68367163c4f141af9136216c22b88b682e7309c306889a827b30a42ff8519109504c6422891f16962592073c4b5034500de46d846b11c100b60168447006e02fe2db8d28806f00b40fd8d19006e02fc16480e70a8204f475584fb032e067406f809d069e1d9408840e7805a02fc1648037039e17e40fd88f30322338c14d85930b3a089c3d985410e9223a453140bf806e00b40fd8131059602fc15580e70d9211e472a808714f1039e2a085f903f6122c632844d01d629a463a806e817f00b40988541006e17e4291817308f206bc05f8a63081203ac53c88a31b9620c430e8568817f07ec05f83410696139c45188e8817f111c4798d19089a039c0758113012636fc05f8df7077e06c40d98e0d169213620d7c02d02e611e421b81a30a82114468c8d0d006e17e4632844d01ce03ac0898a630a4636fc5b78357077e06d40d88245196a383426082ea82e700b409885230a820b2c01b86c918ca05cc226876101d62ae20b9c1fb091618942ec8c650eca0762098c037005a17e40fd813d02620aac0b9844d06960d1c0d78915010e1f2426f417381ce03ac4f48110827b111c23c8da1022a16142c880e71aae1c7c2264131834600b42918541006e17e468c84371a1a11440b981af031a081c2a5834f1b16113471a80eb073e04f40aa8b5f0262072209ec5c90bb231ac26084cf027a243c4b588eb12f20f5424285a7108106be01b802d0d9207ec632844d01ce04443fd809c82e7148c2a081fb022a045c31680e701c2113400c834f040e0272037c08716c21b941ba852100de0dda01bc02d03f623cc68c81af05921b640788d0d0a8200dc082847906c237b41908225032e2e2c0fe817316be0a4c132840912062452112c02d006e11e40d782c911e6041436c80f106c20c843cc81a31a3203cc22384371406055c048874d1aa2066c1128127055a04d418343218a82346468681fb17b2319422680eb07f2065c5c585630aba0c821fcc5d91bda15041fc80231aa2370c1328907097d0fe62ec8bd902a2383c25c8e8f012231a42ac856106f50d862a08d191a1a068c4798523032231e45f08b711a9a0d840ab80910e9217046a88127036e00f21b0c523086e319419084c1099e280c175c5c9027a25ac47588bb12f217cc1ea8485099904f62d285e50c2e1b9a01bc02d035e0b244798d190ee6111c0fd8d2b006e37b409e8d1911e607ec223802d035e1dcc1648d2b006e15040d1866101e603c436c85f9086e3bbc5db8197055a0bac1ae8a03060f0c1c49b897f0a4a25e21aec0230a3a04d42868b4906c10c1e2d284350dfa1bec366868f195a23944688f0711cd0bae3cc874d012104ce224896a806f16442c98585059219842a080f10db217e4291819118f22dc46a682eb006e3bbc0ab87470b7e0d74099877a85d717b443c41af805a07ec68c8bc3035e041c1658bf905d631941fc844d1bda0aac18342eb808e2f0c76382eb09ce0242228c95d1202393c46d444988d224da1fcc5230a82011c5e185f9091618942ec8e0f1d1e380c3cf8dc30ac2158c2dc84d305521eea0d7c02d0a82011c5e185f903f634640d7810508f2370c1758be105ae37b415583f902aa07f427d8eff016629a21fccc65089a0c1e0758a6885d7383c36441af9a3234343b98447005a011c5e181fb1e32198469580fb02aa3b1c2c28593016606bc6f687e0835f3c6407d80b31b5a011c291854b1dde139c43c8a6907f21c7c1548307094a32920c4ce9911cd03e61338456806f148c103818d0f1e072a016c447005a1144016803705d500b601b844703f623cc68c80f9031217dc28f84b70ea600b415082110dda25a472b402d888e00dc07c8189096e1d4c2db85f703f623cc68c81af054a0844016809714c6102422480eb07ce090c11b80c50e821b142d086390fdd06be3a985f70346034c21b8207116a0a8c0d782c11bee269c436853b17221c1c3478b4111421cc45a844b78a3e17dc4108081037a2dfc037856709d61c941bb4189831207ec4798d19104206f41558367042103e601b84b70bf603e428f82a10c96147c22381fb11e613fa07cc03701f112de01b80f90a3e12dc325c7530a860d3c22680eb14c512de07c851f0bee111c0fd88f3096e13fe0438b6118ea006c00c84ff0af21afc3e844b781f2147c2fb81fb116a06d425b8df709fe1f4225bcdbf11d2150c2a2847b0eb103e63188833089a03ac07c42eb8c622baa0c4c63114f903e63188ab881a717143884037888e00dc22880d281bf065c69840d381be034c01b863101f227fc09ece87012103e631888f30db217ec0fd88791bda06c46fb847b0e5a2cb206fc037088e11443188833189e2bb2069c037088e114425b4037888e07ec4798d1911f617dc2db851f01a61b6407882a1053e0a2c14288c70f5a353406f82110c0a26d42b3856307061afc04a8097027a29b4538814f0f0e0ce43b982eb006e1dc45ff40df91f6034c14f8d4d0f5a0a1401e40d391f6147c22385b7034606244fb80d3020e18142b3855501be1cb438c8a6f12060de206fc5f711463bfc0598a6f096a) (ReplayFast.packedGroup 6 0x9b458a8a23162e025439a80d311b605cc1ff8b5681a70abc2d283d30bde034c33b8c971381034e332866f0d1e126c10c8cc51d360ffc2c14057806e150424585d911be068c1e98057129e034c4758267027a0b246a08433043e138c63c89e50c9a213c0798105035e16d435c868719221744442413d80ae257401680370346172406985d911d6099c4b585b9091615042fc890f0562086c74c845d0cee19ec493866f0c6a148412d81af1cca11e4769870300fa2b9c2028ae481a700dc0d1805712ba17242ec88bb11d6034c6a0896b0be60f5409e86b3035d04f610a83d3129e20744bc851d1d4d034e01b826d00ae23ac45d81a3121e0aa472182cb034d015e01b81a307a6176446f848b0a8217e42d2805705923504102821f09c631e471189e507b60f6432680f3004a0d7409e86fb0d1e117c2d288e1108a386c13387a90982034c0a78e8e840b068c1e98e23040a1bec22f86650b4a22c447082151e2d015e0d1805707a6388c2d289c104fe0a362d286fb0cde117c4aa88e10562137410d8e4f0802144a13fc5ff168630a428c827188be04c202bc1a307a6388c01b81a31382081437d845f116223841588056840b02445eb843480af1cd402b4173919605cc42f41d98bae052415b8b8509d106165aa8184835f039c10241a7921e22ec44288eb113a01245f882bd0f06309a0c2c45f026721ec61388e082532f2c4b240e782662572069c45f10f502560d788a08093243c442897f08ae23aa01bc0e7006e02540948049053e38b45574049806e039c094809512be1f1401680d3034e0d9c4438aaf10a208040c3896d0be622f42958b7f060e061423d893903460d5429e8269009225ec19083031796007c1f9856318922c120d3c8bd05420644716829912da25441c788ed0426270c2eb827e81a700dc0738129117a02544af81a7155e00dc428895f12da0f540738129012a00b418381851272068c1aa80d308a61acc332868f1d3613045e5897b00a623b20d3c96d117a0a8471689511b2223b44e185d7042a09fa094c037087502564d3803781ce00dc0ec85211a8e076401b84f101ce17ec04a827102521bb40cb8ed91bee0d441a081a712ba0a344b541a78a32117c49785390dbd04a61a0812905d625ac44283d5030e080423087090e0a1964358845309c2069a138c4f118f2275409d8e7b055e040c30a8c330e0a1ac4319820592ba25ac2a48936812b076401b84f101ce119c3968ef91866025463c81031cf5076601b80e71a920242094c95d107e1b1c43b409597e61ccc3638736806f039c2fd8347006e025409486ed032e3b646fb83510e5a0764146883f125a14e40d1897d121a24f438387050cca1ac42298581115e16ac134820509822f2c1388956851b0f5422986350e162e5c4a988d083b325544588845125e173c5cb87070cca1a3c0d1897d1d3625142608bcb12ca014c470412981ce0d1c01b8095005a04a414681d9034625f415d8307115637a443a4307926a0efc28f85fb0b6e2dfc71681b30fea39542578df709d61b8432682870c7612c439342bb907e207c40b85cf05761184383870d0d1e1a1c1348e9b05be13040ff863a83b33bb40d180d30c221c14358830703b222bc2a488a683b33bb430887050d6237a40ec43079dda184438286b1107e152441d428d916221ec1838844812b17ec45a82a10322068c4be8e2d1bee09b44c3839e806f0d1c28f80e70bf600dc14686ed032e197c16285451c3e3abc356833b034625f41af845d123a229441a891b04d216dc30283b3171a025435f81ff0ac635540a78b45124614cc277435f868e039c01b828d0a8a147c2fd86ed1d5e068c19d82c51c3e1ab432f8197116209a41af83b388f62a3c6248d0313690d7e5c680950d7e07fc0a7835e86770b143768e1f0d5a197c0cb85fb0e5a1cc45c680950d7e07fc0a7835f08d6236c19d895886bf23844b3833b8a661152146c1290c32117443688a5060e20d2094c7310e660c1c39b4037868e147c07382a1006e0b14320403781ce0d1c0d18191054235fc13688b50a3e17ec1e889bd06be304c0948037162e0cec1d9403781a61cc439b85ab08c21c1c332828d006d0f46396839f88f635fc58b4361903e20942d58cd4868f039c0168361055a0d04048839f140606142e783470f7a01521cfc6ed0cbe0b1476c8d510d5a16f21b0c0e70bf600b40c880910926280c1b08bf312d60f540d9846e86c3280c2e785fb08be1eac458836110f61bb432f82c51c6a0e042a585bd0fb204745cb8b490c650d862d7853b0576118471787070a221a3c4b28bcb0e56068a190c30306410d1e28c845f1162262443d4341909e117c42243218b76353a183cde903450bae22f8a0e848b2cac56e84051659039e073824512fa23f213fc26307a109160738aaf01ce25f449e8945130e1cfa101c5330a8d039e4a1802d01ce244448089bf120a0f5428f827f1c5a068c183854506420a9410189090b4e232c6b882450e0e1c14386868f0d621a1c5ac8453077e0baa190c901120a0f544df89110b9e17dc45a8e3507020d4447c8ecf0e0a1ac42294307834638b41ea89110b9e219c16084610e121c1c382870d0cb21a3c3588687060e22841d38203105e242428a81870402069a183c2691d360b7c260845303fe18ec175c35511f109fe07389d8848b))) (q (ReplayFast.packedGroup 6 0x15c06b8131028a398405082a500d20a2c4ad8bdf04fe112c0d18aaf12fa17140ec887501b71ba441e40a180d617dc45a8827054206d42ee8bc3008e3a4413d89ab01b602846fb8eef0a8a0bec1b987cf1cd5051603585f702060a145e182a5057609c445a85dd0a8a13440aa87cf00ba383410c8878826309b4094c7851561035e00f830701ae357402b8307003e180413685f7040a00b4089811500d236fc73c81e3059e07bc4898c63086e1e1457381a304c612d44d988811dc5015e13680570252041c01e412980ae00b423a8307003e180413685f7040a2ac40988129054a01a40a28925089625f40ec4145850211640ec8579081a323a094c26d1562147c2fb8e79116a00f409882cf0a8a38d46d4835508b21fa40ec4057803e0c1c02b80d796da02cc02d88c680af35740168475060e007c30085f7040a035c157810f06ba0a942f18367058a0a0c14081e906ce178c0c4835f07ae119c136872703660fc42ee842506ea0c0c0ab8531028a068c3338d7f199608ac383870d0cca1a1c1b08057040221ec42f812910b5035e6ae84750c0217dc08880691b7e361c45a81b50382151417d80d706ea0dcc1a941e981520cec0f48b6086cf033c066805b1ba10d7e1f5841509ed0d766ae86010a3e17dc73c88b5036a0704167854509a238d46d480d706aa0cec1a9c3531cd50d561b682e686a7321463180cf016e018c70840d7882a1e4a00fc30704da147c0168b3904de161400f80d70f5d007e183826d005a11d43d7851f04de162c2c485870b0a2ce42fb8d5d019e033410e801f00c6018401084310aa61584372833b06461c6c74243478aa60d0605487148677154c1c383730e9d0ca629085fb06b606744c9432199ce0df42e0829a861f154c3724307840a18c217dc1f30a9601a2175c42d085e177419142dd8bf63b8215ac5ad0bf90a360da81c50a19089e464845912da0ad448242258b0a162421741d983b2089c4564141844a04c200fc28d019a033c010801f0032018c030805b010605045b0428d9c5a38540c441419aca20240a0828c858715e420642bd8832103a15dc601104e0a92112c22508da398a112c225112a1e22146cd0919d909fe06d80e10822234c748427b8232045c06d8e90813b05640ab801b00ba02720cfc09d033e07aa116c337076e1aa41164271808e2f0c167894084d3267c4764263834622f444d8007114109760c785d4840b18bc249802d12c600b41eb85db08ee34ac13682a904ba03fc2178d4d040a2b2212ec2a9005a0f5c2ed84770bf22acc6ae842f07da27ac3c9425b84de29a42c5806b0881035e06780cd19ca035a116c337087d089e1338896844b2254454421986d6220a10ac62f09250816461845f02610766131826911ad06be1618da483530efc49a854303222e8c36c87f1037a3c3a0d3c621020e331a0c5c2dd14ed0626042863d010d0616136803282e7364453440d386a6146c24381870a6e034a09ec54300d230cc4dc41318262226413388b282671e645ee8328826309a4471412986aa098c10a89530e0e1c1433286b108a615dc11640e7835235a2069cd2d1d0502fe1d6834309f101e608980b300f100de15885a5006d025625d86a104f501260b68642806f086c72784dd17a210043368512805b00dc0168049059202260d486d080af2344439883b04ce3242024c02d006e18bc02481a91db9012601b802d0c5e01240d183d311fa2dfc4ec4049806e00b40d183d3009202fc49e4049806e00b40d180570c5e01240d486268093171c1e9862f140204cc33c86cd009234a459b85b71292235471d887480af18bc3a58625055e0b2c0d1846707a6280433d8635044a062c05f8945079e0fec495404987aa24cc0c4846906aa19f2016c037005a150402b809512ba25fc02482c912d6068c1e9894f011211e46a0858f01a635042c8858508f20b246dd8097171a159c1f886f30759034e475826712fe22140698149056e099c2e980e70ce21a1460d8c9102e6213a073c1490a6e0adc1ea85f3090e174c32d86cd194612b44278403099a05ca044c8eb006e0b240d1896b12ba174c2a080e7126e0d54187853504ce04a44428197035e1ad434c86cd071a022425641298a6a0adc0a481d909d2085436788bb0c6e31e4651884e81a723ac4bf8885056e05243698b1c80930254487805712fe00dc475821b0346034c13381310091034e4ae896b07aa174c0738937035e0c3c35a86b3044e1b3435286e30bc2102a04ac02d012a16142c881a307a6169406981290df6015c22f813c82e731e45d1845d1149053e61a86f309cd04f6347803708f2068c1e985850a8200b43d5894512ce23841338e1b189a13044b28dd3168a14745df86f31162251c09a82fb1a29034e06981a28267259c470892f026621ec18785350292396433c41298bfe04a4287413197720242094c091182210d204ac037012a068c6a080d380ae280c22f83d31c46238413380d2812b00dc02b81a30b4a171c09484791da63b541578095140604c437e86fb0dea1b34337868f030a3b4448588cb10ce17a40a4853704ba101c25641318b4a0f4c2ff8b43185225dc138850e8253280c02b81a307a6388c4e0828d08be2d0c6148977026222c413480d38122259c497830f19fe130c2608128812b0abc2d280570b8e17bc01682a91afe) (q (ReplayFast.packedGroup 6 0x338c3118cc68283015c13e807f019a05040a5cab3031238b41b34141816a01fc02b8d1b04fa03342fd801f19c606446638d0f05aa15f423f814b179e081c2688e6b049e342202bc27d019a02d42fd82a1034e061402b86010c06187c30d8da9028106160d3801f04fa02d4150807f019a17ec0c286030c3e36a45b08d03035f035c55840898a3e15040448eae834f02d413e82a1019a007c0d380570309069e15085fb0c02180c0d38481095e37dc143841f08fd069e2fd8172830b01fc55c417383d63aba0a0c22b16c102262a085210dca1ee42b7407f80fe022428f8b39003e224203fc07f003e033405a81730ec218c42a081851bda016c6818b6d028106162918b7118fe02ec639417380fe007c066874515a901fe06682ad012201fc0e28d21016a0a24145806b0bf6007c6fb81a7030a05cc31885410c3615b416e8375035e31cc1ac8c311c621d141f985d50aa202e426d8431196a13541914185819a348405a82850309069e05a85fb01220a2c0668d21003e343c1428bdf055a01fc0e081850c6215040d78e31082626940d38b490925069e00f898b034505ce4eb85e682a326044bd84c303d9035e3ee87e304ce1f9a066c0cd01ad037e1a78764819b02d42fd80cf011205cc00f808914d22db402d8061016631cc5b580b5023615040d3821701be03d466c83290199037e2fd80df0aba1432066cd5114d235745c5815103b2033210bc54110b21b520d3c089023615045348b6d16d602cc05a85fb058e1d8426585231d022bb208dc6311525022605a828504fa022413e851f016a0a2400f85fb186238c40f5848108fe0b742df80b304ae2242067cd79036636444ca40cd919e119447540b5816a0a9413180cd04fa033c06680b5054a098c0d340cf9c5a0d9c55940cd816a0a9413840b584c6046c4f5827f04f609f429685f7042e007c31781eb08fe12046d48281019e0334031805b004202d40418df706ae0e041df84ab19da107a140c27d0236385213fc27d0a5a046c305401b8036004400c81930d7d09f600f89de84f7046c138c26314f1085e08d82631565046e1548217003e18bc0d187f302361fb210bc2a9098a098c00f8a7d0a5a22d40de81b503d60a3447f8da90afe0e4410b4263803e03da12dc61b0c3e1e6a129cb7f04a50486090809e84af16dc161844a81df111407742538b6e2cdc630422b80b6311210cc47d1be212020f7cc3506ae1bcc4c141eb8a82150c24041e996e60c8a0f1c579092506be0e28763051a324c73b41a783122aca082c5cd053501e63aa80f30049007e136801f03de01e46c88218816f0a14152407983de01e40f4801f16fe394c3c28a9080f3007c01680790c5207a405b8621122502de0f4801f00f218840d7407983d214b400f865103d2007c01681051232078c167875d003e02dc10c8d5d00f10416016801f0dae244c167801f03d222d42fb8b7f03de011c6ff8e34816f08ac01681e9003e07ac0d3825303de29cc0828107034e11d405b8d9116da2dfc2db806300c2016c1e68e810a3e181c40780df1c3e151446e8dff09f207f42ee80230f9d094e02b821883d7094c00f81e903d629cc0d78d9084a7007c11581eb1a421e7456a4251858a065c5ef422b803e0b640f74227972a0a4a10cc78515a507a600f81e904320ab43c281bd1521086600f8785163108160c88c7483d307a400f81ef111600ca0f7c01f03d71e1457441e9803e2bb20ecc1ef04ae2b6c12a8afc83530c0c2dd83f682b307146d4828d05d2009205bc5890b2e16442cd83d7016d05163d5845f0f7904c617d8d86813f027c0a8412989f63062050c90d0c661b2a04fc09f02b1015e0c48b7f06cd007e13680a10252007c6a68144803f00b410280a100ae04a40f484c5003e15742aa86310c02068c1e9813114ce112c0ec41319b2202cc09881b30f4104a600f80a11c1606f4102812902831e1456441299b2227dc31840a181ae015c00f82050142357455b8ab3156220840de8e55028102865a68115022607ac0348dbf03520b3a02bc26d0252051400f8567025200b405084750aba158c2aa820507fa2dac6c88b6d0166353431885b718c6018c2fb80571962380c77f82dd05ce0d8c3c28a8d151608645f5867e84330cdc19c8b20814304a45318129014200b423a801f0aba159c2aa82051aba29e47848111043218c46ce84c51aba15742b185550c02089c15281cf0536385c2c9859d0b3e1ecc5c780b708621a8c1f84227840e22d403a4219898a0ed41908075040e0a920f7c25704a6094456b412984da007c050855d040a0c1c0948e0b1a4227dc0d88d9104b603c43c28227162104a600f802d08ea07ac05081111aba04a20f5c27d1b0d028613681eb020e02820f5c01f0aba159c2aa81eb098a1ee4410803505e21f220f5c107003e15741028ab30ec22ce41b382071cf20b3a0f4c63102e7147c02b4157809a17520a5c51f0bee0d1a00fc01f02ad04c67308d5d1b2202cc6a681191e320f5c2d9842d085e03ec2c9828b03d6052a00fc13102e6007c183851f0bee0814016810301fe015c300895b054a0b3c45a854509a2063473287690395052e1eb872707e2052c21641738262041c0abc01f04da1e1454182db151105163c28a668263007c06bc26d01431e1453b405794f22ce40b9401f860e0814016801f0c02) (ReplayFast.packedGroup 6 0x144430409d855600d417885030b3a13d41bb80a11b2e36fc4298d6b0222277a024c07f012a1584004862f0ec200d4178858f0a06166c282859d00ae16e405284790656276c1968049053a0a6c07980f10282234c5f180511b3d012601a802b0b3a122c15581a10142214c3ce81111e1204c404e86530612074c02440a5812a002431789de8143141427a81cb0486265204ac07f0e76025403f80991a4227e204cc03505e213d4281837f012102566ba807e801301fc01a82f10a0613d402b8009012a08ec4e7856706ee20844ca409580fe002457d8143006a0bc427e85030a0a167427a80570496263404a86310ace158c45a829f13fa0ddc410809913321b6c08389b103fa3a0415f8889148629041f085ea81330b4477389a2812b01fc004858f09fa166c27a80950ad2203c6bd8343086200b42418743013236fc4d7409580fe00244c68afb0aca00d4178848913c228d450a8a0704aa2392004c07f006a0bc427e8503091213d424580571aea18c445a8009047615e44ca80951cd60ddc6d8805f010d02562c785030b3613d4245848d1c260efc0f4847b086203b44c2400980ae01fc6ba8631053e050c27e8505001239ac04a8857014207d405240a189fa14140878e188013015c03f8d750c620a7c45a8143012a0024050814a801301fc02b8d750c620a7c2b0809509fa1414245848f021e0b3c61c81f70012194c0aa814502970e1c016414582b601744e48d191932276c23a83e112de0d8c17a409585a20252050c4fd0a0a02840fc80a5857e286a050c03505e2140c27a806907360dfc05240959dce286a044c10101ed01fe03f80890bee2f9a044c07f00ae02240508151007e051404a861b0c4618bc2dc82ab0fee087c2e64095828a01fc0a880690142022402b84670c620a7c3018a63047629dc0ab8475029615546ce80950a19055e240806907460ea40a541518142022403f80570b7205140a88185043e0a7c0e0840d083e1d8431881cf1d56186c0ce85cd02ae0144027804b009a37245314185811201fc155862f02a2244a06dc1a3155e23341e985c501b505ce2dc8717090207ac0b98da9083e0c6432e4173890207ac2578eae82a3051404480570b720f5c0a8821f053e1d7a0a8c057028a0284044807f0b720aac3018151030a05cc18784eb034e08dc2068cc11a8a318c2138111059e137c2a2805d1d5e0b342b641a78896095c49284130442088c16784df0a8a012c7578da90e9906161eb85b90c3e15447578da90442088c11b878105ee2f1c5b0417380ae16e4240830f02e607ac1ee89f51bee36a432e818482a3022403f82ab0c06015c0a283d7014216e42338a63047608dc53b8cc10aa2109c0a5815108ea044416781df012b0d440d189b3096a3b4413388d10a7202520a8c1ed03450516050808900ae051410f829f0ec218c430d84e302a20a7c249415193ca3c2423e89350df10516016808900fe0aac317847e8143022402b85b90142051414f860304b6244a0a2c4930143028404480570b720f5c0a2829f0c06096c0a88107034e02cc3ce8eff0aa634440d182651365069e301829f04ae08bc05a855500790546044805701420f5c4a6814580fe015c2dc82ab0c62186c46e40a180ae028414f802d01ed0286016807f05560a2c23e8df70121022603f808900d20712044c14500ae16e404480a1084e10842d082371571028604481451aae2ae2044c05704063ba42498089034e11d423b8203028a0444157807f00ae16e42338b7f07ae0aac27182c50256170c20a83f504862d2463182f1034605443ec88c50c2a0284319873882af10c40ab823e8407051403f80570b72069c0488ab9046e103453e8085010e14a400e805f07ae094a0d3c02d0113277c0d3814500fe022453e41ed84ce1fb20eccc9b100107160a28a7c834f015c0c481a68383109c21084e2834f01fc15586f904f212020a2c057028a06262dc8d2e828b07040d38057031208dc08384750c5216e4206807f08ce0aac07980b3048608dc048849305560a2c2dc8cc11a8a318c2e182f11692068c0a2820302a105165a481a3028a05444e38611024e1c2431981470d9a25fc77589788383069c0e08473191208620e0c057129a07040e284808383069c02b8189046e01fc155828b0f8e02cc2dc841f081a08ec63186f9038231cc240839919b234441d741a7805a015c4a681a708fd071603f82ab04f20e820e0cd210065069e03f8189055602cc639854105ba062e29080908313062403f8a731a4237b467b80328313041c64441858a1614042848481195e11fa090c4fb0241037e20b80de8297062c53a407f80ae0a8c03f89df01af11dc01640cd81da346413940bb816617e42a085231dfd02d62cc80bb1dfd01fe02b82a3053a250a02bc0b5019a015c24584f50912167428284fd00fe0a6406b8e0b1bda399c02f805d09b215b206bc0570a0a167405a807f052622d43b08a3a80ff015c282859d019a02d403f88b501ae050414d862300fe015c06688b5003e00d417884fd09021a5c41080871c262cc47354141806a0bc47298e670f91035e03f873b00ad01fe1568057019a06f403f80d70c46015c06680b50b3a25c46c081e281af015c00f826d01ae28d203fc4fd09ea18c42b7856b155a01844e78b6d13f1015e06680b500fe09f402b81410296)))) (q (q (ReplayFast.packedGroup 6 0x1fb402985730572198c3348b3b0cd61bbc6658cc3015e2d0211bc997034508d62c2865484633434019422b87fa00b210ec23700f10386070821c844f2b1c5708b0b1b562a1401982850f39087620880788307060c2d840bf878602fa10bc52106ae150c61780cf0366354a101c0b30bee147c0fac10b01e907be4be81ec834b069412341ed83ea124c0f68d4911f907b60f681a30a1e2e8437a8b551d3223520f6c94f03de22ac2dc81ed12a2022431780090dee00b43fe41ed83da068a0fac01f0ff907be3fe8229003d07b613b851683d720e441b8823006e20aa01ac009006907a6336843703cb1e942894035812210e400f400b833600d409f800a83c73b0c6e2832483c30dbc1b4807e83bf150c1d841dd8a861de20eac5b90749035e7408ae301ad073e26c856880e316fc1d58024805701c4702401b8056006a0e5c02b068102d601580b4838b00ac0f74019805600620acc02b02b1070e01582bc833f00ac0cf41c180560a32037c02b00dd06fe0158982836700ac0df41ad80561b9204dc02b013506ae0158802834f00ac73b41a180563aba0c5c02b0f3d061601581c282e700ac732415780561d220aac02b046905460158526829700ac0d6414580563bfa0a1c02b06e905060158ed8826300ac2a8405980560162090c02b0439046e01588e8822300ac120410f80561a22086c02b1745042e0158e02820b00ac1c040f7805638d203ac02b00e9037e0158df681b700ac27140cf805636a2065c02b0725030e01581e0817b00ac05e40bb805608c2052c02b0abd02860158422813f00ac660409d8056124204cc02b051d021e0158b92810700ac206407f8056143203cc02b0b4101262dc821f020901166a88078803b1d5c04f4017803a005a021c1dd024100d6145876e802f005c380402b805600d42458489009100d6015807f014a0f840508045008600d41788a5501060d8c1ca80c30931020e01580a10096004404189ac80ff00ac02680510af2113c04e8796805700d4178802b0f920e54054807f0696021c0758d6b089e019c1f0815b006a0bc41b1850309ea122c246869703d212644f840878af2122c04384890175021e329803505e200ac03f87c91af606aa015c02b01b615e406f80870b2a1224065845d1332033c4d082430132259206fc02b01be264406540df898213f427a8091116a39c42b640db8912122c05d402b8056194a043c0df1c2500ae01585610e760242015c07f0ca62cd40ad8087132200d4015878b13520cc431f80da810f2cc404380df916a0242065c1a30912122c49084c3124501fe2ca8489091606cc05d8653006a0bc4245848d00fe0d8c3e483c70d2e15842b28d6d03ca0c8c06581a307a6126452b407f8b2a06cc03f85610e760e8203fc595036623d44c883a1166201fa06dc3650779032e0658a0902d6282a06bcd95048d027604e8034819705840af8a16813b0f944e54099806a12544cd409582fa091a03fc8b5010d006603f80d7003101fe02b8019001216e404489de803300640048057012a026404e85fb043e39ec14c8ea90c9e140403686e51aa604a43188e2d00fe036a05dc1a307a620a2052c013009a032a04ec00900ae16e42bd894281330254004805719c2244c04a80190012015c2dc80990bf6087c73d82991a1e140428586e508fe120420f8d328133025400c800900ae16e44f68099014e0b44052820710121f6c04e40a598ea07ac037409980ae025400489ed00322acc06285b901320b4c773857b013b18c4591409988fe343c2dc854501321c5c04e84df00ba12040b984fb061a07dc20f831f0e79027629188d90eb638d204cc54501521b9447483810901025600c800900ae01ac04c821f012a041c078822713aa34fc27d8501040a399c705856d0096016c04e888919ee139204ec0091aa2015c10f85fb0b7216d43a684e3083e12c42ef409580321d1404a409980321e7404ac00900ae16e42bd863115a90066004801914f1022628f8d3a80ff068c1e98e2680f709cc576401980ae16e4004807b1a5217e4534807f0112025400c861b0132087c5c0809109260fa44ce40999a52062c12d409593aa02ea044c00900ae29a4059807f01ee21645c0407f8012015c2dc807b0c462a4a03dc57b023501260d187b109861ed201ec067062e055200cca930013002403f859d00ae006401e8afb009212dc07186c319f6092a024c29f0a0614140448995092e01ec08580dc807b015c00c807f0012025449d8049116a00d417884fd0a0616742ca84f500ae16e439d8d290366038c01e856d06ee1c843098086807b165402481b301c6010418484fd0a0a1584709863b090204340fc803d1ab20754466409580fe002402485950366038c4ca4019801201fc282859d00ae025457d8099037a348404087f700320434628871d0495026604c807e812b002403f80490b2a06cc07181e2809313f427a80de8013015c2dc80091a5201fc02480570476078a024c00900fe00d4178858f0a06166c282859d0b2a13d402b85b9012a18bc3b0804915f6159c125809d053a0a6c69086db06f60b5c74088890e4e1be423b88f311a5027603f80490012025431782ab037a0262024c07f00ae002404a862f0ec200d417884fd0a0614142ce848909ea123c024856d013a0a7414d8297049633bc1bd80908143) (q (ReplayFast.packedGroup 6 0x6740cd874d018a0fd468c8765001500ee10a801a806f00b4448401d8812217200dc01b003a0b24017401d80122ed200dc011043e16e429085410bf2006c01b801c803700442a0821f0b7214842fc801b006f1b5c2ed81310c8a00a61ef81f4803700442a08c2f0a4215ac2b7834d0bf2006c5da8c0f17b233446a885911a2e042c60180371b620be401280f10431006e0088541185e14842b5856f069a0f2410f8ec90b7217e416481e700362d9468b8029006e20446d881a9112100de008834d043e1484124824702fa375425184d9190e1c3c0608135004a06b4085819d0fa900a606684090491006e2c8801b17790076008821f1d92150429080291a3639ec14c801d1d02035c2858d95006e091c0bc82110946352c6ea8568805300a42dc85210a8217e4085803b0bb2062a01dc0110bf21504290829100fe0d6408582c9043e3b242dc87a70076391c0ab820d05da02cc3e08d0d07ea224201dc0110a423a046ca8249048e02cc0bc80250422128c09a805f039d00a62a086d519a201dc60785911aa22f6463c8bb5043e3b242fc803b08f200a201dc07718f2354c6a8821f0a420714014c01101ae3a0474e8d95064e092417c894a803714842fc847d192630bc0df80df0282067400d828301022f640e2401b8bf2037c0cd804304be0d0c2a0810d185e148400d85d9042e071200dc21f0b7217e461f803701ad0046008845f0f550056016802e80231ef4017801f0b72004428f804d009600fc020804f00a21cbc13780090225004e2a0807e8023147c0088d47003d004600a829f0b720224009801101ea014a00ac04f009a09d400980c9186206ba006ce87002a11e42738935001a0d5c2a680870bf2043c06981050a46006c0c281b5036618ec1a180290d2e1bcc17285db138a01e2014c5f90bb20c6c04e8672802b00342a685f901a600a474381b5002900de2678e8e805322fc0c3401588f20efc13683630706183c58b8b1307721a6c35d822b08e100360c384790a9a0e0c2fc860f001a0d8c1e08bb918660efc29080df09ce024c031862f015e01cc0cf8efb0046049400a8037054e22fc57c8af300760574014807d18e200b203ecb13162e09ac1dc8b150d363b1c35d83fd08e100560068bb908f230cc04985f90a9a0f04273852100c618bc057819f004639fc68380150c75018e00684790c4a053a00ac1e3002a01f201bcefb0556091a006c02d001a18bc48c400d806e176c75e818701f20ac423c800d00c6047c5aa8681117e0b7a08fc2b1183e309c0cb4063806e246475e80f9001a061c031831f197a1584478839d0741018e0318d27111e076c4c740639036076c42a403780c6061c07c82b1043602bc00681a304ce349c01b811105be206c34186750259018e23c854d1daa0b2c68985d900c503e607c802c80c7025c3c6806300c207742b38c4a81f303e40d185a5030e099c057800d1b8a3af4157811f10c61ea4415411f84ce044616f8bb3168503e6057890e801b0444006884f001a03e408880af03fe080448784791b42170c0c3821b183e0ac433b866f0346099c12c81470b522212006c187001a047c72f85a50345047e006820101f2044405781ff08f236842c28ec31b8a061c2a6811f10d2025c3bb80610f19047e48582670b4a25dc37d868f1c36313426088671212025c0fc8d610942066408f400d81f2371408880af006e0034417403783d62472006c1870562086c23c80f91b42170c6e281ff0346099c00685a5006e2f4440a866d012e3c340f940f98456060408880af105e060409182cb030e03e448e8843001a205207cc18102460b2c1578111015e11e40c385db032e38fc42586dd01f2116c41a4197843620642d28e4f07a62f4421b88130cda0f5c0f2418182460b2c08880af030e14641008197183e2f5437f8ba10301065e431845b10c90606437845b10f9048e165811102460804438845d10fd048e427811188f2039a07cc82d108e03e442440b78bb2048a03cc0790cba044405b8efa829f30cc1ab854d0bf2097c3158c2f1232060467481b3029d061e0c385851a52063a0c3c479030e35a4475418f91d6061e22f88e081a70d5c06940798b72197403c410f8a5e063c03f40d38a5e01fa05bc52f00fe064c12e40af88f20b24761854d1db602443a381c8813710b411283d70376318a029c29f19c100be4ef809b0fe600bc40680191122014c3eb862f16fe18945e088010ff2201c3ef85f301a5026e3f6802f101a22440d180530fae307c5ea86ff12ee202c3178b7f03b1014e017880d03462244400809b0bb61fb43ff80530fe600dc22e880b0d5e1fe204dc019005e20346b489de805f00bc0d18053132e1fca029c89113ba2e6c405402f93be25f444881a3046e1fcc2fd87d70a3e16dc01780530fbe065c2a280af016e1fe45bf8bcb06060bfc5a480df0136158c6aa81f6816f068c2a785fb06c6068408781a30a9e1fb413682b9151202dc53b410f84da2a1a057c545046e1fcc3078717043e0a7c35e8c7b0fa6080c53440538b8a1c5c6f484610fca1c2435e86591d061fe2017c2370fe61f5c2e288050a2a00bc3ef81871bd2080423086e90fca1c24130821f053e19640d2402f900a08dc3f9851f0fae183c2a28053043e0a7c63d810f16f2080c017831509c9014e2d384850b8a17c43f286c10992) (ReplayFast.packedGroup 6 0x39ec14c8a79033a354a00bc21f00e22a4c1f181d4800300dc00b800100a100de00585b901120242000c21f0b720004044800b008a0e82000c0010ab616e44e64017843e213410f80eb0b7217ec00b850b033a066c0268985003b03141f5804a802f087c075834b0b72005c01b844c802f005c00e84a8806f0114227401d843e3b242dc857b0c62000200bc21f0b7217ec00e8b81193e01cc285803701d6240c00b804d838636e201bc01d0696087c2dc8249049a03b40bd86f1089a23bc01b401d843e213403b8291069603ac00e8523009a34940e6813700cd007603b80eb052203c400e8409059239b410f85b90bf637843d3857b024e18c411e8062803b01dc48185fb043e016407880f30b72007420481c30e1e15ec04840778696087c2dc85fb0532346c285819d109a03ac22780c507d6012c0e1844c80e305fc1cb406395da02ac69c405585560002022c3d70261004e2fc801280870aac00582ac800b16ec0024039808600b2010c0830f85003e0d581a6800b0c0402a8dd28007071c216400195aa000c56e8001000a0f84549801507fa00e4594800f164a0fac1f78b2b1b4a0cdc0178bfb15d602b4035879d020e02446a88052801f00e45948015000200141f080211656104c593836505c6003a01cc01500022a4c00283e1015200e45928021165603ac209844300362c9c0ad849906c6179c5754039802a2a4c000834908ea00ba010ca93000a0f840018add05e2008458580a70072011458c80e900c6060c593840705c61a34575836310f1018e597816902c62bdc57f823d0ef9011654980a7147a05bc0b38161165e2bdc57f81b9023a054c0a88b7a804300e40b58021163100e600283e100062b7401c8d9b0d560ccc038402182da05940af8af715fe08f403b8c48801f0cc4179868b0d3a0ef2002caeb1b2218242494001965a28f4000802f03de0f841f583ed07ce36945928aeb005a2a4c059806b07fa0014593809101f60d8c38780450d26040c04c4005911a070a000c003048a2cb4017802d085a0894595800315ba00e45498aeb00d6003c0e8833d16520cdc33f86a70d56191c32480d5000200145e2808b02b6008455480e90ed9003e5958b2518c60f940f640038006355c56a400392fa027c0f68003013a0fca001c09f16560ff4043800306c6018c0078b2880c721ac1e9822c8007000c59382e5067a027c59583fd0d460c142dd807916520cdc33f86a700c636fc549407980062c9c19e82e5060a1a8c2dd809f067e018c35380791525018e0498b2d005e2aa40018b2708520ff404386470d7602342388aeb03a6183c07f80630fd5000e04f8b2b07fa021c197867f0d4e1a441858b25015e2ca400780030345003e1b88a92800702bc59483fd013e2cac19780870cfe1a9c348831105c20c2c59283130d56000c0ad84c70042003c59782271b46059457b40af87fa021c04f8b2b065e19fc35586950775027e20e8a3d005e2bac00f8ad5024203fc04f409987162aa2043cad501ba021c04c8aa901fa2baa043cd5d1aae024c06e8b2d147a16e40438b29070a0e245938aa90142042404fc2330795021e6ab85b9147a021c59380a10466068c750856515d9021e06e8093165a28f41c58aa9021203f453c8087117102766ae85b918c502660498b2d07060e2c20d8b2680432c640b3802115ed024e56a80dd02022baa043cdbf00d214bc1b581b10196030c6c3407996560ff456a80e315d60f84631806b087a074419b8b2880432c6451e816102d605bc57f8b0b165e052c010807880fb0d146c28e01060901e64ba8c6d0296088c062824880ef2cbc2598463147a02f45754071887a0ff400a40678152006a007c3450156003a021cebd0086217c75e84770bb635a44b181a3110a01c469588670b4a393c1eb82af04362f440f44043803e11dc2ed85f912c6010c6b481a300e2027c1098a050cee19bc347818f00e20f5c15982670b96144c22b825901a2051c21784371c9e28bc2ba4043803e16e475e84770bb617e446582b71ad215040d1890f00e2169413383d7013e1ea41098223044220bc291804302aa08bc03b890b016e1adc033810b14ed01de2538ca1121213045a240439196099c15b85b90bb617e4021890b0f4e129c0a48ca115f2242426080bb1689010e29188cb04ce15042dc85f9016e1adc18e8193019e01fc021835b03fe044447b4073852a0112037c54100dd01c61e98e2880df31e473d85b90bf2148c085818a8023004403840458022011201ec0110079019e008815880c7004415a40558022135a029c011138d01460088054809f0044251404d80222582025c01105dd0126008874c808700442c640418022204201fc0110d7900ee008865c806f00442fe402980221752012c01101310076008802480370044033400b8bf2006c00586230c36036c290801d002200dc32680df005a11f200ec01101b615042fc896300520122005c00b0a8210cc017400b8036187463c85d90bb600ec0e4801d0b2218bc10f85b90a8217e4099800b1a3234340fd803f170201bc6918335005a092c66d813e807f0814673400b98f216442dc852107e20fd418182fd018a002c03f8eab06b600b407a403b8bb600da00ec3c70bb617641df83270036158430e8c790b2216e42a085f900762f2c00581e1003a0fc2005c0110b72))) (q (ReplayFast.packedGroup 5 0x29a40238c7500da33dc2d14053802e013456a8283059e06340234039956a005e01a8015002e355c00c802f0072044a00bc015009a27ec0178019006a005401c811303de00d401c83d7003e16e401f8055043e036c10b8017014208d41a4875100a500e60348009007d00d60178039009a29f2012c04d1375005601c802e800f012c00380570001002602580090a460a7400a88d9004a013200ac00903220a745c08207002a0b24026401583220a745c0801505a9002e00f805d001600d200ac01500dd00de6908036805302fc0144061805e04542a089310c5a355c2c9806101ca33dc1368d070ed6006a030c5410c5a164c01781151262355c124801e80bf0704034405d802a3c4a02dc1b70495016625780548087011c06d8020802b176c00a4005800a010a02bc0050f8d0156002809080a700143ec4051800a1efa026c0050c61011e00282aa807f00144a14037800a02040de806d0fed00a61e181de804300141564009853a0002003c055000b001400c80e6800b147c017801f0b7209bc017802d03de00bc01b804d00120144003813d003e0a7c2fb851f0a86051405980b9007e29ac08185b902e602d40238029000a08e42fb844b0f2200843e5807c807f0abc77a82be800b00dc017801f053e17dc28f80070a86051405980b901de02d412580290b7205cc023800908961e440e18795000a0f1404740298012014472a4007805e007c14f8037008e2f0c0048051000e394c0358ded19d63a443ce802900be017402d80b905d609cc227824b007e1dd2003c037005e007c14f804d0012068c28f85f700a6001c537823b016605142a28555127e07c2029c02f0312007a01bc02f005a07bc017801f053e16e402680090346147c02885f707ae01640038a7b156e015c01b8069018a141c3ac8c630a8a050c067819500a5001e0eb800704d10166017801f00b20a7c00481a300a239541324059805e007c14f89b30345015e004851f00a217dc0348e53034215143ac404d8346013445e851f1a8e12d2004c0090872015a028c3a70095004623a8010804b16e463c80251cf50136114804b803e00ba022c113169a01d2020c239173a049a00bc0b1002d00de2dc821c802f03846ab40058272001400d40018002087c2dc80170ae200dc020806100960114063824d191e0fcc028800b0e51012e6a18492808b087c0008129053215c44dd813b0a4623fc70384f311b214fc6ea806b09b2195c1a1804a8083087c00080170ae201ec032805d00821c8201bc21f0002005c2b88833006e03ac020805d1a1a005c57640418036010404a4037843e000400b85710e421f3200bc21f002e) (q (ReplayFast.packedGroup 4 0x5e0078005051617ec0f08c62802b00641d680168027003c002802f00160134000828b000e006410f85b90bf6151400a820b0412004c06c811903fa006c01e8273014200a40118017014a013c6ff4017803201343a881a311a210ac49c4013802a082410580051c16003c017800b009a006407e80970026001453987b701d6110c00d40158a8a0014007802f0016013400380f3043e16e42fd8251004e2e3407e80150386005c64c817502ee05340b884bd003a092a00bc04d0461005600c8013813607ba007c015007d00361bc8054800b001400a8017009a2742002c01714c600842918005001e01fc00a800d03960092007c015004200bc00f8e7b0a8a003a006c021003200bc00f8e7b002e083c103800f0bf21504006811b14c5003600280210a4600bc00f8e7b040e003c00985410bf2083400b800d06b60d64022803b19f6016c4f740218042011c01a800b005d00d600b804d1571008600b8ab2801f005c16782c11569001600b8ab30072014c2808509002e011c010828703360674007824b006a02140d680370eea0014028849d0efd003e28585010a1213ec00b8cf7001e298a01cc0530072142c2808509002e002407b82c1005e006408b806100be298a029c01700a62acc00b81b514c5014e029802f00160b2c00f8017008e) (ReplayFast.packedGroup 3 0x25800f001200bc016800f000a00bc005804d000e00640798013002a03f4034800303de10b4095803114e6003c000800501e203cc1218dab00662d7405189e70a860042001c01500d2001401780fd0026003c005804d0032087c2dc85fb038629cc001800d00b200aa00ac005001e00bc005804d000e000400c8119002a10444778042802b003c2fd821f0b7200bc002800b009a001c00c8119014203640098001051603c407981ef025601540248017008204bc0278014802f00bc007800b009a00140038019023201540f785fb043e16e405080011b56005400b85570065))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22427 : (runProg 6 (evenMask 217) (s22427,get4 s22427 0) p22427).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H4 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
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
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3919 := (m.poolC true [28] [1, 2] 1 0 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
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
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  intro h14 h16 h32 h46 h64 h78 h91 h96 h109 h112 h120 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u46 (R u16 (R u14 Z656 14) 16) 46)
  have u10 := (R u46 (R u16 (R u14 Z665 14) 16) 46)
  have u6 := (R u46 (R u16 (R u14 Z667 14) 16) 46)
  have u30 := (R u46 (R u16 (R u14 Z668 14) 16) 46)
  have u80 := (R u16 Z758 16)
  have u15 := (R u32 (R u16 (R u14 Z761 14) 16) 32)
  have u12 := (R u32 (R u16 (R u14 Z770 14) 16) 32)
  have u8 := (R u32 (R u16 (R u14 Z772 14) 16) 32)
  have u48 := (R u32 (R u16 (R u14 Z774 14) 16) 32)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s22427 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R (R Z5029 u15 15) u48 48) u109 109) u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u32 Z1184 32),(R Z6362 u30 30),(R u32 Z1184 32),(R u32 Z1184 32)⟩,Z2193,Z3197⟩,⟨⟨(R Z275 u78 78),(R (R Z5293 u48 48) u112 112),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1474,(R (R Z6796 u6 6) u30 30),Z1474,Z1474⟩,(R (R Z2451 u109 109) u112 112),Z3614⟩,⟨⟨Z744,(R (R Z5552 u48 48) u112 112),Z744,Z744⟩,⟨Z1752,Z7602,Z1752,Z1752⟩,(R u117 Z2745 117),Z3880⟩,⟨⟨(R u68 Z1015 68),(R (R Z5846 u48 48) u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,(R Z1976 u110 110),(R u57 Z2928 57),Z4398⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5087,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u121 Z1270 121),(R Z6490 u64 64),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2228,Z3246⟩,⟨⟨(R u68 Z361 68),(R (R Z5333 u48 48) u112 112),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1535,(R Z6888 u10 10),Z1535,Z1535⟩,Z2608,Z3692⟩,⟨⟨(R u65 Z849 65),(R (R Z5687 u48 48) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1813,Z7725,Z1813,Z1813⟩,(R u120 (R u117 Z2782 117) 120),Z4134⟩,⟨⟨Z1076,(R (R Z5990 u6 6) u30 30),Z1076,Z1076⟩,Z2016,(R u121 Z2945 121),(R Z4592 u109 109)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z5159,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1330,Z6578,Z1330,Z1330⟩,(R (R Z2268 u12 12) u48 48),Z3355⟩,⟨⟨Z469,Z5411,Z469,Z469⟩,⟨Z1568,(R Z7107 u10 10),Z1568,Z1568⟩,Z2666,Z3776⟩,⟨⟨Z914,Z5756,Z914,Z914⟩,(R u68 Z1853 68),(R u120 (R u117 Z2834 117) 120),Z4206⟩,⟨⟨Z1119,(R Z6126 u10 10),Z1119,Z1119⟩,Z2060,(R Z2998 u124 124),(R (R Z4670 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z5221 u91 91),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1394,(R Z6710 u64 64),Z1394,Z1394⟩,(R u46 (R u14 Z2366 14) 46),Z3550⟩,⟨⟨(R Z543 u91 91),(R (R (R (R Z5481 u48 48) u91 91) u109 109) u112 112),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1659,(R (R Z7342 u13 13) u64 64),Z1659,Z1659⟩,(R u53 Z2724 53),Z3841⟩,⟨⟨(R u4 Z978 4),Z5805,(R u4 Z978 4),(R u4 Z978 4)⟩,(R Z1919 u109 109),(R u120 Z2902 120),Z4294⟩,⟨⟨Z1158,(R Z6230 u64 64),Z1158,Z1158⟩,Z2136,Z3066,(R Z4936 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R (R Z5039 u15 15) u48 48) u112 112) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u120 Z1215 120),Z6402,(R u120 Z1215 120),(R u120 Z1215 120)⟩,Z2207,(R Z3207 u110 110)⟩,⟨⟨Z281,Z5301,Z281,Z281⟩,⟨Z1479,(R Z6830 u6 6),Z1479,Z1479⟩,(R u121 (R u117 Z2538 117) 121),Z3620⟩,⟨⟨Z748,(R (R Z5566 u48 48) u112 112),Z748,Z748⟩,⟨Z1762,(R Z7643 u30 30),Z1762,Z1762⟩,(R u117 Z2750 117),Z3884⟩,⟨⟨(R u53 Z1032 53),Z5856,(R u53 Z1032 53),(R u53 Z1032 53)⟩,Z1986,(R u121 Z2933 121),(R (R Z4486 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z5101 u91 91),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1288,Z6502,Z1288,Z1288⟩,Z2235,Z3260⟩,⟨⟨(R u68 Z373 68),(R Z5370 u124 124),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z7000 u30 30) u64 64),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,Z2634,Z3727⟩,⟨⟨Z864,(R (R Z5692 u48 48) u112 112),Z864,Z864⟩,⟨Z1817,(R (R Z7758 u30 30) u64 64),Z1817,Z1817⟩,(R u117 Z2786 117),(R (R Z4161 u48 48) u112 112)⟩,⟨⟨(R (R Z1101 u6 6) u30 30),(R Z6006 u6 6),(R (R Z1101 u6 6) u30 30),(R (R Z1101 u6 6) u30 30)⟩,Z2023,(R u57 Z2949 57),(R (R (R Z4623 u48 48) u109 109) u112 112)⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R Z5169 u109 109) u124 124),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1337,Z6618,Z1337,Z1337⟩,(R Z2290 u112 112),Z3422⟩,⟨⟨(R Z487 u78 78),(R Z5421 u91 91),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1595,(R (R Z7118 u10 10) u30 30),Z1595,Z1595⟩,Z2680,Z3786⟩,⟨⟨Z935,(R (R Z5768 u48 48) u112 112),Z935,Z935⟩,(R u68 Z1860 68),(R u117 Z2844 117),(R (R Z4226 u48 48) u112 112)⟩,⟨⟨Z1124,(R Z6142 u10 10),Z1124,Z1124⟩,(R u120 Z2072 120),(R u57 Z3002 57),(R Z4682 u124 124)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z5232 u124 124),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u32 Z1407 32),(R (R (R Z6738 u6 6) u10 10) u30 30),(R u32 Z1407 32),(R u32 Z1407 32)⟩,Z2412,Z3570⟩,⟨⟨(R u68 Z586 68),(R (R (R (R Z5491 u48 48) u91 91) u112 112) u124 124),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u65 Z1698 65),(R (R Z7352 u13 13) u64 64),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u53 Z2729 53),Z3860⟩,⟨⟨(R u4 Z986 4),(R (R (R (R Z5820 u48 48) u109 109) u112 112) u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,Z1951,(R u120 Z2906 120),(R Z4314 u91 91)⟩,⟨⟨Z1164,(R Z6250 u13 13),Z1164,Z1164⟩,Z2171,(R Z3075 u64 64),(R Z4951 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5050 u15 15),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1229 u96 96),Z6418,(R Z1229 u96 96),(R Z1229 u96 96)⟩,Z2219,(R Z3232 u64 64)⟩,⟨⟨Z321,(R Z5311 u124 124),Z321,Z321⟩,⟨Z1487,(R (R Z6838 u6 6) u64 64),Z1487,Z1487⟩,Z2560,Z3642⟩,⟨⟨(R Z752 u80 80),(R (R Z5571 u48 48) u112 112),(R Z752 u80 80),(R Z752 u80 80)⟩,⟨Z1787,(R Z7688 u30 30),Z1787,Z1787⟩,(R u53 Z2758 53),Z3950⟩,⟨⟨(R u117 Z1058 117),(R Z5867 u124 124),(R u117 Z1058 117),(R u117 Z1058 117)⟩,Z2005,(R u121 Z2937 121),Z4520⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z5113,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1316,Z6515,Z1316,Z1316⟩,Z2239,(R (R (R Z3313 u96 96) u112 112) u124 124)⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5390 u48 48) u109 109) u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u32 Z1554 32),(R (R Z7057 u10 10) u13 13),(R u32 Z1554 32),(R u32 Z1554 32)⟩,Z2647,Z3735⟩,⟨⟨Z895,(R (R Z5732 u48 48) u112 112),Z895,Z895⟩,⟨(R u4 Z1831 4),(R Z7822 u64 64),(R u4 Z1831 4),(R u4 Z1831 4)⟩,Z2806,Z4170⟩,⟨⟨Z1105,Z6050,Z1105,Z1105⟩,Z2027,(R u57 Z2955 57),(R (R Z4652 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z5177 u48 48) u112 112),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1346,Z6634,Z1346,Z1346⟩,(R u46 Z2296 46),Z3498⟩,⟨⟨Z493,(R (R (R Z5457 u48 48) u91 91) u112 112),Z493,Z493⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z7126 u10 10),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,(R u120 Z2698 120),Z3800⟩,⟨⟨(R Z964 u91 91),(R (R Z5773 u48 48) u112 112),(R Z964 u91 91),(R Z964 u91 91)⟩,Z1871,(R u117 Z2848 117),(R Z4254 u91 91)⟩,⟨⟨Z1128,(R (R Z6168 u10 10) u64 64),Z1128,Z1128⟩,(R u57 Z2089 57),(R u57 Z3012 57),Z4708⟩⟩,⟨⟨⟨(R u65 Z212 65),Z5256,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R (R Z1444 u91 91) u124 124),(R (R Z6746 u6 6) u10 10),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,(R (R Z2426 u15 15) u48 48),Z3577⟩,⟨⟨Z637,(R Z5502 u91 91),Z637,Z637⟩,⟨Z1712,Z7503,Z1712,Z1712⟩,(R u53 Z2736 53),Z3866⟩,⟨⟨(R u68 Z999 68),(R Z5830 u109 109),(R u68 Z999 68),(R u68 Z999 68)⟩,Z1963,(R u120 Z2910 120),(R (R (R Z4342 u48 48) u91 91) u112 112)⟩,⟨⟨Z1175,(R Z6266 u13 13),Z1175,Z1175⟩,(R Z2183 u110 110),(R u57 (R u53 Z3116 53) 57),(R (R Z4965 u15 15) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5070 u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u57 Z1245 57),(R Z6454 u30 30),(R u57 Z1245 57),(R u57 Z1245 57)⟩,Z2223,Z3237⟩,⟨⟨Z328,(R (R Z5319 u91 91) u109 109),Z328,Z328⟩,⟨Z1498,(R Z6871 u6 6),Z1498,Z1498⟩,Z2582,Z3684⟩,⟨⟨(R Z756 u80 80),(R Z5664 u109 109),(R Z756 u80 80),(R Z756 u80 80)⟩,⟨Z1802,(R (R Z7696 u30 30) u64 64),Z1802,Z1802⟩,(R u53 Z2762 53),(R Z4118 u15 15)⟩,⟨⟨(R u117 Z1065 117),(R (R Z5966 u6 6) u13 13),(R u117 Z1065 117),(R u117 Z1065 117)⟩,Z2011,(R u121 Z2941 121),Z4566⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z5136,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1325,(R Z6562 u30 30),Z1325,Z1325⟩,Z2245,Z3341⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5400 u48 48) u112 112) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u32 Z1560 32),(R (R (R Z7067 u10 10) u13 13) u64 64),(R u32 Z1560 32),(R u32 Z1560 32)⟩,Z2660,Z3741⟩,⟨⟨Z905,(R (R Z5737 u48 48) u112 112),Z905,Z905⟩,(R u4 Z1837 4),(R u53 Z2820 53),Z4188⟩,⟨⟨Z1114,Z6094,Z1114,Z1114⟩,(R (R (R Z2054 u8 8) u48 48) u56 56),(R u121 Z2979 121),(R (R (R Z4664 u48 48) u112 112) u124 124)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z5190 u124 124),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1363,Z6654,Z1363,Z1363⟩,(R u46 (R u14 Z2355 14) 46),Z3531⟩,⟨⟨Z526,(R Z5472 u91 91),Z526,Z526⟩,⟨(R u32 (R u16 Z1612 16) 32),(R Z7238 u30 30),(R u32 (R u16 Z1612 16) 32),(R u32 (R u16 Z1612 16) 32)⟩,(R Z2716 u124 124),Z3830⟩,⟨⟨(R Z969 u91 91),(R (R Z5797 u48 48) u112 112),(R Z969 u91 91),(R Z969 u91 91)⟩,(R u117 Z1903 117),(R u120 Z2896 120),(R (R Z4285 u48 48) u112 112)⟩,⟨⟨Z1137,Z6202,Z1137,Z1137⟩,(R u121 Z2117 121),(R u121 Z3036 121),(R Z4920 u15 15)⟩⟩,⟨⟨⟨(R u65 Z219 65),(R Z5282 u124 124),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1469 u30 30),(R (R (R Z6769 u6 6) u13 13) u30 30),(R Z1469 u30 30),(R Z1469 u30 30)⟩,Z2447,Z3594⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z5535 u48 48) u112 112),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1744,(R Z7578 u30 30),Z1744,Z1744⟩,(R u117 Z2740 117),Z3875⟩,⟨⟨(R u68 Z1008 68),(R (R Z5841 u48 48) u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,(R Z1972 u110 110),(R u57 Z2918 57),(R Z4366 u91 91)⟩,⟨⟨Z1179,(R (R Z6290 u13 13) u64 64),Z1179,Z1179⟩,(R Z2187 u110 110),(R u121 (R u117 Z3142 117) 121),(R (R (R Z4995 u15 15) u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5034 u15 15) u109 109),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u32 Z1193 32),Z6374,(R u32 Z1193 32),(R u32 Z1193 32)⟩,Z2194,Z3199⟩,⟨⟨(R Z276 u78 78),(R (R (R Z5295 u48 48) u112 112) u124 124),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1475,(R Z6818 u6 6),Z1475,Z1475⟩,(R Z2452 u112 112),Z3615⟩,⟨⟨Z745,Z5553,Z745,Z745⟩,⟨Z1755,Z7634,Z1755,Z1755⟩,(R u117 Z2747 117),Z3881⟩,⟨⟨(R u68 Z1016 68),(R (R (R Z5850 u48 48) u112 112) u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,Z1977,(R u57 Z2929 57),(R Z4410 u124 124)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5090 u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u121 Z1271 121),(R Z6493 u30 30),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2230,Z3247⟩,⟨⟨(R u68 Z366 68),Z5339,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1544,(R Z6890 u10 10),Z1544,Z1544⟩,Z2609,Z3696⟩,⟨⟨(R u65 Z851 65),(R (R Z5688 u48 48) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1814,(R (R Z7740 u30 30) u64 64),Z1814,Z1814⟩,(R u120 (R u117 Z2783 117) 120),Z4142⟩,⟨⟨(R (R Z1097 u6 6) u30 30),(R Z5994 u6 6),(R (R Z1097 u6 6) u30 30),(R (R Z1097 u6 6) u30 30)⟩,Z2018,Z2946,Z4613⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z5162 u124 124),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1331,Z6594,Z1331,Z1331⟩,Z2270,Z3357⟩,⟨⟨Z470,(R Z5415 u124 124),Z470,Z470⟩,⟨Z1571,(R (R Z7108 u10 10) u30 30),Z1571,Z1571⟩,Z2668,Z3778⟩,⟨⟨Z915,(R Z5758 u124 124),Z915,Z915⟩,(R u68 Z1854 68),(R u120 (R u117 Z2835 117) 120),Z4210⟩,⟨⟨Z1121,(R (R Z6129 u10 10) u30 30),Z1121,Z1121⟩,(R u120 Z2062 120),Z2999,(R (R Z4671 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z5223,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u32 Z1395 32),(R (R (R Z6732 u6 6) u10 10) u13 13),(R u32 Z1395 32),(R u32 Z1395 32)⟩,(R u46 (R u14 Z2367 14) 46),Z3563⟩,⟨⟨(R u68 Z574 68),(R (R (R Z5485 u91 91) u109 109) u124 124),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u1 Z1663 1),(R Z7344 u13 13),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u53 Z2725 53),Z3854⟩,⟨⟨(R u4 Z980 4),Z5809,(R u4 Z980 4),(R u4 Z980 4)⟩,Z1924,(R u120 Z2903 120),(R Z4302 u124 124)⟩,⟨⟨Z1160,(R Z6238 u13 13),Z1160,Z1160⟩,Z2138,Z3072,(R (R Z4937 u15 15) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5040 u15 15) u48 48) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u120 Z1218 120),Z6406,(R u120 Z1218 120),(R u120 Z1218 120)⟩,Z2210,(R Z3208 u110 110)⟩,⟨⟨(R (R Z303 u8 8) u15 15),Z5302,(R (R Z303 u8 8) u15 15),(R (R Z303 u8 8) u15 15)⟩,⟨Z1481,(R Z6833 u6 6),Z1481,Z1481⟩,(R u121 (R u117 Z2544 117) 121),Z3633⟩,⟨⟨Z749,(R (R Z5567 u48 48) u112 112),Z749,Z749⟩,⟨Z1763,(R (R Z7651 u30 30) u64 64),Z1763,Z1763⟩,(R u117 Z2751 117),Z3885⟩,⟨⟨(R u53 Z1038 53),(R Z5860 u124 124),(R u53 Z1038 53),(R u53 Z1038 53)⟩,Z1995,(R u121 Z2934 121),(R (R Z4487 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z5103,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1310 u30 30),Z6506,(R Z1310 u30 30),(R Z1310 u30 30)⟩,Z2236,Z3261⟩,⟨⟨(R u68 Z379 68),(R (R Z5375 u48 48) u112 112),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z7021 u64 64),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,Z2635,Z3729⟩,⟨⟨Z882,(R (R Z5710 u48 48) u112 112),Z882,Z882⟩,⟨Z1818,(R (R Z7762 u30 30) u64 64),Z1818,Z1818⟩,(R u117 Z2787 117),(R (R Z4162 u48 48) u112 112)⟩,⟨⟨(R (R Z1102 u6 6) u30 30),(R Z6010 u6 6),(R (R Z1102 u6 6) u30 30),(R (R Z1102 u6 6) u30 30)⟩,Z2024,(R u57 Z2950 57),(R (R (R Z4624 u48 48) u109 109) u112 112)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z5172 u48 48) u112 112),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1338,Z6622,Z1338,Z1338⟩,(R (R Z2291 u112 112) u124 124),Z3425⟩,⟨⟨(R Z488 u78 78),(R (R (R Z5424 u48 48) u91 91) u112 112),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1599,(R Z7119 u10 10),Z1599,Z1599⟩,Z2681,Z3787⟩,⟨⟨Z940,(R (R Z5769 u48 48) u112 112),Z940,Z940⟩,(R u68 Z1862 68),(R u117 Z2845 117),Z4230⟩,⟨⟨Z1125,(R Z6150 u10 10),Z1125,Z1125⟩,(R Z2078 u112 112),(R u57 Z3003 57),Z4690⟩⟩,⟨⟨⟨(R u65 Z206 65),Z5234,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z6739 u6 6) u10 10),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,Z2413,Z3572⟩,⟨⟨(R u68 Z587 68),(R (R (R Z5492 u48 48) u91 91) u112 112),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u65 Z1700 65),(R (R (R Z7361 u13 13) u30 30) u64 64),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u53 Z2731 53),Z3861⟩,⟨⟨(R u4 Z987 4),(R (R (R Z5821 u48 48) u109 109) u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,Z1954,(R u120 Z2907 120),(R Z4326 u91 91)⟩,⟨⟨Z1165,(R (R Z6254 u13 13) u30 30),Z1165,Z1165⟩,Z2177,(R Z3077 u64 64),(R (R Z4952 u15 15) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5063,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1235,Z6442,Z1235,Z1235⟩,Z2220,(R Z3233 u64 64)⟩,⟨⟨Z322,Z5312,Z322,Z322⟩,⟨Z1495,(R (R (R Z6847 u6 6) u30 30) u64 64),Z1495,Z1495⟩,Z2575,Z3644⟩,⟨⟨(R Z753 u80 80),Z5576,(R Z753 u80 80),(R Z753 u80 80)⟩,⟨Z1790,(R Z7691 u30 30),Z1790,Z1790⟩,(R u53 Z2759 53),Z3954⟩,⟨⟨(R u117 Z1059 117),Z5868,(R u117 Z1059 117),(R u117 Z1059 117)⟩,Z2007,(R u121 Z2938 121),(R (R Z4526 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z5114,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1317,Z6526,Z1317,Z1317⟩,Z2240,Z3331⟩,⟨⟨(R u65 Z418 65),(R (R Z5394 u109 109) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u32 Z1555 32),(R (R (R Z7058 u10 10) u13 13) u30 30),(R u32 Z1555 32),(R u32 Z1555 32)⟩,Z2648,Z3737⟩,⟨⟨Z897,(R (R Z5733 u48 48) u112 112),Z897,Z897⟩,⟨(R u4 Z1833 4),(R Z7831 u64 64),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u53 Z2817 53),(R Z4178 u124 124)⟩,⟨⟨Z1108,Z6058,Z1108,Z1108⟩,Z2028,(R u57 Z2956 57),(R (R Z4654 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z5181,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1347,Z6642,Z1347,Z1347⟩,(R Z2321 u13 13),Z3501⟩,⟨⟨(R (R Z514 u12 12) u15 15),(R (R Z5461 u91 91) u124 124),(R (R Z514 u12 12) u15 15),(R (R Z514 u12 12) u15 15)⟩,⟨(R Z1603 u96 96),(R (R Z7127 u10 10) u64 64),(R Z1603 u96 96),(R Z1603 u96 96)⟩,(R u120 Z2699 120),Z3801⟩,⟨⟨Z966,(R Z5786 u124 124),Z966,Z966⟩,(R u53 Z1879 53),(R u120 Z2893 120),Z4258⟩,⟨⟨Z1129,(R Z6170 u13 13),Z1129,Z1129⟩,(R u57 Z2093 57),(R u57 Z3013 57),(R Z4722 u124 124)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z5261 u48 48) u112 112),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z6747 u6 6) u10 10) u64 64),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,Z2444,Z3589⟩,⟨⟨Z639,(R (R Z5506 u91 91) u124 124),Z639,Z639⟩,⟨Z1734,(R Z7512 u30 30),Z1734,Z1734⟩,(R u117 Z2737 117),Z3868⟩,⟨⟨(R u68 Z1002 68),(R (R Z5835 u109 109) u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,Z1966,(R u120 Z2911 120),(R Z4346 u91 91)⟩,⟨⟨Z1176,(R Z6270 u13 13),Z1176,Z1176⟩,(R Z2184 u110 110),(R u57 (R u53 Z3122 53) 57),(R (R (R Z4972 u15 15) u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5071,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u57 Z1248 57),Z6458,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2224,Z3243⟩,⟨⟨Z329,(R (R (R Z5320 u48 48) u91 91) u112 112),Z329,Z329⟩,⟨Z1499,(R (R Z6873 u6 6) u64 64),Z1499,Z1499⟩,Z2601,Z3689⟩,⟨⟨(R u1 Z814 1),(R (R Z5665 u48 48) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1803,Z7700,Z1803,Z1803⟩,(R u53 Z2763 53),Z4122⟩,⟨⟨(R u117 Z1067 117),(R Z5974 u6 6),(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2012,(R u121 Z2942 121),Z4570⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z5141 u48 48) u112 112),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1326,(R (R Z6566 u30 30) u64 64),Z1326,Z1326⟩,Z2256,Z3351⟩,⟨⟨(R u65 Z430 65),(R (R Z5401 u48 48) u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u32 Z1562 32),(R Z7084 u10 10),(R u32 Z1562 32),(R u32 Z1562 32)⟩,Z2661,Z3750⟩,⟨⟨Z908,(R Z5751 u124 124),Z908,Z908⟩,(R u4 Z1838 4),(R u53 Z2821 53),Z4190⟩,⟨⟨Z1115,(R Z6102 u10 10),Z1115,Z1115⟩,(R (R (R Z2055 u8 8) u48 48) u56 56),(R u121 Z2980 121),(R (R Z4666 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z5201 u48 48) u112 112),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1364,Z6662,Z1364,Z1364⟩,(R u46 Z2356 46),Z3540⟩,⟨⟨Z532,(R (R (R Z5474 u48 48) u91 91) u112 112),Z532,Z532⟩,⟨(R u32 (R u16 Z1614 16) 32),(R Z7248 u30 30),(R u32 (R u16 Z1614 16) 32),(R u32 (R u16 Z1614 16) 32)⟩,(R u53 Z2721 53),Z3833⟩,⟨⟨Z970,(R (R (R Z5799 u48 48) u112 112) u124 124),Z970,Z970⟩,(R u117 Z1907 117),(R u120 Z2899 120),(R (R Z4286 u48 48) u112 112)⟩,⟨⟨Z1151,Z6206,Z1151,Z1151⟩,(R u121 Z2119 121),(R u121 Z3037 121),(R (R Z4922 u15 15) u91 91)⟩⟩,⟨⟨⟨Z225,(R (R (R Z5285 u48 48) u109 109) u112 112),Z225,Z225⟩,⟨(R (R Z1470 u13 13) u30 30),(R (R Z6776 u6 6) u13 13),(R (R Z1470 u13 13) u30 30),(R (R Z1470 u13 13) u30 30)⟩,(R (R Z2448 u109 109) u112 112),Z3595⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z5541,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1746,Z7579,Z1746,Z1746⟩,(R u117 Z2741 117),Z3876⟩,⟨⟨(R u68 Z1010 68),(R (R Z5842 u48 48) u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,Z1973,(R u57 Z2920 57),(R Z4368 u91 91)⟩,⟨⟨Z1180,(R (R Z6292 u13 13) u64 64),Z1180,Z1180⟩,(R Z2188 u110 110),(R u121 (R u117 Z3149 117) 121),(R Z5000 u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z5036 u15 15) u48 48) u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1205 u8 8) u56 56),Z6394,(R (R Z1205 u8 8) u56 56),(R (R Z1205 u8 8) u56 56)⟩,Z2196,(R Z3205 u110 110)⟩,⟨⟨(R Z279 u78 78),(R (R Z5296 u48 48) u112 112),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1476,(R (R Z6828 u6 6) u64 64),Z1476,Z1476⟩,(R u57 (R u53 Z2512 53) 57),Z3617⟩,⟨⟨Z746,(R (R (R Z5559 u48 48) u109 109) u112 112),Z746,Z746⟩,⟨Z1760,Z7640,Z1760,Z1760⟩,(R u117 Z2748 117),Z3882⟩,⟨⟨Z1023,(R (R (R Z5851 u48 48) u112 112) u124 124),Z1023,Z1023⟩,Z1982,(R u121 Z2930 121),Z4414⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5095 u48 48) u91 91) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u121 Z1279 121),(R Z6494 u30 30),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2232,Z3258⟩,⟨⟨(R u68 Z367 68),(R (R Z5356 u48 48) u112 112),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z6892 u10 10),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,Z2611,Z3719⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5690 u48 48) u112 112) u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1815,(R (R Z7747 u30 30) u64 64),Z1815,Z1815⟩,(R u117 Z2784 117),Z4150⟩,⟨⟨(R Z1098 u30 30),(R Z5998 u6 6),(R Z1098 u30 30),(R Z1098 u30 30)⟩,Z2021,(R u57 Z2947 57),(R (R (R Z4621 u48 48) u109 109) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R Z5165 u48 48) u109 109) u112 112),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1335,Z6602,Z1335,Z1335⟩,Z2272,Z3359⟩,⟨⟨Z476,(R Z5416 u124 124),Z476,Z476⟩,⟨Z1593,(R Z7109 u10 10),Z1593,Z1593⟩,Z2670,Z3780⟩,⟨⟨Z916,(R (R (R Z5761 u48 48) u109 109) u112 112),Z916,Z916⟩,(R u68 Z1857 68),(R u120 (R u117 Z2836 117) 120),Z4214⟩,⟨⟨Z1122,(R (R Z6130 u10 10) u30 30),Z1122,Z1122⟩,(R u120 Z2066 120),(R u57 Z3000 57),(R (R Z4672 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z5227 u109 109),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1398,(R (R Z6734 u6 6) u10 10),Z1398,Z1398⟩,(R u46 (R u14 Z2368 14) 46),Z3566⟩,⟨⟨(R u68 Z580 68),(R (R (R Z5488 u48 48) u91 91) u112 112),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u65 Z1689 65),(R Z7348 u13 13),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u53 Z2726 53),Z3858⟩,⟨⟨(R u4 Z982 4),(R (R (R Z5817 u48 48) u109 109) u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,(R u46 Z1935 46),(R u120 Z2904 120),Z4306⟩,⟨⟨Z1162,(R Z6242 u13 13),Z1162,Z1162⟩,(R u46 Z2147 46),(R Z3073 u64 64),(R (R (R Z4945 u15 15) u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5041 u15 15) u48 48) u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u120 Z1221 120),(R Z6410 u30 30),(R u120 Z1221 120),(R u120 Z1221 120)⟩,Z2216,(R Z3209 u110 110)⟩,⟨⟨(R (R Z306 u8 8) u15 15),Z5306,(R (R Z306 u8 8) u15 15),(R (R Z306 u8 8) u15 15)⟩,⟨Z1484,(R Z6834 u6 6),Z1484,Z1484⟩,(R u121 (R u117 Z2550 117) 121),Z3637⟩,⟨⟨Z750,(R (R (R Z5569 u48 48) u112 112) u124 124),Z750,Z750⟩,⟨Z1765,Z7657,Z1765,Z1765⟩,(R u117 Z2752 117),Z3886⟩,⟨⟨(R u117 Z1053 117),(R Z5861 u124 124),(R u117 Z1053 117),(R u117 Z1053 117)⟩,Z2003,(R u121 Z2935 121),(R (R Z4488 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z5107 u109 109),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R (R Z1311 u10 10) u30 30),Z6510,(R (R Z1311 u10 10) u30 30),(R (R Z1311 u10 10) u30 30)⟩,Z2237,Z3263⟩,⟨⟨Z387,(R Z5379 u124 124),Z387,Z387⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z7026 u64 64),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,Z2639,Z3732⟩,⟨⟨Z888,(R (R Z5718 u48 48) u112 112),Z888,Z888⟩,⟨(R u4 Z1822 4),(R (R Z7767 u30 30) u64 64),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u117 Z2788 117),(R (R Z4163 u48 48) u112 112)⟩,⟨⟨Z1103,(R Z6022 u6 6),Z1103,Z1103⟩,Z2025,(R u57 Z2951 57),(R (R Z4638 u109 109) u124 124)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R (R Z5175 u48 48) u112 112) u124 124),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1339,(R Z6626 u64 64),Z1339,Z1339⟩,(R (R Z2293 u112 112) u124 124),Z3488⟩,⟨⟨(R Z491 u78 78),(R Z5430 u91 91),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z7120 u10 10),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,(R Z2689 u56 56),Z3789⟩,⟨⟨Z944,(R (R (R Z5771 u48 48) u112 112) u124 124),Z944,Z944⟩,(R u68 Z1863 68),(R u117 Z2846 117),Z4250⟩,⟨⟨Z1126,(R Z6162 u10 10),Z1126,Z1126⟩,Z2083,(R u57 Z3010 57),(R Z4698 u124 124)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z5251 u48 48) u112 112),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R Z6742 u6 6) u10 10),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,Z2415,Z3574⟩,⟨⟨(R u68 Z592 68),(R (R (R Z5493 u48 48) u91 91) u112 112),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u65 Z1703 65),Z7490,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u53 Z2732 53),Z3862⟩,⟨⟨(R u4 Z989 4),(R (R (R Z5822 u48 48) u109 109) u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,Z1957,(R u120 Z2908 120),(R Z4330 u91 91)⟩,⟨⟨Z1167,(R (R Z6256 u13 13) u30 30),Z1167,Z1167⟩,Z2178,(R Z3078 u64 64),(R (R (R (R Z4959 u15 15) u48 48) u91 91) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5064,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u57 Z1239 57),(R Z6446 u64 64),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2221,(R Z3234 u64 64)⟩,⟨⟨Z323,(R Z5316 u91 91),Z323,Z323⟩,⟨Z1496,(R Z6860 u6 6),Z1496,Z1496⟩,Z2576,Z3647⟩,⟨⟨(R Z754 u80 80),(R Z5585 u124 124),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1796,(R Z7692 u30 30),Z1796,Z1796⟩,(R u53 Z2760 53),(R (R (R Z4094 u15 15) u48 48) u112 112)⟩,⟨⟨(R u117 Z1062 117),(R (R Z5958 u6 6) u10 10),(R u117 Z1062 117),(R u117 Z1062 117)⟩,Z2008,(R u121 Z2939 121),(R (R Z4562 u48 48) u112 112)⟩⟩,⟨⟨⟨Z88,(R (R Z5131 u48 48) u112 112),Z88,Z88⟩,⟨Z1319,(R Z6530 u64 64),Z1319,Z1319⟩,Z2241,Z3337⟩,⟨⟨(R u65 Z421 65),(R (R Z5397 u48 48) u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u32 Z1557 32),(R (R Z7059 u10 10) u13 13),(R u32 Z1557 32),(R u32 Z1557 32)⟩,Z2649,Z3738⟩,⟨⟨Z899,(R (R (R Z5735 u48 48) u112 112) u124 124),Z899,Z899⟩,⟨(R u4 Z1834 4),(R Z7841 u64 64),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u53 Z2818 53),Z4182⟩,⟨⟨Z1110,Z6082,Z1110,Z1110⟩,Z2029,(R u121 Z2977 121),(R (R Z4656 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z5185,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1349,Z6646,Z1349,Z1349⟩,(R u46 Z2353 46),Z3527⟩,⟨⟨(R (R Z515 u12 12) u15 15),(R (R (R Z5466 u48 48) u91 91) u112 112),(R (R Z515 u12 12) u15 15),(R (R Z515 u12 12) u15 15)⟩,⟨(R (R Z1604 u91 91) u96 96),(R (R (R Z7136 u10 10) u30 30) u64 64),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,(R u120 Z2704 120),Z3806⟩,⟨⟨(R Z967 u91 91),(R (R (R Z5789 u48 48) u109 109) u112 112),(R Z967 u91 91),(R Z967 u91 91)⟩,(R u53 Z1885 53),(R u120 Z2894 120),Z4274⟩,⟨⟨Z1134,Z6190,Z1134,Z1134⟩,(R u57 Z2095 57),(R u57 Z3014 57),(R Z4726 u124 124)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z5270 u48 48) u112 112),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R Z6767 u6 6) u13 13),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,Z2445,Z3591⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R Z5507 u91 91) u124 124),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1738,Z7515,Z1738,Z1738⟩,(R u117 Z2738 117),Z3873⟩,⟨⟨(R u68 Z1004 68),(R (R Z5838 u48 48) u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,Z1969,(R u57 Z2914 57),(R (R Z4358 u91 91) u124 124)⟩,⟨⟨Z1177,(R Z6274 u13 13),Z1177,Z1177⟩,(R Z2185 u110 110),(R u57 (R u53 Z3123 53) 57),(R Z4978 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5072,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u57 Z1250 57),Z6462,(R u57 Z1250 57),(R u57 Z1250 57)⟩,Z2225,Z3244⟩,⟨⟨Z330,(R Z5325 u91 91),Z330,Z330⟩,⟨Z1531,(R (R Z6882 u6 6) u64 64),Z1531,Z1531⟩,Z2602,Z3690⟩,⟨⟨(R u65 Z840 65),(R (R Z5673 u48 48) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1805,Z7702,Z1805,Z1805⟩,(R u120 (R u117 Z2780 117) 120),Z4126⟩,⟨⟨(R u117 Z1069 117),(R Z5982 u6 6),(R u117 Z1069 117),(R u117 Z1069 117)⟩,Z2013,(R u121 Z2943 121),(R Z4578 u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z5150 u48 48) u112 112),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1328,(R (R Z6568 u30 30) u64 64),Z1328,Z1328⟩,(R (R Z2264 u12 12) u48 48),Z3352⟩,⟨⟨(R u65 Z431 65),(R (R Z5402 u48 48) u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1564,(R Z7093 u10 10),Z1564,Z1564⟩,Z2662,Z3756⟩,⟨⟨Z911,(R (R Z5754 u48 48) u112 112),Z911,Z911⟩,(R u68 Z1848 68),(R u53 Z2822 53),(R Z4194 u91 91)⟩,⟨⟨Z1116,(R (R Z6106 u10 10) u13 13),Z1116,Z1116⟩,(R (R (R Z2056 u8 8) u48 48) u56 56),(R u121 Z2981 121),(R (R Z4668 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z5207,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1366,Z6666,Z1366,Z1366⟩,(R u46 (R u14 Z2357 14) 46),Z3543⟩,⟨⟨(R Z540 u91 91),(R Z5476 u91 91),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u32 (R u16 Z1623 16) 32),(R (R Z7256 u30 30) u64 64),(R u32 (R u16 Z1623 16) 32),(R u32 (R u16 Z1623 16) 32)⟩,(R u53 Z2722 53),Z3835⟩,⟨⟨(R u4 Z973 4),(R (R Z5800 u48 48) u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,(R u117 Z1909 117),(R u120 Z2900 120),(R (R Z4287 u48 48) u112 112)⟩,⟨⟨Z1156,Z6210,Z1156,Z1156⟩,(R u121 Z2123 121),(R u121 Z3039 121),(R Z4923 u15 15)⟩⟩,⟨⟨⟨Z264,(R (R Z5289 u109 109) u124 124),Z264,Z264⟩,⟨(R (R Z1471 u13 13) u30 30),(R (R (R Z6778 u6 6) u13 13) u64 64),(R (R Z1471 u13 13) u30 30),(R (R Z1471 u13 13) u30 30)⟩,(R (R Z2449 u109 109) u112 112),Z3596⟩,⟨⟨Z742,(R (R Z5544 u48 48) u112 112),Z742,Z742⟩,⟨Z1749,(R Z7588 u30 30),Z1749,Z1749⟩,(R u117 Z2742 117),Z3877⟩,⟨⟨(R u68 Z1012 68),(R (R (R Z5844 u48 48) u112 112) u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,(R Z1974 u110 110),(R u57 Z2922 57),Z4382⟩,⟨⟨Z1181,Z6350,Z1181,Z1181⟩,Z2189,Z3158,(R (R (R Z5014 u15 15) u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z5037 u15 15) u48 48) u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u120 Z1212 120),(R Z6398 u64 64),(R u120 Z1212 120),(R u120 Z1212 120)⟩,Z2198,Z3206⟩,⟨⟨(R Z280 u78 78),(R (R Z5297 u48 48) u112 112),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1478,(R (R Z6829 u6 6) u30 30),Z1478,Z1478⟩,(R u57 (R u53 Z2518 53) 57),Z3619⟩,⟨⟨Z747,(R Z5564 u109 109),Z747,Z747⟩,⟨Z1761,(R Z7642 u64 64),Z1761,Z1761⟩,(R u117 Z2749 117),Z3883⟩,⟨⟨(R u53 Z1027 53),(R (R Z5852 u48 48) u112 112),(R u53 Z1027 53),(R u53 Z1027 53)⟩,Z1984,(R u121 Z2932 121),Z4474⟩⟩,⟨⟨⟨Z35,(R Z5100 u91 91),Z35,Z35⟩,⟨(R u121 Z1280 121),Z6498,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2234,Z3259⟩,⟨⟨(R u68 Z372 68),(R (R Z5366 u48 48) u112 112),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1548 u96 96),Z6910,(R Z1548 u96 96),(R Z1548 u96 96)⟩,Z2623,Z3725⟩,⟨⟨Z859,(R (R Z5691 u48 48) u112 112),Z859,Z859⟩,⟨Z1816,(R (R Z7753 u30 30) u64 64),Z1816,Z1816⟩,(R u117 Z2785 117),Z4154⟩,⟨⟨(R (R Z1100 u6 6) u30 30),(R Z6002 u6 6),(R (R Z1100 u6 6) u30 30),(R (R Z1100 u6 6) u30 30)⟩,Z2022,(R u57 Z2948 57),(R (R (R Z4622 u48 48) u109 109) u112 112)⟩⟩,⟨⟨⟨(R (R (R u4 Z158 4) u8 8) u12 12),(R Z5167 u109 109),(R (R (R u4 Z158 4) u8 8) u12 12),(R (R (R u4 Z158 4) u8 8) u12 12)⟩,⟨Z1336,Z6610,Z1336,Z1336⟩,(R (R Z2289 u112 112) u124 124),Z3382⟩,⟨⟨Z482,Z5417,Z482,Z482⟩,⟨Z1594,(R (R Z7117 u10 10) u64 64),Z1594,Z1594⟩,Z2675,Z3784⟩,⟨⟨Z917,(R (R Z5765 u109 109) u124 124),Z917,Z917⟩,(R u68 Z1859 68),(R u117 Z2843 117),(R Z4222 u109 109)⟩,⟨⟨Z1123,(R Z6138 u10 10),Z1123,Z1123⟩,(R u120 Z2068 120),(R u57 Z3001 57),Z4676⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z5228 u48 48) u112 112),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u32 Z1401 32),(R (R Z6737 u6 6) u10 10),(R u32 Z1401 32),(R u32 Z1401 32)⟩,Z2401,Z3568⟩,⟨⟨(R u68 Z581 68),(R (R (R Z5489 u48 48) u91 91) u112 112),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u65 Z1692 65),(R Z7350 u13 13),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u53 Z2728 53),Z3859⟩,⟨⟨(R u4 Z984 4),(R (R (R Z5818 u48 48) u109 109) u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,(R Z1947 u6 6),(R u120 Z2905 120),Z4310⟩,⟨⟨Z1163,(R Z6246 u13 13),Z1163,Z1163⟩,Z2166,(R Z3074 u64 64),(R (R Z4949 u15 15) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5046 u15 15),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u120 Z1224 120),Z6414,(R u120 Z1224 120),(R u120 Z1224 120)⟩,Z2217,Z3211⟩,⟨⟨Z316,(R Z5310 u124 124),Z316,Z316⟩,⟨Z1485,(R Z6836 u6 6),Z1485,Z1485⟩,(R u121 (R u117 Z2551 117) 121),Z3641⟩,⟨⟨Z751,(R (R Z5570 u48 48) u112 112),Z751,Z751⟩,⟨Z1782,(R Z7659 u64 64),Z1782,Z1782⟩,Z2753,Z3919⟩,⟨⟨(R u117 Z1056 117),(R Z5866 u124 124),(R u117 Z1056 117),(R u117 Z1056 117)⟩,Z2004,(R u121 Z2936 121),Z4490⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z5108 u48 48) u112 112),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1315,Z6513,Z1315,Z1315⟩,Z2238,(R u120 Z3292 120)⟩,⟨⟨(R u1 Z402 1),(R (R Z5383 u48 48) u112 112),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1553,(R Z7035 u64 64),Z1553,Z1553⟩,Z2646,Z3733⟩,⟨⟨Z892,(R (R (R Z5725 u48 48) u109 109) u112 112),Z892,Z892⟩,⟨(R u4 Z1827 4),(R (R Z7768 u30 30) u64 64),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u117 Z2789 117),Z4166⟩,⟨⟨Z1104,(R (R Z6026 u6 6) u64 64),Z1104,Z1104⟩,Z2026,(R u57 Z2953 57),(R (R Z4650 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z5176 u48 48) u112 112),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1340,Z6630,Z1340,Z1340⟩,(R (R Z2294 u112 112) u124 124),Z3489⟩,⟨⟨(R Z492 u78 78),(R (R (R Z5447 u48 48) u91 91) u112 112),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z7123 u10 10),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,(R u120 Z2693 120),Z3792⟩,⟨⟨Z956,(R (R Z5772 u48 48) u112 112),Z956,Z956⟩,(R u68 Z1864 68),(R u117 Z2847 117),Z4252⟩,⟨⟨Z1127,(R (R Z6166 u10 10) u64 64),Z1127,Z1127⟩,(R u57 Z2086 57),(R u57 Z3011 57),Z4706⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z5255 u124 124),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R Z6745 u6 6) u10 10),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,Z2418,Z3575⟩,⟨⟨(R Z595 u80 80),(R Z5498 u91 91),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨Z1706,(R Z7502 u30 30),Z1706,Z1706⟩,(R u53 Z2735 53),Z3864⟩,⟨⟨(R u4 Z990 4),(R Z5826 u109 109),(R u4 Z990 4),(R u4 Z990 4)⟩,Z1962,(R u120 Z2909 120),(R (R Z4338 u91 91) u109 109)⟩,⟨⟨Z1169,(R Z6262 u13 13),Z1169,Z1169⟩,Z2182,(R u57 (R u53 Z3110 53) 57),(R (R (R Z4963 u15 15) u91 91) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5066 u48 48) u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u57 Z1242 57),Z6450,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2222,(R Z3235 u64 64)⟩,⟨⟨Z327,(R Z5317 u91 91),Z327,Z327⟩,⟨Z1497,(R (R Z6862 u6 6) u64 64),Z1497,Z1497⟩,Z2581,Z3675⟩,⟨⟨(R Z755 u80 80),(R (R Z5656 u48 48) u112 112),(R Z755 u80 80),(R Z755 u80 80)⟩,⟨Z1799,(R Z7694 u30 30),Z1799,Z1799⟩,(R u53 Z2761 53),(R (R (R Z4096 u15 15) u48 48) u112 112)⟩,⟨⟨(R u117 Z1064 117),(R Z5962 u6 6),(R u117 Z1064 117),(R u117 Z1064 117)⟩,Z2010,(R u121 Z2940 121),(R (R Z4564 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z5135 u124 124),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1320,(R Z6534 u30 30),Z1320,Z1320⟩,Z2242,Z3339⟩,⟨⟨(R u65 Z422 65),(R (R Z5398 u48 48) u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u32 Z1558 32),(R (R Z7065 u10 10) u13 13),(R u32 Z1558 32),(R u32 Z1558 32)⟩,Z2658,Z3739⟩,⟨⟨Z901,(R (R Z5736 u48 48) u112 112),Z901,Z901⟩,(R u4 Z1836 4),(R u53 Z2819 53),Z4186⟩,⟨⟨Z1113,Z6090,Z1113,Z1113⟩,(R (R Z2052 u8 8) u48 48),(R u121 Z2978 121),(R (R (R Z4662 u48 48) u112 112) u124 124)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z5186,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1358,(R Z6650 u64 64),Z1358,Z1358⟩,(R u46 Z2354 46),Z3528⟩,⟨⟨Z523,(R (R Z5470 u91 91) u124 124),Z523,Z523⟩,⟨(R u32 Z1611 32),(R Z7217 u30 30),(R u32 Z1611 32),(R u32 Z1611 32)⟩,(R u120 Z2705 120),Z3823⟩,⟨⟨(R Z968 u91 91),(R (R Z5796 u48 48) u112 112),(R Z968 u91 91),(R Z968 u91 91)⟩,(R u117 Z1900 117),(R u120 Z2895 120),(R Z4282 u109 109)⟩,⟨⟨Z1135,(R Z6194 u30 30),Z1135,Z1135⟩,(R u121 Z2112 121),(R u57 Z3015 57),(R (R (R Z4914 u15 15) u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R Z5278 u48 48) u112 112),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1447,(R (R Z6768 u6 6) u13 13),Z1447,Z1447⟩,Z2446,Z3593⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R Z5525 u48 48) u112 112),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1743,(R (R Z7530 u30 30) u64 64),Z1743,Z1743⟩,(R u117 Z2739 117),Z3874⟩,⟨⟨(R u68 Z1006 68),(R (R (R Z5840 u48 48) u112 112) u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,(R Z1971 u110 110),(R u57 Z2917 57),(R Z4362 u91 91)⟩,⟨⟨Z1178,(R Z6286 u13 13),Z1178,Z1178⟩,Z2186,(R u121 (R u117 Z3136 117) 121),(R (R Z4994 u15 15) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5081 u48 48) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u121 Z1268 121),Z6486,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2226,Z3245⟩,⟨⟨Z332,(R Z5326 u91 91),Z332,Z332⟩,⟨Z1533,(R Z6884 u10 10),Z1533,Z1533⟩,Z2607,Z3691⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5680 u48 48) u109 109) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1808,(R Z7704 u64 64),Z1808,Z1808⟩,(R u120 (R u117 Z2781 117) 120),(R Z4130 u91 91)⟩,⟨⟨Z1070,(R Z5986 u6 6),Z1070,Z1070⟩,Z2014,(R u121 Z2944 121),Z4582⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z5158 u48 48) u112 112),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1329,Z6570,Z1329,Z1329⟩,(R (R Z2267 u12 12) u48 48),Z3353⟩,⟨⟨Z436,Z5407,Z436,Z436⟩,⟨Z1566,(R Z7098 u10 10),Z1566,Z1566⟩,Z2665,Z3775⟩,⟨⟨Z913,Z5755,Z913,Z913⟩,(R u68 Z1851 68),(R u120 (R u117 Z2833 117) 120),Z4198⟩,⟨⟨Z1118,(R Z6122 u10 10),Z1118,Z1118⟩,(R u120 Z2059 120),(R u121 Z2982 121),(R (R Z4669 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R (R Z5215 u48 48) u91 91) u112 112),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1367,Z6682,Z1367,Z1367⟩,(R u46 (R u14 Z2358 14) 46),Z3547⟩,⟨⟨Z541,(R Z5479 u91 91),Z541,Z541⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R Z7333 u13 13) u30 30),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,(R u53 Z2723 53),Z3837⟩,⟨⟨(R u4 Z976 4),(R (R Z5801 u48 48) u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,(R u117 Z1913 117),(R u120 Z2901 120),Z4290⟩,⟨⟨Z1157,Z6226,Z1157,Z1157⟩,(R u121 Z2125 121),(R (R Z3050 u91 91) u124 124),(R (R (R Z4930 u15 15) u48 48) u112 112)⟩⟩,⟨⟨⟨Z270,(R Z5290 u109 109),Z270,Z270⟩,⟨(R (R Z1472 u13 13) u30 30),(R Z6795 u6 6),(R (R Z1472 u13 13) u30 30),(R (R Z1472 u13 13) u30 30)⟩,(R (R Z2450 u109 109) u112 112),Z3613⟩,⟨⟨Z743,Z5550,Z743,Z743⟩,⟨Z1750,(R (R Z7596 u30 30) u64 64),Z1750,Z1750⟩,(R u117 Z2744 117),Z3879⟩,⟨⟨(R u68 Z1013 68),(R (R Z5845 u48 48) u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,(R Z1975 u110 110),(R u57 Z2927 57),(R (R Z4394 u48 48) u112 112)⟩,⟨⟨Z1182,Z6358,Z1182,Z1182⟩,Z2190,(R (R Z3180 u30 30) u64 64),(R (R (R Z5022 u15 15) u48 48) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22427 ok22427)
