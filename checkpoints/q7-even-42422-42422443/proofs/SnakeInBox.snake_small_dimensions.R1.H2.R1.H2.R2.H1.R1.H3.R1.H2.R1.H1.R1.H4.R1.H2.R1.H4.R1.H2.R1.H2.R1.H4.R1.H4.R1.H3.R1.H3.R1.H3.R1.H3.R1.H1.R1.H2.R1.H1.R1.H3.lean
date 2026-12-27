import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s32029 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162439) (lf 6789122479731647971354) (lf 90117)) (node (lf 15637749927) (lf 688156) (lf 15637749927) (lf 15637749927)) (node (lf 100344827939109294114947140) (lf 8265069186607118663734) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 909355) (lf 137999850012710) (lf 909355) (lf 909355))) (node (node (lf 1138699) (lf 3506547) (lf 972865486348484640) (lf 1138699)) (node (lf 1466515) (lf 1035951066443415580) (lf 1466515) (lf 1466515)) (node (lf 48934106488855) (lf 9371909871923351961676) (lf 48934106488855) (lf 48934106488855)) (node (lf 679987) (lf 5460875833932270125068) (lf 679987) (lf 679987))) (node (node (lf 10403111059) (lf 16644087928) (lf 8191345264005464424508) (lf 10403111059)) (node (lf 94905178124558541550665754) (lf 126457528238156) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9224371956933029675162) (lf 9372081014206750490710) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1121531563521933496) (lf 8117414146134136815628) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 51131384569883) (lf 1135009369605242938) (lf 51131384569883) (lf 51131384569883)) (node (lf 55531042086981) (lf 136347495596076) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332690018337) (lf 1022401787874983958) (lf 53332690018337) (lf 53332690018337)) (node (lf 3293461) (lf 7969714097152671875092) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1597575) (lf 3424597) (lf 8117396139432208695322) (lf 1597575)) (node (lf 837765199679471754) (lf 963865983540641820) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1695823) (lf 9298167919530025418806) (lf 1695823) (lf 1695823)) (node (lf 2056395) (lf 1022438074040942648) (lf 2056395) (lf 2056395))) (node (node (lf 42333143932939) (lf 3408255) (lf 7010591501604692099110) (lf 42333143932939)) (node (lf 16443187365) (lf 14630469676) (lf 16443187365) (lf 16443187365)) (node (lf 135804653068487) (lf 8265105228598277226574) (lf 135804653068487) (lf 135804653068487)) (node (lf 1728691) (lf 8117234002149041668108) (lf 1728691) (lf 1728691))) (node (node (lf 10256777044238889312262) (lf 8926298156) (lf 8117540278809540624454) (lf 10256777044238889312262)) (node (lf 68723570860077) (lf 819284) (lf 68723570860077) (lf 68723570860077)) (node (lf 68725987057749) (lf 9298276032309361573990) (lf 68725987057749) (lf 68725987057749)) (node (lf 1139548161054703836) (lf 8560280119092047478796) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1297089471455658008) (lf 123151745449991) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 127008023060679) (lf 1144050653250650156) (lf 127008023060679) (lf 127008023060679)) (node (lf 123710025179297) (lf 1044959918186889238) (lf 123710025179297) (lf 123710025179297)) (node (lf 3178789) (lf 846758099175309332) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1613957) (lf 3440987) (lf 8117306070738196004896) (lf 1613957)) (node (lf 91277957943849737030778894) (lf 981896874993221660) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1071978770998018190) (lf 1116994970223018042) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7449927759) (lf 1130525564877914172) (lf 7449927759) (lf 7449927759))) (node (node (lf 783705509597364358) (lf 9060384796) (lf 8117540261217354580006) (lf 783705509597364358)) (node (lf 93696104730989123407855654) (lf 136351119769646) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 66526963769429) (lf 1008923970718318676) (lf 66526963769429) (lf 66526963769429)) (node (lf 8523800679) (lf 8191048000041778364428) (lf 8523800679) (lf 8523800679))) (node (node (lf 5972959257) (lf 1135002772535476270) (lf 5972959257) (lf 5972959257)) (node (lf 17114325175) (lf 139652607492186) (lf 17114325175) (lf 17114325175)) (node (lf 138553499295948) (lf 1022424876948422668) (lf 138553499295948) (lf 138553499295948)) (node (lf 9408965512754617893054) (lf 8117396132835138928654) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10773348921001831055364) (lf 119855827943514) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7047028805) (lf 1116988373153251374) (lf 7047028805) (lf 7047028805)) (node (lf 107598678076773038304280644) (lf 1022408385615937568) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3457327) (lf 8560280123490093989908) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1106053) (lf 3178857) (lf 8191183119025716002848) (lf 1106053)) (node (lf 11215841098488869093392) (lf 6711574556) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14698569923) (lf 9298276008120105762874) (lf 14698569923) (lf 14698569923)) (node (lf 15906709681) (lf 124807857963078) (lf 15906709681) (lf 15906709681))) (node (node (lf 9731956877) (lf 11678048302) (lf 7969876246530466807864) (lf 9731956877)) (node (lf 1405154423445192728) (lf 113262180548666) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 1117015867454455960) (lf 1117019159478976596) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 2039929) (lf 7969741114352389636108) (lf 2039929) (lf 2039929))) (node (node (lf 120409073868947) (lf 1035927978913873974) (lf 120409073868947) (lf 120409073868947)) (node (lf 104466222612656) (lf 1008901980485435436) (lf 104466222612656) (lf 104466222612656)) (node (lf 140202833862863) (lf 124804099866638) (lf 140202833862863) (lf 140202833862863)) (node (lf 3260681) (lf 6493947549655459119124) (lf 3260681) (lf 3260681))) (node (node (lf 8486322024707362447494) (lf 1117019160351539302) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 13893214411) (lf 9372080992216517935150) (lf 13893214411) (lf 13893214411)) (node (lf 66527500738601) (lf 1022413883442593828) (lf 66527500738601) (lf 66527500738601)) (node (lf 3309881) (lf 828744800177422358) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 286731) (lf 3293511) (lf 7969714100451206758426) (lf 286731)) (node (lf 12416589993) (lf 819228) (lf 12416589993) (lf 12416589993)) (node (lf 100344827939109294114897932) (lf 1116992771199762486) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 109412288176133264657432618) (lf 846773493613166640) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 9597722763) (lf 3473785) (lf 8191327234213792120864) (lf 9597722763)) (node (lf 12550824099) (lf 138546787418140) (lf 12550824099) (lf 12550824099)) (node (lf 103367511432038389123694614) (lf 9371927886321861476428) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2007267) (lf 8117206980551277395980) (lf 2007267) (lf 2007267))) (node (node (lf 14161240211) (lf 16912449543) (lf 990896377800818750) (lf 14161240211)) (node (lf 105016045559963) (lf 13825114190) (lf 105016045559963) (lf 105016045559963)) (node (lf 1810525) (lf 1135026961187111002) (lf 1810525) (lf 1810525)) (node (lf 2056315) (lf 7305766414088694906892) (lf 2056315) (lf 2056315))) (node (node (lf 33537319477261) (lf 981896877879017548) (lf 33537319477261) (lf 33537319477261)) (node (lf 918844288368394372) (lf 1135024762163740716) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 53332555800657) (lf 1022418280549646358) (lf 53332555800657) (lf 53332555800657)) (node (lf 3227927) (lf 6789140490831622602772) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1335443) (lf 3408215) (lf 8191201130125690634266) (lf 1335443)) (node (lf 33538393350181) (lf 1008906378532012060) (lf 33538393350181) (lf 33538393350181)) (node (lf 52232238784527) (lf 9298276005921082507318) (lf 52232238784527) (lf 52232238784527)) (node (lf 1941613) (lf 882808887701962812) (lf 1941613) (lf 1941613))) (node (node (lf 81000833945388945089052676) (lf 3539327) (lf 8191183122324250886182) (lf 81000833945388945089052676)) (node (lf 846777896962130068) (lf 16912449580) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 9076798002144061571270) (lf 9150566958536455831630) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121131109) (lf 6936651388628737638412) (lf 8121131109) (lf 8121131109))) (node (node (lf 7896026202252887867526) (lf 138547391594540) (lf 8191345279398627213400) (lf 7896026202252887867526)) (node (lf 16980091067) (lf 17046683732) (lf 16980091067) (lf 16980091067)) (node (lf 68725987057693) (lf 138001326563388) (lf 68725987057693) (lf 68725987057693)) (node (lf 2089087) (lf 7010438366023221690382) (lf 2089087) (lf 2089087))) (node (node (lf 15100813465) (lf 126452763508820) (lf 15100813465) (lf 15100813465)) (node (lf 7896134315035445444742) (lf 9150404811357684154414) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1013431976714764448) (lf 1022413882771505178) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3309861) (lf 855765298430066708) (lf 3309861) (lf 3309861)))) (node (node (node (lf 581639) (lf 3318163) (lf 7969741125347505913888) (lf 581639)) (node (lf 97318524477583) (lf 1117004865827602460) (lf 97318524477583) (lf 97318524477583)) (node (lf 101553310987325458780586000) (lf 9298122885732774887482) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7449731119) (lf 1022435875420307518) (lf 7449731119) (lf 7449731119))) (node (node (lf 927837190347636870) (lf 123154362794012) (lf 882802289357127728) (lf 927837190347636870)) (node (lf 135802102669479) (lf 112162400469046) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709622509769) (lf 1135024762163740756) (lf 123709622509769) (lf 123709622509769)) (node (lf 7986798647) (lf 6936696424625011425292) (lf 7986798647) (lf 7986798647))) (node (node (lf 12416393367) (lf 837769595174993974) (lf 12416393367) (lf 12416393367)) (node (lf 140200551833775) (lf 138553498501216) (lf 140200551833775) (lf 140200551833775)) (node (lf 69825498701915) (lf 1022435872064864268) (lf 69825498701915) (lf 69825498701915)) (node (lf 8389599329) (lf 8117450176030667472910) (lf 8389599329) (lf 8389599329))) (node (node (lf 56628540203047) (lf 123154228609120) (lf 56628540203047) (lf 56628540203047)) (node (lf 13490512069) (lf 9298122879135705120814) (lf 13490512069) (lf 13490512069)) (node (lf 57731273252903) (lf 1022420480244023328) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211569) (lf 8117261029244364079126) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1646727) (lf 3359083) (lf 8117414157129253093408) (lf 1646727)) (node (lf 11879702673) (lf 139646433132572) (lf 11879702673) (lf 11879702673)) (node (lf 51133264076869) (lf 9298086866831360507980) (lf 51133264076869) (lf 51133264076869)) (node (lf 15973843120) (lf 1044959921408114758) (lf 15973843120) (lf 15973843120))) (node (node (lf 11879456909) (lf 12483354682) (lf 972878680488017976) (lf 11879456909)) (node (lf 16711622839) (lf 123157785346106) (lf 16711622839) (lf 16711622839)) (node (lf 104576584825608357357961242) (lf 1144050653250650196) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8121131097) (lf 792710505600253964) (lf 8121131097) (lf 8121131097))) (node (node (lf 119859250946194) (lf 1144014369836744758) (lf 119859250946194) (lf 119859250946194)) (node (lf 103366442483872) (lf 1008906378532012076) (lf 103366442483872) (lf 103366442483872)) (node (lf 140202699579599) (lf 1022405086275698708) (lf 140202699579599) (lf 140202699579599)) (node (lf 3195149) (lf 7231817312605183361044) (lf 3195149) (lf 3195149))) (node (node (lf 3288670247) (lf 1144040758250029158) (lf 3288670247) (lf 3288670247)) (node (lf 13893198019) (lf 837769592960401462) (lf 13893198019) (lf 13893198019)) (node (lf 16712016103) (lf 1022424878559035428) (lf 16712016103) (lf 16712016103)) (node (lf 3440955) (lf 8117414151631694954518) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457357) (lf 8117306067439661121562) (lf 77978150488493595035746308)) (node (lf 3154485291) (lf 17046683676) (lf 3154485291) (lf 3154485291)) (node (lf 130305886822541) (lf 9150548930943806783542) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941707) (lf 846777891659677752) (lf 1941707) (lf 1941707))) (node (node (lf 10403045515) (lf 3391869) (lf 7231952429390097743908) (lf 10403045515)) (node (lf 12416606357) (lf 1144040757645852700) (lf 12416606357) (lf 12416606357)) (node (lf 135804653084887) (lf 9298194953222417596492) (lf 135804653084887) (lf 135804653084887)) (node (lf 2023651) (lf 6124985642184786214924) (lf 2023651) (lf 2023651))) (node (node (lf 10182728842672787832836) (lf 17046757502) (lf 8117459212916736180292) (lf 10182728842672787832836)) (node (lf 105015911211163) (lf 13825245262) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332555816989) (lf 1035951066443448416) (lf 53332555816989) (lf 53332555816989)) (node (lf 1007675) (lf 8191210129628363997196) (lf 1007675) (lf 1007675))) (node (node (lf 51129237020685) (lf 1135019265209892940) (lf 51129237020685) (lf 51129237020685)) (node (lf 1630279) (lf 1144034160575987756) (lf 1630279) (lf 1630279)) (node (lf 53332555735073) (lf 1022421579084578838) (lf 53332555735073) (lf 53332555735073)) (node (lf 3244315) (lf 8191102047635353419796) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1089541) (lf 3178841) (lf 8117459189826991996954) (lf 1089541)) (node (lf 90673421238059478307651596) (lf 1144014369366392860) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 52232104501263) (lf 9150503897146556252218) (lf 52232104501263) (lf 52232104501263)) (node (lf 8389501005) (lf 103360737443900) (lf 8389501005) (lf 8389501005))) (node (node (lf 112159850864772) (lf 8925839388) (lf 855775194034716710) (lf 112159850864772)) (node (lf 1098981675118133396) (lf 112161863598126) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 9076798002144061472918) (lf 8486511193479468286030) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7852564565) (lf 5903651734897633214476) (lf 7852564565) (lf 7852564565))) (node (node (lf 1677910037) (lf 918829990421299246) (lf 1677910037) (lf 1677910037)) (node (lf 34638576148527) (lf 136353804124246) (lf 34638576148527) (lf 34638576148527)) (node (lf 68725718491165) (lf 1022401787203895308) (lf 68725718491165) (lf 68725718491165)) (node (lf 115457101795695841518534718) (lf 8117261024846317568014) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 3422855203) (lf 138547525812308) (lf 3422855203) (lf 3422855203)) (node (lf 8486466157489704943750) (lf 9150422825756193669166) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 827491) (lf 1130506870898262042) (lf 827491) (lf 827491)) (node (lf 3227943) (lf 8191237155624174780436) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1630343) (lf 3424613) (lf 7969786161343779700768) (lf 1630343)) (node (lf 105015105872015) (lf 981897974504865820) (lf 105015105872015) (lf 105015105872015)) (node (lf 1728595) (lf 9298140900131284402234) (lf 1728595) (lf 1728595)) (node (lf 1958063) (lf 1044959920871243838) (lf 1958063) (lf 1958063))) (node (node (lf 3288473615) (lf 136348368306204) (lf 8117540266714912718896) (lf 3288473615)) (node (lf 135801968320663) (lf 119858981978166) (lf 135801968320663) (lf 135801968320663)) (node (lf 136903762043033) (lf 123152013983828) (lf 136903762043033) (lf 136903762043033)) (node (lf 16712130775) (lf 7969714092754625363980) (lf 16712130775) (lf 16712130775))) (node (node (lf 14563877013) (lf 963870384741597238) (lf 14563877013) (lf 14563877013)) (node (lf 12819341473) (lf 16912449636) (lf 12819341473) (lf 12819341473)) (node (lf 69825364451415) (lf 1044959917515800588) (lf 69825364451415) (lf 69825364451415)) (node (lf 3416479) (lf 8560280120191559106574) (lf 3416479) (lf 3416479))) (node (node (lf 88859811120685952419553286) (lf 1135030260460388448) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 15638012101) (lf 9298167915131978907694) (lf 15638012101) (lf 15638012101)) (node (lf 128108608413863) (lf 1022425977802244128) (lf 128108608413863) (lf 128108608413863)) (node (lf 3408183) (lf 7969714098252183502870) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1646725) (lf 3506539) (lf 855771895499833376) (lf 1646725)) (node (lf 1450129) (lf 1035945568885194780) (lf 1450129) (lf 1450129)) (node (lf 102762974726248130400632900) (lf 112156897607756) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 958547) (lf 138003608223824) (lf 958547) (lf 958547))) (node (node (lf 1543675923) (lf 14362402902) (lf 8117423179721670639676) (lf 1543675923)) (node (lf 1515689) (lf 138550948364346) (lf 1515689) (lf 1515689)) (node (lf 122610379350227) (lf 9298140915524447191126) (lf 122610379350227) (lf 122610379350227)) (node (lf 66527500640313) (lf 7231952416195958210572) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 18143888236557) (lf 102263507550266) (lf 18143888236557) (lf 18143888236557)) (node (lf 13356277955) (lf 1116994970222805036) (lf 13356277955) (lf 13356277955)) (node (lf 1144037465621479630) (lf 846758100450377748) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3162383) (lf 8191048004439824875540) (lf 3162383) (lf 3162383))) (node (node (lf 3825541157) (lf 1144052852273938439) (lf 3825541157) (lf 3825541157)) (node (lf 14698504331) (lf 9371783759039157452854) (lf 14698504331) (lf 14698504331)) (node (lf 16712016041) (lf 1022418281623388198) (lf 16712016041) (lf 16712016041)) (node (lf 3350935) (lf 8191210135125922136086) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597573) (lf 3244369) (lf 8117360110635189665818) (lf 1597573)) (node (lf 12550791339) (lf 6711246876) (lf 12550791339) (lf 12550791339)) (node (lf 1062962225558880396) (lf 8486484158687564480566) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1958091) (lf 1022424879901212728) (lf 1958091) (lf 1958091))) (node (node (lf 13624369291) (lf 3506557) (lf 8117450188125295378468) (lf 13624369291)) (node (lf 12685090981) (lf 12214255660) (lf 12685090981) (lf 12685090981)) (node (lf 135804250415255) (lf 1117005965339295822) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056403) (lf 7010429357724455305228) (lf 2056403) (lf 2056403))) (node (node (lf 83572884127876) (lf 112159112134700) (lf 8191327254005001420868) (lf 83572884127876)) (node (lf 9224218816401005428890) (lf 139651802185806) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 68725718605901) (lf 9371981940512506298464) (lf 68725718605901) (lf 68725718605901)) (node (lf 2056379) (lf 972854491232206860) (lf 2056379) (lf 2056379))) (node (node (lf 85837127663781805736230924) (lf 1144027564110495822) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 98531217821732469624815622) (lf 1117019159478976556) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6510288929) (lf 124804636737558) (lf 6510288929) (lf 6510288929)) (node (lf 3211553) (lf 8117396136133673811988) (lf 3211553) (lf 3211553)))) (node (node (node (lf 565253) (lf 3293529) (lf 8191345245313766752282) (lf 565253)) (node (lf 34637904994319) (lf 1116994970222805020) (lf 34637904994319) (lf 34637904994319)) (node (lf 131406606491791) (lf 927843784531230778) (lf 131406606491791) (lf 131406606491791)) (node (lf 1941709) (lf 990895278759051324) (lf 1941709) (lf 1941709))) (node (node (lf 9961593105863934074886) (lf 112159112134684) (lf 8560145025396877279270) (lf 9961593105863934074886)) (node (lf 34638441930791) (lf 119858445107246) (lf 34638441930791) (lf 34638441930791)) (node (lf 66526426882133) (lf 9371981930616901648462) (lf 66526426882133) (lf 66526426882133)) (node (lf 8523817079) (lf 6936669403027247153164) (lf 8523817079) (lf 8523817079))) (node (node (lf 2214797333) (lf 95666437914670) (lf 2214797333) (lf 2214797333)) (node (lf 12819325111) (lf 14630551642) (lf 12819325111) (lf 12819325111)) (node (lf 123160135155916) (lf 1022413881831981068) (lf 123160135155916) (lf 123160135155916)) (node (lf 1148555360443678942) (lf 8117288046444081840142) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 12013854883) (lf 1035945571099918422) (lf 12013854883) (lf 12013854883)) (node (lf 5973286983) (lf 9371864819434403758126) (lf 5973286983) (lf 5973286983)) (node (lf 1892579) (lf 1022438072027676698) (lf 1892579) (lf 1892579)) (node (lf 3375405) (lf 990873288056635412) (lf 3375405) (lf 3375405)))) (node (node (node (lf 598033) (lf 3408231) (lf 7231952427191074488352) (lf 598033)) (node (lf 8781505959783715651726) (lf 1135020364117164060) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 6107619411) (lf 9298167921729048674362) (lf 6107619411) (lf 6107619411)) (node (lf 17114718415) (lf 1022438074846249028) (lf 17114718415) (lf 17114718415))) (node (node (lf 5435957261) (lf 139647037456412) (lf 8117414170323392626744) (lf 5435957261)) (node (lf 9076626847213796245654) (lf 136351656640566) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1008925627905540248) (lf 1144037459110920276) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 17114783927) (lf 8117306059743079727116) (lf 17114783927) (lf 17114783927))) (node (node (lf 1269787) (lf 1008906381015384118) (lf 1269787) (lf 1269787)) (node (lf 12685090993) (lf 139653412798566) (lf 12685090993) (lf 12685090993)) (node (lf 123710025195727) (lf 1130504671069667342) (lf 123710025195727) (lf 123710025195727)) (node (lf 3383707) (lf 7010438369321756573716) (lf 3383707) (lf 3383707))) (node (node (lf 127005875364007) (lf 138547391594596) (lf 127005875364007) (lf 127005875364007)) (node (lf 5302231115) (lf 9298194936729743179822) (lf 5302231115) (lf 5302231115)) (node (lf 9076870067985174806694) (lf 1130524463487221792) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3178809) (lf 747680006884605974) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1384601) (lf 3359091) (lf 7969876233336327274528) (lf 1384601)) (node (lf 3959840787) (lf 1117012562409111580) (lf 3959840787) (lf 3959840787)) (node (lf 102762974726248130400518164) (lf 1144026463994544204) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 974899) (lf 1022439175700070488) (lf 974899) (lf 974899))) (node (node (lf 10134659219) (lf 1106020) (lf 8117459208518689669180) (lf 10134659219)) (node (lf 16711622809) (lf 117661435084876) (lf 16711622809) (lf 16711622809)) (node (lf 122610245066955) (lf 1135024762163855446) (lf 122610245066955) (lf 122610245066955)) (node (lf 136905641238745) (lf 7010609501709550452748) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 33537051025429) (lf 102263507681338) (lf 33537051025429) (lf 33537051025429)) (node (lf 14161600707) (lf 1144026463994478636) (lf 14161600707) (lf 14161600707)) (node (lf 53332690051153) (lf 1022435872601735188) (lf 53332690051153) (lf 53332690051153)) (node (lf 3326223) (lf 6936696429023057936404) (lf 3326223) (lf 3326223))) (node (node (lf 7046897705) (lf 12214255644) (lf 7046897705) (lf 7046897705)) (node (lf 51132727140421) (lf 9150503894947532996662) (lf 51132727140421) (lf 51132727140421)) (node (lf 893003) (lf 1130507971215212582) (lf 893003) (lf 893003)) (node (lf 3227973) (lf 8117540252421261557782) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 155653) (lf 3211591) (lf 6936696432321592819738) (lf 155653)) (node (lf 11879653541) (lf 14362001436) (lf 11879653541) (lf 11879653541)) (node (lf 100344237589254090412032012) (lf 9298086854736732602422) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 811083) (lf 1022435873809694758) (lf 811083) (lf 811083))) (node (node (lf 1006739467) (lf 3252619) (lf 990879885126402080) (lf 1006739467)) (node (lf 12550856883) (lf 1135030259721961500) (lf 12550856883) (lf 12550856883)) (node (lf 52232641372183) (lf 8265123241897275113548) (lf 52232641372183) (lf 52232641372183)) (node (lf 111830139851395718072385586) (lf 5903597691702104670220) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12013723795) (lf 16644104312) (lf 8560280145480326545468) (lf 12013723795)) (node (lf 94905178124558541550600218) (lf 136353133035596) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224371956933029609626) (lf 1008926170010091610) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1121531563521802424) (lf 8191201122429109239820) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 18143888187405) (lf 1135009369739460666) (lf 18143888187405) (lf 18143888187405)) (node (lf 97926090784102505085681668) (lf 138546787287084) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6510338129) (lf 1022405086409916438) (lf 6510338129) (lf 6510338129)) (node (lf 3326229) (lf 8117288049742616723476) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1204363) (lf 3473749) (lf 846761397710192666) (lf 1204363)) (node (lf 33538124898341) (lf 1008901980485435420) (lf 33538124898341) (lf 33538124898341)) (node (lf 52232238784583) (lf 9371954895824997842998) (lf 52232238784583) (lf 52232238784583)) (node (lf 2056363) (lf 1022439173552586808) (lf 2056363) (lf 2056363))) (node (node (lf 42333143965709) (lf 3441023) (lf 7231952430489609371686) (lf 42333143965709)) (node (lf 16443187349) (lf 15033172012) (lf 16443187349) (lf 16443187349)) (node (lf 122609976533143) (lf 9298122896727891165262) (lf 122609976533143) (lf 122609976533143)) (node (lf 9224480056518695862450) (lf 8191020978444014092300) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 118209782145171) (lf 126452763508780) (lf 8560280150977884684358) (lf 118209782145171)) (node (lf 68723570860061) (lf 15435874388) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332555767837) (lf 9372063008604333998182) (lf 53332555767837) (lf 53332555767837)) (node (lf 1139548161054703804) (lf 5903624714399380570126) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1297089471455658000) (lf 123154362794068) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 118211393151171) (lf 1144052852273938476) (lf 118211393151171) (lf 118211393151171)) (node (lf 123709890961569) (lf 1022405086678351898) (lf 123709890961569) (lf 123709890961569)) (node (lf 3195173) (lf 8117414150532183326740) (lf 3195173) (lf 3195173)))) (node (node (node (lf 122887) (lf 3473755) (lf 8191093047033168429088) (lf 122887)) (node (lf 97318524510375) (lf 1008918473160097820) (lf 97318524510375) (lf 97318524510375)) (node (lf 8781650092016033906830) (lf 1135009369000935482) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449927727) (lf 1044938474623098940) (lf 7449927727) (lf 7449927727))) (node (node (lf 927820697673220230) (lf 117656804573212) (lf 8191345251910836518950) (lf 927820697673220230)) (node (lf 101717107957911) (lf 138550143057966) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526426865689) (lf 117654455763028) (lf 66526426865689) (lf 66526426865689)) (node (lf 8523800663) (lf 6125039685380314759180) (lf 8523800663) (lf 8523800663))) (node (node (lf 5973155865) (lf 1135002772669693998) (lf 5973155865) (lf 5973155865)) (node (lf 17114325167) (lf 15033204832) (lf 17114325167) (lf 17114325167)) (node (lf 1826911) (lf 882782501033508876) (lf 1826911) (lf 1826911)) (node (lf 8523849849) (lf 8117414147233648443406) (lf 8523849849) (lf 8523849849))) (node (node (lf 92370051022980) (lf 1117012563281772634) (lf 92370051022980) (lf 92370051022980)) (node (lf 5973352521) (lf 1135002771931168814) (lf 5973352521) (lf 5973352521)) (node (lf 107598678076773038304280612) (lf 1022413883174158368) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3506479) (lf 6125012669280108625942) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1187975) (lf 3260777) (lf 7231970441589584003104) (lf 1187975)) (node (lf 1369121227842846736) (lf 126450682986524) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 14698569875) (lf 9372062984415078187066) (lf 14698569875) (lf 14698569875)) (node (lf 15973843176) (lf 1022435875957178438) (lf 15973843176) (lf 15973843176))) (node (node (lf 10805715087) (lf 12214902838) (lf 8117450199120411656248) (lf 10805715087)) (node (lf 11511308765289750265880) (lf 12482936890) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1794139) (lf 1135033558256894036) (lf 1794139) (lf 1794139)) (node (lf 8121147497) (lf 8117315066942334484492) (lf 8121147497) (lf 8121147497))) (node (node (lf 120409073868939) (lf 1116992772072472630) (lf 120409073868939) (lf 120409073868939)) (node (lf 104466222612640) (lf 1116988373152940076) (lf 104466222612640) (lf 104466222612640)) (node (lf 122610245099727) (lf 1022438071222370318) (lf 122610245099727) (lf 122610245099727)) (node (lf 3293449) (lf 6789095454835348815892) (lf 3293449) (lf 3293449))) (node (node (lf 8486322024707295297670) (lf 1117019160485757030) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13758980291) (lf 7527109351664846848054) (lf 13758980291) (lf 13758980291)) (node (lf 13282128667113555558440) (lf 1022418281489170468) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3326265) (lf 8117396137233185439766) (lf 3326265) (lf 3326265))))) (node (node (node (node (lf 548875) (lf 3342663) (lf 8117288053041151606810) (lf 548875)) (node (lf 15637815465) (lf 15435874332) (lf 15637815465) (lf 15637815465)) (node (lf 112713566560397) (lf 1135007169977679926) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958125) (lf 1022420481317765168) (lf 1958125) (lf 1958125))) (node (node (lf 10403029131) (lf 3187075) (lf 8191345248612301635616) (lf 10403029131)) (node (lf 12550824083) (lf 139646433263644) (lf 12550824083) (lf 12550824083)) (node (lf 122610110882003) (lf 9298167931624653324364) (lf 122610110882003) (lf 122610110882003)) (node (lf 2007251) (lf 5682263784414951669772) (lf 2007251) (lf 2007251))) (node (node (lf 7748434236364146507923) (lf 16912539772) (lf 8117540274411494113342) (lf 7748434236364146507923)) (node (lf 103916399648923) (lf 117661569302606) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332555817045) (lf 9298194960918998990938) (lf 53332555817045) (lf 53332555817045)) (node (lf 1024123) (lf 855760900383555596) (lf 1024123) (lf 1024123))) (node (node (lf 51129505521677) (lf 112159112331340) (lf 51129505521677) (lf 51129505521677)) (node (lf 109964384813188) (lf 1008926169741606956) (lf 109964384813188) (lf 109964384813188)) (node (lf 6510321753) (lf 1130504671606538262) (lf 6510321753) (lf 6510321753)) (node (lf 3277079) (lf 6789149498030877360148) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597587) (lf 3424599) (lf 7969849208440028119066) (lf 1597587)) (node (lf 26941055082509) (lf 1035927976698888220) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232104534087) (lf 9372062982216054931510) (lf 52232104534087) (lf 52232104534087)) (node (lf 8389501029) (lf 1022424880169648188) (lf 8389501029) (lf 8389501029))) (node (node (lf 79174300680324) (lf 3342721) (lf 7010609516003201613862) (lf 79174300680324)) (node (lf 1098981675520901284) (lf 17046683692) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 8191327264458147414166) (lf 9298140911126400680014) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121131093) (lf 7010438364923710062604) (lf 8121131093) (lf 8121131093))) (node (node (lf 963870386017198214) (lf 139646903238700) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 16980091067) (lf 119861129461846) (lf 16980091067) (lf 16980091067)) (node (lf 68725718556749) (lf 1022395190134030348) (lf 68725718556749) (lf 68725718556749)) (node (lf 8523800687) (lf 8117243010447808053262) (lf 8523800687) (lf 8523800687))) (node (node (lf 15100813457) (lf 126452897726548) (lf 15100813457) (lf 15100813457)) (node (lf 8486430125394151096454) (lf 9297978763947629002798) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 123709958095008) (lf 1022418280818081818) (lf 123709958095008) (lf 123709958095008)) (node (lf 3326245) (lf 8117423157731438084116) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1171591) (lf 3514795) (lf 8117315077937450762272) (lf 1171591)) (node (lf 105015240155279) (lf 1135019264605519900) (lf 105015240155279) (lf 105015240155279)) (node (lf 12396576851988690042896) (lf 9371909862027747311674) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1958119) (lf 990896378270679102) (lf 1958119) (lf 1958119))) (node (node (lf 1187857) (lf 9060515868) (lf 8117450194722365145136) (lf 1187857)) (node (lf 135802102669463) (lf 113261912113206) (lf 135802102669463) (lf 135802102669463)) (node (lf 136904298930391) (lf 1008926169741606996) (lf 136904298930391) (lf 136904298930391)) (node (lf 7986667575) (lf 7010483400919983849484) (lf 7986667575) (lf 7986667575))) (node (node (lf 14563877015) (lf 918834388467810358) (lf 14563877015) (lf 14563877015)) (node (lf 1144019321196298414) (lf 139653010145376) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 69825498701911) (lf 1022438071088152588) (lf 69825498701911) (lf 69825498701911)) (node (lf 1729451534465302624) (lf 8117459183229922230286) (lf 1729451534465302624) (lf 1729451534465302624))) (node (node (lf 88858040197222780681601030) (lf 123154362826848) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14564270279) (lf 9371909855430677545006) (lf 14564270279) (lf 14564270279)) (node (lf 108203214782563847118798918) (lf 1130506871300915232) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3244337) (lf 6125039690877872898070) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1187973) (lf 3391851) (lf 8191201133424225517600) (lf 1187973)) (node (lf 1450159) (lf 981902372551442460) (lf 1450159) (lf 1450159)) (node (lf 51133264076821) (lf 963882476215369804) (lf 51133264076821) (lf 51133264076821)) (node (lf 15973810352) (lf 124809065988176) (lf 15973810352) (lf 15973810352))) (node (node (lf 11879587985) (lf 13691314252) (lf 990893079265935416) (lf 11879587985)) (node (lf 12416639145) (lf 12483067962) (lf 12416639145) (lf 12416639145)) (node (lf 104576584825608357357895706) (lf 1144052852273938516) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8121032793) (lf 8117360102938608271372) (lf 8121032793) (lf 8121032793))) (node (node (lf 119859250946186) (lf 1144014369970962486) (lf 119859250946186) (lf 119859250946186)) (node (lf 4765294659) (lf 1116992771199516716) (lf 4765294659) (lf 4765294659)) (node (lf 9371954918371161194702) (lf 1022408384810631188) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3244301) (lf 693635711844433940) (lf 3244301) (lf 3244301))) (node (node (lf 3825541159) (lf 1135043454465704056) (lf 3825541159) (lf 3825541159)) (node (lf 14698537163) (lf 8486340043499488362550) (lf 14698537163) (lf 14698537163)) (node (lf 15638257865) (lf 124805576261668) (lf 15638257865) (lf 15638257865)) (node (lf 3473723) (lf 855766397941694486) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1138821) (lf 3490125) (lf 7010510430214329516058) (lf 1138821)) (node (lf 3959791659) (lf 100059182366748) (lf 3959791659) (lf 3959791659)) (node (lf 130306960629901) (lf 9298122883533751631926) (lf 130306960629901) (lf 130306960629901)) (node (lf 1941675) (lf 1022420481854636088) (lf 1941675) (lf 1941675))) (node (node (lf 11476787339) (lf 3416479) (lf 7231970443788607258660) (lf 11476787339)) (node (lf 12685041829) (lf 1135043453861691420) (lf 12685041829) (lf 12685041829)) (node (lf 122610110881943) (lf 9371981929517390020684) (lf 122610110881943) (lf 122610110881943)) (node (lf 2023635) (lf 6493920523659648335884) (lf 2023635) (lf 2023635))) (node (node (lf 83418980732527781374738436) (lf 95666437472300) (lf 972885277557784644) (lf 83418980732527781374738436)) (node (lf 9224227824150620029098) (lf 126457662455886) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 51133398294605) (lf 1135030259721994336) (lf 51133398294605) (lf 51133398294605)) (node (lf 2072827) (lf 7969876222341210996748) (lf 2072827) (lf 2072827))) (node (node (lf 51131384569877) (lf 1144026464464650316) (lf 51131384569877) (lf 51131384569877)) (node (lf 56630687948871) (lf 1135030259721961516) (lf 56630687948871) (lf 56630687948871)) (node (lf 6510321697) (lf 1130507970141470742) (lf 6510321697) (lf 6510321697)) (node (lf 3277083) (lf 8117360107336654782484) (lf 3277083) (lf 3277083)))) (node (node (node (lf 106501) (lf 3211609) (lf 972862187813601306) (lf 106501)) (node (lf 1433647) (lf 927843783054671900) (lf 1433647) (lf 1433647)) (node (lf 122609439695047) (lf 9298077849736501100602) (lf 122609439695047) (lf 122609439695047)) (node (lf 8389500973) (lf 124807186874428) (lf 8389500973) (lf 8389500973))) (node (node (lf 1171471) (lf 95666437472284) (lf 7969849215037097885734) (lf 1171471)) (node (lf 1098981675520786580) (lf 113261375242286) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 9076798001593970114710) (lf 9371954909019137376334) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980582645) (lf 6125012663782550487052) (lf 16980582645) (lf 16980582645))) (node (node (lf 2214797335) (lf 95666437783598) (lf 2214797335) (lf 2214797335)) (node (lf 69823216705591) (lf 138552827412566) (lf 69823216705591) (lf 69823216705591)) (node (lf 123709890977997) (lf 1022405085738827788) (lf 123709890977997) (lf 123709890977997)) (node (lf 140204310388959) (lf 6493974567954688507918) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 11208532131) (lf 139646903238740) (lf 11208532131) (lf 11208532131)) (node (lf 1646665) (lf 9371783754641110941742) (lf 1646665) (lf 1646665)) (node (lf 843875) (lf 1022421579353014298) (lf 843875) (lf 843875)) (node (lf 3260711) (lf 7969885233938512265236) (lf 3260711) (lf 3260711)))) (node (node (node (lf 204807) (lf 3457381) (lf 8117360113933724549152) (lf 204807)) (node (lf 7010555477762724118670) (lf 1008919572671741980) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5839167571) (lf 9371927876426256826426) (lf 5839167571) (lf 5839167571)) (node (lf 17114718439) (lf 1022425980218163268) (lf 17114718439) (lf 17114718439))) (node (node (lf 5435957263) (lf 136348502523932) (lf 7010609525898806263864) (lf 5435957263)) (node (lf 7010591510958326464662) (lf 123157516910646) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 136904298930377) (lf 1035951066443415636) (lf 136904298930377) (lf 136904298930377)) (node (lf 16712130743) (lf 8117288045344570212364) (lf 16712130743) (lf 16712130743))) (node (node (lf 12416458905) (lf 963870384875814966) (lf 12416458905) (lf 12416458905)) (node (lf 12819308721) (lf 17046683748) (lf 12819308721) (lf 12819308721)) (node (lf 69825364451407) (lf 1022405085873045518) (lf 69825364451407) (lf 69825364451407)) (node (lf 3482023) (lf 5903633724897170210836) (lf 3482023) (lf 3482023))) (node (node (lf 88859811120685952352403462) (lf 126452763508836) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15638143177) (lf 9371954891426951331886) (lf 15638143177) (lf 15638143177)) (node (lf 131407143297191) (lf 124805307826208) (lf 131407143297191) (lf 131407143297191)) (node (lf 3424567) (lf 8117288050842128351254) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1253521) (lf 3539307) (lf 8117423164328507850784) (lf 1253521)) (node (lf 1466419) (lf 1135024762163740700) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632852) (lf 1035940071327039564) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 958515) (lf 127558583386192) (lf 958515) (lf 958515))) (node (node (lf 1812111379) (lf 14630838362) (lf 7969876248729490063420) (lf 1812111379)) (node (lf 1515673) (lf 139650460008506) (lf 1515673) (lf 1515673)) (node (lf 122610379350219) (lf 1008923970986836054) (lf 122610379350219) (lf 122610379350219)) (node (lf 113643491687329514818043960) (lf 7969822179145682452492) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 33537319477275) (lf 963872583764852794) (lf 33537319477275) (lf 33537319477275)) (node (lf 13624713411) (lf 1135009369000722476) (lf 13624713411) (lf 13624713411)) (node (lf 1144037465621446862) (lf 1022420479438716948) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3211535) (lf 6125039689778361270292) (lf 3211535) (lf 3211535))) (node (node (lf 7046766629) (lf 1144052852877934716) (lf 7046766629) (lf 7046766629)) (node (lf 1679437) (lf 8043699250522946633782) (lf 1679437) (lf 1679437)) (node (lf 1117020816129196200) (lf 846767996055027750) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3547567) (lf 8560145016600784257046) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138823) (lf 3260753) (lf 6936804518712649908250) (lf 1138823)) (node (lf 11745452171) (lf 136347495268380) (lf 11745452171) (lf 11745452171)) (node (lf 1062970472097464460) (lf 9150566945342316298294) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1958059) (lf 1130512370469748792) (lf 1958059) (lf 1958059))) (node (node (lf 7453250302387237781643) (lf 3539325) (lf 8117360117232259432486) (lf 7453250302387237781643)) (node (lf 12685090965) (lf 12482723884) (lf 12685090965) (lf 12685090965)) (node (lf 122609976631495) (lf 1135020364117213262) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056371) (lf 7231790286609372577804) (lf 2056371) (lf 2056371))) (node (node (lf 10256632912558071889926) (lf 8926167084) (lf 8191345268403510935620) (lf 10256632912558071889926)) (node (lf 9224227823600260169882) (lf 14362001492) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 51133398229021) (lf 9372081019704308629600) (lf 51133398229021) (lf 51133398229021)) (node (lf 2072701) (lf 990868890010124300) (lf 2072701) (lf 2072701))) (node (node (lf 1318945) (lf 119855693643860) (lf 1318945) (lf 1318945)) (node (lf 98531217821735768226848774) (lf 1135033558256893996) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 6510223393) (lf 1022435872735952918) (lf 6510223393) (lf 6510223393)) (node (lf 3244321) (lf 8191183112428646236180) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1155205) (lf 3342681) (lf 8560280126788628873242) (lf 1155205)) (node (lf 34637770711055) (lf 1135009369000722460) (lf 34637770711055) (lf 34637770711055)) (node (lf 1071978770998051014) (lf 9298086856935755857978) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16980484301) (lf 1022438074309378108) (lf 16980484301) (lf 16980484301))) (node (node (lf 96216999387275) (lf 112159246352412) (lf 8117450189224807006246) (lf 96216999387275)) (node (lf 34638441930775) (lf 123156980039726) (lf 34638441930775) (lf 34638441930775)) (node (lf 53332287348809) (lf 9298276019115222040654) (lf 53332287348809) (lf 53332287348809)) (node (lf 8121147495) (lf 7010456379322219577356) (lf 8121147495) (lf 8121147495))) (node (node (lf 3825410069) (lf 95666572132398) (lf 3825410069) (lf 3825410069)) (node (lf 12819325103) (lf 126458467762266) (lf 12819325103) (lf 12819325103)) (node (lf 138553499295962) (lf 1022418279878557708) (lf 138553499295962) (lf 138553499295962)) (node (lf 1148555360443678910) (lf 8117315068041846112270) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1351717) (lf 1135024762768031830) (lf 1351717) (lf 1351717)) (node (lf 7047028807) (lf 8265069182209072152622) (lf 7047028807) (lf 7047028807)) (node (lf 1859779) (lf 1130524463084568602) (lf 1859779) (lf 1859779)) (node (lf 3457325) (lf 8117540251321749930004) (lf 3457325) (lf 3457325)))) (node (node (node (lf 335897) (lf 3424615) (lf 828750297735561248) (lf 335897)) (node (lf 8781505959783715618958) (lf 1144027563506122780) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14698602707) (lf 9371954898024021098554) (lf 14698602707) (lf 14698602707)) (node (lf 17114718383) (lf 990899678416175172) (lf 17114718383) (lf 17114718383))) (node (node (lf 3288604689) (lf 1089580) (lf 855785089639366712) (lf 3288604689)) (node (lf 9076653869361651826838) (lf 138550679928886) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1117015867454570648) (lf 136347495727188) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 16577781975) (lf 6936723446222775697420) (lf 16577781975) (lf 16577781975))) (node (node (lf 32437539397643) (lf 1008906381149601846) (lf 32437539397643) (lf 32437539397643)) (node (lf 12685090977) (lf 138555109113976) (lf 12685090977) (lf 12685090977)) (node (lf 140202833862875) (lf 846754801915494414) (lf 140202833862875) (lf 140202833862875)) (node (lf 3178761) (lf 8117243013746342936596) (lf 3178761) (lf 3178761))) (node (node (lf 6715398561535624495238) (lf 138547525812324) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 5167996995) (lf 9371981913024715604014) (lf 5167996995) (lf 5167996995)) (node (lf 1908841) (lf 1022439171941974048) (lf 1908841) (lf 1908841)) (node (lf 3211577) (lf 8117315072439892623382) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1646745) (lf 3391859) (lf 8117450185926272122912) (lf 1646745)) (node (lf 1499315) (lf 1135026961187029020) (lf 1499315) (lf 1499315)) (node (lf 1761367) (lf 8486466156383682871372) (lf 1761367) (lf 1761367)) (node (lf 1007667) (lf 1044959922616074328) (lf 1007667) (lf 1007667))) (node (node (lf 10403094675) (lf 15435874309) (lf 972880879511273532) (lf 10403094675)) (node (lf 1531963) (lf 119860458373196) (lf 1531963) (lf 1531963)) (node (lf 122610245066907) (lf 9298194958719975735382) (lf 122610245066907) (lf 122610245066907)) (node (lf 136905641238713) (lf 7231970430594467725324) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 51129237069845) (lf 102263641899066) (lf 51129237069845) (lf 51129237069845)) (node (lf 8338874188302428700867) (lf 1117005965339246636) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6510338141) (lf 1022438071625023508) (lf 6510338141) (lf 6510338141)) (node (lf 3178773) (lf 7010483405318030360596) (lf 3178773) (lf 3178773))) (node (node (lf 11342766245) (lf 12482723868) (lf 11342766245) (lf 11342766245)) (node (lf 44535388872717) (lf 9298077847537477845046) (lf 44535388872717) (lf 44535388872717)) (node (lf 892971) (lf 1022424878693253158) (lf 892971) (lf 892971)) (node (lf 3260741) (lf 8191345243114743496726) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 548869) (lf 3227975) (lf 7010483408616565243930) (lf 548869)) (node (lf 12416524453) (lf 14630469660) (lf 12416524453) (lf 12416524453)) (node (lf 100344827939109294114947084) (lf 9371873831031705026614) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 811051) (lf 1022438072832983078) (lf 811051) (lf 811051))) (node (node (lf 1812045835) (lf 3424633) (lf 999887084515360800) (lf 1812045835)) (node (lf 12282388643) (lf 1144037459110920220) (lf 12282388643) (lf 12282388643)) (node (lf 103367511432038939215151174) (lf 9150566957436944203852) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023669) (lf 6493893502061884063756) (lf 2023669) (lf 2023669))) (node (node (lf 14161207443) (lf 16912449541) (lf 8117450202418946539582) (lf 14161207443)) (node (lf 94905178115550791936065562) (lf 138552156323916) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 9224362949183415074970) (lf 9298167939321234718810) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1121531562716496056) (lf 8560136003903971360780) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 33537319477269) (lf 1144016568860000314) (lf 33537319477269) (lf 33537319477269)) (node (lf 97926681079912863791333380) (lf 139646433132588) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 53332689952801) (lf 1022408384944848918) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162391) (lf 8191075026037589147668) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1335435) (lf 3490133) (lf 7969840201240773361690) (lf 1335435)) (node (lf 24741897609229) (lf 1144009971319816220) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535523106831) (lf 1135007169977810998) (lf 44535523106831) (lf 44535523106831)) (node (lf 1663147) (lf 1044959920468590648) (lf 1663147) (lf 1663147))) (node (node (lf 42334217805837) (lf 3473791) (lf 828753596270444582) (lf 42334217805837)) (node (lf 12684927125) (lf 819244) (lf 12684927125) (lf 12684927125)) (node (lf 135804653068439) (lf 9371909873022863589454) (lf 135804653068439) (lf 135804653068439)) (node (lf 2007157) (lf 8559955859918876213260) (lf 2007157) (lf 2007157))) (node (node (lf 819738705199775878) (lf 136348368306220) (lf 990910671452045392) (lf 819738705199775878)) (node (lf 68723570745373) (lf 16643981396) (lf 68723570745373) (lf 68723570745373)) (node (lf 68725987057741) (lf 9372081023002843512934) (lf 68725987057741) (lf 68725987057741)) (node (lf 1139548161054572732) (lf 7231790287708884205582) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1297089471455625232) (lf 8926298196) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 127007486173379) (lf 819750795330633774) (lf 127007486173379) (lf 127007486173379)) (node (lf 123709958095064) (lf 1130491477735243802) (lf 123709958095064) (lf 123709958095064)) (node (lf 3227941) (lf 8191201126827155750932) (lf 3227941) (lf 3227941)))) (node (node (node (lf 188423) (lf 3490139) (lf 6789149504627947126816) (lf 188423)) (node (lf 97318524510351) (lf 112156897542172) (lf 97318524510351) (lf 97318524510351)) (node (lf 44535523156041) (lf 1144016568389894202) (lf 44535523156041) (lf 44535523156041)) (node (lf 8523735119) (lf 1022424880303865918) (lf 8523735119) (lf 8523735119))) (node (node (lf 7600842263877932630150) (lf 119855693643804) (lf 8117414165925346115632) (lf 7600842263877932630150)) (node (lf 105015777091735) (lf 139649654702126) (lf 105015777091735) (lf 105015777091735)) (node (lf 103971162662587912732344344) (lf 1035945568885194836) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 8523800631) (lf 6493974566855176880140) (lf 8523800631) (lf 8523800631))) (node (node (lf 10268893333) (lf 1144009971790233646) (lf 10268893333) (lf 10268893333)) (node (lf 140200551866551) (lf 126458870415456) (lf 140200551866551) (lf 140200551866551)) (node (lf 53332690034775) (lf 1022425976460066828) (lf 53332690034775) (lf 53332690034775)) (node (lf 8523849825) (lf 8117423154432903200782) (lf 8523849825) (lf 8523849825))) (node (node (lf 1368103) (lf 1135026961791287386) (lf 1368103) (lf 1368103)) (node (lf 7047094345) (lf 1144009971320127534) (lf 7047094345) (lf 7047094345)) (node (lf 107598678076771388835266596) (lf 1022418281220735008) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3522863) (lf 7010456384819777716246) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1253511) (lf 3309929) (lf 846764696245076000) (lf 1253511)) (node (lf 1369121227708629008) (lf 136347495596060) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 981902380672499858) (lf 9372080998813587701818) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 130857723297968) (lf 1022438074980466758) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 11879456911) (lf 12214919222) (lf 8560172056890246201400) (lf 11879456911)) (node (lf 1405189058262794264) (lf 117660227125306) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 52233044189211) (lf 1144040757645852756) (lf 52233044189211) (lf 52233044189211)) (node (lf 8121147481) (lf 8560036924712169029644) (lf 8121147481) (lf 8121147481))) (node (node (lf 102264984453258) (lf 1135007170581987382) (lf 102264984453258) (lf 102264984453258)) (node (lf 104466222547104) (lf 1135002771930857516) (lf 104466222547104) (lf 104466222547104)) (node (lf 140202699612375) (lf 1022439170734014478) (lf 140202699612375) (lf 140202699612375)) (node (lf 3326217) (lf 6936669407425293664276) (lf 3326217) (lf 3326217))) (node (node (lf 1384489) (lf 1135033558861054054) (lf 1384489) (lf 1384489)) (node (lf 14698520779) (lf 7600896327959819272246) (lf 14698520779) (lf 14698520779)) (node (lf 108807751456828358694338600) (lf 846766896543399972) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3359035) (lf 8191183113528157863958) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 286739) (lf 3375437) (lf 8191075029336124031002) (lf 286739)) (node (lf 15637881001) (lf 16643981340) (lf 15637881001) (lf 15637881001)) (node (lf 121509793849485) (lf 1144014369366638646) (lf 121509793849485) (lf 121509793849485)) (node (lf 1941731) (lf 1022424879364341808) (lf 1941731) (lf 1941731))) (node (node (lf 11476770955) (lf 3219847) (lf 8560280130087163756576) (lf 11476770955)) (node (lf 12685090995) (lf 1117019159478976540) (lf 12685090995) (lf 12685090995)) (node (lf 119311441748119) (lf 9371954907919625748556) (lf 119311441748119) (lf 119311441748119)) (node (lf 2007219) (lf 5903624713299868942348) (lf 2007219) (lf 2007219))) (node (node (lf 1220629) (lf 17046741118) (lf 8191345265104976052286) (lf 1220629)) (node (lf 103916399583387) (lf 119860592590926) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332555817037) (lf 9371981937213971415130) (lf 53332555817037) (lf 53332555817037)) (node (lf 1040507) (lf 7969849200743446724620) (lf 1040507) (lf 1040507))) (node (node (lf 51131384602653) (lf 1035940073407561804) (lf 51131384602653) (lf 51131384602653)) (node (lf 112163408068740) (lf 1117012562409111596) (lf 112163408068740) (lf 112163408068740)) (node (lf 53332555800609) (lf 846759199962005526) (lf 53332555800609) (lf 53332555800609)) (node (lf 3293463) (lf 7010510426915794632724) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1597603) (lf 3473751) (lf 8117423161029972967450) (lf 1597603)) (node (lf 33538393350157) (lf 1116992771199516700) (lf 33538393350157) (lf 33538393350157)) (node (lf 43435743043599) (lf 9372080996614564446262) (lf 43435743043599) (lf 43435743043599)) (node (lf 7315693645) (lf 891816086956720188) (lf 7315693645) (lf 7315693645))) (node (node (lf 918813498284261508) (lf 100064484048903) (lf 7231970444888118886438) (lf 918813498284261508)) (node (lf 1098981675520901268) (lf 100067235512366) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 9076798002144061571222) (lf 9371927887421373104206) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8389566565) (lf 7969669056758351577100) (lf 8389566565) (lf 8389566565))) (node (node (lf 963870385950048390) (lf 819750798618968110) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 2072765) (lf 123159664394326) (lf 2072765) (lf 2072765)) (node (lf 51132995575837) (lf 1022398488668962828) (lf 51132995575837) (lf 51132995575837)) (node (lf 8523735135) (lf 8191029986742780477454) (lf 8523735135) (lf 8523735135))) (node (node (lf 123156108083344) (lf 136348368306260) (lf 123156108083344) (lf 123156108083344)) (node (lf 8486466154191170060422) (lf 8264979110216524578862) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 123709958062240) (lf 846761398985261082) (lf 123709958062240) (lf 123709958062240)) (node (lf 3162407) (lf 8191210134026410508308) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1237127) (lf 3375461) (lf 6789194540624220913696) (lf 1237127)) (node (lf 131403519221903) (lf 1144026463994478620) (lf 131403519221903) (lf 131403519221903)) (node (lf 12396644407632502259728) (lf 8265123232001670463546) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2089199) (lf 1130524465500487742) (lf 2089199) (lf 2089199))) (node (node (lf 1140973581) (lf 126452763508764) (lf 972874282441506864) (lf 1140973581)) (node (lf 105015642841239) (lf 12214501430) (lf 105015642841239) (lf 105015642841239)) (node (lf 123709622509721) (lf 1135026961187029076) (lf 123709622509721) (lf 123709622509721)) (node (lf 17114800375) (lf 7231844329804901122060) (lf 17114800375) (lf 17114800375))) (node (node (lf 10805780629) (lf 927841587856785462) (lf 10805780629) (lf 10805780629)) (node (lf 12819341497) (lf 15435874404) (lf 12819341497) (lf 12819341497)) (node (lf 69825498701903) (lf 1130524462145044492) (lf 69825498701903) (lf 69825498701903)) (node (lf 3162371) (lf 990869989521752078) (lf 3162371) (lf 3162371))) (node (node (lf 88859811084653856798556166) (lf 1117015861816655968) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638012103) (lf 9150566940944269787182) (lf 15638012103) (lf 15638012103)) (node (lf 108203214782563847118798886) (lf 1022421579755667488) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260721) (lf 6789122477532624715798) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1253509) (lf 3441003) (lf 8560136014899087638560) (lf 1253509)) (node (lf 11879702673) (lf 1008923970718318620) (lf 11879702673) (lf 11879702673)) (node (lf 48933972254741) (lf 981896874993287244) (lf 48933972254741) (lf 48933972254741)) (node (lf 15839592624) (lf 124809334456400) (lf 15839592624) (lf 15839592624))) (node (node (lf 792721505079378060) (lf 13825531982) (lf 8117540271112959230008) (lf 792721505079378060)) (node (lf 12416639129) (lf 126456320278586) (lf 12416639129) (lf 12416639129)) (node (lf 104576584816600607743361050) (lf 8265123247394833252438) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 8121032761) (lf 6936804511016068513804) (lf 8121032761) (lf 8121032761))) (node (node (lf 981886983751221386) (lf 918836587491065914) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 5033746499) (lf 1135007169977434156) (lf 5033746499) (lf 5033746499)) (node (lf 1008928926708973774) (lf 1022413882368851988) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3260685) (lf 7969687075554907602964) (lf 3260685) (lf 3260685))) (node (node (lf 7046766631) (lf 1144050653720461432) (lf 7046766631) (lf 7046766631)) (node (lf 13893197963) (lf 9150422830154240180278) (lf 13893197963) (lf 13893197963)) (node (lf 15638257833) (lf 1022438072698765348) (lf 15638257833) (lf 15638257833)) (node (lf 3506491) (lf 7969849206241004863510) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1204357) (lf 3178833) (lf 7969741122048971030554) (lf 1204357)) (node (lf 3959808043) (lf 102258474057756) (lf 3959808043) (lf 3959808043)) (node (lf 1062970472097464516) (lf 9371909859828724056118) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1958115) (lf 1022421581366280248) (lf 1958115) (lf 1958115))) (node (node (lf 13624270987) (lf 3441021) (lf 8117423166527531106340) (lf 13624270987)) (node (lf 12685041813) (lf 1144052852273938460) (lf 12685041813) (lf 12685041813)) (node (lf 135804250415303) (lf 9298276018015710412876) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023603) (lf 6789068428839538032652) (lf 2023603) (lf 2023603))) (node (node (lf 10182981044251920580612) (lf 100064484048940) (lf 990899676335702084) (lf 10182981044251920580612)) (node (lf 9224227824150620029082) (lf 136353267253326) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725718605909) (lf 1144037459110953056) (lf 68725718605909) (lf 68725718605909)) (node (lf 2089211) (lf 8117450174931155845132) (lf 2089211) (lf 2089211))) (node (node (lf 51131384569869) (lf 1135020364721520718) (lf 51131384569869) (lf 51131384569869)) (node (lf 98530627489893313900199942) (lf 1144037459110920236) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6510288977) (lf 1022424877619511318) (lf 6510288977) (lf 6510288977)) (node (lf 3490077) (lf 7010591491709087449108) (lf 3490077) (lf 3490077)))) (node (node (node (lf 172037) (lf 3227993) (lf 990876586591518746) (lf 172037)) (node (lf 34637904994343) (lf 1008908577555300380) (lf 34637904994343) (lf 34637904994343)) (node (lf 122609439694991) (lf 9371864826031473524794) (lf 122609439694991) (lf 122609439694991)) (node (lf 7315497005) (lf 972880880249536572) (lf 7315497005) (lf 7315497005))) (node (node (lf 9961448974183116652550) (lf 100064484048924) (lf 8117423167627042734118) (lf 9961448974183116652550)) (node (lf 1499191) (lf 11677630510) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 1135020364117344334) (lf 1777753) (lf 1777753)) (node (lf 2040053) (lf 6493947545257412608012) (lf 2040053) (lf 2040053))) (node (node (lf 3825410071) (lf 95666572001326) (lf 3825410071) (lf 3825410071)) (node (lf 69823216705583) (lf 139652339056726) (lf 69823216705583) (lf 69823216705583)) (node (lf 139103322218715) (lf 1022407284762116108) (lf 139103322218715) (lf 139103322218715)) (node (lf 140204310257855) (lf 7231844330904412749838) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 11476967587) (lf 117656670470230) (lf 11476967587) (lf 11476967587)) (node (lf 4899528773) (lf 7896125293534955274286) (lf 4899528773) (lf 4899528773)) (node (lf 811075) (lf 1022424877887946778) (lf 811075) (lf 811075)) (node (lf 3309863) (lf 8117459186528457113620) (lf 3309863) (lf 3309863)))) (node (node (node (lf 204805) (lf 3506533) (lf 6936804522011184791584) (lf 204805)) (node (lf 8781505959783715651750) (lf 113256409186332) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107603027) (lf 1008908577824047162) (lf 6107603027) (lf 6107603027)) (node (lf 16040911055) (lf 124807723745348) (lf 16040911055) (lf 16040911055))) (node (node (lf 2214731789) (lf 138547525812252) (lf 7231970454783723536440) (lf 2214731789)) (node (lf 9076653869361651925158) (lf 12214632502) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136904298930329) (lf 1117015860944044116) (lf 136904298930329) (lf 136904298930329)) (node (lf 17114783975) (lf 8191075021639542636556) (lf 17114783975) (lf 17114783975))) (node (node (lf 14563942553) (lf 981884783251111990) (lf 14563942553) (lf 14563942553)) (node (lf 12819308705) (lf 136354877866086) (lf 12819308705) (lf 12819308705)) (node (lf 69825364418639) (lf 1130494775464869902) (lf 69825364418639) (lf 69825364418639)) (node (lf 3514795) (lf 6124994653782087483412) (lf 3514795) (lf 3514795))) (node (node (lf 100617059360931) (lf 126452897726564) (lf 100617059360931) (lf 100617059360931)) (node (lf 1044953874296258756) (lf 1135002771931299886) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 9076870068535266394310) (lf 1022435873407041568) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3473719) (lf 6936723451720333836310) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1384593) (lf 3285391) (lf 8191210140623480274976) (lf 1384593)) (node (lf 3959873587) (lf 1144031961552699420) (lf 3959873587) (lf 3959873587)) (node (lf 102762974708232082422267924) (lf 1117004865827668044) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 974947) (lf 990910671921840216) (lf 974947) (lf 974947))) (node (node (lf 3422724115) (lf 15033491552) (lf 8117450201319434911804) (lf 3422724115)) (node (lf 2039993) (lf 113263388508236) (lf 2039993) (lf 2039993)) (node (lf 122610379350171) (lf 9298167937122211463254) (lf 122610379350171) (lf 122610379350171)) (node (lf 136905775456473) (lf 8117396131735627300876) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 51129505521691) (lf 981886982274367546) (lf 51129505521691) (lf 51129505521691)) (node (lf 14161584323) (lf 1144016568389681196) (lf 14161584323) (lf 14161584323)) (node (lf 1144036915530088654) (lf 1022424877485293588) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3244303) (lf 6493974571253223391252) (lf 3244303) (lf 3244303))) (node (node (lf 3825606697) (lf 360476) (lf 3825606697) (lf 3825606697)) (node (lf 51132458688581) (lf 8265060179407863906358) (lf 51132458688581) (lf 51132458688581)) (node (lf 893027) (lf 1022420480646676518) (lf 893027) (lf 893027)) (node (lf 3178821) (lf 8117450180428713984022) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204359) (lf 3342673) (lf 7010591495007622332442) (lf 1204359)) (node (lf 12550758563) (lf 138546786959388) (lf 12550758563) (lf 12550758563)) (node (lf 8707854107422429315212) (lf 1008906378800791606) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1859787) (lf 124806918438968) (lf 1859787) (lf 1859787))) (node (node (lf 1155085) (lf 3359103) (lf 8560081975002093977638) (lf 1155085)) (node (lf 16443220153) (lf 13690830892) (lf 16443220153) (lf 16443220153)) (node (lf 122609976631447) (lf 1144027563506171982) (lf 122609976631447) (lf 122609976631447)) (node (lf 1859795) (lf 666609716033650700) (lf 1859795) (lf 1859795))) (node (node (lf 10256777027746147745798) (lf 119855693643820) (lf 8560280149878373056580) (lf 10256777027746147745798)) (node (lf 1548349) (lf 14630469716) (lf 1548349) (lf 1548349)) (node (lf 68725718605853) (lf 1135033558256894052) (lf 68725718605853) (lf 68725718605853)) (node (lf 8389369917) (lf 8117540246923703418892) (lf 8389369917) (lf 8389369917))) (node (node (lf 1297054836503805968) (lf 123151745449989) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 118210990497987) (lf 1144040757645852716) (lf 118210990497987) (lf 118210990497987)) (node (lf 123710025212121) (lf 1022438071759241238) (lf 123710025212121) (lf 123710025212121)) (node (lf 3277089) (lf 8560117993903508357140) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1220741) (lf 3359067) (lf 6493992592248802672672) (lf 1220741)) (node (lf 91277957943850287122169894) (lf 1144016568389681180) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1071970524325265550) (lf 9371873833230728282170) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1957999) (lf 1130524465366270012) (lf 1957999) (lf 1957999))) (node (node (lf 113811198713999) (lf 113258757996572) (lf 972868784883367974) (lf 113811198713999)) (node (lf 31339772698647) (lf 11677761582) (lf 31339772698647) (lf 31339772698647)) (node (lf 66526963769431) (lf 9372062995410194464846) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121147479) (lf 7969687071156861091852) (lf 8121147479) (lf 8121147479))) (node (node (lf 5972893717) (lf 1116988374025961518) (lf 5972893717) (lf 5972893717)) (node (lf 17114325179) (lf 136354072559706) (lf 17114325179) (lf 17114325179)) (node (lf 1135030266232520908) (lf 846753702403866636) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 1148555360443547838) (lf 8117360104038119899150) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 55528357437477) (lf 1135024762902249558) (lf 55528357437477) (lf 55528357437477)) (node (lf 5436416069) (lf 9298086850338686091310) (lf 5436416069) (lf 5436416069)) (node (lf 1859747) (lf 1044959918455324698) (lf 1859747) (lf 1859747)) (node (lf 3408175) (lf 8191327227616722354196) (lf 3408175) (lf 3408175)))) (node (node (node (lf 598041) (lf 3457383) (lf 7969822190140798730272) (lf 598041)) (node (lf 8781505959233624260750) (lf 119852807913500) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430134467) (lf 1135009369001066554) (lf 14430134467) (lf 14430134467)) (node (lf 16040714415) (lf 1022439174357893188) (lf 16040714415) (lf 16040714415))) (node (node (lf 5436088337) (lf 1105964) (lf 8117423177522647384120) (lf 5436088337)) (node (lf 9076653868811560468630) (lf 139650191573046) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1117012018962432152) (lf 138546787418196) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 16577781943) (lf 7010510422517748121612) (lf 16577781943) (lf 16577781943))) (node (node (lf 50031738724379) (lf 100064484425782) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685025441) (lf 139654620758136) (lf 12685025441) (lf 12685025441)) (node (lf 123710025162959) (lf 1022420479036063758) (lf 123710025162959) (lf 123710025162959)) (node (lf 3211529) (lf 5903651739295679725588) (lf 3211529) (lf 3211529))) (node (node (lf 8486285992611741450374) (lf 139646903238756) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6107537483) (lf 9298276001523035996206) (lf 6107537483) (lf 6107537483)) (node (lf 66527500755045) (lf 1130525562998865952) (lf 66527500755045) (lf 66527500755045)) (node (lf 3227961) (lf 8191102048734865047574) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1646761) (lf 3424627) (lf 8191237162221244547104) (lf 1646761)) (node (lf 1532083) (lf 1144034160575987740) (lf 1532083) (lf 1532083)) (node (lf 52232775721031) (lf 9150548943038434689100) (lf 52232775721031) (lf 52232775721031)) (node (lf 811091) (lf 1022439175968505948) (lf 811091) (lf 811091))) (node (node (lf 12013707411) (lf 15436144742) (lf 990895278289190972) (lf 12013707411)) (node (lf 33539064487963) (lf 123158993305676) (lf 33539064487963) (lf 33539064487963)) (node (lf 122610245001371) (lf 9371981935014948159574) (lf 122610245001371) (lf 122610245001371)) (node (lf 136904835801273) (lf 846753701128798220) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 33537051025421) (lf 1035930177802911802) (lf 33537051025421) (lf 33537051025421)) (node (lf 1613893) (lf 1135020364117164076) (lf 1613893) (lf 1613893)) (node (lf 53332690018385) (lf 1022439171136667668) (lf 53332690018385) (lf 53332690018385)) (node (lf 3195157) (lf 7231844334202947633172) (lf 3195157) (lf 3195157))) (node (node (lf 11879653543) (lf 13690830876) (lf 11879653543) (lf 11879653543)) (node (lf 51132727140365) (lf 9371864823832450269238) (lf 51132727140365) (lf 51132727140365)) (node (lf 909411) (lf 1130512369261789222) (lf 909411) (lf 909411)) (node (lf 3293509) (lf 6125039693076896153626) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 155659) (lf 3260743) (lf 720660608143589402) (lf 155659)) (node (lf 15637749925) (lf 15033171996) (lf 15637749925) (lf 15637749925)) (node (lf 100344827939107644646129676) (lf 1008906378532257846) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 614443) (lf 1022418282294476848) (lf 614443) (lf 614443))) (node (node (lf 1812062219) (lf 3449251) (lf 8117540257918819696672) (lf 1812062219)) (node (lf 12282388627) (lf 136347495727132) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215151126) (lf 9298140910026889052236) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056437) (lf 639588118269378572) (lf 2056437) (lf 2056437))) (node (node (lf 12013756563) (lf 16912523388) (lf 8117459209618201296958) (lf 12013756563)) (node (lf 94905178124557991190806554) (lf 139651667968076) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9224371956382669815962) (lf 9371954915616207143002) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1121530463204868280) (lf 7231979437793722482700) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 51129505521685) (lf 112159112200268) (lf 51129505521685) (lf 51129505521685)) (node (lf 97926681115941660810297348) (lf 1008923970718318636) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6510338081) (lf 1130494776001740822) (lf 6510338081) (lf 6510338081)) (node (lf 3211543) (lf 8560009907512451268628) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597579) (lf 3359063) (lf 8117414153830718210074) (lf 1597579)) (node (lf 33538124898317) (lf 927841584031383580) (lf 33538124898317) (lf 33538124898317)) (node (lf 61029271347279) (lf 9298194941127789690934) (lf 61029271347279) (lf 61029271347279)) (node (lf 9224444023323630321834) (lf 855787289937690684) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 80999653353768227677749252) (lf 3506559) (lf 8117396146029278461990) (lf 80999653353768227677749252)) (node (lf 16443220133) (lf 16643981356) (lf 16443220133) (lf 16443220133)) (node (lf 135804116066455) (lf 8265123242996786741326) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389599349) (lf 6124994649384040972300) (lf 8389599349) (lf 8389599349))) (node (node (lf 963853893275631750) (lf 136348502523948) (lf 999917870841004112) (lf 963853893275631750)) (node (lf 1548475) (lf 16912449620) (lf 1548475) (lf 1548475)) (node (lf 53332555702301) (lf 9372081032898448162936) (lf 53332555702301) (lf 53332555702301)) (node (lf 1139548160517701820) (lf 8117234003248553295886) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 10625756950164750401552) (lf 9060515924) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 127008023109831) (lf 8264961095818015064110) (lf 127008023109831) (lf 127008023109831)) (node (lf 1013431976714764448) (lf 1022408385213284378) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3260709) (lf 7305766418486741418004) (lf 3260709) (lf 3260709)))) (node (node (node (lf 319495) (lf 3539291) (lf 7010510433512864399392) (lf 319495)) (node (lf 105015240155303) (lf 1035940071326973980) (lf 105015240155303) (lf 105015240155303)) (node (lf 53331750412365) (lf 8265105217603160948794) (lf 53331750412365) (lf 53331750412365)) (node (lf 8523735087) (lf 124807321092158) (lf 8523735087) (lf 8523735087))) (node (node (lf 927837190414786694) (lf 123154228576284) (lf 8117423173124600873008) (lf 927837190414786694)) (node (lf 101717107859607) (lf 102266795671606) (lf 101717107859607) (lf 101717107859607)) (node (lf 103972048137830297584074776) (lf 1117010363385823316) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 7986798679) (lf 6789122472035066576908) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805780631) (lf 1144009971924451374) (lf 10805780631) (lf 10805780631)) (node (lf 140200551866543) (lf 136354475212896) (lf 140200551866543) (lf 140200551866543)) (node (lf 53332690034767) (lf 124803965648908) (lf 53332690034767) (lf 53332690034767)) (node (lf 8523817057) (lf 7969876223440722624526) (lf 8523817057) (lf 8523817057))) (node (node (lf 30239724216359) (lf 1135026961925505114) (lf 30239724216359) (lf 30239724216359)) (node (lf 7047159881) (lf 9150548926545760272430) (lf 7047159881) (lf 7047159881)) (node (lf 1892455) (lf 846764697520144416) (lf 1892455) (lf 1892455)) (node (lf 3178801) (lf 7969687076654419230742) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1384583) (lf 3342697) (lf 7969840204539308245024) (lf 1384583)) (node (lf 11879702697) (lf 138546787287068) (lf 11879702697) (lf 11879702697)) (node (lf 48933972369429) (lf 8265069198701746569292) (lf 48933972369429) (lf 48933972369429)) (node (lf 130857723297968) (lf 1022439174492110918) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 10805715085) (lf 12483338298) (lf 8117459206319666413624) (lf 10805715085)) (node (lf 1515703) (lf 119859250413626) (lf 1515703) (lf 1515703)) (node (lf 104576584825608357357961290) (lf 1135043453861691476) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8121131113) (lf 7231916387398939181068) (lf 8121131113) (lf 8121131113))) (node (node (lf 119857170497674) (lf 1135007170716205110) (lf 119857170497674) (lf 119857170497674)) (node (lf 104465954111648) (lf 1144009971319816236) (lf 104465954111648) (lf 104465954111648)) (node (lf 140202699612367) (lf 1022401787740766228) (lf 140202699612367) (lf 140202699612367)) (node (lf 3178765) (lf 7010456383720266088468) (lf 3178765) (lf 3178765))) (node (node (lf 2751782949) (lf 1135033558995271782) (lf 2751782949) (lf 2751782949)) (node (lf 13758980235) (lf 8264979114614571089974) (lf 13758980235) (lf 13758980235)) (node (lf 13282196222757367775272) (lf 1022420480512458788) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3391803) (lf 7010609507207108591638) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 548883) (lf 3440973) (lf 6789140494130157486106) (lf 548883)) (node (lf 1400875) (lf 16912449564) (lf 1400875) (lf 1400875)) (node (lf 121509793800333) (lf 8486466144289054965814) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056429) (lf 124806381568048) (lf 2056429) (lf 2056429))) (node (node (lf 13624254603) (lf 3375485) (lf 8560036937906308562980) (lf 13624254603)) (node (lf 12416606373) (lf 1135033558256893980) (lf 12416606373) (lf 12416606373)) (node (lf 122610110881991) (lf 1144026463994675276) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056439) (lf 6051198665889813790732) (lf 2056439) (lf 2056439))) (node (node (lf 46731190542357) (lf 17046683655) (lf 8560280146579838173246) (lf 46731190542357)) (node (lf 105015911276699) (lf 123159127523406) (lf 105015911276699) (lf 105015911276699)) (node (lf 68725987057755) (lf 9372081016405773746266) (lf 68725987057755) (lf 68725987057755)) (node (lf 1007707) (lf 8117423153333391573004) (lf 1007707) (lf 1007707))) (node (node (lf 33537050976269) (lf 1117004866700378188) (lf 33537050976269) (lf 33537050976269)) (node (lf 112163609419908) (lf 1135026961187029036) (lf 112163609419908) (lf 112163609419908)) (node (lf 6510321745) (lf 1022420479572934678) (lf 6510321745) (lf 6510321745)) (node (lf 3326231) (lf 8117315071340380995604) (lf 3326231) (lf 3326231)))) (node (node (node (lf 7158066364012550996100) (lf 3490135) (lf 8117450182627737239578) (lf 7158066364012550996100)) (node (lf 33538124849165) (lf 1135007169977434140) (lf 33538124849165) (lf 33538124849165)) (node (lf 52232104534031) (lf 8265060181606887161914) (lf 52232104534031) (lf 52232104534031)) (node (lf 7315693613) (lf 1022425979681292348) (lf 7315693613) (lf 7315693613))) (node (node (lf 112159649513604) (lf 1105948) (lf 8117414160427787976742) (lf 112159649513604)) (node (lf 1098979476094877844) (lf 102266258800686) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 9076770979996205891734) (lf 1008919572940324942) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8389566549) (lf 8117243009348296425484) (lf 8389566549) (lf 8389566549))) (node (node (lf 1253401) (lf 837765197128482862) (lf 1253401) (lf 1253401)) (node (lf 1564735) (lf 14362116182) (lf 1564735) (lf 1564735)) (node (lf 68725718556701) (lf 1022399588180606988) (lf 68725718556701) (lf 68725718556701)) (node (lf 8523604031) (lf 5903651735997144842254) (lf 8523604031) (lf 8523604031))) (node (node (lf 2617548835) (lf 136347495596039) (lf 2617548835) (lf 2617548835)) (node (lf 8486466157489772093574) (lf 837765194913890350) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 123709823844512) (lf 1022420479841370138) (lf 123709823844512) (lf 123709823844512)) (node (lf 3211559) (lf 8117450179329202356244) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1368199) (lf 3391845) (lf 792721500716531744) (lf 1368199)) (node (lf 96218744414351) (lf 963883575726948380) (lf 96218744414351) (lf 96218744414351)) (node (lf 12396644407632368042000) (lf 9150566947541339553850) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1958095) (lf 1130525565012131902) (lf 1958095) (lf 1958095))) (node (node (lf 2214731791) (lf 126452897726492) (lf 990888681219424304) (lf 2214731791)) (node (lf 135802505322647) (lf 117659958689846) (lf 135802505322647) (lf 135802505322647)) (node (lf 136903762043081) (lf 1144034160575987796) (lf 136903762043081) (lf 136903762043081)) (node (lf 16712130791) (lf 720652911562194956) (lf 16712130791) (lf 16712130791))) (node (node (lf 12416393365) (lf 100064484294710) (lf 12416393365) (lf 12416393365)) (node (lf 12819341489) (lf 16643981412) (lf 12819341489) (lf 12819341489)) (node (lf 52232909938767) (lf 1022439170599796748) (lf 52232909938767) (lf 52232909938767)) (node (lf 3195139) (lf 8117540248023215046670) (lf 3195139) (lf 3195139))) (node (node (lf 88859811120682653817520134) (lf 1135030260326170720) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14564270277) (lf 1008901980754280494) (lf 14564270277) (lf 14564270277)) (node (lf 108203214782563297027211302) (lf 1022424878290599968) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3309873) (lf 7010483406417541988374) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1384581) (lf 3457387) (lf 7305766425083811184672) (lf 1384581)) (node (lf 1450153) (lf 117654455762972) (lf 1450153) (lf 1450153)) (node (lf 51132995510293) (lf 1008918473160163404) (lf 51132995510293) (lf 51132995510293)) (node (lf 958563) (lf 124809468690512) (lf 958563) (lf 958563))) (node (node (lf 1204243) (lf 1089620) (lf 8191345261806441168952) (lf 1204243)) (node (lf 16711622839) (lf 136351925076026) (lf 16711622839) (lf 16711622839)) (node (lf 104576584825607806998102042) (lf 9150566962934502342742) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8120901689) (lf 7010591487311040937996) (lf 8120901689) (lf 8120901689))) (node (node (lf 18143888236565) (lf 927843786880041018) (lf 18143888236565) (lf 18143888236565)) (node (lf 5570617411) (lf 1008908577555300396) (lf 5570617411) (lf 5570617411)) (node (lf 1144037465621479638) (lf 1022418280415428628) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3326221) (lf 8117261028144852451348) (lf 3326221) (lf 3326221))) (node (node (lf 3288670245) (lf 1144052852743716988) (lf 3288670245) (lf 3288670245)) (node (lf 14698504387) (lf 9297996782744185028662) (lf 14698504387) (lf 14698504387)) (node (lf 16712016073) (lf 1022413883576811558) (lf 16712016073) (lf 16712016073)) (node (lf 3522875) (lf 8117423158830949711894) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1335429) (lf 3211601) (lf 8117315074638915878938) (lf 1335429)) (node (lf 11745452195) (lf 123151745122332) (lf 11745452195) (lf 11745452195)) (node (lf 990904631520952460) (lf 8265123229802647207990) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2056431) (lf 1130507972423172152) (lf 2056431) (lf 2056431))) (node (node (lf 11476885643) (lf 3473789) (lf 7969876235535350530084) (lf 11476885643)) (node (lf 12013838485) (lf 11677319212) (lf 12013838485) (lf 12013838485)) (node (lf 119311441649815) (lf 9372062994310682837068) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056419) (lf 6936642381429482881036) (lf 2056419) (lf 2056419))) (node (node (lf 10268876947) (lf 102263507337260) (lf 8117540277710028996676) (lf 10268876947)) (node (lf 9224227824150619963546) (lf 138552290541646) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 51133398294557) (lf 9298194964217533874272) (lf 51133398294557) (lf 51133398294557)) (node (lf 2056411) (lf 8117459182130410602508) (lf 2056411) (lf 2056411))) (node (node (lf 85837127663781805736280076) (lf 1135020364855738446) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 98531217785703672605851654) (lf 139646433263660) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 53332287299617) (lf 1022425977131155478) (lf 53332287299617) (lf 53332287299617)) (node (lf 3178785) (lf 7969822183543728963604) (lf 3178785) (lf 3178785)))) (node (node (node (lf 303109) (lf 3277145) (lf 8117540254620284813338) (lf 303109)) (node (lf 26941189316623) (lf 102261292744732) (lf 26941189316623) (lf 26941189316623)) (node (lf 122609439662223) (lf 8265069188806141919290) (lf 122609439662223) (lf 122609439662223)) (node (lf 2072813) (lf 1022435875286089788) (lf 2072813) (lf 2072813))) (node (node (lf 9961593089371192508422) (lf 102263507337244) (lf 8191210143922015158310) (lf 9961593089371192508422)) (node (lf 31339772796951) (lf 117659421818926) (lf 31339772796951) (lf 31339772796951)) (node (lf 53332287348821) (lf 9298194954321929224270) (lf 53332287348821) (lf 53332287348821)) (node (lf 2072821) (lf 6789095450437302304780) (lf 2072821) (lf 2072821))) (node (node (lf 5972893719) (lf 1008901982968873006) (lf 5972893719) (lf 5972893719)) (node (lf 69823216672815) (lf 123159932829786) (lf 69823216672815) (lf 69823216672815)) (node (lf 139103322218701) (lf 1022408384273760268) (lf 139103322218701) (lf 139103322218701)) (node (lf 140203773386943) (lf 720654011073822734) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 11476983971) (lf 117656804687958) (lf 11476983971) (lf 11476983971)) (node (lf 5436416071) (lf 9298077843139431333934) (lf 5436416071) (lf 5436416071)) (node (lf 811043) (lf 124804905173018) (lf 811043) (lf 811043)) (node (lf 3326247) (lf 972858889278717972) (lf 3326247) (lf 3326247)))) (node (node (node (lf 204817) (lf 3359079) (lf 7010591498306157215776) (lf 204817)) (node (lf 8781442908838841073806) (lf 1117005965339246620) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5704933395) (lf 8486511182484352008250) (lf 5704933395) (lf 5704933395)) (node (lf 16040911023) (lf 1022435875822960708) (lf 16040911023) (lf 16040911023))) (node (node (lf 3288473613) (lf 139646903238684) (lf 7305757431078695960632) (lf 3288473613)) (node (lf 9076653869361651925142) (lf 126456051843126) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1117015867454570696) (lf 1135030259721961556) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 17114783959) (lf 8560009903114404757516) (lf 17114783959) (lf 17114783959))) (node (node (lf 14564139161) (lf 981884783385329718) (lf 14564139161) (lf 14564139161)) (node (lf 12819243169) (lf 138553901154406) (lf 12819243169) (lf 12819243169)) (node (lf 123710025195735) (lf 1022413881966198798) (lf 123710025195735) (lf 123710025195735)) (node (lf 3547567) (lf 6789077440436839301140) (lf 3547567) (lf 3547567))) (node (node (lf 127005875298467) (lf 136348368306276) (lf 127005875298467) (lf 127005875298467)) (node (lf 1663051) (lf 1144009971320258606) (lf 1663051) (lf 1663051)) (node (lf 9076870068535266394278) (lf 1022438072430329888) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3506487) (lf 7010510428015306260502) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1646737) (lf 3482023) (lf 882793493264105504) (lf 1646737)) (node (lf 3959840803) (lf 1008926169741606940) (lf 3959840803) (lf 3959840803)) (node (lf 102762974726246480931749908) (lf 1135019264605585484) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 974931) (lf 1022438076188426328) (lf 974931) (lf 974931))) (node (node (lf 1812127763) (lf 819205) (lf 8560172059089269456956) (lf 1812127763)) (node (lf 16711622825) (lf 13690896460) (lf 16711622825) (lf 16711622825)) (node (lf 121510733373595) (lf 9371954913417183887446) (lf 121510733373595) (lf 121510733373595)) (node (lf 136905775456441) (lf 8191183108030599725068) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 15944730714125) (lf 1008908580038639674) (lf 15944730714125) (lf 15944730714125)) (node (lf 13624729795) (lf 1008918473160097836) (lf 13624729795) (lf 13624729795)) (node (lf 1843297) (lf 124804502519828) (lf 1843297) (lf 1843297)) (node (lf 3260687) (lf 6789122476433113088020) (lf 3260687) (lf 3260687))) (node (node (lf 7046832169) (lf 11677319196) (lf 7046832169) (lf 7046832169)) (node (lf 42336231399437) (lf 8486421108292781178934) (lf 42336231399437) (lf 42336231399437)) (node (lf 1007725) (lf 1022421580158320678) (lf 1007725) (lf 1007725)) (node (lf 3195205) (lf 990874387568263190) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1335431) (lf 3375445) (lf 7231952423892539605018) (lf 1335431)) (node (lf 12550758539) (lf 139646432804892) (lf 12550758539) (lf 12550758539)) (node (lf 1062970472097415308) (lf 8486511180285328752694) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1859755) (lf 138001057972280) (lf 1859755) (lf 1859755))) (node (node (lf 15944059559947) (lf 3383707) (lf 6936804525309719674918) (lf 15944059559947)) (node (lf 12416491669) (lf 688172) (lf 12416491669) (lf 12416491669)) (node (lf 118211661586583) (lf 8043744299713359953998) (lf 118211661586583) (lf 118211661586583)) (node (lf 1859763) (lf 7969660049559096819724) (lf 1859763) (lf 1859763))) (node (node (lf 84023517546404981246148614) (lf 123154228576300) (lf 990900775847329862) (lf 84023517546404981246148614)) (node (lf 33539064438813) (lf 15033172052) (lf 33539064438813) (lf 33539064438813)) (node (lf 53332555767885) (lf 1144040757645852772) (lf 53332555767885) (lf 53332555767885)) (node (lf 114852565098911132447113276) (lf 8191345237617185357836) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10625756950164750401552) (lf 123154228576340) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 127007486189767) (lf 1135043453861691436) (lf 127007486189767) (lf 127007486189767)) (node (lf 123710025212065) (lf 1022439171270885398) (lf 123710025212065) (lf 123710025212065)) (node (lf 3326241) (lf 7231970434992514236436) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1351813) (lf 3391835) (lf 6789140497428692369440) (lf 1351813)) (node (lf 91277957943850287122169870) (lf 112155823800348) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1071978770998050958) (lf 1008908577555513402) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8523735143) (lf 999902478013808700) (lf 8523735143) (lf 8523735143))) (node (node (lf 113811198697611) (lf 8926167068) (lf 990883183661285414) (lf 113811198697611)) (node (lf 34638307581975) (lf 126455514972206) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426882073) (lf 9372081009808703979598) (lf 66526426882073) (lf 66526426882073)) (node (lf 8121147447) (lf 8117261023746805940236) (lf 8121147447) (lf 8121147447))) (node (node (lf 3825475609) (lf 1116988374160179246) (lf 3825475609) (lf 3825475609)) (node (lf 12819292335) (lf 138553095848026) (lf 12819292335) (lf 12819292335)) (node (lf 138553297944780) (lf 1022420478901846028) (lf 138553297944780) (lf 138553297944780)) (node (lf 1148555359906676926) (lf 6936804512115580141582) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 10773096719422698307588) (lf 119855693725786) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 5973286981) (lf 9371873826633658515502) (lf 5973286981) (lf 5973286981)) (node (lf 57731139018789) (lf 1022407286104293408) (lf 57731139018789) (lf 57731139018789)) (node (lf 3440943) (lf 8191345242015231868948) (lf 3440943) (lf 3440943)))) (node (node (node (lf 79791760605869320014184452) (lf 3539303) (lf 8117396142730743578656) (lf 79791760605869320014184452)) (node (lf 1450033) (lf 123151745450012) (lf 1450033) (lf 1450033)) (node (lf 14430134419) (lf 1144016568390025274) (lf 14430134419) (lf 14430134419)) (node (lf 16040927409) (lf 1044959921273897028) (lf 16040927409) (lf 16040927409))) (node (node (lf 5436219409) (lf 11678031918) (lf 8191210153817619808312) (lf 5436219409)) (node (lf 1515577) (lf 112162668904506) (lf 1515577) (lf 1515577)) (node (lf 9150593986187843141784) (lf 139646433263700) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 16577650871) (lf 7231871351402665394188) (lf 16577650871) (lf 16577650871))) (node (node (lf 10404368996933625331722) (lf 1035927978779656246) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 12416589985) (lf 139654889193596) (lf 12416589985) (lf 12416589985)) (node (lf 140202833862871) (lf 1022424877082640398) (lf 140202833862871) (lf 140202833862871)) (node (lf 3227913) (lf 6125012668180596998164) (lf 3227913) (lf 3227913))) (node (node (lf 8486322021408760414342) (lf 139647037456484) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 6107553867) (lf 9372062977818008420398) (lf 6107553867) (lf 6107553867)) (node (lf 57731273498665) (lf 1044959918857977888) (lf 57731273498665) (lf 57731273498665)) (node (lf 3277113) (lf 6936804516513626652694) (lf 3277113) (lf 3277113)))) (node (node (node (lf 7379454317793767374980) (lf 3473779) (lf 8117459193125526880288) (lf 7379454317793767374980)) (node (lf 1466531) (lf 123152013983772) (lf 1466531) (lf 1466531)) (node (lf 52232775720983) (lf 9298122895628379537484) (lf 52232775720983) (lf 52232775720983)) (node (lf 811059) (lf 1044959922884509788) (lf 811059) (lf 811059))) (node (node (lf 14161191059) (lf 16643981317) (lf 8117540273311982485564) (lf 14161191059)) (node (lf 94905178124558541550665770) (lf 13691027532) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9224371956933029675210) (lf 9298276023513268551766) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1121531563521933528) (lf 7969840193544191967244) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 51129237069837) (lf 1116994971095728186) (lf 51129237069837) (lf 51129237069837)) (node (lf 55530505150531) (lf 1144027563506122796) (lf 55530505150531) (lf 55530505150531)) (node (lf 6510338137) (lf 1044959918052671508) (lf 6510338137) (lf 6510338137)) (node (lf 3277077) (lf 720657309608706068) (lf 3277077) (lf 3277077))) (node (node (lf 12416524455) (lf 13825064988) (lf 12416524455) (lf 12416524455)) (node (lf 51132458639373) (lf 8043708257722201391158) (lf 51132458639373) (lf 51132458639373)) (node (lf 909387) (lf 124805710479398) (lf 909387) (lf 909387)) (node (lf 3342661) (lf 6493974574551758274586) (lf 3342661) (lf 3342661)))))))
set_option maxRecDepth 524288 in
private def p32029 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7140e482d9184127464e89214907f26dc37e85e9134e1c2434d868f0c42185c38c883f242a26dc2f487190a92185c310868f0d361c2437e883f134e17c44ed8a190e2e1c546eec4d10add33ce1359166979f269c4db85f113b6286438b87150ade134490a4a199ce2166c6ee49db82aa2706075807e937f1a6c347832f06660cd416a826b175526c619a8baa907f1524026804b009e01444c189e705b210f431f86c112ce265c19983df0e622284449883f243a26c24dbc6170cc526d60e48df8934f185c4bdc5ef0cc524ee17a897b12762f3c343868f0e0217c42f787031432269c4ec89db2429269e38b871504e226fc4ef87451382132c4d385151c7a16747208551136e26d403f4a198c2e19a24bdc93b179e1a1c34787010bde286430b871912f619a250cc69b0c2e1a1c156803d1432276c60ed2150cd12866190832314312f3e49d869b0d1e1a1c17c870302a20ab249dd22b16a21c545a986870d1e1c042f485ef0be21c0c30b8745127619a24e5c81f08e524ee18e87170e121a6c3478719069e09ac49d84d509a2052c62a8d111a062f3c67982d719a21b0419a8453183a1abc28a827522b924ee138893b138327244e5807e92771c5c4df871912f624ec19a84cb134e14547268551136e26d490a49bf938226fc90a49a7934e269490a493b84d624ec49c921492f725ec4bc92149c9b393c2ce8e4ca457185c914c3590cd1489e3d1875c8ec3017c3b08836a447488c3af5225889e20d4911c883103148861ac8664a43f188c30b917b00fe012c12e47a591061e924efc9dd13be01fa90ec4550a16139a90dc8a5240647da90cc15700fd485e1358366908b1c5c38c816882d71b0c2a8845909d2211442587ed114e0c0c300873082d305ac0118168a42b09c4137807ea427084c1908302a423194412c520f8606482c277520d83de06fa8e7c7150cb6473a905c7ef0fe6211a904c7150daa194c39d51dda3ba1cea415c8871055457e388815d0a36457a903c7f30fdd48163ea920390ee21728d5c711066646aa900c3a70ba947fe8ab888ea3fb46ec31351b38b6646ca8fdc0e5018547e630e869d0a0947de1c985caa3eb18dc39151538a4e18d40529152a3e714b48f8c0a50702101a8f7c71905060ce418d51ed87c210528f5c3d100fd47a63ce91e78ec2017a3eec8830fb9479641c87e190921f828f1c459090d478638c83470e7d1ee62e885f28eb31d643dc51df8c72198a258c7190c9a12c28eec6950625476e4378608a3a7193439c51c187d6474a448c65104a90a2e38c86a105120a2c8e085068ea31d4444851d98432189a41ec89f1079475e03b807b03594756326873ea333017c8cc82e489b7040409644d789ae01ec26d44b1867a1cfa255c4b10d2612aa8e9c64f0c4d0fa61f683e9005d173e2d985cea3a31b5c39c51cf868e1cea8e6c3490e75472e2dc85bd03b921a63ac88690c114726304823d10d6224c3de51c78e3e1824447889f10d11d563aa8844a38b224c41f51c387e247061f7802ea2ab455441f51bf8056059a8ded1b7114546ee2dd85bd005d204644b87e790ee20423e2c4550a26139a3a9c5b30fce1fac3a887530f7a216443782410b9e10b430447578eae1f128dcc7bf236f221c42d51b5842a08f289dd13b0c1146ce1c985cea363217443b882ca33f1cc48cf823ca35f13ac8d6c609108621dc4375151a2a21cc28d5c27505fd46a610a8275060d469e0a58124a34b114c242480d907a227c40651a3907a468644f888e8f8321dc3e0519f8f8221dc452519d8192031c0118073024d195e0ed865703bd466e171805f23331f7c3b0c8750ec10ace1b883aa85530aa434682b2a32f013c0fe824703b546563be9193911a1e628c8c45b0a01463e06a819c81fb03fc07e86a2a31b09f4189518b824a1b7c09340ab8ca202c40558639011e086c313518984f60b5a897c6dd225d461e34a86a10951461624584910d45460e2ca844ca30300f40a7807e894317441e684a08ba716e42e98626a2ff06cc0e1512da25a45fc1d68371082945fe1e48414a25b10cc896517d82ae0f4c8bd40018016000423683828943013c250517b809e07fc03f5043a08613d4820517983ea0b828bbc16502ce0c448bac4fd0c4d45ce1f286268943077c01683ac8937128424d86a2a2e301441e6807ea2df16e438a86d50d4545b601d80aa8cf719fc33d86790c121734435889310b11e8e44687a2a2d3013c8b4516b83f6013c0d981dea2d3077c00b807ea2cf013c0fe81e09003222c40051658e2a1b348b051638e1619c42758301107a19cc3ac888f0e3d19c638587e50fda1d643aa888f108a13a427586710bf21c7a8b0c65b06861cea8afc3050d0213b217bc2f705f201fa8aed15b0e3e223c3ac87e510f20bfc3028682a2b717d42fd868305fe21f444387e8a2871c5c2ac9142a2b301cc26c5157913e1f928aac7511141454e22383d9080944c68988506a2a344fc181514f8c7614e28a6c27d0561452e36f86a2a2931c5c1f28504a28f0bd415651458e2e116c2b1914387d613fa8a0c71708b6158c1f58506a27f228489ec8930fcd20563b8888b102944ee449886aa27309d418251378e1e115428a84e6a26b0dc41e4838a913b227c44e5133814a065a898c46108c600ba897c5b90cae07642ec512d86ee0ec2895c6d90e81) (ReplayFast.packedGroup 6 0x48be2d885b31a391c1e83d85bf20811c1638286850e0d48b64ab85aea4573c3c7d5818320e50dee1e583cf06f5255e26989569ffb3ff45258c770a2e321a913c16f03063afa911c14b02921c0a90fc4d1095d487632783e1087d486e90d818703163a8a90dcfbf03063c7a8d8cecb1ef6064483942dd809a013c16e4f2f9e5e3a0c0bb8f22a343006c00e81669ffb3ff48c9c52d0a3633327feca670a2629ea7b9cfaf205e05dc78a4ec38c9e25ea030c061132b194413586688fcb0bd415443f58a5e26ca030c907007a018400b803f00de007c73886b505ea1ef443782a904e61a540ed831d0e02393c2ed87e5065e387c42e83f5124624b4199894492470cd4198896890bb24544898331122d1f9638589230c660fd410982ff0fca1fac44f8877111e21744ca893911661ab438f852f126526564ca895d13a625f62d9897c932b1c2c2d886ad0e3e21ac4be88cd0a5e26a24bec6430d923b0a435c8b50a5e253a1fac6330e1600ec0208979125e25244be85b10d5a08440e486430d92173442b8859113e224c426888f10d60fd42e049239246245448989170b66190c36481c9042a26521fac71f0c1214241eb83f5083a25b2761c1c90b991d663ac87e49ce31ad413e87bc9c9f16e46ee4e4d8bd2192c3314e1f8d9a24ea3ddc8770f75386e01d8041083d385e1ef91369c0305dc6d14dfd9ffe3dd40bb8ec48883193c2204df99ffa3b0c0bb8f729bbb17a4367892a9b2735640e28d8b84be08f26c3c64f0cd135662f48ca78c9619924f7c3451275279622c855109d127164db8ec902ee400a4dbc16f03063ae23dec03d007e1ef2437c6b510dd269e388821506620bfa4cac5cd13a20bfa4c9c61b0cd126363e087ea90df00f401f827b10dd2506177833905a924ee326873a9257192c2eb485b8ca209ac332485385de1b4c38047bd85ea0aba384c87710a5007e00f803b008226dc2f485db127616c438b87150e12188430b87190cd210643de862b0d5a09ac42d8940923f24ac3a2891e928325c448d8987136626a44cd8321042618fc1ee8519238d216e356803d007e1c5c38a87090d361c64343885b132626344b68919131224c436083210a2a115419a915d04ea252c437c2ef055d216e356862b007a00fc2d887090d361a1c1c0852b0b82214444388950e3e0c7415847bd84be16c44e289ef130227944c886c10c7e09ac31683dd1252250410983350c1221b4437886b110e21dc449885b114a1ef42e58731047e0e442a980b3087a26522e5c63f0b951d7e441875f00bd1e7e40e819f0fe21e7a41fc44d05ef488c02f401f927626dc41f801f0c2e19a42f885db134e1a6c347868704e2485417b870309aa054415786ad0c5616c438b87090d36188434381bb0386170c01682ad10a20e2c18e88870a76225420a8ca70e3d3556226881b10ea1e740d249c180be489c0df499990a2221c44a496f829201fa123c24703b9259e0d28967098d25364ed894d0e052586418878591161e124adc2152359255e26a807e92a7480c421494d82a6270200fc6170cd217a42ed85b1003e0d644a6487b912621ec341494d8c42012c30b8051087a013c02687170e2a1a6c34786870e060b644a689531b16361c15c834f1b25254e310804b0c2e014421e87150e32254c4cc896f0666255c15e834f1c2d255e027834f1bf1254e4a9804f0096255c15e8e01084a35524abce1f084a35624a9c051009e386c15e8dfc929b12d44b5895712c2253431f855312b6132c4a984590726286200fc5f105ea007c34d868703860aaa678c19f1287250c3c4477d911a1df2676c6830e3e468443c4cbf92ce069a659c79b034d329e6538ca18a1e32824adc95b0e8a25aa653c717194e32ae665852b1905329e38b87150a4a1d146444ca18a3214546374c9f81e204725f7cbef0a8a151c2a48ca497df2fbc659854f19ed2fbe2a88553194127ce653855519d9279e2a5854d193d20fe30b883f0cd126fe4df89c7938e322c2898cd6938f142c2868c76937f3414643851f199926f613182e3136b1f743e54769a3261da24d8c393162d265e5f789b118591f4e44387d290fb221c43e8682906b220c41a49838f2e1dc6445877092cf20d44a1c8830f3520fe4db893b134e1a3c343883f0e060be42f885e90d1e1a1c38189bf0bb616c438b87090d32188430b894304da487c03f9171065e092c02689e7095e10f431f86c1138e265c4de49438bd21a3c3438703137e1c641778353242a459c4c189e71286259c19a89b493a3480c3f549bf8e2a27cc17c9214907f26dc2f8883f134e1c544f989db137e346c4e8871704e2377403f4a198d8e12148d885ca93a31c5438b8d0f0c42185c50c85470a8a32fc680843b087e13440729170937f269c38a883f13e6135490a483f936e1bf42f485f10bb624ec2d889a70e2e188430b883f09aa132c4e389d1242a1b0c38486210c2e1c64025804f00a2260c4f389bf087a18fc4cbc7312436265a5e7c88d0ed127464de9214938f150c4e385510aa626f4651807f01ca10fa4e3c543138e33c403f855501ca10fc655483f936e17c44d387170c42185c41f8d05138e2f3c2a1854d0a9632ac678843f09a2039403f483f936e1bf42f489a7107e345c4e884d1029633d42a886c10c7e1c6462c825f0e121a6c347826b17262f441098335233e)) (q (ReplayFast.packedGroup 6 0xab2958c30902d14abe0a38124a527114c94952ad88a611c2225c27d0d450bde17b844aa55702348b6525187ca4942954c3a708754a9e193918ca54b1b543298738a4ff0cec93f4805900a2062951c7090b814a861c88484904f0e0431686b108a611c4411881f0e12209c2e084850bb60e442ea529f8eaa13a294ec37107514a6e356862b10861d5438488990b861c7c0dd831d055149b63548459097248ea29bc53724d94a6632986d507960f4c2ea52978402076a94ad1c509cd4a4e25c8484a523025421e528f90f62282946c7550d0548ee1c0923aa5170244060528987b2471a943c101250b0524092421784b2096c10b81dea507116425c9137250312144158840a4ff0864189527da4ea13aa93dc091019149e63ae87cf04c549de2ee920d8c5a483291dc51324761f1293ad1a30e3d49ce319871ea4e3009c060526f80221dca936c63b0e4149ae04880c2a4d3168c382526787c210ea932c6cd0e71099e134826700fd498e1a192618cb61cfa92fc5c124bb11c44128854a4b71b5c8b05259842a0c8c38f91ff0605495e32c91d0a4ab123c26f525388b214641ee84e6a4a314cc27f524f8cb2158439c51c78e16085419191c6a33707d48cd524588aa490e1ef84e6a47711c4913c8211081487e3ae87cf04c9484e2ed85c0a41f155c22d84fea41b0e042e051f78c561c7a8eec0eb0359476e10a8306a39b1b348d4c6590e71467e07280c6a33b0844439518386e20eb28bfc84109d1457e89d88588f8b0f743e247538c921d4a8aec0492489456e0249242a2a31c4490751398e1a467a898c70b22b902560258094943316cc50c512d87ba457a0b5c71102d502ae01d80aa993f1c5c89849ef807e45fa2fbc5f722b5279636391f6936f1c548ee494180a244b2455c3c3230522a62d9923a913f1c544f748938e2a4732446c187244d222e0c289b6910f011464f45cb8b66172a123c04f048d2216141894091071c344f248818da2487a43fc711242521e601b920c90ef01348ce4875866246a23e2c70f0f8900061df800086071c4418145c18b621702088c0350221070601b81c0837f00dc0df438580720e121c1c03907050e1e01c8386814f00cc05340a9806602a208fc045023d0476022811c82430114090411b808a046a08ac035022902d602180b4816f010c05b40b9808602e20e6c0470399073e02381ce8397011c0e541d3808e074a0e8c04703a1044e01a811290db1c4489c439780920e5a1ccc04907310e560248394873701241cd45cd8b661732427c893109d218e44f886c90af227c42b4827913e209a3fdc8750ff51ece43a87b28f4f21d43d3476d90ea1db2425c87510c51f3643a87cc8eef21d43bb481b90ea206a403c875100d1fe644187f88f63220c3d8478991061e22402c883100920be425882e904b212c41248139096204a3cac84b0f2921ce43b91da90a3221c4424821910e20823ffc88710a11fc63f887fe90cf1fc4433483b8fe220ea40ec7f1103921963f888aa90171fc44054849909221923e7c8490f9d1ed642487b48f5321243d44011911a00423fbc88d0fed1d36445874c8f5b222c3d6468391021a0a438c87f0d0521b643c86828c1321cc304476590e218223b1c86d0c11017e3b2805e8ebb1d8c02f475b8eba017a3a7c75b00bd00463a780108fe70cd4323870d02ba08548a847ef8fde1fcc454873085ff1c4417f43078e220c1a180c71106010c1638883048e3f1c2c38f47318e1a1cc2275c70f09d513be38784ee89cf1c3c27344e98e1e13a2276c70f09d9170e2d885c28b8b16c42e25239809648e21bdc5bb06f5469e02691a69c3f1c5470f493b8e2a24ea3dec6b50f7947ee02591fa925716e4495524d8c72361a70dc6391c35007e389801ea3ab1c548ea51f58e2647d28e9c71523a5478632d91e0a3a31c548e8518b809a462a32bc04f0cad492e074916c8567014415944db809a136a8c8c7172321463638c918ca49307ec8bf44a184021282923c08b22d9458638a916083b7013c0ed41dd809e07720efc04f03bd078e02781e2875b01441d643b180a20ec21d5c05107550ea602883a8875f01441d7473d8e2a1cf239dc7150e751cfe38a873e8e731c5439c47418e2a1d02895c7152255078602781e0838700fc0e145038e2e140a280c7170a010c6e38c831a8a0f1c5c28344ff8e2e13fa282c7170a091c963898724815f00ec0574119807a0462062c04b0189032602580c88bb316e42ec4127809a049a094c04d025104b6026812c8257013409540c78096031a060c04b0181030e02580c2815b00ec05640b1807602c2092c04d0249175e2dc85d68bab16e42ea438980820e221c6c04107190e2e020838a871f01041c743138e320c4a18ac71906290c5e38c831686331c6418c47278e261c9a391c7130e451c863898720a46b1c2c91a4d0f8e16343a8fcc71723f1472e02791caa26b010489a474d8e9a0042922c0df24870edc41f40958182024c04a8626a48313d40b44379875a16ec1bc86a282171a8c085923ca47f187c10f821d0d46117422f802ea1f743ec832859520cd43ee2cd859921f548f630f861d013646ea91dc63f0b9948e604a80c2a46f012c02782569bbb16e40ec8ddca46b1c3c3888c50a4672c5c2aa8b329a1f1c3c3868d0ea4031b4432785b90bd24802918c0510955) (ReplayFast.packedGroup 6 0x4c4078811aa837506c72f83bd1ce5003600681bea8630384a17c089018150b66d781711a7d50ae70981891a7550a68f386f10fbe0b92a13c085014d50960a884e0a847037c0688d60a8430f3c1c5541f828a03e408c541d807200dc6f4541b878a0f0472a49c1835e27026b9cd73030a05cc6b34d739ae605bc6d7541981aa03746a34a47948e17745225415a82a34fc0c18d72a82b0614a0a54178036018c05640c581120312a0ac1891a594fd61e593f48b0316046ea8ddb0afa374a2c0d4151cd6160473754158b2e161473c54138f160472a08cdd302de36daa07cc7518e61774638540d823a2584262540b819a479aa04c77101691da63b4819e85ef108c17b54079c3a38641fd8d3aa80b008c05654038b7e373a9fcc1330239331606d921e94c701240228d9694c3298c2ee8a60998716e466285dd19854fc69fc8dd727e237529fcd3f90b2e164473b53f99cda163473553f3a7e64fe2a00c60709d9497e316838124bd4ffe6e793fd8b3639529fdc5bb07154fe66e985951ba94fde424875ca7eb16e42dd848f07594fce2cc859b1cd54fc62c48dd2a7d700f49f553efa7de352c0c18d7aa7df061c0c58d2c9aff39fc0ba8d7ea7db077c12a515d8ebe4f5a6cfc555161d27ce3948bef13e50f6e7338e790902367a1bfc62d06fe0f6c2034dbd884a45726bfcdbd1cfe061c0c58d7f1aa24fae07d93e9811646ea9f3c6890e414f96423920706014f8e1ef84ea8f730f343dc47618ec213129f0c80508910966305861304b14f7e0a5849727bb0f2c26e47b984021ee23fdc7fb106d4f6e1f5843e894f0e8403f449f893e129c35153d98f321df408853d78f3606929eac1ff03bd3b6e14186dd05ad3aa676d82bf1d514f4e144821d06254f462ec92970ba94f3e36693b4a79b03a420c53cb8c72039c20d53c981c64a2a9e3c3e50a66140a145c6a105154f16312821d043e327a9e1c66b06be1c129e0c64d27694efe31b92fd86564bf2969d2530a324b4a9dec33d24114eee38284d309aa19b690a866b8cda182c33549e58b6627929dcc3290d6647d29dbc147024d4ed619e873aa767215c447428b8a0e0fc414553b1843e00ba9d7c3a70db612a2659c75f19654eb62f48852a757155c8c853a987d610ea9d3c55724a14e9632691d0a7471bac23853a190e621c29cfc561254947362b091cca73b1c24421539b86be1c0a9ccc81310a94e5e2ad8738a72b0f441c75393865a1c929c8c7150db24e3e13d86a28c7718ec97c538d8dba1a8a9c5c1b303b54e2634a82aaa70f155c254538584fa4534155814f02314e0e36982e923114e069be814b024e469c24682cd26f54dfe2f8806100fd4df6081810526f71be437a86a2a6f303f49b553778476072a9bac10502061a8a9b9c08901c245b29b8c80b0ef10756014802501c6051c06081d50249107e30586190831105e20f8611082d4dbe209840d0c4d4db6144821d06314dae0a68118a6d317240e6839b10161eda9b3c23301814d9601980d90e9d4d8e0a980e323d5000600080a8a6c303cc0b78112997f32fc262535f8dfa4d761e985f2a6b70f4431c83888f9f202c3c742618eba1f3c1305359823600340e543af879a0eba9abc60b0c32106a99cc27b26710b6e36c873c85a70b6c34a82d2a6ab480c4385353820e1a8a9a8c0f102254d3e37a849509b94d36015838aa69700841c5534981f60462161c2cb05861a8a9a3c0f302ee044a9a2c08b01594d0e0e081cf0f5a1e823c0c7a90f011e4607b815f023a1e243c8534186e20e2a99fc08901c2030a99ec69f0d220b6299dc20503854ce636982d4a66f04cc99880f70eea1e2408e51eb808247aa007d1e700be1e2c405811f001e0e5299ac27522614cce07b811aa663021c05b532fa0a643442cb90ce8d771aec898532d8d2a1a8425651838792460a995c1af037d452e38c828322954ca60aa84d900ee06b2993c0a503314c9610c91eea647039c0585321828e04aa98fc0e3018d4c7632a81d70bb14c6e088877d0f0d4c660458166a62f02440b353158c8e1cc296bc6af25ad473e1a38219239e1a5418d5313864a49ca988c5650a7549ce3579272862f0c5418b86950c361cea2e2c62d0b894c3e1ee840688cb0424232802702cd4bd636992f4a61b0404093530b8db20d1439d53098b2a100297ac6b525e94c1e0398118a273191c89c530585060ce418953038caa1b6c1d385d4a60319e439852ff86720b9c1938362a5fb1adc39148938db2196c44952fb8d7621f297cc6b7065a1c8a97bc28503b94bd617487028bf717ec38f52f384f60ba415552f188aa13a22e2c3810b894bbe18586a2a5db0fa431352c18646057496052eb89964b6a974c6db0d454aa632a92a8a5cf180c27352e5865e1cf2971c6cd0e794b86044802ea5bf05740b552dd8d9e4b42965c33b25954b6e36892d0a5b31b3496852d78c621c7a243c4b9090d4b5625c8470a5a718c493a52d18d6a0bd438152cf828a0492902d20505814b362d986c910f94676324919ca597086495352c9825a136c0818314a3d347a40ce52c780fa01e427052c58c0a4a328a3c6b5228d4b0e13a8300a58319c418052bf829604aa95ec0e708314aee1f0856ca57307fc0f052b780ea01e40d652b58d0a1a3439d861b062547f60b18161062247f24dac2e104cb26d413252b384fa))) (q (q (ReplayFast.packedGroup 6 0x115443d482fa78a0a2c18d44898d9616cc1c994730d060afc4178488a25b18e432783e1243a10ec9b99135083118261ee860910e6481c421912ca52b4a544505543811602ba102c27d040a03ec8a6933b0559081613e9385038601e410281190559550610a827503920b0411e87c10fa94e263429388a3fb0f9431c91fcaa7f299463a80a51701302635c86c5181154f62ed825f0cd554ee31586ad0b85470e35082812386141a230c46107de13faa9cc64f0ab210faa9bd52f26d954d6366873aa40b072490295338bba25f26c9cd931c9d54c61e683a8a74f116c9d3552f804a00a40b3527d87ba146493e54738b6651ca9bfc5ef26fd54b61e7838ea3fb1c648fe400f8772003a1c1c3bf070551760a0945c800b0124002519582724652941c6bd250548fe38c923e86f301441bc550f8786543a956c6af25591f8607b87e0a89f04cca2754b383da52ca143d1cb050d4d7e106935ea5831474960523b8d6248eaa91c2752a4554863299520a8bf04eca2f525781a6495aa31c0d328c5536e1f794daa657079c99553e980764fa29b1c20d26c54d061e89340a69f0f4c9a7552b879e1372455c0df115554660a59518aa53081ca8b5485828a5212a55c20129554ce6174933893cb19044f2531d8dba4c72989c52f2625502610181c291531b0445448878262221a2e5c6c10b95091e0fe8246910b1b4c44248758e2221d23e3c0d104c650243e3489f8db2227a9c5c1fb2715549e0a69348818b03840625525879e4fea94ec3c92539007e307801e85670f241595249807e4922a91c21306660bfaa90c6d527a153f614094fcaa3f1b348e9520ba4160c12a8ed1550e61546e1e984e0a433082490c5519893204a2a8ac14f2a291fee2c487faaa2f0f442f9551585460a82007c0490902003c00280030f16047aa89c045026e1d7a0ebc04f005e075c09255118c2210faa87c57d08521122a86d4ad0231542e0749246aa1303949454815902a1122a83c1550359541637e8368aa07070c0169460aa031f343ce4a5da99229dc52e852114f553fe04c80970c4d53f613f802ea9f7193c1f094f98c72189aa7bc161005d100631883dd0a3210023fdc3bd08d20fe41c1c7fb070553d636b893a88971c6422554f38c720f8490e8245848a53c60728094a55b14ac95654ef87b21002a76c6b30a6d53a634586930e05096e59a8b190a9e2d02129c25b0c36094aa70d4e129d22c7aa69c6d329a553ae281850508b615caa74d4e129d214bc5a454e38bd21c12231c14729c6049c23184fea9d3538450354e7864228d2a70d4e10a42148c50754e581c649aaa71c147020a4c3428254e1964e14a450054df84d64842a6ec2e7231103fe0a68119269203fc28254db804e00ac23081650a09536634682d6a9af039c92354c9a992142c288850f14cd332e53b8ccb29ab14bc68254d385de0b5aa68d4d114be14ac52154d18a6214bc63754cfa2da105aa66c64b0ba9532e1c985dd14315326a648a830a2a297aa64c51d0a2e335aa63c3bd06d6108ca43535182624d42a62d1e7106e131a9b4c0c3018210841199368a7ef4fdc2f25469875251a41d6535382124d4aa61c083298552ce11d94b2a987033405454c186d6524aa5fc423292552f601c83bd23cd52ee1e5807ea4af021c92b5475826651d2a5cc3d30cd51da63b480a8a96f10dc99f54b59016017aa59c5c903a152c60429496a95f0f2c0aa848f0b4213623e7c7cf073132ae0aa8caaa71b13d429d42878052076c0ee8287271952b6011916c8ff71fec26254ab8ba2077a9ecd3d9033d250e4a181a4a95305dca4a54a7879a0eb2a52c0e72947103c05654a182ae1bf41e984dca93f039c056549d90020e6423d812a87130dc41e48388a9370f3c26c54999126196c90493d504a9525e06c83fb0151525604280a8a9270edc1ca54919696523e5a48cf18e862d1a3f0c13319e204723c6c7e10f19523636c873a859f4dd409342cd859a0b3c351548b87960ea2a44c08901c202b2a43c4830729521607c8126a9072444486807ea903196439f547f81f65132a3ec015003a01faa3dc013003601faa38d47102310a8607e8118851f0a8414786a2a8f30edc2118448a8ef01cc03b84e0a8eb01148f4547390f621642e754718d6a03f2a37c6d10d9e0eb2a36c20d0be551ae14882a30d4551a632a85d6a2b707c401b813f01ba456a9b0c13926c1519e046808f0c4d51962498ffca3cb47941725463885202daa30c3d10715495e21280b69ffb052c9864cab8076039c03f4c6d8fee200a2b4c56924ad26fe7fe89bf195614842928c6c9ffb32844df424d9ffa0934a30852f0a562902a30c24d14ba14c4636424d8a3a145428c8a3e848b09141268626a8bf03cc088545d8b1a061c65fc46b197d516e2cf81aca8b3052c2498126a8af011ca2ac75d0fc20b82a29c13301ee33c408d4105893a041409354518202469aa27c1f105760b82a26c1510231512e21b83a8a2b301dc8ac54498ade15cc1f58504a88f077401280c0a88b079c0d781c0a88710dc9354005900e479c0028394a2bb036c8ae54418c7210728cac187033e4654089543f879210dc94e488b91163a2c0b98e96a87b28444fd833513ed50b6a16818902e634c2a1dc4811b4150e64278858a66f033c99b53e9a82e4fa2a1bc0cf1ac150d609d8110a867) (ReplayFast.packedGroup 6 0x18dc4ca485b8bb6216a67bc2712555307e01481648347068cb0b8ad28d770f7cb0541a38d762ba419882750346307c38886ab23aa2cdc90494f508aa2d2467b8b2ca4a72254447887d107a4b9a67bc5430ada2aec5a2826b259a4934420925315f9068eb0b958d29a906860d080570345307eb0b8ad319ee307c355871104ea475490485430ace2d145968b0f08a61226320848899ef585ca6a8c1f0666346c67b8453066609d435f86ab0e22578c44a887d0b623452af1ca8526262e5260fcb492bc6585c60f958d86662d2a9d9d3750259315e9d9897c988f116c2838c5723211aeeb0b86bb188e532c5698b492bc6281c29783232b462cb2a6acc1f1841500635f9400a9972d243a18b4aa80307244be86ed058117ee89e87510bf60bfa885c8751c9727444be4c5787ca1502626c52f0646568a623c6bb189a315c7258c5b2bc6311c22984b923aa150c2b38c370c82532c62a4e4b8e863162626cc5924125632129c2530402085a60fc74318451aee91a8c4d15d2535429d8e4b2c2e1aac35d8c211a0a2a0c35f845502ba21f4ab087e928011aeea6a96170d561d0c35d8a851846341c191845526691aeea6a86ab0dc2482435d8b3708aa4cd419194f509ae442c53646bbac2e1aac60b8a29183e115419186baab1b1d0c62d4c4dac2e1b8462694d52b1a09d462c874318b653d426b8c47221712e4885558d984228a45f383232b1a223c9898b68ac730574a00d401060d31366268275182d55a61ec9568a4ef1aac93b52fd84020782195c32b231a184c97e56378c5e1d92b1ac87d0eaa58ce30184ecac6305340d6562f8d6e47d2b16d24905b158ae045949eac270ce4b0956298c9e57ac89a8414ac2f585cb13c63725f154f638487bb241a54f4ab8562585be1bcab11d4ff02c9272e35584530972218c4e553a387024e8c90656218c6e1c9ab0fd1571099586e13d82e705a9585e5a487432c36585ab0ec64907b221a2b0bc7432c2e2d2a43fc32110fe49cab0bc6d92c2d586e1a08b4aac33210ca13c3df284d56de28a84550e1656c433888412b6e0c12b0bc93b169558561358252a21714eca6a910aac270a0cb0783270d0a4f4c10283148b9f18fc2e756118aa22cb2b07c283064e0b9cb06d4dd05aa507cac9560b87264a0ab04c0e30185581e36c8341127557e630c95f8ac0b02bcaa1808f0a09580eaae8668ac0315949d255ff8dae1a8aafeca43070229fa43fd1ff10fd57ee14986a2abf3116c2b28506abef5344645852d150557d601f803d056157ce34082fea39316cc32181c9239109e62a8926c84ef09e413b874d0f4206faaf8c5db0cc557be0e485ceabdb154c92255bb8e2244f4add416b82ba145c0b555ebab9255daaf4c1fb03b9367e6cf8b2ca2ab455492154d5a992535452e55e7879e1382af2c68b096553cea79924ca3b31c5432d91d8abc71b5c2b2873cabc3159c8d4515182ba4542aefd4fb0ad957762b291d0ab7756ec43d55778c7255daaedc3e1083143362c890cca63703c4098931aabb3063c75855d38a16574aaebc6530ba957568c284d6aba7151c922523b88aa48eaacac3d92b2911ce2298472a7b305bc9ec448788a6121aae8c6392b9f14cc1f2841aab9b14ac2978a4ca5f716cc97d55cb8d321a74a7d523f8dbe48faae4d3730879571ea3380aeaaff223c41e912b08aa225441088970fce55faae2c0750be555feabf958eab87187435155a384ea1abcad155c1878e53128e1c27f238556fea7e86a2ab7b1abc38584532af956ee302867f05fd56e61f58502ab6f181443e55a388a6568aadac09d046156ce2a78e16ab63145497855af8a2a14bc53e55ad82ee3b4aad5c38129dd56a61e28448ab4f0efca6255a58d9e1752944c6310c924a22a13c64910e51e963d2876b284d568e3659130ab1b455c41e845502ba5632ad0c04f00a217623d9c1cb0f661e2a99ac6bf2669567e0d982d8ab3b06cc0ee49839306067a3b4c08501aa05c43b4531ba636046a9ecc0f302724f62abec5b32af9566e1f585590a054bce35a92f2ab3318bc2e0559788e2209434155958b6619044395593a4920aa2ac8c45b0d45563e289930eab1b13b43038302a5ab114c96a558b8716105aac4c1d905a9418e0ae912a9f3f418c0c18f9eab0f44941fd8f1ca417482c89555858fd2560e276860310f956060ae8b40aaff05dc23b557d8d8e21f28dcc23d23721732abdc6530daa175a239c4b908e555863888841108e21f49038605060d44ae28995608693196c1a4912aa78f156c9e35579804e00ac0b244878d7a121aabbc3e1083555d60e182aea2e718e48b955738db624aaab8c0a50c6a08c2ab7d409055155b67d18f01030641a2ab5c4b91a0155a631a8872aacf063c0c89068a78b053c9a444ef87be13ba145d3c505160c62ab2c6930a0d10467c9901902ee3baa205c40b0822189aab0c4552ac1558e810905f02e23bd2ab0c3dd09d9557ea3380acaabb03a4058555b8c16556630c841486e70dcc1c651bf804e46faaabd467249548ae02f881d089146c691591b1030e062c74c53f7878a4fdaaaacf99204205dc77a465d84aa094c32e926aa523186c30f86252521554e0a58126aaa301dc1d5554f8132022c20d554d8a5a145c644554ba30e469c2595549804e030aaa3c2892a5e0c6aaa2c4dd0296055c16954738e1e)) (q (ReplayFast.packedGroup 6 0x1afc13a8711063a4f1c289887115160c7cb178ba296f32de4508920b88aa1c440ae9063258a482a5bcc45508a21aac39286bf04ea1c445bc8a4d042655340ae9634a78f2de418f8a4ca6af2ae41989356a66b1aac35f82750e2217d4b379334a6af2bec595852b2b454cd635584550a2a4cd2972cb2b2b7a2cea929c34322ff09ac1b048718d5616c4ac283810c5a21c22fac4550a2a494c38f85f50bf221f4420913693631c945a045378836105c9ab83e328c2477a228c451034613043a4853725ca45fc31d93c7167e18ec35586bf04ea1c4459984532b6e21ec4149671065e48248ea8b570a86159c4d88484ace31c44b288875158556de2d88b50a78f580459f517f88a2068c3a4917ea5cb14dc22881a30e92130435f86e104ea0bec271850b02d245fc0ae9559065e18ec29d903729ea135a8bfc63b141d14de22881a30e921c9431d8b5e88a314dc8bf95b7278e14bc191965d2ce21aac2ad925108a21a4c9729334ace32cacad1965106622ae29e3d5b7140a0f949e385330c9a18e4aa7841b2cd7492c33455b78d561afc13a966b06460574aac95b72cdf0cbc2a191d4acd71aac22a85152ca227dc4fa833106424cd28bfc5370e4a59ac5a093a72cda14bc1918b3522fe568ab36c725142159ae39286bf04ea2844aac917faca20cc456245378a6e59ac8bf966d0ab62cfab36c5372cd645fc59f92510d26474a8bfc6ab0d7e09d438884552cba283c0ae85172ab20cbc1988b3324122b0c5ab92632afa150c8bf566b8a6e1c945af56698662568a302c841108e21f49038605060958d643687e92c6a1fb2b33c20306d159962ad9262abaf19348ef45378d6e14da950c6d5254a575c2a192a0acc71adc9c95661a41a176c33554ef870253bab2fc55707d64aa2393c32d0e4d53be22394eea30f1c5436b86a30966461c0a593750249269e13a89a6acbb157c9d2565b842a0bfa9eec6db27b959662a68b16acaf193c21e55698c8a55a2b24c56301852916318862b14894bb632792eca81b04dca0655618b6218b4ab0563387d6156428355618e22191c10a8872aab3057438886ab08aa5582961c63907a60f3caac91dea2ab55d42a99154a03716b41b48d870cd61844954935e8e4b406c392831f2c921d0c55447258e4a406eb248743141d1c963a196492cae4b0c3f687550fd21c94593851702ba596422a96328e4b59243a187470e4a0bec80d8cccacb359243a387250d7e09d438882fb0d56406c22a887cacaf1d0cb2487470e4a0bec271901b164d5926392962eac8f44fc8d552a38722172a392c7430e4a0cb4593487190e21bac95155838dda438a9eec3a709651c9639287470345287632791de8e4b0cb4392831d0d561d0c35f82750e224f7453d8a1d08aa548c3f4887d0b622a229eec32d0e4a0c7435f86ab0e864f74961c3332586548c0ae8b8ea7bb09d438887e90fda1d549ee8b3eaaeb19142a98730a7bb11540ae85172b052a860ae8aa08e4b1d0c1968724971319142aa87308e4b4f7435f831d0d561c945c483330e5209d438882fb056a591c1f585590c9e361c92695390cd610ec30984a12aea09541a885ab0b5a142425a8b3308a62c14ac28b50aaeb19ac1e6834b2aea06a40d580c1004e51ec2f683acaaeb595c1b353dd8d7e0c74355872517120ccc1ac835d04d609bc13886e12c8e0fac2ac864f2a7216b421d950901824f74283802502a21a2c3509574ac8f228435f92330e62191458b55bb8ab216aa5c4c33304ea44f4add952308a62e22392d3a7063a283c3558b050e4a2aa282ac6472c8d406e3a196489ddb3bb482a817120355956b2b8368ac9f184430c8664ac93593c55482b50e5259241a59654acaf19aca5085acacab0ccc3868b33141e2b0c43a831f1c4d5926b248aa8aca719aca5085aeac931aac50796492ca318e44ca564fac52532c55486ab274e283cb24c31f160a1c963928b50ac8f19145de563986960d82b14c743167d585e2d9935512f9582e2649214abf30da4acbc36304d60d2aac2c5b10702565a0a2c1450251532eb0b81a315a5453eafc95dc8e4b578c109953d0fd5068e0d1960b2c8e1c92683c3e12c511c96a658d07065a1adc97c914f0e49341ea6581a30d560cbc35f960b1a0e0d0c91a8a072c92532c59b86ab03460cbc35f94cb2c16341c50393a50a862ba413a92c11691341e62d8a851a0e1c4413a845502ba558628b95612b0a58e2b26c2152c85532ea6593bf140e5934b0b81a306961934aee964f0b622d0ab27c1a3065e2aec574871110ea2cb2b26d60b03460d0c5a5564b8c56590aa65d60b0346532cb23c33d1695532e0d194cb06861934aee8a072c8e1c2cb24c1a3065e2ba455d8b43165a16c443a564783460cbc6898c5917a233d42d8871110e9582eb0586372c8d4ba62dc92e8ac8f4be4b0549cb82ba2cda43ac21504ea1afc355845310fa1fa443a82ff030205e44e55439aa6650e493b56458c9e53ca9d1c6ab274555962b383eb2aca5782b21c2ff23ff47fc38f56418b624e82239c21516c10cae35584728347068c193832aa7a71a5449d432b83460cac95a831727a60812b1fc209230158f613e82b101f64e12195c1a30656532a60ec2f3183958ee0a981acac171d0c5a452e988b64ba2af1c31f2a45068eb1381a2ab1b1a1449d54d583921fa43e982c0a5cf) (q (ReplayFast.packedGroup 6 0x2cca9c8a78812b595435a8095022f29941928b80812b18e418e91c524061f0438494572caa1ad4352868d2ca2088c138821f14360c8c5b880950c36193c18c83a7248e573a04ac6b528ae5954b098b6b2ca22d8c492892704e218e434586890d0e198c2ed953b12fa06ec5cc85eb242a30740d48363055247f408b83a72a6e02541f492ed087a0e949d8421f84be18e4a2b96550c561c2c2d886b50d121a1c3428321064a28e44fb96130c8e0844516913b066e0f5c11e81c503922a3432585d90c4e44d410f924b0831088e31587092ca218e438585b11b0e33b433586190bb654ec2e0837d082a14cc1d38325044627dc53c942714ad0e9e5bd8b8d0aa6385a1bfc6b5168d09de9ee83a725524c7409183e882b71c242e287e72a7a056c0bb837f04ed143eb3086b5168e1ad4592868512760cbc287864d2bba581c89b96550d6a14845988cd515b1143e28786b5167944de34293c10d6a2bba287c6b5164a143c1ef86b52caa515c315870b0b621a149e091d322c2150c89b884315de2b0410a94268a1f1ad459296350d6a5954b30850f0d0a24ec2b4832f1662581c9e08ad915de3356b3295a28a1f143c28a8cd4acc31934b2a94570d6a1a94342939723a6493c2a19660acf3145428e8a64acef385c28a9274acc318ac2d88b25162a2cf470b851507be210c3aa88990e3e2a9c3858321233a59828b1c51d0646458a79ac4291e6959d63628730ace7542433556718be619aab37c4550702144c23b528fa51e2e22980c70d0c8a0f6443987eb114a4c0417f5139838a44e2b06c68d0d0a0b9c19f960cacdb2cc49d38b02accb0c84553566195de4b2c560495b87be19244ad56558d6a1adc5ad52898a624a22b26c52b0a5e2922b1ac6b5162926662958a2113321c7aa2bc6b528ae2d3a80dd01b03564a2ab07d12d0a7d515ea2b8b20abf3194463d55db87d6141aac4c2e7067e5622ae6c3e50a0d562634686852b1156f63308626a3fb14cc8fe9148ab0f0ce4b0755678e92532aa8ed4610cd5515ea8e94570e862d4aa8ec6850c9a1cec19e83412a3955661938314aa9b19349cb52b5867a0c9c95a55478a664522a8ecaeb03462b52a87c7472995515e35b8b50a03754e4a84901b2ca9220e2a8951d11054f8e62e923b18654da617a95f8844b089420353098f8a210c3f383dd070218b4984923aa6b3196421d526d887646a61e583ac97d71574a424be58a3a4b125f1c1fd036e090c0ed49c18e862fc438a864d13822f942b091a90d222fa493694f317c5270622985150e862fc425c86a70d7a385c1ef884125062084415885107260cac5f5810d2542176c3798be905be4a6a3d8c1e713811e263c487b126b14d8e04180b4a6af04ac09286d126e94cd631b930f8d661c82974cec703223dda8afd15f12f93b962ee81c91dc94b1622c854f248513aea85866a880b149c0ae83dd080a13ac2c28196a41b0574288854727c545ce28d930e9ceb153c9694ced8c7219a2647c1832acd320610e954698f71c5c8b94bb581a6543a5c4c6c3171129c638b92e88b8b1ac42e245cf8d82173a537c6392bb52886358920c9363012c9b14875a2e201fc02584408fa307b49b445fb806e515a202c3dd0a1a1012228c6390cc9068e35589b103461d24a6588750ab63204510852f0646599422886310e3e223c8ab89a723aa0cbcad18ab688a31aac22889b103461d24a6588751902288429783232cca156c952827523aa0cbc2fd95a30fa2216463d9401176928860d192c50a56323c43a89b10e92532c2ad8c81254a1afc13a871126ae29c4510943914dd323e43a89b103461d24b3294ca990321d40d18b678e925974a65487590ea068c39284512b9a1aac35f82750e222d9c5a99335166931fe53a933515152d9eae68711149a323c64083230b6218ac2298cec90eb068cb3683230e4a1144ae68749299626c4355887518fe18c438f8897111e1c243f39157134e2f5c1c0927717b6597c5df83d9080e02945b34c7f84ea323c5dc862b0662593243ac1a32cda0c8c39284512b9a1aac1358b070c621c7c44b87092cc22d4a0d1d2e513621934aee962708a21b8417d8c7f2a9a156c0d1854109ae130429194db1cea0e3488b95592b0e4824197887507022d42ac3c45113624b94b13954d0ab61504370864d2bba135c0d184c118fe148c17d94db071a445ca6a9559868609ac4ca82592912561c5824c7fac4e283a43ad62708a21c445db887518fd5536228962725ca4a9493194d5960a4f1e5a88b5728722b0a9abc4532a994cd62298870a5e318b4a7752e58e4a486eb138b5ea417486c8458f8503223b525bcc27529aa269a4d8c4510d5609d45bc871b0e920934a65920b13625974978832315f618c438f889526ae4b9436a9160a5e3482c50249b19362482e5bc84510e36093435f82750e2211549059335064655344fe520b8d7e1aac5bc84510e4a09d4b36832324162c1a5bcd627167e09d435f95bd0d564f1c9058b7908a22c1422886bf0d56115428b82752ab20cbc904815d0e2258d439f854325e2210497d8b00ac6b182c97c55bd8d7e115496285130e2209d4aa6c87114114f1e22a8b790d561afc13a8711278e144c4388a092ab2418c197884125f648245a653c788a24b1418f8a9ca58b11444fe4b7993621aac39286bf04ea2de422a84510e4a) (ReplayFast.packedGroup 6 0x184430c866290af16ac2ab8c7e86f7063c1178a1e86e7056c345913506e60e341c7837b0d0a08a4a668cfc8ec71f5457b884f0ec6025456f81a31591213e1a092088fab056c583476382b64ef4583410f8986043c23c4655971a2bb2243c5dd0b9509de2a58c4882b7056c397827687430cd45614277890e09dc546815b0a860254a2b86b70d1619543a1874729964944b2f8b05162e0f641d08a2110aa204c3168a0f23e62aa2396c4cd035216b21d0c6a50d6e515c3868a8d012a1d0c0ad872d0a8609dc345874729964944582965f162e1d8c41187d50702192c48589070d721a142ed86ed0dd655cc2ea81c5226a0e844278adb05821a04238852d141d213e17390e1099a19b23b1c3d90c5a16c44278873179a088a32ac48704ee2a340ad8543012a515c35b86a50d161a143a18747166648cca6584b908a60fac32a912d2a72450cb198a0f160a4dcc21d850907022aa489a925f014a176c78385d70cd60944a84448784ee2a340ad8543012a515c35b86a50d16121c3a1874716662d5c91994cb0972114c2ee912d22862c14284925e890f121c13b8a8d02b6150c04a86b70d16295c56d872504461d1c11994cb24a25352243c0950e86215c13b8a8d02b6150c386809528ae16c435b868b162e5964322961329962bc49288b05090e18b41ec87ff0ec62f361098aa890af2a3404a950f012a1d0c5e6815b0a8609dc3459251228a14248a08159151a0254a2b86b716ae2c14243961310ae2134578868122ae0c048ed831d2c1a2b0a5e6c72f02b509de60d8277012a2a340ad85510aa611542a194570d6e1d0c58b8adb16661c943038223160a08cc2898bcd29a909de04a8a8d02b6306c2a8855308aa150c35b8743162e241c4858b3304ee44b45ab8c07160909de34582769837025435b962898130a7482c4c078a26215ea2b80950bba2a340ad85430d4a1a2c342927724be213425a8857254612a25e6c6a50d164c0c9d785db096a497a5e0cc3f0e4a301a5d8cb1d0aa22c6a5d4c64f08752e6661d872518052e363928c269703147c2918a4a96f71304a6544ef828203746aa415b94ae056c35b84ef15e128e6b19855907d6406ca9c49098f8a48ec42186eb0e122882482c62f233913be04a8a5702b628e454694cb0d721c34a2b85b10d6e1a9496582232c26191c56d83370e622294450870924064714a998b570c9613bc58b884f160a18e48ef85db155256643178211233a0df4a1383d7082a14cc59f484f8b6218b41ec919d155113bea2b86b70d16181c58287c514422cfc2ed963307d659cca9c4487960a49dc5ab44758c96477a114c68b0d0a4e1a0adc0950e4a2a3435c94570d6e1a140ad8a5715b62b0c19f95892c362d5c0e285dd0c7e173442c884f24ee5944582415ba8ae025411486b9066a191c39888a10e86085489e82ff0d020c0c0ac88a3104222943848a39151a532c35b86a50d1624144848a0f0fe62cfcaa38b05070214b451084770bc2056a17ec3eb2a7108a652b86b7012a1c9456d8a8d1472532c5bd831d0d721a94b068ac30c8e085439888a511462284410882b238a2e0434082fd04522c1431c8607162e11d42778b3e88eb14cc1f293a7082a2ccc1be84b9090e11c423a8193263508a604a86b90c8e1cc44528709151a515c35b868524ee17145108aa916ae08a42ed864b2272175a5c0d13d042a025435c870d28ae16c435b86a50d1621f4a398453060e2cfc5998159274e155c2838b0507ae55825bdc31d0e4a0cbc19a8ac315b60b9c8bf4b6baa1654725b1c6b7164d2a3635b8b2714af1d0c04a4a398e8e0252287c5712219088e57892cb15850256b2a80950e8a088a275d39929dd088e35a8222874f4c4c1d38896812b1ad404a82238a1e2d7204ac6b5012a088c5a384eb2c6a181eb2886390d121a1c32794fb249a09c494891352aae29ba275c4eb17120fcc35a966d2ca21ad430395751679181e32294572caa18ac2d886b50d4a181cb098b3d07be2c945778ac1141a14548e346078d8a306c3628553181228b45b583252ced13aeb2a86b509d628e4b3c860689d70cbc31c85330d16551c1f2841b082a295c275957928c1295e31c85332a8e553c1f2841b254e492c30d8cec94731ad4b288bcd066a0cdc62796131835181e197864528ae5954315870b0b621ad4352868d07be154cb28860714720cd45e08b63064259da51ccc4116e22ec4af682112c31181e9539559041e05648d7437fa18a3d0c11b90ae8447088c35a8b248447088c44b837f0c0d249e283859f0a090dfeb2a9313124d08965d483331761088e3f3870928ae595431586a504460dfc1c085c50c0e08941d389278d6a2832303c6b5154d0896303822487d303a49a243a7864a54f21d2c3810c5645ccabf871f02fa063c89592272cdd0dfe35a8b028447595435a8116812b2294450809506fd087e33584cd2c1502563a894572caa18ac38586b50d4a1a2c04a871f0a12045c31c85371a0e594404e821f0a2a14bc53c93a72a8e491c03b8073035613742d7421f8c721eec38485b1170232645e0919d04220f5c118841504be0df4909866a822f5934532853118e9025604a96550d6a045c55387c10fce1c24a2b96550c561c2c2d886b506420c9451c8a492596584c4fb83810b8a28b43238211045e08a419b9569227608fcac78a5707ae))))) (q (q (q (ReplayFast.packedGroup 6 0xc9c602953708f232e4a9988590ea24c4c5bf44798c964f420d8d6510c5616c40d844758546515c315815b0b621a94b28845703632d0458c8ac5142206c45794457a26a18e434683272a6e11d467684570c4a0f9c953831902ce0d4c07d956e88eb186c325841f063246fcaa89246884f0f341d544018b6224121bdc3e50c7219a467b8418854f18b4510851f09d508a689a952d045106d60da8220844f18e410fc3e50a6610520dfc61b0c720234b3541b187be19248e3410f884e0a8c0ad809528ae1a94087821f0ec62ca41c084550a3218ac38585e10dc61bac43884711046207c41087090fce20f444a85c5074a1004ac7912b0e3e06c406c822f0f4a06fa10fc62b0bba324c672851308aa0e0437584711046208438487e7112a171410f958e821f0a8ca2b80950bba056c213810f192633942ed86a5152219ac5ce826b074e08445ed421f8e3e08bc5ce410f86f611e4087815b1681043e325821f021e1564113410f884e1d8c32585db0d160a9c08784ff061b184433142a7854e056c58c42a78d0a176c49582a707d654e433582492a110a9e10f864b0d1658cc11385070c2257c2113c2a3084e1d8c295945707021a142ed85d5226a056c04a85430aae0a9c6258ca50346043c60a86ed05ce438a10fc2a3084e1d8c295864b02b60254a2b868b0d0a089cb1986e30dd60c3410f85050a0e043c2a188271949087e34285db0baa44d4213868d0c22189423a821f06310c36345868d0aae141c31283270631089e21387630d0a192c2ed85d5226a1a34aa1830d0c22184c10f83130d160a8c29594570702056c04a86a50dda4b2c51c8227021e2efc5bf8a5b053b08441d34227a41e438c1aa83532ca5043e04a86eb0dda0a8c113810e843f0a8c21387630a56515c1c0862b0e160254352831d053a1c7c44b88950e122084376821f1de1129e5bf80a514b50c3621386850bb60a8c3b1852b28ae0e0432585d5226a02543448687094e0a74186862709ee560a253c4270d0a176c495924905461d8c29594570702192c2ea913502b61a1c25385d32b0e2f8c33244a7aa8613dc78a909921ea08bc555447982b62ca223ac6890d0e571a22bd3cd08ad119e3128414884f176c23a842688af1a243438419088b519c8b64427a8ae02542ee815b16b10e3e79c85a11e9d0e3635e929286f70a8c0ad80952ace1d2466c437398ca4b9461642a789721af441342a38d6e056c5af42278a120fcc04a84b52a5a0a8c37682268547515c04a85db07020fcc0ad86b705462a543358ba32aba029477d829d0dda3bc2151c3d928ae0e0431686a50e3e225c44a87e710420dec20342278b461674a2b80950bba176c1c083f302b61adc3458227152a3494335864b0cc618442838ba32aba51fc0528ecd030a3a6a113c5a30b3a515c28483d9070218b40ad8227101e101cad5837b10461c242e2822f143e063c0be81890545089e18e94570bb60e041f9815b0d4a1ffc41085c508f24ab41bd81bb021a0aa40ab8227030a3b3483b907d29123cd2113c8d711b229d4264866c821f515c04a85dd0bb614241ec83810c5a0fcc352810f0e3e225c44a87e71042101c1bd92ad06e5043e28483d928ae0e0431683f302b61a940878407101e208423c92ad06e6444c78994891e8e10a488c859f0aae41e40c28a74821f515c1c0815b0d0a043c5488a1f0c9624ac11785d5249244d484b410f8a12515c1c0862d07e61a940c7817d031211e441187e72b560a8c89a838d071e00ac03d81191f023ecc2cf84231f7903d604a870b0a120f64a2b83810c5a056c2d886a51442266442688551026209420395ab084e21a41138a1f021e063c19584790dde12d4a2b862d1442215440995ab088a0f641c0840701b200cc1f986b723e214fc07a818f02fa0624151838d272a0e3c015807b023219ac7c3835f1f390a8e34486870d0a0a8ca8a90592a4e407a151c4211efa3da42cf8fb10852539479240f5a8ae0e04316815b0d6a1adc352899913e23404114913501ea1ee4872829d21ed03d607a829d054e428c3d8909081eb1a2c34486870d0a4354856828f0f62424a053c6a528ae025407a83810c5a288442a88132b560f64203882507e6129c9ca80a723e2115c37782a321c611dc14e818f21e9115e35294571442215441283810c5a056c35b8479031e26645d140f58cee1b9492f40a7a8ae0e041f9868b0c5a288442a88132b56129c9ca8e5b07b2101c06c8709111220944268421012a16c435286890d0e1a1422b925f08ee130c37790e3053a0a3c87a9099045e218c07a81110efe1db43d381b1014e21e40408083219647ec7a444578aee025435a86a508a6115c15184790de6445c09d81110ef61df43c28799034e41ec2d0911b084644449ef87b91fea42ec15e811e85470254377846721c60a8c7d744a78842447489a838d071e448c0138077084a030c7a8437b8a56515c31586a50e16025410f87ff112a1c7c1c0815b0d0a176c2ee86e30dd611c423c8681031e235c46c8a9118fe19ac325855704de09c42ea872d094d087ea2b838102b602543528a210b8a4e8c2ed86e30dda1bac3408479043e438414e837b21e5087ea2b838102b6025442b85a3151a235c46c821f18fd2a36086818f030630247cf4857a8ae0e040ad80950d16438c14e90f5031e215c2d084ff14af) (ReplayFast.packedGroup 6 0x27a64b589e90392251a4ccc6b11331379e67281c91819325e17a8c9699ab08343488689129a312a64bc5b9041a0b542f98cfd2c4e0f4c1e683b319aa16f40ef86150c3e1a7c30686690bc20d7c1a993f30626379a5fecbfd18f2325c0d18c349bcf379c6328ba3143e38be1918b7498cb396c63283251479379ea0e8dc91c6e38cc6f38df51c5e050406e804703ce017c41f881d084a113c6ae93731989396e190831f152938060748de1a8f645b26b3c3d3182931fe63f8d55830605c46b34c1584161cb25cbc5b9182a2e5a69acdeb1a6a0fec6f44d019a820ff472a4cfd8c2a18349144cf78c2a183491042d585ce0b5266ac5b9041a545a662cd3f1c560fec71949998c56266265ccd331b8608ac6df4ca58402077263fce011ad1306e1e9872c977f01dc03a872c85ab2efc62586910d3e32641ab82d4977f31fc627869f0d120abc652834f1836507c5df4cad83e207d46f04c998b7216f464c4ca58b721a4434f85bd05aa0d9c64cc26f04d60772649c33f242d31fe34f86890556313e2de940918971854306866898831a443448702987f16e42dd84970759306e30a860d0cc930565d085dd1739302667285dd19d1301e30a860d0cc52f6e348869f0b7216f416b824726792f36a018dbe979701148ae4bbf8d221a7c16b933d067e2e4610091ca884f16e42dd8426971b1a4434f824b04920b525bfc5bd28112de66f685bf1cb1297652e8b4696d72dac2cd859922492dae843859521052d9e309861b0cc92976a658cd882b7056ca648a5d0a4633325b1d04120a608ac7694ae7a9962d1a572c60b2a212b3ea65899e951b10044214a398bde17c403f49f18c9e0144025881e9383194c36a95a0861b193c18649bd879610ea374c3430ac24982373c5e92b49122637386e909111b9e320839314321b9c244498d809a0144259495b8d2a552a4a9d26f016d24ae4be8aec92130af40e7490581f24b3a46bc051297521e656c8337158121c613e955890c707d466248578a3e4bc2413c1f51379208e4a984a6903f0f8421e46078c86181a407c633064a1c7a3ffc3332b451cf62af873c8fab1d145a347b18c021cc23d3cf0d0afe3c423d2c8130dc51dfe1a19216894f1b1c25343f1812a1c5c30e83f12b7d1dee38b95c30a0d1db636087308ec71b245bc45f9a27e2e22204c67d0cde19d433f9130880710242fc84028e5b16e42f946e58642548a339c3210c66084c3f688990a3a057438f867306091b8e2d88711042658da35bc5b10c5a0f643b246b587be1d921bbc5d90bae0ddca9846078662269c0e4898d0479178610381c28bab0a2410e831a8ba73bbc0b8905689d702549c244c38506025417383270555129e32091b285b7022c01742b78e2e5642151c6810cee0cd43f791da821f025401f803d055d03d61a082da814f0d04a6e4095812a043c253874929960a8c15b810f014e025434280f52a9a115a15bc10f012a174c0d184c30e16029c342924f09d6114c35e84b928ae16c435285d52b660f7c2a78841250620ac428887d0726478c15b86f30bb64a849e08aec8bab03d457045d3814e1a149e080a70d0a553456880a70d0a458404a84c323a6150ca2b862b0e16493c275810f0b6227045568acb12b6385a261c6b715b603d408780950d6e130a275c4eb0546043c0538095256a144e57281a3159d13ae08780a7012a2d9c253c0a70546043c04a86b70d0a129a261c1a315e1129e9e08af108eb068c56d445795ce068c56843a59826068c62442a3ac0e029a087c09516c61d240874229864614a4b21410f821e2c7a0d8c68109d1056e2948a5c821f029c342924f1612029c342954d163a029cb03965d0d0a4584a2b8b630c561c2c07a80950b621a941ef8ae3156a2c6c56682150c921af422c8275274103d695a80a782b62ca4352809528ae06c41c082a30a56043c5108855104a4b544098749299603d4053862b02b608a46528457195a0e9452d4457a41e0f5c253840684531a9404a945703620a8c295810f0c56266407a87492996056c345914304522e441928a7c84531154484925f0a8612d42d241b184520c7407a86b50d1a1f5431c81b10a6e115ca85924b011a0c6222bc63919da19ac30d86190c960c6420a924707a25712114c15b160e03d4151815b0c0e18e429b933f045206c423a95af08ae43f47a190f9084a130a23ac09505461d24a6594570c56043c0ad86a5044e0df42e087ff112a1c7c2978a108363025415187492996181c07a815b28ae1a9434581b08453025415187492996181c07a815b28ae1a943458327036308a4ad781b0845318e429b94db2a8e2dac11340f588ea056c58386a528ae043c15180f502b618ac4cc8229064611e61908a1e845328843ff889516ea4c4c51e40f5a59611d40ad8b070d4a0254a2b83810a12043c5108855104a4b54409884d054618ac4cc83270e92532c23c84750e16056c2d8868d0d1628e42e9851301ea0f64488890d14222cd4203828b04521cb40c784ea8ba7155c27a8ca517960c64107961c8a27296c1928b7e89d74d247d8447988ea1adc29f44758c0e02541518749299614cc28494570c561c2c087815b0d4a1a1423a81b12596130c5a08ac508aa0f7c3249613064e2b74a9b86bf08f22d640e496170cf6084455544c3812a056c151945725961a1452d8bbf2c26)) (q (ReplayFast.packedGroup 6 0x7cc72f485b83fe16f40f781c31bd107463c381d10f9336cc74d41d1806a37ec02381d11b2a04c46f883130eb6395406f80dd1b023832189c3b30b72357472a41d1862639140e883531c1907461898e4503a2036c42d41d19bf607a40e887c904c5216e1aa8dce83a305240e88dfb008e00d42dc823310b638340f482371abe049401180c100ee032c0718dcf1caa04e43ad8d5d8786506c72b86fd28d9216e18983531c890c4e0e88dfb0c3e1a7c197885b046a38346ae8205066e0cd41ac8313158d357634886150e75216e6fd87c910b638340f48e55192f037c131485b8f320d7c1ac8dcf1c5604e40c28e5501ba35720e8cdfb0d2218546d582c51c8a074442d4b9181ba067a3a0ce5d1c8a1a4430a874083a30b1472282b50f5e16e45c8805b027204f46e78e57295e5164729802303a24d7c72f41d1a96617246af81d101c64d9a5c8c2c51c8a0ad43d780350b7a2e446f88c971cbe37d40d7933b1bd137d69bb81cf0396357c2e48233018e10dc7294c9797220b147228149009a0ad402387af041a37d46f481af26ee072c6af823301820224a3d8d410766325c3ad4df5841a16f401f807f076639543ad80df281238325c8cb911be3079c0f48de916fe38325c8c0cb00ee011c2dc875b1722397ca3686fd1cae37be1e18e549b570ad43c38daa9bcf11ec2dc85bb08fe120c72b91a91ca5373610485b90b7a077c6d9c2c7056a36aea198d949b43011c0f6875a9b23011c0228dfb058e36526c0c35f1b9d35760cd93ff034d326610580eb0c1a1a24396937f06ba1c8a64bc0d91ca92e7607c936a972f35044b58d5e97230ecc77783bb187e394a4f4c7d905c125ae044924a90b739743a0c7410e5e081217dc6150c1a32644f48b910cc90b56025804f04b908161028b7f0c2a183433285bd0bc2081610285b90b7a0b5442d81e3192e1a7c17d8689055e25ac6f882bf283e36224b5c689192e1a7c15785b90b7a0b5442d81e305f6081415d82b9283e361242dc205065e325c16a86150c3e1a7c2dc868904d609548b582af05aa1854102832f0c3e09545ce82fb192e216c71282bb1ab9251e34886890e021c0c0a88a3885f70b5456e42059896081464b82d51e4a0d3c17d8d8118550bee1028f2506ba0d3c6e682d512d225ac64b86910d121c04381820b04e2391c4ab859b1845081664b82fb040a2e5c4a3834f1b0209ac5ef4d819c2a1bb4724494785aa2e5c65c820505f6325c34886891b02251c4a2834f1c2a37dc38082bd0bde48549118d909b0309ac5cb4d5d920a3682691c61d0c1a4f3420c947b249532e62dc85bd03fa077a5cbc61f0c2a357416a860d172e095c5ce8664972f357416a8d81040a35746d5833b06a2187c30a8d5d246e325c16a869f0d124dcc1578905172e28446918205063a2bcc5a98aab04ea18ac3568213197205d4b214dab8c2a18342de85e10cc9348e6918b5e9b03216c6c04b979b4e36cc1288b969b4f00f42de85bb012203ec0174d8fab0228426c0c6150c3e09545ce8e5090b7183442d4d6f84ea35ae10996429abb0bec5624d23865a0812632c15128fa51325cec5b90b7a11e610081de840b081464b82d50d3e1a2423c8d8f120a0ab251ec797033911e664b8e1305aa1a7c2dc8689057a37d48b582aa840b0bec344860d08f20814191831f0e462e8a102ca3d040a2eca51ec6890d3e183493f8b750e46319223cc69f08f228f493f8a2488f311e4344860d0e462a525cbcda71b020af46d549e98c1a265217dc5b90b7a0b5411981e3192e187c34f82fb13d22e5c6f783271bea0da418c8b9d192e37c4348868929ae34dc116818f1ad651fc3818e030dde2e825cec69f0c3e0c646fa8def29ae287c1168d36972f27a417d81c9064e16e41198c970c3e1a7c30686890e460da418c8d2527922a445cb8e0b046e35725cbc5b9173927a617d8233192e0b5430f869f0b72348c4f481c9172e0d3c1ab83191522379c6b74b9d864a2e726b7ce131b8a0614a1593eb1add379e2dc8a910d3e187c18c8c9705aa1a2415e92b3120a4fac6c78d83031234ba691c5b90b7a0b540f18df7069e3c92686c69f0d123c4a17dc2fb0b7216f416a823303c63c1c6fb823305aa0d2a5cbc61f254d0bee5cb827505f616e42de82d50466078c6918f35063a596c3f5920312fa347c6928d0d1e19347e30692f89a1b16e468f8c970d221a24381821504ea0bec11982d50c3a1a74356862b2c86142468684ff23f251941a58d91057a3852686c2d50b72343428a8de69e6b325c17d82d504663c94b1c4c098d5a3022792c689192e1a7c789cb7f0555392670a8e510dde30541e98e489a4716e416a8f130466348c0d18de69e2716e42de82d50466078c17d8f0d869637da604c62b04512e5e2dc85bd05aa08cc0f18c970d22185430686890bb61c043328b97181237c46fb86ed069e1c8c6fa83211a4d30263488689192e176c380823305aa16e469181a318113c1e57681c917653bee364864306625502691cd23185607245ef4c97992e301a778cefb1cc137467788dd09df739cc2e48dfe9de337042e48dde9ddf0f041e38e569d3716e42de93d49cb716e42dd83ad0ac60eaa71bce3714d22a542908a849c6f38dc66c852f1a3538de294852319d538ce6a08d4908da34b2604c5b91812337a102c61f0d3e16f434482050631) (ReplayFast.packedGroup 6 0x2e46ba8df51abe1d2c41881c70f0a000c08e474b817235d43c987c8838f010c2dc85bd106220dc3b8878523ce048408e81e5056a001c0ef80b5038e37ea31dc66702be02e46ba874b0b3a395472b83c301ba1d7c3c98e191b5602e46ba829f283a37a431d829b1c5518ee0af857702e61f84a3a863b1ab91e4e72b8e550786057c2bb80b91aea185430686ef098e507c6ca87918c76198a3afc15f0aee20d49eb474b9cba1d2c0cd85ad02bd1d2e333815f0aee02e46ba944d1caa364406e89428ccf02e46d98d748af31a4434e804d00a212ba2b5c0f702390f5602592e082bf02e46ba815f1b9e05342bc856b0cce185430e81ad23ae038c72d8e55087a357c729842513fd057e0af8e570cce39542cb8a0682bf15e42b5874b09ea36d433380b91aea0544a0f8d950266057c6af875f07aa13623afc4e308f6158c3c8933f010a35021eac3d50c2a18344bd415f817235d43a5944d01de15e49fa8e530ad613d46da866709c6021c0af87930eee495c72a474b9cb21d2c6e785930cce281a3a5c0b90e9635d2333c0b91aea199c6e7814d0ebe219607381ac8ebf15e42b5875f09ea36d405c8d750cce373c72a83d50dc235046f8803301b205f46ca8e2b008a0d7443293f51ca60a6c15283b71c3232b409a919890cb0d6c620475f817235d43338dcf0e9715ac30e80fe8ccf15ac05c8d750c3a1a7430686671cb2141420a818b01f64fa46a046679caa15ac2bc80b91aea13d46da817302e238ac6a093fd0cce395c9fa941f289a394c5318d950536008c15283b702663864925941d1c1a32b48ae466787aa02e46ba86910d1212d414d87028c7716e42dd847b0902529c72943d58e96373c1ea93fd168d0f564328e530ad615e405c8d750ebe0f54a12944d00ee135c011964887ab395c4328e530ebe012c05c8d750c2a183431d8e5f07aa199c37880e52c7e386231dc74b1b9e39542cb86150c1a19a43778e1910ca394c3af874b1b9e18ec102868906b232848fa8a469943395402580b91aea369c6da817302e238ac6a08cfd03fe4cfc70c8de90842456a432c56b0af218543068e5b079a198a3afcd5f0c2a18741c8843d1caa18ec2bc857308f61d2c6e7856b084a2c3c05c8d750b223964a0f84f51b2a4cdc6da474b817235d430a860d0b7205340d691d7256e03ac2f986668c771a4430a860d0e7618ec6e783570cd118ee2bc856b0aca159c3a5863b27fa2cb23a5c5b927fa2d1231dc5b90b760ec4729863b017235d4a428d9509020e4c72b8b1102a2137c2ee83d31cbd18ee5aa8b3107262c522b5c0b91aea185430686890ad6395c0a88e452726198c33483d30416348c29c456b9caa0f0c25a8e250ad61ca431d80b91aea1a4430a860d0b7216f4344873b0cd216543af8247168e37ec381829f06aa37a4a0e8dcf03ce050406e805f103a2194227874b07e61c6c650853d1cb1391631d861d0c1a14ec72c8415138d38962b586150c1a198c34886150e761b843068e251cae1bbc70c83530cd1389605c8d7507a650922b5c56b040a1d1c6e6d4cb163d319607c91ba948f1d1c3a18a82938f32844e349478b72291a2b5ce250a7215ac05c8d750d22185430e869d0c1a1a244a38c07084e37345a385f10bde19a49e68c65095e1c0c02691809b9b389405c8d751b9a4ffa4a3c0b91aea1874306924d143a27c410593cd128e2d1c39691d727fd251e01e860d1d8646044a3456b9c4a15e430a861d0b7216ec2b58539143a29bca5395c89c4b18ec30686891cb21c84a644e158172507c6ba4df781f2516231dcdf70c763962705c02326d537de6fb8e0b1995384e2938529190d382e6fb815a9c0718349f34df78c1a14249f34b97882a52222bccdf71b6a39745cb8e5909ca187434e84ff166e15e472a4df78c3a1a745cb84ff017235d46fb8d4123424faa6fbc0b91aea37d404e861d0c1a2e5c20e8d5f1cb2397430a8e55087e34042bc842918cd37d60258da68c7714ec31d8538972f2e5c72a8e5d017235d4348869d0d3e1a242c2857d1b9e395ca3f8df4972f02e46ba8b971b9e37dca938db49bef02e46ba86910d3a1a7c34481591beb1dec6e64de781ee379c08e4df1829a00f402680f9247a038c0d64dcd8c3a18349b585390046106495e916c972f02e46ba8b971b6704cc6d5d41f1b292e5e72e8e5501ba02e46ba81a50f2e1e6c3c28835172e395ca268d91817235d407780f91b2a379c9fc4b979caa0f0c5cb8d81898a2dec2634b979cba02e46ba847b1bce52146ca47c9a78a38623afc04700861d7a05cc0b9021a1a7c3448c4f055d0b6e2de85bb00760b6a3afcd5f1bf61d060fe824923950c4ea448d4083ff16f42f041d184964a2a05ccc4b01723602088c59f0e8102e63e48d5f0222350404181d1017237ec0ff8047062639545e7803502722dfc0c18de92986079c3af879b0eea216e05b8447033d04461ac81d10efa38ac925808b1b6a03cc0bc8111027236023e4c96b017237ec0e887a310b637a46a087c906b238aa42dc2090b7a070a3e4c22f265507fe72a80df01a603645cb8e0c81730c4c72a81ff239602e406f80d31c1a09246af40b981723a6c1638d95026207fc8e582331b2200d43af91e70f961e2c6e68c971c1902e60ff91cb046616f43e4878b0eee216c70682491abe02e421084252812394c6f484271abb))) (q (q (ReplayFast.packedGroup 6 0x974650896b136533f674b8f7902e23d92665c13f1f2d328612e88ef1202239c44981a311c524364ae81a312f1097648691cf121a32841a382190cb601b4035806f00e2482439f916919960972668c62b0c662482665c06b002a004c98b85670185328632d930a936725a44d989ed0346261264cc6331ad5319612c899497ef1ac492f4bb18dbe025413d82b6965b0bbc1b34ae78e8626b21a4c34900fe25ae13d82e7021d0d262a1834912d6520a515c04f0096189430c825c92d725ac5158a4191e215544764a2b80a201342a186df0966116c476855311e525ae028804b0a8611021cfc07d073e07723fdc0330086502a3eac3c524f11d0604a82a08e4301e403e8667a69a0462213cae714bd0de6364961682b71504ae6853a81471834344872129c101660ad94c91995015e051805701960de4a56869f0b7a1a2402c83d528120d7415543798146015c1bc805906be0f56a118d5701a6383a1bcc057019652b2051c7c900ae374c06993731aa5016601d85bd0b760f5202bc0a300b2015c06b80cd01b21f246e98d991ac2383c3a08dff06be38745ed82bd1c3a39ac348860d0d120d7433387030e46081437787d51851028e05183cb00ae036406b8e0f019a358402587c91ba6055430a860d1932198a051c057019a03646b0804b0f92374c0aa80d71c1e0d7c05183d31931028e02b80d701b2383c0668d610e823bc402b80d901ae383c0668d610e8237fc6cc800306fa187430684190b7238745ed82bd17ee028c515405980ae016406b80d90f921a4430a8dd31c1e16847378739040a1cbc1ab8e4680b31a4430a869d0c1a016425784ad0aba109c331405986f215dc02b80cd01b21f24001837d0c2a187430684191ba636647308d611cd612043fd859f1cde10ec02c47fb9cd6000c73683ff08d231aa02cc059019625ac9358db686f315dc02b80cd01b20164001837d0c3a18342dc85bb294e0ec420c8d991ac239ac73984371cde11fc4b58db71bea35dc2368a4080af351c0698d2b00ae35141bc87fb0aee016430a860d0b7216ec6a380df1a722cb41e583ad099630543314b2d80060df430e860d0832353c69786910d3a16e42dd8d49095a11fca538d5112d634c46fa8e33148125ae23f800301ee5034597838115f11fee3e48d3300060df430e860d27ea167c6a4841d1a96351c1fc846915ed0de602b8d4506f2353c3e48d330b7216ec8eb83ab086e31921bcc0571a8a1f2469980cb0d221a742a183792a0e12b21bcc6910d3e1a5c2dc868923ae0de202bcd2f00061a4434e839106d61fec69680f100ae150c24184b312d62cb45d88d2b086232825d8c48300060dac065926b08423282596c4830a86000c1b586910d3a1a7c344877b19422cb42a38b2a92d7150c69687c91a66000c34886150c3a1a744b585a30e7213fc6a5820508de2ec24b5c48300060df47198b1a80af1fec001836b1a5e1f24699805706fa353c6a380df1a7233444b585770b3e16846a58e331a920fe4240838299a31a7c344815316fe0aba4b5c7c91a66032c0d647fb9a5e1f2469987fb090612046a78d490b4225ac632cd2b01a6351a4b5c47b0f9234cc065861d0d3a37d46a3896b01be141469c86670add1fee001836b1a5e0df430e860d0832351c0698d2b1bea34c407b87fb1a9e108c65047fb81a634ac06f8d390e8234dc3e48d331a5e015c065800312d6352c3fd83f91a9216841af8d3b17b6163c15e8bf492d70534a2d47c98f9250623e7c7cf110d1f26632896b0f91331e3d494449943015c02c8ca10239330e1b583948f671ecc08d4ca18f16201c1ca4c6581b603747074c41876e479a0e8c0e503a130fe0b8949497df08348f54b979b7205bc6bd4a479cee061c6bc4a418d221a2466186ff198d279e4f3817502e638ea4f9c04d18c9279e6dc818d1b5d250e0a081331b3511de23b8e648f930374a1b47c799a6177466847939cf650ec7344791841a46023b7c595168d1d7e256814703591d2e1af8c4a8ccf1a4430a83570e7511f604187c688ef39dc2408d9c87b70c8438f431388a611da16dc6150c1a305433441c797de279c4f940a9815239bc2128e6683430f6c0d0847d08fe365a0d0ce630906366a0afc14726190446026810105b502e66b48dd7032234ca001c00327f60f4460340a9885210c47304003838e000c6da80b928fe35d2001c0a91abe071c0018e5902be15dc08885a127ea373c72a8e5302ea495c3b881a08223000c08885ab02bd02a60e380031cb2057c2bb80b91aea012c6d38db5015236541898e5d0b42373c09986671a8234043b446678c1a000c30e8b968627199c001860d0c3a105402580b91aea369c6da8e5902fe0c4a333c0031cb2012c05c8d751b4e36d4272860d0c3a105434e85052912340452040a99caa012c05c8d751b4e36d40e380031cb2057c2bb803d01f237dc8dd8e5d010202246a08d0102fe0364054876f103a51e472983cb187d18ee3a18b3c83431e5c0d041c7800604442d7815e8223000c306861d082a396405c8d750d1203fc390824c800702e46ba941f038e36d40af80031b9e168c72b859f1cba04446ca81371bce1e3c41d879306aa38620e3c0031b9e02e4a938d74800702e46ba863b1b6a51fc72b8def017235d431d8db528fe199c05c8d751bea357c0678e570c2a183470a8d950f22) (ReplayFast.packedGroup 6 0x18ac2d8803b00621c7c8e38897112a1c243dd88510c9a53d422885c12a761bcc4a8894b077e0fdc0de8749097e55c48ae8ed6802b25ac471801500da27ac03586ad0c56097400c83210426590c19888de8033005403689eb00d61ab4315825d00321c7c4479157134e244a00cc06d13d60c8c458401593d61c7400989eb002a246c3a4852113590056284896b13d6005470d894b0a6222d200ac06d002a0b7c009804104ba00f44f6893d00320cc43b189e0807b01b44b58013118e01040d186e7007a00644d9403d80da068c35f801505be01ac1989205135100564b5801313d601ac356862b118e010412e803d007e0aa418e8015130a24bc4a4897f00c21c7c44b92032a662bb400c874912ed018646388b713d614bc4b84015821e1a5401f803d05520c744b5801313d601ac356862b118e010442b80152c8626cc4358061135a22fc3a4851d133e55344cd4061802627ac29781a311a10056087869504ba010419780151276251200ac96b065e043c34a893b1245004e036804104ba0054459894510ae004a00ac06f04ba005c43781db012a0bd43de86950e02393c01f803d05ea0aa418e806d10de176c00a88cd116a25f44e889a6802b00fc01e82f505520c743de827300da085443789eb00d61ab431580410026248c1fa96428027589c03086390c2200fc01e82f505520c743de86a104e601b44f5806b0d5a18ac46380150026387ca8f832f0a860594b2192c10a1214c4282898880db231c473406b918e25e449289eb118a24844b5832112ba269c13a83310fd61fa490187d300d6247c4eb406b92d62574020806f00da01ac03889df13d61d24a0089c90032274a462c921118a25ac4864019a73e0062486c8c71219231602089dd0c161b3439d832f13d60c84492809505ea1ef438082730bb6596c3f5920300de097400b886f03b624944ae897d1189249612e89388eb3084418f95710eb2269a48fd62700c1241e31284188033097400b801900e2213c4839520921b24344eb491d923a16542cc8f7e923b3edc2cd8f8092372b3c4e64919830605bc75a4607842a181a42bc25d042a084c489480d90ae2034ae949178392129a304c70f0c11241e952855f0751240632785592751010602089ea91df0cd410a91509173145caf6485d87fa432214ec6b30e45010614e863100821d0c4d689a510de231c356894f12e222fc48d85311a911b9e12e89328693192c373429d80822b9c020871b00c218e44c3404180820d2438d80610c721abc12e886f125a25744a58915053a22d23f2c6af0aa659da1a4c96b0e86258a020c3490e861d1447783370d5e1c6c02088c7120209d43f289cf044e263c29586311a9221723f2c2150d5e1c6c03086290fca596cb2192070a56226c45c47e5807a00fc18e87e4920301bc12e8017056a076c01d804112fe25dc727822712f22bb44b683810392245c76f80a5116d23be357871b04ba010449e893700c2089c3148931122614ac6a48e71125d231e01e803f012a0c9c8a648b98e36018431c88c7262622e2463c6391231231672789d286931abc1a4885d0c6623143928d490a2a270a462c8c7064e2312463c095007a00fc8a688c58e8625fa42ec095007a00fc49287250bee453448b45f7864e245a1a4c6c5056a1abc12e803d007e1ef417a827304fa0aa418e8349118a244c48b891d10ba085422a85f72c852316037825d002e0ad40ed86af0e1a18cc38f8d49112a25d422a8e4f259a2bb21a4c5150a5e231212ec92911de241c1a488c704ba236c18e8d5084bb097448388ef118e247c28a86af130218ac48c8d49259625b246dc5150d5e18c493a87c4918f231c48088db10de255246dc2b513150d26037806d00d601c41a4890711de0974668898b0a2a154446d88e304ba23bc48386af1a92259448092cb12ee4bac4b9498b920e334446388ef0d5e09744c48955123a14ac6a492cb12e924a6483871b125224024b2c9070e8a09724acc26b067e2cb2463c901012a21bc3de92cb05ea1a5435088c70e022404483871b00da01ac00a801300de01c4328826b00c217a4309916902ca095cb1980c2923f240404a82f50f7a1a544638703096a4bac139886f11de241c357825d0e1a21ac4a896510d86114c4ae95851295231e480886f12b2241c12e8729123e23bc48386af04ba18cc4b28d490e8a14bc4634959920e1c6c4ac825c9303241c38d890100c218e44c54965920e1c6c4778901012a1ef496582f51a6e1a5445b931300c2225c38086390e12176c510896c925318e40304907920e24a49dc8900925324044948d2f130124a6480892925ce21bc4b249299aa2240449489911a5e27624c8c31d04ba548c3f587090fd209d436288ef12021c342d886b110fa114c6ab89bb0da2018431c89911442176c04a8d5d85ea1c026abcd2f120124a64808d2f1251354e22a91549aa3240401e803f0fc9352619983211add351613a96429a8318d48f8495992ca1d144ac4d2f807a00fc6974d3b84d617a43354d398d9e17a437f490184ba27ac3a18900921b24344d24d37a59625e24f5d627120d273e4f587430e8e273a4f5cb470e8a27aa697c32d0fc934ae7c08ed102ee4022691c63124f932862ce873884bb09748b28ca089d34f942744d019f0656b48054ca180e201bc036806b29051c1e383908c84bb)) (q (ReplayFast.packedGroup 6 0xca429c96208dc7190caf745c5870249742e246b586525882341c207041a0aba136c26d017a22d4334439f87a20dd61ba838a83ab051c0ea807f073e031a31bc4e9055609fc0ed46018066035c8f345fd81c6510a287c137098e2584020450d946e0c8454442c18582152494f44e984f60aaa271c1f70fa900260f487890eea02d400380090f65130e0a8949a88a303dc23f811c860303344c1892085bf0cd498a42c18e8a13a431b82c10e4e34ec56142c1858218dc274876d0a92229c33c86470e621b1436182df184e2bb4442924909850b7e2a48729069217a472782df060231246518c1319920ce450e850b2492443c84a838919f216fc88243018aee138c9008c031876326c19c850b0a1d0b7e386850d07be302cae98c25151a2db2160c63709d2152445386790f861c3418082c10c8e085439886750d8a1b0c6138c131b26480431486b518050b06300864b0c6e17a418084e9114e152416087310d8a2eac612826b181611444968bfa858319142fe86370c02393c0e285e90d9e0c0427487d70e1a1cac37189ad1756116413a82c10d060b7c35287008dc734ec31b4601860213a42a488a70cf21fb461386c50e6218041838a8e860318dc2748549114e19e418083df0c8a143468e86e31735143604a93ac86030c0431b84e90a92229c33c87c3196e192c2f48e4f1bba07145de9055236a097c2288cb518d224b464d430189d2229c2a489b30602191c39886c316650c0631b84e90a920c042f48ddd143a2edc5ea892d17850c0631b84e90a92229c33c8bd905de09ac19f924d06c2324418e850d06022a3a4d9c63709d21524453867924022d5a393c4e90a92229c33c8b568c6f1d1c274874516b50c1e13a815d060d13a631b876d0e4d0c060ae88a70fda0c0434084e8935b2ef49008bc89353493429e476d8aee138c29d876d2c5d269632396748f6315dc29d476d8aee138c196853a8cf318fc3b644e989d20c0c33c87b0933f07ecace499b92c619a24c8c0af0162008c983498f8d9a4f024c5c08b02c9262631f83930aaa2862253c337094d261e40d844c9023155c2d244079022101a4c2c135057624f43c691789303271c2888d048027004c4f9497f802633524bcc01314710fc600983f091af004c46b482f802620ba336c0130cd921d600988748517004c1454977802630724bac013247d25ce00991c283af004c0eb4971802653f24b7c013243125b60098d7e92d7004c9dd42678026099a085c013021525a6009922c92af004c4ab494d802625324b2c01313b5258e009921492bf004c64f495d802645ea4adc01322f925560099170805f004c017407f802601fa4a8c647110521764a8885d219e0fec865485d87fe21724a8ceeb1dd20fe4773494f8d2a1c0a4a5c09506a20d54a93914705521a5413f85e10e01129e0e484a6844b089419b833517d9252635691f6928b1c54aff44a7894e46f45c4493d826a046a1bdc61b06f513be1e184ee927305748b145f58e1617d2462c049118924de3198d4892671a844ad4931827e069a497d4cb1781220e3618882925b142c98449298d5e59da486c64f1219238e31188e2843b025c10e46998d32086a1edc63307b514462888e1286ef18641bb42a38c8e0a8a355c6ab25a924962908b8092471ac4b37476386621d8a428c0f310a10fb61da8cc2807f0fb401f473d8dae1cf2053c6d9014d24860669362923f0254959444b812a112a48dc09527210aae04a82aa8563025415842ad812a0ab248ac14f02a21c12489c6b12a791f461dd87d08bf707bc2fd4911a9fe45da29bc6390a6d24361f095ea91cf18e468348e38c264a4246fc0952c79003e09b800e91a3004c1e9820b13b52336a3185851305231e0fa915c918b037462043f587f60fd245fc13101e2120c0059412916f37345a348b58c16184421e48b191622442459c99504d6184c91b48b191ea1d143a3890b266a240a456ced3210621be1fd907a8f8b1f149ce8a20843b004c10e94f690d728741f0864f0b7616e400194a706fa10f49b98a6e90af004c50e924d0416193c1f0921d087653cc07283cd22e21a2434e86910e5a134491184ac90a305e4a1a42af812a0aba3e9c16f28bd1ef624992be85870b0c5bd8b47096e2cc2161cb1f163612f45924105829204141618125025612949ba4439a33e10e4a7847778c72393228cc5ed194d0e56044949e80330064298851914f1002e3bb8807016e002c1ca474182760b82379c03301b21d72373c2d325ee0b5a2fbca05163a14bc59f44bfa20e3d14212910887ef155459543f581aa30fa12ec03500663a3210dc1510e81043e0f582bd05c61e340904071847208dc85a406f9e7a3cec11a8f4480db04dc09a90ec80d72d2c569833315d1018604a82810561010609b811c807f086c05f809a807b004c03f921904161c0201dc013009a25ba018c2bb28650066524851d1909005e31c80158c9617ac33140138082231c4b580150026261413a896880270054139810f012a57d41ac834d00de097400b896b03b6004c03588c7007600fc03892090be6006413a892f12fe17dc57685dd03923b94847822b213900664b589eb10d601ac009896b12c60054139810f012a57d41a6920912be177412e892d0c86231c4a48215122a22d4456807100de17cc16f835b06b20c7433c89eb0d5a) (q (ReplayFast.packedGroup 6 0x397e29d955a9cbb1b242fac6af0be9223644688bf02ea062c7454a3d81b628f272dc17702f605e47804e1ba19e386c0688f4c9cb30bd41554e2b9c5614c48c98e2a9c8f092c8cf41959d9e06548324df79bf637dc8344e1b9c8e433a01ec0e9007935de2c88cb289bf137c0ab83669a03589c2a048bf917e3402038d4111aed01be038806f1c36431a72bcfb91e3605dc81a4e55830e06340ba8f649ca73c2c0c18fa89ca33c840be91029c9311848df4e479fee43ac85f8f4d001304d400449078c26241a722d5251c49383e013838a9bf737ec7078f0102e2409a719c181032a3ac26fdc173031a37ea715cb050a3a2bea0dcd16b03720aba6dacdb51f82060c7904da7831a062c77e4d9b9b4e38ac0c581871d2535566cd80c29233355448c81711d2536ce6d98f269c573bac0c18f929c4b183430e84148f670ab43d982a89c3b420c87e81891e35386e11d909a930313d429e45118a222604298851d190538660bc900a9c2b25c4156414581f20512004c2bd001101e603e807884ff09fc1574e1380ee01cc26e407980f21372634c3cf06e927160a58c68917f22347b781711d41222e44588bf138a57647ae4d5592323d82696ceb703063d8a63fcc7f1a663554696816f1a61383e0c581751d71383610589e09bf7062475f4df79da605f48054df59d9e06448414df1a85a37be6eb8dc90302368a038c07100dd2ef69fa8bbc9bd33a740c58fb89b4f414c6d38f749bcf04fc8cc4ddd9bba379c782818d1e41379e0c4818b2205377676b906d032a42326e7d4cf015937367d0816f204534be03a926a991f37346978c8f1d1a06547c14dcd9b9a06240c2818d1d413736ab6818703163a5a647c193191e3b4a697cec9191e3de266accd51a5d36de38a93532c4536d60c3818b1d4936ce0c181871d1136ae076947a9b4f06447624d9f83223b5a6cdc02501264fb26ccc65b042d365e7ef90d3057e427a6c8c13923d132c66588d909b2b07d40f78f889a5f34bc7a981351eed364e1d693589963036c6584d919962037c06b8ece9aff00d401b80331d1d35d61e592549adf35bc86d8feb057a42c26b7cd6f1fc20ae47ec4d6f85760afc8524d6b85760afc8534d6185760afc822416d844200a40b644678c26119a05bc087016d354601c80dd1aa1357e15c8fca99ab04e466a4d5783de07d481f4d51877a32ca6a4c04f03fa01fa69dc0431e5527262c389c8989307e46244ccb9782332a69bc08328c534be09d813902623f32683c3bd070d278602589e099fb1cec2b74cb19962035406e8ee899633b1406c904e819b32c479980cd1d8933e667c8cfd01b2034c7414cfd9d9e033479b4cf981aa03740678e868edb1b4c3b64cd5827e04cc7ab4cd18096038403f4cc3998643348684cc38b2e16348674cb181aa033c7424ca785764c6a651c9f30e61327e3078621083529e609a8a78992301441e4807e990b04e40ce4a3d81a2035c74140b7816e1dc451e4c69820204a2624c3c72851261607b8984988318e48f64c3f88f6309a61bc60d0c3a1062613c42524ae4dc41f64c1d9da205f48044bbb8366465a3ecc249023707f40ed400d83e20aeca2787d90fb61e143d1800d02351e3609882bb00620b863c682e092eb0a0c4ba488b917e062444549c582f205f474648bf938a33f2004c237001110c621888be821f04d40874763996230dc5dd87631801304e13d8c1d1826284419989f8982709ec60e8c27065e1a546094c2793ee0cc44fc4c1d84fa27ea609c65b0e75303e22c92812589300e2b0948097f702542dc86dd271d207e1e89135071649c440f4bed8a2a56c48d1927297b30254afd4115826a03c408a4bc9876e521a5e0c13d0282050c7bb4bbd8c3a185421e4bb7804603025d5c0e3289610dcaa44ba7881e4d125d2c0f127f12e260aa84d89703114c596c52d17ed2b9e1c9887b10524692567cf67200a060c75d41b98372077a546d07707fe3b3a53cc13b027e3d4a51ccd8f15e528de0ba816f1f7d27ce36286c10d86303a4f6d0330b3640224f5c17702e23dea4f0c0e500fd277e2b7856d0cb254d24e5ca0713962ba24e7c545139e2d2a4eec9dd20ba165482d49dd8b36166487449db93b63c7c751817b1d81276e4ed903903223dc24edc17702fe3efa4ecc04d009e0b4a4ddc3351375275e027820100fd274e24682d8918f04fc46349d1831e06247c249cfac222cda4e6c5510aa6293a4e4c59b0b32449a4e3c3f71619270e17a93890552086c96849239e063e940c1906a8b7f0e0442188410fce2084ac7818f124508be11785bf154926ee1998ba490270c7c409454593762d042a28b349377152c2a48b2a85ab184c30582d4936726cc62d8c2306622f4a4d9c9b3175a0cdc5f349b3866a0ccc5d349ad86662b124c1c33506622b724b0c54d260110163aa879508091fae3f595f29243367c2a6854b16150b060ae82c0916b009c0168220914f19143988b890cf21b1460741c7838e096a202c0a50c6a1012409c2130c6a1822201c63f0d8228841c080a5109a215444e88130e62160c201485790ae21acb2247d78c9e4f6a3ead41f0f874ce4924872a8f6709fc0e14789835606a43c4897909a619b23c4c1ab035225e49e147758192031c012807503b51db604a82e90e010fc61f783f08e5709ec17482ae8e4f070c17896668653) (ReplayFast.packedGroup 6 0x12d4492845d0a921d4c33b91450582100c64342c188aa0b0233bc6d1012a0bd438085e90bb6589c33b87e68ea7589c19783330f862b6a33bd22f0cee2a9465a82130ea519de15386768fcf589c5824549924a292c544854917ee451422a8a7a88072e3c68484031a151d4e31a89608cef32dc2018b7c8c7b290c4cc8a7e8a9b30bc4cc8c548a93292c54482a714b11176619854918ba45141538c3a880b117458f84050e8a0c2a202c30b08ba18e46ac924d0e1a007cb13831d1706310c64d8ce319ba084c360862f0cd226545348bc3181626ec20244738e8a2c7a238d13f05bd117631c899508ba11c429786d1012a0bd438085db0d5e18e46ac924d0616007cb13831d0cd229a43a289b30a9a19dc64c84730c7919de1398275056e2da46008c53182d18f664c8a312c8515365768b6f17ce2eb462b931288e31b4404a82f50e02117431c8d59249a0c2c00f962709a20c7423889790cd2265430c8a690a9a0cbc609836726f60e7c95e454d8e1a1d1450b8a3514522a045298a230c66084c36284048a8f09d4b2544718e8a232222ec6391ab24934185801f2c4e0c7422e8b7317362e4c5be86c10a9a19a44ca8a6916ca2db410a964705bd11763689627012a0bd438085db0c723564185801f063a151c334899514d211c4a70845c88e3317468e8c2517aa392ca91445d8c7219a431e8619132a1b4438085db003e589c26884b50c5e1ac49ab834b06ce4af41be845d0b82150c4268855113a209423886770e623ae44cb454789a2242c4bc440583921d4ca91430b864e589c71b86d1003e086c26884cf063a486c04a82f50e02287c2a38541061631145c28cd918f2337c4a4889711321f9c2029153199e451464e430b8da2025417a87010bd217c42ed831d191a2a2c5128bb9061606e419f87c2861719444ca8613151a095c1a8937306162232512ca2517621f0c6c7832f14992a2e61a899918bd151e18e86d1003e086cb138e372436025417a8701143e17a42ed8639249a151c6228ce519b2337c64e89492536483444b8ccf132a480c5d88bc512fa30322a3c31d24361b4400f821b2c4e38dc04a82f50e02287c92685470c7219a44ca8a69144a2b12534c6d104362ec45e48e5e944b1abc4c18aab14d22b722a3c6d1012a0bd4380854717622892534c27519312936357887f24b228c63158aa4944b18e42f485db16ea2bb45f89313112e2654901897d1765287e2f485db14d2287c5488c51151649cc52688970c7226543849203144a54ec4be81bb0e5628c25ebc025183d2ee65dc899917ad323664689991a2931462ed899915151526628854927c6314262dd34b12f1314e31987e48a8f316c6298c3d188a2dd42a38633125121fe290887e87c70f8c20d4e5d961a2c5c5848acb1cba2c4a1f1c3e32b153ae61988337155d3ac61db87ce8c43183c31084189d4b2d1ca658c6e9b570dac1da839886170c2c0458daa988f311c29d4dab861602446d5430b908a4d4c0b3816506160ada0cec13303393a7607b93f89d372b2c2a68adc9d27040498c4e8588b645226a0ca0d142227ec39289f8919b03744664ccb8a5a3502277c59709dd26b609c8cca86630cc44d6445182821142136c65104d90fde2a983f68e8307c43a04b0181ce2c026abc1071d092ef65de8d569d07193c93346998d261a6242dc0cf10b50e9e35883a692ef18e44bb44e381be138a738c30906cd318e6318168943705d40b88d4a942b01240218f4a9427286c50a8725142539567da903102ee3c5a22ed421226a11742594a5d8d0a5792497cb47125e29726abc61d0c2a10fa631c71925dd2e4674181911e4529f615d82b91fb529d62c88b908a07566c91c850294d70f4c37a84dc94b73a4c582852d164d294606780db1e79064e835908b03263e124e6cd57207a07c48264225844a27346318331185527361128bde8aab296c4e68a510aaa29aa52dca7514fa153c52d48ad8b7616e430e861524d90ff61fe88ac951b182c309825487fb0ff454641138272044a70ece1d1caa05d40c58ec09cab40340bf8ed4831b3954738900d031a40e2738c1730302422a72ad06b205205d48804e199d36386472a8f8302e63dba72ace5503023d7270cce9b1ce2061470c4e9b9d363de472a8fa29d3739c4834816f204d3a3609f81331fc528de7468a37201a05ec7c24a37946e061c7b84e8da0723efc0b7908a9c3b3c7c81c8171211537d6955831a9b6336c40b9818d1b7536c671e81751b61369e71d81731b71065670e8da703290c3e187834a92db542c647486f90de3b4a45fc96d1bbd223645f888d1bea3ac40c88f5c9beb05fc0bd8e8c9bd337a46fa8f7e9bd337a40c181871e353a5e1918e89863e2aa26dacf271d1205dc7984b01a80a4daa54eca9d15922ac45808adf160a0c843034d9f82a251c22fbc2f506d1145e2fb85170a3a2c9a634cdb5211a367c7c34bd9953a0c7c56f4bc98e5631a45ec4a3d88462f22066ca3d01993a4e298852f15ed34b6696817102de3a521fec3fd07f23b32730c7330d45077e0ef889303b935460018cb31aa20ed47304e8f89ea4ac2144c289005d3a2ea8583669d0f57dc58f4e8581160c2c0b24e539ca641c2738c1931caa05ec8014e69941a28044fc81a313f5366690488931b31399e0db81da9bfb0f9495d4919923237f2731c3d30e01)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb41d646058d86181257dc6332339106e31c841a8cf73aa477c46058d8a18121bcc2110cf60de2412c81d0899204e0a88a6a8cff0f74409831f09d919be65481a317fd13b633784ec874b33fc1d28cc88cfb09ec15746758e5e1d4a302c6b9182113b633e86750cfe181427647a58f4a332a35bcce70e4a302a355c3810d6e20943554acf973232ea54bc74316e12a4665e8c9d03463012426c3230a622132411c51d258a072441147d58faa4e0a545ca6f23063a0a2a7c4590d7a153c1c99243181e210c90186eb13c92a261ef91ad2589205606988152661181638886049393114c9aa440b9a5a2722047c0b122da4dbc2058639011e1052426c4092511137ea5c84de838f071c4264a8582a235d243ec6cb04ea21f2541d083206a05c478d4a6d972e375a514cd731b91287e6ed8d7d0306353a4f8c9f1282d27ae56789eb1d9605bc74c49c99eee3b1c0bb90009247272449149d187ca51024e4c9d11daa061475149bda9722e22004c0d100111526327854914ae26f43364883866e220a4d9c3cb09b11a2e04a82ad0d2a1c02222c68b0d261c02186c30d2cad104e209844492271c5c308861907ca557a260c09514ce4eca0c9c00306fa30da0b6c1930981025e04b816c898331ac2608c7c8b07244c56044b7896e160a230c59908c112de4e484b68b0727248448583210125764ae8ba30e922e824aec7470e8a2e7a49ec95d28d11bde2f48ca48d371b4c381868d05b115fe1e889d689df09ec15642ed85da287a275c26b2a1112f637d86f70d4512de2ca857f210911862ca9006832712f425b8c74831b0aec49e41638b3640ca017d621005e273c2c384ef005e288c1f584ff116e1a4c968402f89de161c0c68a6d09de161c0ac8a8322021a6c0c980fb2202058c2309485005e584c27593c526923fec0d990ef00e6430c4d982bd1451064e8808193140d1a6eb09869a950729b42778587150601640b1846107ca38dc542934900f601cc1c5916d28812a1613e9147291d2a0e2c38e86831b06345034a6d8b0e524417a92f52b2e17da511c921169513beb1084ee8d371a6c9658a89064a2e2c5c38b9516d22a0c5b0469b950a29b453b8a2925962a0c51144ef8ae6108434d85871692281c551832521fe41a427790fc942f285c545832506462dba545cb93063e3162544cd0519ea346c6108bd115070cdc4a84a8197a61d0c5e84a7f9d9205fc801469b8d36161c53f8572942f2a0ca738a1694ff55dc743469b8b0e3a1c9b9857307c2193c620913508791a3e53f8f4e85af1a3c34d82d694ff3d342cb8f388327064c0c28fbe94f727dc508833713f129a6661932f209e16248284a67812a4e3a529cac513062bca526cef31d5a0af477045139636144c5984a4b8286312251bc2190676537a518d2d10d2a451a292c63314610bb6290852515ed0bae17682eb00fd0e861d08af0946b21545ad4a2584f60ba497986d32c59161e5128b6a8af715ec2c349bb84264c022c3c9bb0afe161c8434a258b1e164c2c59080932f03ecb11457b8af6265a50fcb050a3e2c9a4ddd1290b32422a05bc0cf016d26ce8458189031a491c78f49978b16164c84449618bde316a49bcb5d15e62b740d18b2892272ad455681a3155d2156578872515b518263278609249910fe9b980af011e10fa426d20b248e28da41ecdd902e235323f5d1b1101a08ec3f5480d9b663ce23f5cee31f1e060c82547e59f5640b40bb8f0e8ea71d4c7c28ed502ee40323a9c7531ee205c47514753830605bc7604677a97259c21ffc00307fe0fe46a344cf8c2a183416d866284a7194412986648887193c22140db81b6414c06b8ed281b7036c06a8eea86e70544af342a78c720a9a139c74906e5043eb13810f11ea133c13984d10c7b1854306899a88e739b42cd8dd688bb0d3c334410f84e6185430684d1099e043c22e8472821f09cc2a682fb0dc211ec31e951f092614ec02c8e051c42043c6ce463d84e6185430684d1099e11ce10284730cd1153637e8cf688bb1594a8f427388ba09cc26884cf0a991826122843c8a9b23d44b1454980960144220448b8e8a520a17fd65b05fe084c54b445d88ba1b4449d834f04e51176b13827309a2133c22e847392c61d14485445d84e61344267827104de520a160c6110c3219a2153c41f0cd109ce368831d2c4e0b0438a856908ba19348e9893b2782581caee85430916123c197834908e619ac33485db26f618a413982a715c62bdc58e8a0108fb0f7449c42a788fa397457d8b39054e2cda239cb27063a0254351827308e511f646d8af515fe18ac49444739692397459f8b05101a2d4222ec2c10c9a33b2202c23908f9100eb138b2685830c9c160430b8a5e4c4c4a48aa485830c2c368801f04360c7420282c108e61b4404a82f50e0217a4b13854119ae31dc5c18c4314ce338c66e922f042618bc3a9863f0c122584666914519350b0620286d1012a0bd438085e90bb6589c2a0830b063a0b04357874529a2153431e8403228a361c314871f111e20f457e899920c6340a201c6af0e1a100c5bb8c670c6624dc3f28bf51762320a201c6af0c62266438f8aa5195e344444b82132b290b06368809505ea1c042ed801f0436589c25a82c11506322c5c98c591a26084c48987530fd62cb2160c6d1012a0bd438085e90bb6589c2a0801f0436) (ReplayFast.packedGroup 6 0x982110c36713da24ec34a9409055d033644683272af22f5c064832d069a0d3c5968221019a012c048866b12e21784157422194f251944d640cd819a366c0fa888d02d208842b28bb1069608cc13187cb0fba0b94a48874704e50886446884502d255e41108237188219346124237a6b619aa110c88d02d2274426b8de90b0e1dbc74388ee837f2f143a287471851064635b8c428193032430d86230c2606fcae340c98c460c9c196809518a2088414d8295283e029c0648191046e097c5f192092baa10e460f85d3149a305c2cc8ae9168a3bec1358aba84872c6c60f8438846f0884064829b06cd064630d86230c26265a064cc510c460884a0f80a7052a0a6c30d8613064e0cb404a8735069e0d0c6db821b0d46312458d858b0c46184c0db8191012603220c8cb9b163610e45c38191057a05c4771422198a2186c193832d18a6490411089eb13260d64205873b0d261b641218c3316d10886193832d18a2314c1a0834d069e0d0c11b8093036b06d413f8220846f4904312861b0c46184c5b38c550a3208da62ad24109ae14668a7853a836f184c0db851898a7186c3118613111a53fc5eb89950441090e31181fd17c6090c0db8bfb03b9314619689ec96cb3c745b29036988b1c54622816926a61ccc6204c4989e214ea622c71502d2588c27d8e6098831c5c8ba4bdfa3f22f7a61ec64d0c72555c3344c3b8ae23a142b94c378cd218e4aa14c1f983e0aec15c8ea71f8605c47e54c1f983e0af476e904702e2404a61ad311058530ce15c843995b22b4c3a48ada8193032421c8d86985f264c18c4c2da3ea27b2615cb971dd9058e0c486ef02c62d1a612c56f238215ca60fcfcf1d5605c47e24c179ac23f3235fcc170d7e1b145ae4c1795b21ae456e4c138e8a2b6a2e9c5d3203926a64d4857082cf50546998dc9031e35a204cc09909fa059a194d58d272502e69f780b8862313d41888328981b18e490494f518023032188c719067a0c445f3d4fb0ae10ca627a832913012ece1698edb03b9244632f866112212e46904967093db52446098747182d24762c388b6901b0edc1cb8805900a1132347c80d0d1e2e422cac59520ad118623089ec8b2b0af48234185830a43ec5d9891d0b2a2f9a5e3c15d15dd2dbea488163831243ec0b184610b2a2dba5dcc92f126e1d1451a491995862b143a18ac08b27161c4974261819a35fc6cd859311de20342cc80430472410c7c18b6320f607bc09e83bf04c112ee63d854084bb2ee48434237819a31fc48c840b0c4e07d44d68b830dde2d1c2cc825d1e5e010c25d823716d2080473344bba4f212ec5e34913a3f2244ca75850501624aacae5476f8dde1dba60ed4772a0d00be26b802e982f1d245af4bb3976624724e6c9cd03ea36540f7816f201d304e5ad874516b930461608504981f03ec4c54bf197e22bba5b9c0eb2c612936526905c83132dcc0b9cc1d031205cc75e4c0d8ada53d42b84c0b86ae0d3c4454c0595d22a8c57e875915a5300653783e1230618225ffc64d0c9e15c25faca9b15562a643928aa68b172fd4377858b168d2fd65fa8ebd031640225fac17502fe3b425f8c15d16792f9e0bc900897c335b46e1816f1b512f7e02c8a6c97bb2c1c5818adf0e4a2b224e5c583126e0cdc19a8ac6801305a400489cb03212f5628e9026895b235c2564bd39a2e1d0c68c4bd1aa02098a5e4cfad030641d25e0c3c3244a2daa540cbc115022d1a359c65104ce19a214ec6d10d660a740878702898f1bbc2634ba39746365c7f382bd21552e0e5c18d2a82c7166c2cc8f1902e2058a5e2cc2d18561d246114bc3a12a431c1158f0e8a3314640ed49938c26264a5e0cbc317822f725e1c7470e922f825e0c74517bd146628c81e2977305c478e45f380ea1b6c2f94bb38b3616640b79032975b41740c58ef29747365c15d82b91fa929f62e88ca48013386c0048b8694d335ac53e8fe2880b07d4202468f8316061c740400994d21a3c2cb8ff9218200248764191832240825d0d0d9204205f477a4b9b9fa63abc0b88fc8972f2e6c5cb8ec6973705cc0c48eb697333d5c7c582bf1f292db65b68f9a972f05f48004b95aa52241a5c9c2b91fb92df625584ad0db60eaa5b4cb7d1bf129fe7808b69204d26868928fb908da44520c8cfc91e624064004901682f755540c8817f02f63a520c8ceb703223d8a4cecdf71bf638cc53f4761968e532c4ce89a10ec12e3e1e183b722412e2e64f824c970f3ce48258fd320be00248294b858de257025c1cb831d3e05c47b64b83830605bc75e4b7d96fa3a440b88f5e96fb060c0b78eb2830b06145be49ad935a2f045c14b73a0ce2dcc8124a91952230f25c1d05d027604fc7c04b7d9b9a4192526ca4d02e240ac80a82bf1f8d2dde6af8fcc96eb50b46e44b7382e23bfa4b3c14112cd2dbe0be8ece830b2dbc0b981851ed52dbe80381791efd2db683081831ded1d861e1876096d70f0c263441381d2104a5b4c1771f452d960bb8fba8b27162c2c98ed103223e02477cfbb210e060c78e42a3854623ba5b0c66b0c9617ca59ccb3916c2062c0ba8eb496c340640b88eea96733ffc829817f1d892c6eab18b1b031605d475b4b1b96364002596cb2d1f32417c0c18ef4965b4ba40c3818b1d292c6e0bf8ec68ceb19d44f54309911a0c248d8443f8c9e4dcc90e843e875b)) (q (ReplayFast.packedGroup 6 0x1c41de83f309a6135401c805714c60984476922b007a07fc4e68be0862302a41fb8d64861f1a7c344869d01921a443bd82428533291c6ea41959baa04dc6c14185808e01146c240c981920654117859d030a05fa13fcdff03ce37aa121d6270a7d0656001837d0d2218543068689032a167413f41958486187c0ca869f06321a243488703069a0c6a121c6150c1a542c33441958486065214bca291ae6368c0bc8d68832b0654064800306fa1a4430a860d0d1216bc13fc4d509a63894139d41704c700f43344195819206540bf82438b3a08ba11bd42d16ea34cc0be8da2845f1a44968417f84e634cc6eb817f1b4506560649241030b02e407ec6910d1251fc9e287028193168434486910e961c0a04cc61d0d3a249c1268db91a9605dc6bd408d801200bc07e808d0132032444f84da811b002407e802f011a026604a91f50e2a507c0828e19055a1a54350931109810236046809881fb00bc004809501fa1c64a0f8105123d03f60178009032a08bc07e8009012a00bc082941f09de1ef40ca822f030a24ba117c1011315065604c941f11150266920941f191d00be04c802f0c9a1c540ca80e9016218e4aab4195805e026404680950012193467691f50a82264470c408d8c9a542c61b408b968e532c3e3401d803a098a017c08b0132002407e802f04fa0c64046924b132503f638987170a7603f20c0c0e9082602c2017c099001202548fa802f0a82060407492ab04850606004809523ea00bc29d840b0301062658a827f159506060178009012a47d42a0924d0ae500be04580990012386401780e925560ff44c8402f813200bc004808b1c3206044c88639046d0606742845b282e141448983f12c9e01dc2f940fd9b6237646d281811b95022e04c808b0e324dcc13e809501fa13d42b785710a72126c206965681fb002413e8719012a47d401791850b0e5242017c0090ae627c4017408b8132022c004924102d2059400e8281005e2ec42b18298814f462427482d30dba57a204cc009012a47d404c80fd014e0024a7a899d09ae06220b1c5c9137103f600480951859029e1d1809900124f141b14099886a0e8c004809523ea026438a8735014e03f40b1899d289a062661a818882c7025438a873501fa0cf439b835304d609c400491f525160c4448881692af22f5c6ee81950aca159c8cb94090bae0ec40b185870b36163c1b990411da641ec117906882c72d1c50b86ed1e7e435c2128762813310d41a983a3001202548fa8099133a30ac187829702c60dccaea86210a810c3e004843506a609ac22582ab04fa0d2a04cc35304d609c4004809501f64a2c1888845013224446ee830f052e10e42c38b470dda1bac5d690ec861f112c18782aa886b002421a836488bb0c7c1928af0886b002421a899d074602548fa85410a7618e41f2871708ba10641b98b6e88bb1cd4a8a836888970b9c2744439a30a2a14b2b8572886b0e8c00493c506d10e8e004809523ea222c9c68c8e86230c44920432d865a0444a0f8bde865b507c05c429580d2019c3964273943636e40c58d3084c309846e281351b050986099813f1b110026004869104c224ec628426380ca0462130c0090c1a185422e425984f6462413182d284a70964129400980120d44628835d256e475c5c842458052046211bc095116215c45ff823728ce126c1d18970846f15c45ff890d2b8d08861609656819b10d432782450cd10326252849d08950026004832d0441002604a8009052a0cb411b8c490d4603340648261128a1ccc6fe94f884c308dc19680cd01920c9c121c2610c72102c6124237865a03240048237019a0ff414d827306ce30f412143fda9f630ea139c0cd00120a540648327065a0ff404a8c490d461cd41308639184a57e413943fd869e033411b80c929f618e461d87370cd1033611b832d019a183c30b87170a7a14446ec8dbb02e2580c6a640cd865a0c9c004829b052a08dc1fe834f2aba0254a0f95d513da4824053825f04d6459c21c8c1f13ba033223ec65f2b79090ea0f89ed2412029c679824287fb08dc004829505360324193832d012a150c1b3832f13da1cd439b821b0d4631241fe82c10c4e18a42c38b3715fa2ba423e8b4887fb312427c88b70a0a1a642c3423780120c9c14a829b01920cb404a924102d2211427d86a318a2311448d916f0e6a18e41b3825f283e2f5c607826b03c6033411b83730b0d08de54e843907fa166c6b740cd980a2aea057ca3516bd00260668c510e2a30f4004832d0a8100266288715019a30f462880cd015e008c01280b100e601d403b955d26e60c9c19696070cd60494b3886d5241217848b0834d055e08dca9086a11aea581402c800888172ec45dc4299812a15c42b98717230a164a13fcae10e4a2c62139cbb10695098e36e959d055d033619680cd04431c544f640cd84420334064832d18a2193425d8c0d0a7909865f3853c846f4e2c13f929684430d3c066832d04421c5438b89a884430d3c19380cd24820cb44f687370442453c676853c84430334064832d0442577c29e4221865a032406689ed0e6e12ea066c0cd23622234193816917ae0324196822105320d6414682e7046e37a41308567293249ea130c06b0b3625742c78b62846f366c4468169236255e404a854324221a3c4f6823929ea311455d84df046e) (ReplayFast.packedGroup 6 0x233c2ee87928027006c0098069099d004e60381a71896059c0c98013003618343448c15079a061439181a116e616020d0c6910d3a12a430a8739040a006c5a3948503421d0c67a41858c3a312c0c98615003630541e6843b0d22069c34e84a90e720814009835d06b216045a389210309069e0b381930026006c348869d09ae50941e5941f0965059e0b38c4b0326004c30a860d0cc6006c6b38581116d065600d8bbe8327301c6258013003630548eb8c4b0036183434481950e46305403d80771ace004c30f869f27e6069c0c983192a1a08dc1f841a780364e3414b8426832b312c00d8d67002600241ae93f3084d064e00993eb032626020c2ce790dde388a009c0130c1a18540bfc01b1896359c33140139a3e004a085d55d1895004e009810b0d3e312c5bf835f0555059e0bf810b86ba312a009c10b002605fc4828c4b16fe112a085c1a7032616b402c816700ae069c00980710aee000c1be85bd046e042c62581bd17b632e40c28c070bc20654139940703e234d20dec2370c3e1a7c18c857704c6312c30a860d053e198c348861506a61cec10280570aee006c001837d05b60f3417d82e714c6065450982731a6a06f4286410b8d3e069c2d681930d221a7434b860d0d12042c625853f0ab226548cf41a780261a7c2de8c4b28120aac1178c4b01d2053ca864195853a06540d3879d1036113c13f429d800600e402f8cb3103a113c6e9422f802605fe34f85bd1896502415840138b5a05fc0c9801300b313d429f401382fe01646258359032616b40098bdb003614fc2ad8205045e1d0c1938a34845f006c0018b03164a026e1c08b4e8027187430f8013120a026c0728b8d17d6031a0bfc01b00b2312c074950d00f6133a02cc69f18962dfc1ac82ae803705fc001837d1c4a0ec4025822f177a018c00d8059053a373c46488bd1176111c1ff8e6c88170c8464c417f82fe08bc2d183b100ca018c0d6429d89960a721d8c3b102fe1a44344840b1896234438043b18d221a24381817f0d221a2437f85ef12fd0a76306930f00060df4712817f00b218542d09265115a0a721d1c5a32a0d09861d8800282ff05fc130841d1a190c3e00180391bae379c71042618c1a1854332817f2a0a08ba0bfc17f045e3914130429d8c3a1a7427f824d0aaa39f2130c17f04c218349878c4b00b20c3caae8473124a0ffc51f4261845e312c269829c82ff08bc08786910d1210c40a8829b28fe0464011817f249610e4117800306fa187434e860d0b3a141c1d1410f8996043a0bfc431045e0a9414d817f02a2507c130805728fe016434885b90b761a248d48a63086a10e673184d8886b16e42dd91a9000600e434886150c3a1a742bb859d194222b42838d510aaa376a218cc4f08610a7602c800309aa0a744b1443188621a7c15744318a9a08ba20ec22f08171bf460343fd83d607a470343f180060df430e860d0832290c50b8cc487ab39fc2c68e7a876311a42378d788623128c095430f800657f452f429d919623041c088ba84e7000c01c875b19662f3c6e98da3296234ca131c00306fa37246628d3f0ed236ba0cacdbf03ce37020bfc311195a07bc6f1416792860652038c003077a0efc7354059845e01640aa807123ba312a07ec10f09b102a673e8e6d0b0a375a02cc6910d12357411780710dfa0f4c0bf80a902a2136411780710d221a7434f860d0d120a7408780fd0ef6056c02c40a9845e18540bf9265040a01c40548167143e043c4568920815308bc30a817f24ca08141e980710d221a7434480a9131a134418740a98b7216ec8d488ad267e24846b28ddb1cde02a42cd8b0e82ff05fc11786fd00e2000c1be861d0c1a098c20c8273053a043c2a080fd1be109ce117817f02a20f4c03884d884c708bc0a883d30d2218543068689003a098a0ffd489177905fe11780710d2218540bf8167017231fc08784f51d1e33f20bfc22f27ea1bf4038869d0c1a05fc249829d021e220414b81ff271a39120ffc22f07a61a4430a860d0d1209ca0bfc07100060df430a860d0cd205fc9878e252a862f7a0bfc6910c2a5574435856d0ae613d439d834f052d032610382aa80b301646d38dee80e3000c1be86910c2a187434e869f0c1a1a242bb80c900e207fc11784cb09aa51fc08c877b004605fc2d1841d24ca4c3c4568205049a58246a58e7d1cda36e41fb8d63077a0fec40a417f8d3e1a2434e80c90d2207fc117947f0ef601c4001837d0c3a18340bf83a38832090a188ccad1c0d07fe03880c900060df430e869d0c1a16e42dd831109fe107405c83a3099646a498788ad049a0264a728d4b1af639f47368e6502be358c06c81fe87470c4406485a486230324038822f0b46287c34886151942081426588ad1482134c26a863c80e31a24348822f00e2007426984d5061f1854306826280e301c418780c90b550c3e30e869d019201c427f85b90b7608bc26591a909a61354001837d0d22183434480e7261e38946e7941729120934011803d1ac639b46bd8e7d1cca554c1ea81ff877a10c46ce4071845e134c26a80c90d22185434e860d0d1201c40ff92512342098a0ffd54300e318543068663045e1a4430a868909a613543068071009a098a038c22f0b461a2418786fd0192132c2dc85bb23521a4430a8ca1040a1a7c34e877b0aee22b499f83110006))) (q (q (ReplayFast.packedGroup 6 0x45a14cc6a70d5e33a214bc001014614cc2d685750c72007c926864f1c9a104c6004295940a28342a78a0a84e71d0c506426391c60c620b9c173156509560ae867e845f0c8c1928b7083ab08145af41bd804e00b41f7895e836f0c9c48f40a3814616b42ad853e834f0c940db417f842a084454d417395822afc55c854f156d028e29f817f0a7e028c2d68a110e2e142427a8559141e1d0c50681a725ea28040b98a0313f2114c36186af0e1a27ec504833304ea16c49474173949e289c51987ff063a4da2051c0a3037a16b208bc4b9065604345c140a38a7e028c2d685590a7e13c427a850902e6045c135866b0bb60754117816308ba06de1918a9a82c71d0c5818b2513322d3a08bc5430e2e06440b18743146a0e8408b419196be2c1c12a81b682c72d745778ac1066a064208bcbfb04c60c7408b899102c5098e3a18af1162e2aa45828b57042618d42d9930083232d745ad8aef154e2c0c58a82630c6210244dd41738a7e13d40ff411782e6045c13182730dde06441738b96822f095408b4191874a12e40c841ff864e21c413e936d03fe0c6213fcb330aa22cfa139cc61063e2e7a131c32506462a5a130c27b05b109561928e2e83ff1c9c4c983530555028e2d680a3037b155c29f40a3814606f42d6853f0ab207565938b5f162e2c145a88aa915e20f6432287a4837b028c2d6853f0ab213d40ff92dd03aa02e605c8b5e814714242d6853f0ab213cc0de80a325ea2f6456f8ac915ee2c1c3ff8af8814716b42a180951a724bd400f82f50e0a176c1179369063a176c051825504d60d9c1978679114e2c4a12ac0010bb618c4385834b06ce097c23e820f046e0c2c4cc8897162256545a64237953e2ad4566875915c508be0548205864a2aaa0dec5ad0a7e13d40de41ff910a0bbc19c93250e0a175437b41d584d60864328833b0cd609542ea8478837b007c0d341b78c622ca45558b5316320c2c052838107b2101a0d3c001064e270c9b687268343195469241958646348a0c9cb3f16662b6c4418ac2830b0c9c2fb417f8aae16b20b6caef06662b620b3c6b90d862cc20b1c2e709dd045e693956b19d504465e48f1082171a344a740b9962e2ccc5618adb094e2d5a054cb0716522d4c4cc8b5e81472294450870924061d440518a21165e2d344f28b1081472c844a48b26801b04cc006407181c601c204ccbe3036d022e0998bca80e3013c0ea405792da386200dc2ed1d0d004e31685be80071ac42e240018026000c00080a28007301c000808b0152004c73b8071000600e404c8e7f0036507c02b8d9d008a292c3a58e208037004c0858d4b1cee000c6bd846d1cfe006c375953e8133004c0008071032a0264b188d7a8133004c0858d4b000602640098e77000611b40858d4b032a01c400d86910d3a31bc51f816d031e38ec004875e80030004054c01300060df471240018c2a18340bf80131c06004c000807100361a4430a861d022e09348fc939701fe58ac102826107fe1d0c63b40018002301a04cc3fb1cd90006009800306fa0684712857700e2004c0018e77077e042c6a58e6d07f603642278819102e1fe45e780990002525c6bd80852a4e36e204cc0130216352c0018e77077e01c401c809926d6549c07c8db91b3a05f4a898e3b05360a9471081f11bd902660098d4b1cee1a249c98071000635ec04c846d027a063c0098689003616e49c985770b7631cc6388c7518ee1aa4315871f112e480c0548391294e121cb2e82048153004c73b8071000639941b5838308f6057c23b40718036000c1be85b90b7a01c4033804f00a20a540548dd11bbe27540e18bcc815301c400e807100ca01a40c28013003613840b1816704c20a642c689a280e3004c001837d1c4a01c2045c01b258e08ba038c185015201c400d85b901160444293851f037a064a038c0a900e2061400d92c7045e377c739801b00060fe42c88ea48153004c038800306fa08dc7128185003616e400992c7045e39fc04580a91cda000c0d380b9128e0e0422383fb14aa07fc6a541a7830a006c2dc8013258e08bc73f808b034e02e405441a78036000c5248381150d02e600d818528ee004c6eb80b928fe069a11bc01300060df47128071046e061400d85b900264b1c1178e7f011651dc6eb81bd017251fc0d380a8846f004c038818500364b1c1178e7f0b72000c1e0947706fa338466d8b790bbe006c4d780131bae1f2453280b9053e0c3a117c01b183506f62dc8a60834f004c00d800913cd064e00d8a648223064c291894700362922038c013030a006c2dc807127e2022a038c0710026061400d88bf1bbe0f5421340718026000c1be8e25002606149f880711a3e3a1a038c1850036004c9f88ea500e216e42dd8dd71cee39b43e481411a3e0444a5383cd0f7211ec60a946d1c0a0ff43b041118026000c0c2801b168e532c6eb8e77028239941fd8d4b0d221a740d38cc1098a12bc418811110021dc46dc94c124ae108499f8d62834f061400d8b472996004c6eb8e77028239943e485b919a611dc1c9832d0f3e11320b1c57900360a54028804f009a004c2dc8e7f1c0a399423b8162830b301c0c281a1803618543068d670cd1064e00d85b9281d02e60098a6d268a02e20c2c0130b5d045e08b8c95152614b467341678af2006c14a8051009a16e446188d31196) (ReplayFast.packedGroup 6 0x5c14b40c79c260544a868116802f05a424f859d0e3614fc05d8e13018e48740dc96510a121d4c0ee8017084e069c0b3874312322cf43f98aee83bb1c6c29f840d093e167405d8e13018e48740ff80030a120bac0dc96510c72384c0d392ab22da00940ee864b19da0b6c16b834f1c81077603c81dd2a8a0cbc2138743167a2bbc96f8b30884f2c6459a8b5d16b2153c5a0412782964c3409384dd0052008c1e98a5712bd08de135833f18c908c694584eb1926528433541ff9c26052c09394ad022d031eb28912d018d026e38b815104364d242038a6b14ae141a001c49f0176000c04d871b0a7e384c0ff947f248e06dc0ab8116845f19aca508368822f54ac26e841f07a6477a04dc0bb093e1674001809b00f21c6c49b864d23a64a9439f8677069e193438a853f02d239a40c095d71026222a04dc0bb01361d0c592409b8176026c00187290c0a1c6c284853f1a82144c17681170aa208c204dc0030e36594429f4003893e1674299822f0962026c583849f0b3a08bc258809b1652026c24f859d045e12c425a8509166a114c193847711be06ec0018b5281371d0c05d8533164a2c0c05d849f013628341928aa681371abc31885090e3e225441084b501362cc2117c533093e167405d8509037a08bc03c85330b3a1c6c213823717fa4a9433b825f153908de2ce842708ca01e449b92a50cee097c11b8e6888cb14242ce8465034e39a2232c5130c621abc38f88951042225c9018427096a4ab41c089370c9a4a9439f91a9120211945768baf1872245c5f44465865e568c56a4427a4c624da117c743045e2c942138bf918621ffc63e4427884e144a117c22f1cd1109e25a92d7112a208404dc09b2559104e16c868313dd02ee05d85e9093e134c26a866c87ef114c4c4425b88ca109a0dcc25b07ee271a05dc49f09aa134c4b1866d0dfa0da419384bd093e167426984d512c619b437e83672a3e02ecb28834a8177127c26a84d312c619b437e8369003e1bd420985f1097a1674a8f85db06ce06e418e89790e3614fc29289930a120d2c0de865104ae02ec4b882af0376130426786ad1641133e38f88970e12170c59044c18a4a1c6c357871f112e223c38491570b862a940548ad52a462baa25ec49f09a613544b1866d0dfa1bd41b3801f08262564187827b0e5612ee4cf82d887ef096c1fb8551161512be10a8d4487bb0f748e444a995be2b240d18b02893f589c051449b8b66190c3b24487a8722baa23acaf116b611d459341bdaaf206f223ec74316062c545928aef15821abc19a884c88ef0c9c14544738c762d0222ece7106d1115e2d9821522bd113e2a98b16819b05745784001800203320c0c00103011136000847c888f0004600402f800200ba046c0010119023e000808e8873000425e42cd80020b3221ac0010c1110c60008a66884f000463142cf80020b3a20ec001138504160008104882700046cf440780021a621ffc0011761086e000821a87fb0004aab42b780020ada1fcc001230d0fc600091d887df0004a7843e1800231ea1eac00129f50ec6000935285430004150428f80020a3a1d2c00128d50e3600094708707000424f432d80024dd2195c00126f10c4e000937c861f00049c0430b80024dea183c001229502ae00080aa85f700048c242db8002189a14ac74315dd07563a18b02822f11643a18b1510f24552051c2db0b5a157c2b08117014614cc28481d505f6280c4ff8e69109e0a5217dd2d905b7045c5078117052e028c2d68533003e4bac0c9429784e628420c9c0010c7215d41f094fb0c9e49343048413226a241a08bc297022e064c05182db25b2581c29982ed88ae2cf216dc53316390a5e08b8193014616b42af85610a8614cc19e920916562c745868b3b08a60e4c320898f167a12e4aeb85db1431045e0c985090b5a150c2b0855f022e2c5c5938b33248a210c4208847240620ac90382972c0e2b6a14bc29716ae1b54329920922c24ed41978ac315e2085418342978726245c1c68ac322ca2d6a08bc1932c0e00040c985ad0abe15842a18715014614cc28481d502d24b6428982db0c9a59446768297034e060470b8929108218cc4108117154d0a5e5708323052d0b6e22c870f16122c945718acd07be490c35386bd0646057413a84ed25190a5e5858ae1159659a455941d580021c5419e9209131e1934aeb8ced03020c9c9538871172a237a0c9c0a30a66075459f81d5052e064c05185331a1e14242d6855d05b62c5c421965107be2b0c554840116a10b6e59395ed162d0a760c18f0883ab075414b8193014614cc28487430b5a150c2ae8b25167a2c543578e170eaa22644078aa6852f0a5c5af429986d60e6214bc0a30a662d040c985ad0aba150c0ea82990a122ca458c92450eaa22644078aaa83ab4bac0c9c0a3052e14cc2d681d5053a2cfc00085ad03aa0a7429985750a122874926864f2ca209c40c9815d15e21c640c0881f14dd064e56186471666064c4a8961307410a7629985750a8618ec118c167249a59441188743166108c6000825f0c9e14243a18b25154e2b043578325262618cc1088bed0fe6225c44a8aef0f76208438c8231030205dc537837d062507565af8533168214cc2d685750a8614245ae8b3516524934b28825f1556075456293130c6608445f68897112a05643dd88212b6a)) (q (ReplayFast.packedGroup 6 0x6e412d875283bb14cca768d0f051a08fc2ed877713ee0a4c05d81dd1186233c45e88d90d022622149ca2f152a29cc52c84a7151d0a361498261051a1b4c11f85ef0be2176c3bb863929da007c16b8377075201cc25a84cb0df21bf410d84470a6e0b3c29980bb0b3a1acc0dc8b270dce0e3454a8a7314b20fdc547438d8ea64ac44914293851a08fc2f7863929da547c14983a90b3e0f8a149c64d051a1b4c650853684c3013c02686d305de0982146c293051a0a4c027804d0da608fc26594a104c1077646a88c3119e232c46088bd0d5a0772149c23f29da0b5c2f883770752132ca508073003e1b4c1c686f901d20b3c1b4867d24920a4c16c43a9814616ba1bbd4ed12d2255c05142d78f120b5c676823f00420a342d194612ab50a36177828c85af1b4c11f85ef0be20b5c4a68377099652841ab89d886ef1b4c9cd82d7847e1be437d8789051b0134027869a847f0a343c48a57047e18e420a806926950a36335823f0b5e134c52b841b0c7210541c58027249508fe11f86390cc619ac26a84d30cda09bc14642c38372248a11fc66b047e53b4051428d804238041c5841e847f0d7c934423d8f1211541b441ff88d6131205bd16b0366195cad24097962a068c5844003881a000c45b83a909ae0b0c1a1833d0682160c22e82d706a60d3c1ab819107ba0b5c22e840d065e097c1a1833d0682160c1d485130d9608542ed84c1097a000c1ab88b709ae12dc04687350a860d4c4ee826f04e219340ff8509058609d4388871506ee1764210847708660e444aa8117089a04bc22c8097090a118441688290f82471427385ff0c0608f411f887b057a02dc352828d1fa1130632181c923710f76abd84bd039242f42cd904883ff103400183a9067a0d041ab88b709ae15ec0468e6880070b5c1a1833d068210342c182150752117438883ed069e0d5c12f832f098207fc23a8003099e054426e85ab25324b0c2ad8525097a2a741ee8116899f0fb420683a906ae0d0419e834f03fe11d400184ce8983117419e8341081a0b5c13a834f06ae0cbc21a85430ab6045c0ff8475258239a222ac23109aa134c4b143a988ba0b5c1f68353069e0d0c1a0833d0ad209c413793a52c0259742a183a9116e045c22a8b252c4e22dc3a4847488ab160c38881a30a16115458a8aa724860f7c4218401169d12f65aa81a3164511f60d38e8888ef196423b856727b511de1a181d12aca467a22ec34108ee103423e84bd08ee0b5c1f6834106ae0cbc569965d0006117426c854315a22b2c54c83df0c6624e44fc432d865a469a25ec4bd2a3e12f423b83ed06820d5c260960109b32b4c00b85aa899f015c73444c1897a13041ab84b6898315dcb0084d6897b0fb41a9834f04e209bc1d4855b06822b4c1a0847708fb1d2456c41ff8c9a07fa23bd62706822b6a232d62715b50b5e1a0833d05ae2b1a1d4c6cd075107fe8fa96210d0a07fa22ec5610b550b5e16b840d8d9a0fb41a9834f04e209bc1d4c09525b21ecc380815112f10b5e19e82d715da10341a9834f06860d04577874915d259749cf819106ef1b5432687152af617641bb85eb075222d42264435893e16a20c8c1fd032110361a7833d081a1a148fa8af0881b0cf41ab8341069e103448291d30f7a589c21a965d093e136c70c8a3a886b023451d440d86ae0cf41a782d715da2bc432992a52c4207fc01789fa85af0d0c19e8aaf067a2bbc32181c906a60d3c19e835715d654cc42f875702fe0b5a1f6c33d11d20d4c1a7834306820d5c1f688e51382103422e8435127e068c49a445d93c6068c4d54435842a072432182d70f7e46dc481953311f11036b13890b064627dc19186cd042a103436481c90c860b5c3df91b70b9a109e2ed80950e0110364e088ce87db0d0c12f840d07da2382206c34111c90fb64e0860711f90de691182ce860b0edc1fd93e107d90bae3858afa85b7167c2ce80a284af02544ba825685af0d8c1b4832f1b150a5e0269230851b0cb40964257864e4c1211bc3d50c720f947268857086a0dec2b191828463127c2d741b1864619c41098673060a1d540d841ff9942127a0eec5b30d8e27244f241d983920de2053c2e7014d06469c5863682cf0c8c0ae8bd482c7025436882f525a21c0426889788017034c212800a80f3005c03c849f024f1324266896280f3127c00b8079024e1c6c0b186df19da185c10d864b05ce1b7c1b4867d0526267c4e9843082c70ffc29f4127992609ac04d866b26be127a08bc2ed163901e624f8017099a13244b182c10cda167405d81630a66116c2838079022e117404a827d024d01e626684c90cda176c9658bf51a820c9403c41638d7e1c6c284853f2ca24934676864b02c6059c59e8b5d164a2c5443c8d5282cf176c25a87430d4e2b745628b5912fa480c19388892c4a0da20b1c34b28da0d9a093ca7128d9045e1a5836706ca0a3404a8a7126bd03d64c98256802f000c00b80f5018f167424f409b84d6265419f81d9151901e638d81630151005e24f80bb0b3a000c28480170a664bfc0938e1300f208c43eb8237052e1c6c23e819080f3026c03c8117018e0a5a08bce130161031e13d82e7055e324c12c8c0b0582141c349962c802f127c05d80791c26000c38d853f2ca207fc00b8283067232045d98157022e491c6fa40178176127c38d853f018e) (q (ReplayFast.packedGroup 6 0x2ea44ff41c5820e28441f88a0b2c4e283c1f18897240622a40e283ed13ee25f44fc943d110a09ca1f8d627141e041c50883f107ee0ff6b138a0f020e28443a1876d14190fde0838a1113ea589c50783e3111e455c4fc86e50e8627ec5068e4f24920c7a1f8c5e904e50fb60838a112c4e283c0259627141e041c508827304d627d4b138a0f07c6223c8ab810714220e9c4ac89f90dca27ec19d83670cd61bf41d443e3820e28441398107142228043a2809907c60c7417a823c87c7041c5088745007a026400e89fc820f589c5078a0107c6280cb2e8099020e597404c856913fe1934aee8a052ba61d541ef91d10a8653d436b9627141e1c2c504862b125a27f431c925b2782000c6ac89f713f6282c10a849a87c70f8c04c8a0108a6589c50786af2c0e27e436583ed141a39a49e0833d09621b5460185430ab6282c4ff86bb14090fb6b0389f90c9a589c507870b239a4f3c8b2825b13fe27ec4fb8a09148a27f41ec864904ea0854b2043e388f619345009627141e15dc290960713f20f8c9e7953513f60cbc00195a3063a17dc99492d887c7589c50781078e922832017c02f020d08f6017823c832700bc0c94257805e095a03cc02f00f1058e0178162824f00bc09341bd805e06f205dc02f01750f76017899a802f00bc00b43ad805e38521d3c02f0f110e960178bee843b00bc10e439f805e32aa1a3c02f11a10d160178790868700bc4bc42d5805e20ba145c02f0cd90a26017828a84cf00bc4b94261805e25ba10bc02f12d5076601791ea836300bc133415d805e25a203fc02f12ad01a6017896480cf00bc4b14065805e01fa031cd6f00ca161403180671fba3f9415c8ff080cf019c7c890b7194e42a2033c2bd057e437a032c0651ac21652032cb771f9d018e0888b6d05762e4a028c15d0361013e3778f40809b086c156404b8e8a0262017c02f00ca018c03380692906013410b83450e16014402588e501321d0c4818349003a4bac47e88eb11e218fc318804f0c9e240421e830d116623cc47c83d711ba176c47084590d5a0762027c3450c6216cc478871b115e012c4768a41094e238451b804f11ba23a423e832f1375085e1a2802f00ca018c033806909150136130802f068a0194031806700d20d0ca41402f842e0a241a388af00ca018c02681ad005d085eb038289068a22bc70f832f042e263c470809911ca23a410a8275181223e2144c3470a860d14457855b051223a4479851d02ba06c446e4289868e156c2b0855f13820d1414482d5115e239447e88f111da238441188f2868f12c44578051009611048ea832f2a3e19341a288ed120623a410b83ed0d4e2384676884d11d50d16b13890a86871d0c48142d5868e0b52144c6d9068a0a2216aca2b05aa0fc216ec65101e90a2614182dc809f013c0259614842f581c32689c10096019c1358343042d041e083828902c90e365a98b4f0e862d42063c59f018d0cb624a821a862f0cb424c92be84ab146c12a42d986f2289204cc2411696281c04c832715d20b6455d91650012498a04cc2411696581c5698a0715460e3432688f5061e2aec16c8ae9067a4f3c25889b7062e53d4964808d0132475ca6b8ba312ee19ec0528afc861f45948b0826b24a6498c04686d505e2475cb3842d984822d2cb038ad3140e2a8c1c689a7240e226cb13830f1691090645b962705b22ba4965824116910c7e193827d1cb1090655d8647154608443198a07063e0b6457487190e1a2c7c9898897111e1f04901889d073e2b4c36283370e620e947278b450b6607242e7887304820e4421683d70166110c58743a5940e4c4c44b87c11576084431981c504822d0c2d883a710e62bf42178857161d0e7e16c961315d10c7e55196270a860b64574831f111e2274965961315762b4c19b89a4846f007c2b782370ae50c7e5a4830f140d0b6655196271692281c18f82d915a6548c903889b061f4c4c58f42d9873e1b4c16c82e98e564b4400f821a85b30e7c174827b012a1b4c924933905b24b44429801f061d0e7eb13872913d90e36192962716910dde08092ae86e7051c482812505020ab217dc5af0b560beca50430b82ea1f82146c0f90252546414642d7876e35da167c3c326c90b0e1b9810f09850ace23f8120852f04cc9994293879a29f42e883ac851b12341d2423f82ae167437e951a843f08344aa41dd89ae12da0c9c1ab035201fa01ec52b25ad007612d801d047e007c01e86d10dea064c10f85ad0b5e14cc2ba41938c72193c1fe924c807b00f4a7683a90326007411f8777003e039c0ee859f0aba0a34aad8467011d0a361598961073e051c44041dd832600f414b8788832700f40ee853304b6007c0c985ad043f007411f81a901ce17bc2f88de083bb18e43bb803d0b4a2504486863904b600f42d28575043e00742d780e7047e06a44b0403d803a08fc31c801f0996135401e83e5043e14cc1cf89612796141418580e91aae08ba01ec01d047e17c42f784d5051a1be4265825b0eee53b40ee8cab007a33b492686510aea16ac00b80b883bb007411f85f10bde13540318de080431b34001893a803b53b40ee83a90f1208fca7681dd0752008400e9461054e0d74518425b8d9a193449d800319d9077611f85370a661ddc00f84b509961bd437c85a3043616748e98a8b04b659440ee425b8586) (ReplayFast.packedGroup 6 0x371c71880371c6a0f0c06e802d1c2204b401a805b005204043ec8dad1be605bc02381eb1b2101763a68797033d00de01d8dc7005a3844718805b1a52052c1e780371c86082c70681d91ab603a469e805d02520c4c26e405d8b6a11ec24984971c7e38b469b9371297d00de0a580dd00b6014c2db85b503f20f1401b8de5040601944f080e91ab634f4021803326ca020c09f874d01de04a201bc1f900b600dc09f89c5028a36b46b882910f021f4a01dc05b007638d41e7834700d2050472182031be6379495f85b100ba331c404403b81d6051c0168e111c62014c2db85b3078600ec6a480651be607941058203008e390c6f2815f006e2184433884900be1eb437980d3039a34f46ad8233285d00ee1e1814700b616d42d983d10792390c716815f293a2182016c149041200b41d2803b1922390c1e78e2d02560d7c6e3412b841200ec1d9805b0b6e16d42d985b1025635c40a2847b07320a7c4018de50f4607cc0e0412b9c6a38c42cb80dd029216d42d981cf1a7a04ac6ad8425101904ae02d85b7011204aca18847b04921f446f941cf83060712016ce3100b6014c2db85b5019603ac07280e91b8e356c69e8043010600cc0e78e35078600b43a7874d01de4a120e7c14900b634a40e7828d1ae1073e041805b00a6060c46680cf8f7a38fa016c0eb1b8e08240a48e3100b6165c0678df304d2076c95c802d004a00a40eb40cf83ce3794067829f1ae1033e0748d3d01ca356c0758dc700a6060c11d83531c4d016e029805b1c6a033c6f982c702920b1471381d31c520b446b881cf03ca07b40f48e431c12076407580e501d238c46e38d5b1a7a165c0c1823b84760c020e7c05b1c6a073c1e18e30839f0ad42db85b3019e37cc0e785b1058e0b443db88670f6a35c401a81d31c520524023805b1c6a014c3ae80cb074a390c37585e485a30b1c0678df3056a16dc2d985b1053e37940f3934283a7074ca0f8d7083a7016c71a83bf058e0b147138149019e37cc15a80530b6e16d42d9846d02621ff43fa87f10f6a20043c181cf03a607b40f482330476390c7048d5b1c1a03941e6928b1c5a36b41cb93470842031469e42cb877e04c2163d41f09dd0a462db85b10381057e2d985b10de207e41e385e4826316d42d8846d070d033e163924909d1016e02d80cf026237ca067c0cf1a5207ac0f3815f1c22379436f848d051d057e0f581ed02733844a508e42819f016c6b88035056a014c2db85b3027237cc02381cf0f5a057c6e382911ab6033c3a78e31077a0edc1e28e291c5a4d04721429185220ad42db85b3027237cc0e787af008e016c6b880350b6a3ff46d680f300220b26042843085230ad42db85b3027237cc0e787b7101616d4148415f856a16dc2d981391be6073c3db880b0b6a057c148c47b0926125c71f8e2d297e38c20afc2b50b6e16cc09c8df3039e1ebc023805b1ae200d42da815f1b5a03cc220414183fa01a209fc4971c5a0124029805d077652d209cc05b02630b1c27740f981ba38c202ec5b50b6611ec24b8e2d07760e6202dc05d00b6384469481eb01f1017615a8d290b6e16cc02e87ad039e03e66f982d10435017602d8e11056a014c4f4405b9a520b2c10d40538b6e16cc02d80531b8e04e409f81331ae238446c6805d056a0b1c223405d80a6371c0998d8d027235c409f8e11028238d40978d290519014e07c805306ee363409895271ae1014e07c80531c2204ec09a8d71120a3632029cdad00a601746b84123887a1d3202ec1311b1a04f471a80f91a52015604a831680a703e402e8d290b6a16cc091880300a636340a2847b012a0a441cc83831c59014e02a805300ba016c09785b70b6a16c409b80f71c6a10bc3d087ab0e9a1fc404380851ab634f4071948907e60e1471483cf0e420192091c05b088503e602d85b70b6616c415a80f91c6a04f409b81431ae2363470882c71be6073c3d787a3024503e615a805b0b6e16cc07c8d8d026204d46b88e110592111e6f981cf0f5e110e3d1842e8883004421ec087010a10ce6ad8431a6e634f2217c5b70b62048e14f8122859303e46c681351c2204c46b88d290592086a091c1c11bc903e615a805500a6016c2db85b50b66048c6ad842f01de040407c8dad1ae2021c09d80111c221ebc16381cf1be510be0978d29085d048e0978d2901c6048c217d3b723161234218412380ba016c09785b70b6a16cc015802302462edc07c80c3046635c4210813b1c220b1c1658df3039a1edc40583971c5a0f2c10f893c885b277c282861907d654d42b9442bac4e4b8c28089cf137e443220fc1f5298910360fa860087fb15142b78e1c87ef02ec2d5434389ca05d453b415d80fe127c0ae426da25a031c47341cb803a2d8467640f583961ed437940bd868602f413684a101e90fc622985b30d8e2b9a1f6c68529b10f76173961b05a61b7ca424015802a192c1ee43e3874e19ac2d7827104de01fa1ebc45b0aae0b04283431586360c541ae89928723161c04c427384e20d0a0e2c1c50bb6041c50883f114161b041f689f72c4e283c1f1889724060e4413983fd0dc627e21c8c1c50bb6041c1f683fd14f507161f88a0b2c4e283c1f188972406041c50885cb038a09ce1c89627141e0f8c447810714220fb44fb864713ea18cc108870d07e2282c2d9886907ae227433c85430856))))) (q (q (q (ReplayFast.packedGroup 6 0xe1c6b883f308d238e471883fb1a7a2c0402e8dc6806338c40188d71000e16d42d883bd1a0e0e1423783fb1c7234f401d8e1100b6371c2cd80dd0b6a16c400383bd070a0fec69e83f3007200ac6c68045118e38241f493d91b59016e07383a2807716d42d88007077a0e141fd8d3d006235c4683846f1c7200ec6e380e70b4658ea01dc1570b6a16c400383bd070a0fec69e80311ae2341c2378e390056363406e803b1c860f4c11f820d0dfa52842708cd11c7e11ec2bb8d5b08522e944c3878a807703740ab85b50b62001c1de838507f634f40188d71007200ac6c6804500a616cc2ed803b0dc24fdc0f281ed03ee07cc6f98e091bca03a417388d7016d00ee1f9802b1b1a03c402280530b6e16d4a448d5b007602b49a280811b5a00440b787990ee6216a01dc02b1b1a03a4a3b8e090aee07dc0454031800e16d42d880311c860f041c283f31c620fec4c88d3c806338c40188e2d0b6216d4003803b070a0fcc0a88d2907f634f49a48dad2912086c6ad8c3f14d500c60a88d29269e086a003c03b000d00b60158d8d0b6e16cc0a8834513ae38444848df2800f00b46e380f9006235c401c87f100563634022805300be001c70481f503de384414f8de4800f00ac6c6804500a61fc401c805f03ca001c71a80311ae205440168dc70fea1e1440087f70b6a16cc718805b1ab603944f088d707a638b472183971b4207cc2108df31bca49ac124938b1b5a0ad414b405b800e38d40188d7102a200b46e387f90ed61fd44008039013e38b402d80e91a7a0fd4a3f8dac813f16d42d980b4806300e43f8802d1b8e001c71a87f70f321fd43c288010056363402280530b6e16d42d980f10e9a221c23d80a100be027c0308d5b1c12020c69e80e9006238441308e31079638b405ac425072d00c60158d8d28660ad40f881eb006237946f98bbb1c4d028601680f91b8d027e0158d8d110e11ec022805300be0184704809f1c4e07446d6816f1909027e072802b1b1a50cc15a80f1031a0afc7088df30492256c9c58e4303e63792030c1f503ee04e2003c02d1b8e1fc43c1802b1b1a12d40038d7101e211b408981871c6238e402ec597006f127c04c40078b6600ac6c687f51002027c71680390fe200b46e380371b5a1e143b887fd10920114029805d00e6053c708815f1c86018402f81f103d607d46f28df31c1206cc2e88a7d048e08cc1248e271ab6063400380b4813f12046d5406181aa491c69e405d80721fd40168dc7006e4d246d640378f0a00ac6c680450b6e16d474e80f708a212043a68e3f1c5a021c0428d5b296e34f2016c039007600dc02e8e3508da35c40a69349005a36b202ec03b0fe21fd401c802b1b1a011402985b70b6a017406580eb01c6039c02f8e091ab634f40fa81ef010638446f2874d053e03c46b8405d9c62055401d87f5100200e40158d8d0b6a16cc02d8e2d298e36ac1cb8e3f08f6108421285a10ae6356c98f916509ad016e3f887fd0056363402280530b620f2c46b81e500be037c7048d49040637cc6638de480770ef471840378fe21e0c3fb88170fea200401c802b1b1a01142db85b50b6600dc6b880f126a21d3401d8dad00b634f404180a1013e356ca7280e308420e5c71694431c7e38c422485770afa541c71a405b806e1fc43c1802b1b1a35c49a885b500721fd402285b701e21d3401d8047a9ae36b201dcd7102ee021c21940378fea00e40158d8d008a16dc2da936b01de03ec3a6843d1b5900b63fa802b1b1a01142db85b501ee048a015c02d00562e746b8402b80b600b401b8e3f005638a402985b3264211ec01d8803106636ac71684971c6a0efc23684c50afa38c201dc05b005a0ddc6d680f3005638a401c85b70b6a16c43fb82cb1c6a125c7168049076a00441c28087010a0fcc6ad83951a7900de0168147005638a402d85b30622241499087bd1c5a35c423d8e3507720a646368130805b371c02d89051ae200b471a9451008e36b2016c02d00b624146b8802b1c52014c1df846d02621fdc3f888330f0613149b0847b007500b6718805b005900ae02d8e31006e00ac6e3802d8b2e16140678e348057016c4829321255e040c016802b1c8500b602d932108f6051c01b89051ae200d40168e091c62037c2da85b30b6207dc1e2813f0bc638d4430857d100238fc1cc83111c5900de02d89051c6200b470485b30b6200dc99092af02060174425802b1c8607dc1e285e28057008c0158d2900c1017602d8037255e040c011802b26422414694805d1c8601861d6845f0872018414786db2a51017641b805b006e4c8423d89051ae200d40168e091c62037c02981f7027e38d43758b6a806f00dc02d89051ae236b46e3804782de071201bc05b120a35c401a802d1c1238c406f805306ee4a1ca2884db1b8e384471a847b0b2e07d41e18037107220dc3d48849118a479c148815f1c5a011c6f28e431be606cca55403b89b636b201bc4b500a636040ff849f1c7100b60168e110076371c01b805d08f60404a0f8d71030605bc0c38d3d1b5a38e40748ba68203371c7188e350b2e0f0c06e805b120a38d46e380531ae232fc71c849f1b0220d43cd893080bb00ec6e38e31006e38d42cb80dd00b6014c2db85b5028a35c401a812b1ab6010c09680ef020236b40b7808700b904b602d812c8257016c0a28d710076) (ReplayFast.packedGroup 6 0x1f8c40d87cd1076395c4558c9716d61084119847b10ed0156446804101c6014c1ae841106b605ec1a887e5130a011c0a381ad0b42276c281872f00aa28e456e82830629015660192630e7a21da029ca7f1cb605f475040499dc605dc7c740479eb605dc7574041808e3dbc75f818f14fe010444680e306ba0d6c1a8841102f61f9402a804920760f4c1e88b651ee6105c72b846d07f62bda024c88d01c63afc7b78041008e063c53f835d08220d6c0bd83510fca01541d9807d00a63f2409d80d700661bb4413919b046608d4024901700e2395202ac13b03ea035c032805520221d04115826480ab07ec1039017207608d4376882680a73dbc4468ebf031e29fc1ad817b06ba10440fa83510f1a1f92023cf6f1d7e063c53f8041111a04bc0a381531f9205ec02280f1008e047c3c5805306ba10342084053911a05545b283c32069011e446815516ca051c7e4807b08f611fc240903917563952020c10d013a063c53f888d02ee016c3f280411f920aec1ad817a8083043404e8177031e29fc023805316ca016c3f2888d01c60ad40a38125035a4c84011835d08f61cf4b0484110aba035c4ed80410e5e243a029c2b51b76014c02a8fc880a7016c3f28053057605ea02dc3511119014e1ad888c808f02740868db5021a02740c78a7f013a22341ae835b06a210440bd84050fc9010609e8577021a02740c78a7f111a05dc01a835d06b60d440d581a9082205ec3f281f50dde2e1415c95a72076405c2bf8f7280170edc005403b8a2e071201bc281055500c65e98b46805b0b34482402b840e540a008c20300d1001e0038e291a5216cc01b8e35079e004401a88fb1ae2054410d86cf0db61372008ce31005a371c06e80071c5200ac6c680530b6a00c469e80471c7e16140088d7101e2060c0cf87970f3a20043c2881b147a4fe4716847b0081004601d8010808f00c469e802d1b8e00dc71a80470b3a38e40c581c4808f00b46e38e310b360262018ce31005a371c00880071c5200c40708ba71c72164401b8e3528fe35c40c3802b1b1a03c406e805314ea1e5c3ce878510364fe4a19847b00b638b4020c371253a0e2421083f32b5251847214031802200b46e38e31005636346ad803b1ae203c402f80831a7a010471c81870061010601b8e351c62001c714802b1b1a103c5d383891c5a0104241847b1c7e16748ac4031805a371c6ad8e31000e38a40298a750f2e200401883b7013d00ee01b947f1c690046718802b1b1a36b407b80111ab6021c02f4011805a371c0158d8d1b5a38c406e80071c52004404080851a7a038401d80470a121644185945308f6016c716943f253a38fcadc85ab0685016e718802d1b8e014c53a8797100203740038e29006e38d41e7802b1b1a01142da85b3076e0b5c1cb81e500c210846688e09018a055c12582491745011e003805b1c5100ee003805d1c5100460168dc70056363407b80071c52011402985b70b6a00443cc803b1a7a0384044804700bb05d402dd4a31c71011e0168dc70056363471880dd033900ee0b8918e805b001c71480371c6a0f3c718802b1b1a011402985b70b6a055402d8dad01ee011c69e803301b20214008874d0ece01746ad80e300ca0794016875b1ae20edc01d94a880bb00ac6c680f700bd00b62da85b70056363402d8dad01ee011c69e8033008a021400887af1c6203640038e29006e38d41e7805300ea07943ad802d078a390a023c0371c6a001c71483cf073e011c3908d70808f00dc71a805d000e38a4718802b008e363202ec0071c520f3c015805d1b19016e0038e29006e38d41e7802b1b1a016c02ec47b1712168471f84830061016e0158d8d000e38a4a938d711c62011e01880418b6a16cc758403b87e60e247164037806e371c718803b1ae200ac6c6804101ee011a020ce31006e371c01d8d7100ba356c071805b0082549c1648dac80b700ac6c6847f00b638fa020c14d0056363402285b70b6a01043c380110066543469e405d9c6200dc6e3803b1ae2053402e805f006634f4073950c80bf034c0038e290056363402280530b6e16d4008805f0f0e1084212811d1c5a11ec94e405d807635c40438047aa4e36b201dc0071c5200ac6c68045006a03c401d8e3f00ba11ec240805b1c5a356c94e80d30842017c0418087008e34f202fc5b70b6a254a02ec03b1c7e00ac6c680f1006a0f0c0038e29008a16dc2da85b3110e1f3c3c3878f1c5a004441d808100ba162471c94a51a7a020c0428d5b0bfa36b202ec0531b0207fc2cf8e38807700ac6c680f10786001c71485b50b6611fc2be88870a1e1f3c3c58e2d0712206c1f98bb51ab61bbc3758e111362390a01bce31078600ac6c680dd0b2e00ec6b880371c7e11fc02e4037896a001c714802b1b1a017c69e805d090238b401b846b0712103c71c403780563634078819b232a00dc71c405d805636340cd945d110e38e402e878e80bf060c0158d8d01e200d402280530b6e16d40cf87970f0a1d34443808300b6356a02ec4b500a620ec24f8d8080b7001c714802b1b1a11ec240943f1c5900ee718803b0b2e0f0c25a81c5033600ac6c680450b62127c71c818b02ea34f46d693c51c22542c47b88c71c1100ee2cb80dd07862c7c5bd8967000e38a40158d8d090200c689a8e2c800f16d42d88007006238d41df82cb070a)) (q (ReplayFast.packedGroup 6 0x4f2479480851fda0554008886507661fec7554085878e179a041c13b01e20af40418b47010a42e40fc82e50fb61df408a943510a2148c0c79013183a0104a85938d0f4d02161a390b30ede35ba041c6ed0dde42e41a390b28103020401cc0950071020601b835d06be0d5c156869500f624ec540407b86ba0d7c3458347146101561ae835f06ae0152030d6271585017eb138af080930d7415a835f06ae0dcc0248ba280b709ac1af81b706ba0d7c1ab805b00aa0cc202dc35d06be0d5c557833715e601569e982ac808f011c0a38032808f0d5c1af804700930d741af9592808f2e640238f8d057a3d62023c2bb05723d52020ca69010900fe955808e80730d748fa4037835200ce1ae835f04de003a016c6a10d2a12b449940258836296a011c22514a61d0c51a400f8f6604640149409006d003634387190e2a1c5c6dd801f00a900169b9800180023afc020941f1f9200140069017001e406406b81e900460d541a89021204e04d415e822d1369008e0008041000a003480b800f2032507c7e4902d057e08d4011809307ba0094448931e804b00fc55640238002003c0208005001a038c0608a8d1329003e0008041000a003480b80e3029a507c7e480451d7e00cc1ab835f00be020c09a81eb26d6008c06081b10766515406c9034801b038ca0f800d06ba0d5c12480c1004a029c3ec400d81c6053475f800d206e0174335400d8066507c7e480e3029a58c480c80d7206a15dc0228137078600344eb857f079a40bc8188481060a1084030400da06a406481d81f709c620fc1198421263d00160008041283e3f2475f900b133a0a9414d90112042003c002802d167208ac006902d04a21dd415a903503e203540998045006636eca2a83c3206e00e410d402d8492467a002c00f000201044ce829b20420a9480881f1201636eca0f8fc91d7e40d40168005206e086c01c901901ca07f412480c1288e009436e87d8807307c406a8133008a00cc1159455001a0edc1e2902d206240ec1288495052500b6000800f0082267414d9021054a4044805941f1f9204cc02282b5057640b4128802d004a00a498380c0805b000481a900b1d7e00cc3ec9297167240ec11583c510c5003e0008041133a0a6c81082a520223afc8058dbb283e3f240998045202e0af40079037043640d401683b3076e0ef4818902f092a0dc4a378086805b07c406a803328a9003e7e49017057a07c475f900b01aa04cc0228005206a06bc0f883c301ea17ec119919f2031001675f900b01aa3f240998045006610840079031086e40d481c808905650006023805b133a0d34000805b0722010402d883d043605440008005013e12544d9400580b601042038047107a086c342802d00f6000458d800508f6120c70e873528910016541899d058601241de8417007204d4022883d04360014769886f01b22be42488e1d01020bda002c135008a267406e8e9d0f160204a5e400180b62c6c41e804700820004308941f00f603dc09a80a11c8e2ce406d81f51506022c2d7840704361414056847b0922125470e809f084604741db80050f1502b60dc85751c39028602d8041107a0004308860b014215742d3832d0875028602d80a1086e16aa050c05b00022c6c020941f00f604d454180a12b36108402286110c1615dc4ce80470876027c2a183b7015a120412e80b5016e05c478a8039118e0d3c59c40b796362674769803301b221bc040922a816b05441e78666815b016c020941f00f604d407b8047065e0edc59a8b2b023a1e2c403949307360db41b792950cf1028602d883d008e022c020409fa0fe05c478b400180b620f402380410002022e2d58735043616ba000c05b0b56016c00085af00b6011c7238041107a101c10d8491182215d2000c05b107a000402d85aa810f0544a95405b808e0104071806100b60cfc70580c080c3382cb04405b81c6011c1aa8041029a0d445d0941f00c204d41ab96310aee016c043809f00d202b42ae8561086e022c1dc84810556028419d8262814301a4050834b040e02fc0ec94cf15f221740fa84c70dde4792056c0e300821694b1840a180d21c1472886f1178e33ba04fc08701c605341a8963106aa1684155854907a6081c43a408786a2021c34686950655022e87c817d1e2d02060f882a5010102261e1878b0f0a479c16780dd1da5021e6a6817d1c79021685a808394d23fbc15e90dc808f011c0208f0f02e241cc0be90f1054a21c402d835d17862a8454d4049a0f605c478a4047808e267402082a505362c6c04081f10092507c03d4081a08205c476c407b9d5e05c47e9405580aa28e2038c10f25b501a678e817d21fd01860348eae80bb0f4c4eb404981ee0aec09a82e10319011e02080e32c62011c438805b00ba28e4024827b29a60182034c17d1fd1018604a805480bb038c02e963080bf0d741af8ba080bb300c70580c280b7038cb18959b247203fa02acbf10e8601549c980cc80ab4e4c59f404980920e9c0b64053819a2cfa024c6e10e86598c51a4047a83e010644680e30082014c1ae835b06a210440bd87e5130a011c0a381ad00aa0ad415c812526420124011810327561cf40609609049e157418d89db0e5e28e202ac88d0082038c029835d08220d6c0bd83510fca26140238147035a15dc0fa805516ca1bbc0a182e30fbe) (ReplayFast.packedGroup 6 0x3c056947f096d02c6422885705fa090a056c0c70119029e0078366814309fc5af409fa05a1014798406980d240da049c06505e206da022c0451a75023e1aa918c8117142499a801d010502261d392eb07c652841184085a33e5424acd408394b60712040c0170b5500c659f803b006101ee0e2826b001e09c40938aa915862d6c59982110c92020403d85090a6e296a040d50b0162551c299822725860dd203dd5d116a22c9c582952d0d560e040528d4280d72d442d88b3f007601ac58b8649006101ae01d8b3f16a22c9c2298b5b00d64e7c5af826d04f22c12035cb51096a2d6c5ab935d0bba28745fb8b04809b589c58b404bac4e0e9c1d4402b809602549d6802a8097007c369833f25ea086c3e1403d807201843a28021158900ae00f82ef0da64bd413d804d00e200aa01cc01f05ea00e402586d30079012e17a800f00720da401f894b004208cc1a5827d185d00e6007866b00e20c9c18e8021046617a401580390bd201ac56e4039864e17a411980710056003c17a802106960d9c1d396270072012c5784039863a0c9c2f4823300e200ac00782f500420d2c1b383a72c4e0cd4025824100f617a44f986470bb602044be803919f6269c2a587ee8103191c42c91b7227a228c4d38277194501ee03896270466304c015c2f5012a007c369827b00560de425d406b8bb601ac42c897d16b101ae89e89a715e500f613d804d25a100ae36982e88053003c0c24021807a018c2f485db2c0e1b348e9898f22ca589c083806b0e2200845a88adb15862d5c31686432216115c02983d90ace2c5a010c06b00c6041c01e83f30bb6581cb138323004201ac0158063020e0c8c1d38099007a149c1f991650bb6387c197898f2c4e00a2035c02b074e026401e8063020e149cb03898f22ca589c5578af1158e2bac31880390d5a21643a881a70e3d00f6326898f001e00f46768ade80c7003c335403dac0e1934007803d19da2b2201ec02b074e026401e82151c3e0cbcb13827504b62c1457f86ad0c56012611481c4807b00ac1d386cd23a6150c70f832f2c0e19348b2962701322ac45618aad157a1ab43158275020e4b041148ab9041e0f8201cc5db0bd224aa015c03904b61b348e985431c3e0cbcb03898f22ca589c00d802b15b62ab45648ac7159a1c2c20482150c6200f446d888f15a258742b38aca8057589c36691d304b6006c01c802b1c3e0cbc4c79165001e00a42ed82f506d2085c38294b901f900e6007831d0bed00ae12d8e1f065e581c36691d3131e4594007962705f20da418e801b005600a4010402b85f21b34213401b849a156c00d402980522ad45908ae3164e08543568546805300a45a88b0515e22b0c510961f134d00a6357802915fe2af45758631095d00a635789990c562ac42578ade80432b6c5648acd13322b52007c021005209bc17a802b036e007c024801104e200e40ae823710ae09ac3bb81e1001e589c031826f05ea00ac0db800f002209c40ae9627010214ea031c34b088a1c1495f815b02b2491c03181c5144601ac08840638696018c03d402b85ea0124008827104de057411b800f0106589c261870529d217bc015815b07160c7cabc40838c72003c008827104de057400f96270a760f941bd8419089a2454a86408187ca09ac00f85ef089a0dec70781b480b71c4443e40558286131a028c309191d011e0028db480871474028403f86c200441b140318e1e2a22014c01104e209bc0ae8d01001f00a4137805505ea00c40a8800e806300a400880468053015417a8049007209bc02d8031029604a4014810303860aba018c0830c9e016c17a801119aa020401f834f04e209bc02a803902ba09acb1386e1006202149c591671afe171c2f4952d19f20714596868f18d237a40218099003607e42cd870727ed00c6040803f00b60d3c138826f002200e417a815d0092007c135928b07de22343308a7b0061021600d8041808207143f58aac810700fc02d834f04e209bc02a801100720bd40ae804904d6589c2b980831c92522c1a491670109020601f805b069e09c41378055002200e417a815d009209ac3bb808122ce052cabb87772c4e08dc042c1c5013202e48d8920b0a5229a474d4083911a071201fc05b069e0044138826f05ea0574024801f1d164aacaae803f07aa197c2229149085a071c0e240818c72019c1e7955b12f501ee5638aad15b62a645668099130621fa02dc34f00aa0044138826f00720bd40ae804904d6589c0a28151098609cc46b844514ae0d24a3f950d288214148b389bf008251fc04c83fd13f10156008858704e209bc0ae8098809309c40b1403984e21f541a78038808f015c0e240398da6007c04a816305b100de31c8414802300dc1ae80eb06be0044b1884ee8023004401b835d01d60d7c1ab9627008e00e449d86952c620ab2023c26f06ba0d7c03d814d001d00e60df8c2119e2308a019c321153100c6222842d08550046008814d00650046008835f036d0046135803900aa016c1af835700220d748698081056a011c8b390a1039200dc03d8aed0062257419081a11a41011e1af803701d609bc4f694e30692055446b40118092020402d8047056a00dc1ae835f06ae06441b982a900f6020c7eb81eb039200447f983471fda1dbc7f5401182761bb417287db0fbe1df442588511f8a))) (q (q (ReplayFast.packedGroup 6 0x128c24982db0a8611ec2bb8b8f01b23cf4793838f01be05e409e80c31e86236c1ad804f17810366069842524ae20943bc40d7ac4e035401d855700163a4c2ae933f0946124c16d854308f615dc062806b01b62e3c06b8f4922223ebc2128179102a236c58440d7ac4e036c2bb847b05b6124c251855d00164cfc2ab8e930076031406c8c272242035c7da40dbac4e0b6c249803b1342030a06cd62701aa066c01d855d00164cfc16d8f27071e035e23680c2818b40dc7989031206a40bc1dc80d3084a031206ad62709260ea2061d627092612942af8b2716521d0c9688b2480ab0754583403b8aae589c01d400bac4e124c00583a8808f589c0618b5a8017589c16d855701aa002c04a810517160032005d62701aa0b6c0bd962701aa128c24982db08f615dc035851d1cae011c72a8b6500162e3c41b805481ab12742ab816906ee025418340cb8dde439a018d62700d6157c5af80c316b61ae42ab8543002e095c173805315e20d9c6498e97065e00c456140c3ac4e132c1d4806bac4e2aa4b1380110cd6176c2af92eb071a155c59f855d162e0f7c5af8d0f0a862c9c06188b92ca2210c200891880b7114c358805a807b00f4065874915b2071429480d5007a1d244d39207113601aa02bd5e10ace1b5402b40d58646071201ec0210079033e12f80030c0e48245aa40cbac0e00f62bb82330e3600f44f640c995c2025c56540c586d60322061c38d160a1f1459340bf967e113c5af40b18cd60f342e882012ce1028e1d7866a8127083433b409194a24dcc06d408dac4e2d6a00ac3ff002900be79680c71e5500b693d8004802b005422d8557005e00b4061808d095606f421a8011035606a41a8866b079a275c5be89930cba4f243eb408d8aae00bc06180150aae12ac0468435007e00440d581a9043e19aa046c02f002a155c21a80c32a4e0d5499682ac805f00542ab845b2322141c017849e805b00542ab9627005a464416a828906a2028a016c02d002a2042016c1610aae589c00a80a326d6030c0d581a9095606dc0498327073a08740474015802a483c016802f80220b02016c5570b55005600a83270b46023400ac4c90aae116c0de80150dae493c952914f0756514452e80be802b155c0de84c908b6031409383d7018612cc00a83ab228602c404a8091005e0ada00ac557024e0f5c06180c5099a13249d38717002a184404a920f2a860ec415b85a302ca0a2c04885ed01da00b2062c6db018a133426481270582483c2d1828b26be0da2062c4950db6133426484cb018a032c1a5834f12020f5cb38807524d60336145820105b9032e09383670b460b0490740c5892a1b6c26484cb069a0d6406289cb12020f5c1298d2f2ce1031614d835b069a12540e284cb0aae033406580c4819b0d649d3954307ad032e4f591b1022214d427b8e531752108c03c8acf152103264029492818b41bc14e8fa681870ddca2884348183070c12287b2817f157c1fc4057a4c615a432c83eb2aca06f402b93da816b12a457b405985620d6c1574029811a00a4118891d011a00944c9827d063200a411893bf116e016425b40ad80fa01d43418065068a0322046c025297200a413e8993063219ac9df80950e3251fc15681572942546c17d8683011a29c433b408d839614fa042c2f305e2019203dd527123d01ae4a48b4e80b3016427a8bff19d9019e0b494e50122450c084816480af4a2c93d80771b25010631c8418806305fc2388302804f12f45764025838a005e135826f001e004400b802300620d3c1ac802700ae150c0468127004a054420380872cc652149a4811900ce105c58d809510e20f4c52d8a57001a141414382d3183e045c23a8a9900862b1a012c07b0022003c02b808d0046009c035812700620d641a7801704d609bc44691b128ca01042ad84fd015a00949c986b507da272a012c025010902b644681b717ad021612c8084808322342ba952f2c0e0ca490481df0a2e010203dc06b004600440078057011a009c0188359069e005c135826f0ab255dc03d8151029622340b4952f2c4e2ecc12680858236010203dc06b004609bc138806711ae0f4c186406b8022003c02b808d004e005c13584eb233e021400295772cc6093202bc057016e005c007966313d9015e00b80110b55009e138955d22da0f9c31c80170046009ca1084148063008c00b801100ae054403383cf07a6295c01880372ab900c60118011002e015ca3f899c8047005c0078011004616bc0464023802e003c00885a90af622da00bc0232c4e1ec400788b70046589c008800f015a02dc135849f024e005c29f8ac315522d7cadb8b3304da0844323804d16a218bc018402384d6008ca8496270022003c05680b713da004424f807905fa01ec58b4023816a589c0358011001e02b405b826b18160b544f5867500462d7c4f683ff002d02d6b138011001e02b4a85955d016a14cc62381dd013102d6008800f015a10fc13892ab2a16589c05b826b016a1c648f7818113da192c24f8079024e02e205ac011001e02b4b1380b70a1209ac4f6849f00f2049c5618b5f167e014c59983a112a101ae05a8011001e02b405b962700d627b205bc00323a901ae135826f001e004424f812702a2101c00b8b3300ce2b0c55483d304222d4452b862f0a0e01aa05ac01128fe127c00788b70022) (ReplayFast.packedGroup 6 0x2b82001c64d0005016e2d8805a81271c5c36982ef012a1db413d867d06f2104a013c027038501f619985f9235501de4a48ad50dca2a9203ac3a707ed007e00f82f525a201c40b184d100ea030420e406f8dba025438b82a0809f0c9c01f400980120c3a001c0110e76028c36686d70132144c02b8749164a000c5774011809e0044135806e809f0044135804e80df0044449865b2412300c03b807d1aaa3662027c0110cb654d490486692ce219ac1008a8c808b06c41b3401180221b6449d401180de47542ad80c70e7a482460180450c9a387c1b392b9009e0044049866a80df482402291d50cd64bf4601931f0ab6031c3268e1f0e7a013e037804f038901be55b8abf00c22ae45598ac10a9e147408340458c9a523470f80a300ae028c8ea855b008a150c326948d1c3e482439e8c0300de2abc55b8abf15722acc5568ac108b209d4353854f25f6122438e87e905fd01be904864d291a459c8ea855b018e300c8cf8107009f005c676804f00dd028e19e92a7064e264c011835f007d028656e84650e862b62048d627017d020eb1380a08103589c919406dac4e2462035d627071901a6b1380b880bb589c74b4057ac4e11d2029d62701510146b138a5a809f589c7154047ac4e088a022d627246900d6b138b328067589c5ab4031ac4e2aa2016d62716a1009e142959e8037055402e40038006006c5a3400380062b640138013154e0c8406740278b0609ac009401b8006148400d832f24121abc229870b15b2009c13a957d154e22541ed401b8a421abc56c827508162a9a001c00304ea2b62005d62713d9000e00186af08a62d74361816d001628b4191852f2261002e5ae816d189a0712001c743126e1d2445b80030ab602dc005400380361d2445b81a309721af4019800280371d0c49b40038d5e114c385864d0036150c2b085f50cde0fc460c9209065e000c8988ced0a562fca00dc64d0d5e475405b832f19da44c4295851517e5004e00596270c9a33b4b2e8b5b164e2ccc0168013162e0cf425892090ab6006c5ab854f167d00b6b13960708e9004eb13889f15b619346768b050ac24e7c8f093c68017589c3268ced2cba581c0e2808300260cf425892091806156c16d8c81001600b40f1806f02e5004eb13864d19da020c0e296072cba144c05a8631006203240098b25159a2b8c35383231cea1c7c58e888f0ab6455c93189a70b0500c6b13965d1b0e1ba42b0808115ca015c0d5960f25160012009c6af0c9a33b4b0380b50c62597428981c507b200c436a92a5241255342a1832f05da24e45f292d300262baa018d627084219346769607016a59742898083038a028c01383930062156c16d816905da40c42a78bf080631abc0e2960724c647542c1832f109a2bbc2438ac6804f009c56b402f954e1d0c5554029ac4e02ba00cd6271472014c3a18bf080170cec10c8017112211e433540078abe15742ab8031001a4bac0059627002e0b6c2a1891908e61474016806f000e2d7458a899301624a9c25f833515dd001e28e802d002e1a9c3a18b19000e05a451c802f203208e4798400787be1474555880f112e0bac1938325000d002e97580310abe15740058b150e862c62005d6270062155c2af92eb08e6003448c800b01660cbc2a183df003200a43a18023005f147451c8af306460854338830280532d740118bf115de0c8c1514023864e00a200cd62708e60f7c28e8919065e005c16d854306a20d544c9838d0c5624e400c874315de09f448f95270631006600b866b15e654dc19c9297040a0dfa005d2eb001a00c4005855f0aba155c23d9627002e0b6c2a1857708e6147401680451e7a00bc00c8f39012204cc0d287970f0a04842b582b51e620d2c95880288033589c16d819b0b420d441aa838f1e9a01b47a18f410786037c19286ef03ea23fc90f4011a63e16ba006d62700461684018855f0aba0b6c2ab92eb0ca2006401a800d146e05a2006d62705b6157401185570abe00c42d092eb0ca2006401a847b001a15dc0d48011035628dc632866b05ba02ac1a883550f7215fc0348ba1018a1bbc5f84035a9ca001200cc51d0031008e018855f0aba155c2a192eb2ca2008c965818917ba0f643188473006a2d7451c8af30d4e065201ac74302da24e45774031ac4e00d40358023008e00c4975855d05b626542d7860f0922086c51a8a37267e0142023d6270abe2d7a018c32f0061008eb138c9300460ea2018d627002e157c035804700622d7c1b2832710a900d6b1392eb0abe00d40188adb12320cdc5af4035ac4e155c59f96270abe15742a18b17008e2d7c32286b90e6222848e288b9164d008e26684c9091e06c4897935f0cd5002ea0f800a803314c40118ced00321d0c644400b8016157c2ab803500761d0c5a0403bac4e2cfa01ac00b0aae4bac59e400bac4e128c249855d05b6155c2bb800b267e3a4c01d80d5028e039c00880d7009e40dc79890311ede40d480c8035027a36f40f281f703b240ea027d62701aa002c01d855d267e128c24982db0a8611ec2bb806b009e447c8908f4b1f6a034c0bc813d018643e446d835b01962f02027d62701aa002c00882db0aba4cfc251803b142a124c23d8577009e44947a68fb9219e0ee4068803502f204f487e835b21d61bbc20f404fac4e0354035800b0022066c01d855d267e)) (q (ReplayFast.packedGroup 5 0x3fc3498683004e19f2002c19b001a0c8423980190ce6059c28e90190f2a0d448108005013e065a00fc1c5001a00bc10983210c66028400f802308e6006428e91ff10d9008e00a959b0006144c03e8936803f07140cd800d005e084c190815902d2535c43695d10fda01543ca85312265007600080250146264cb09801b064e09f418c808f00f5000600e823d064e0e9c00e80a7005600841a580010461007637e804a8037006c1184011802201843288031009a486c00780250bb64b2c023802901360714019863f00390046018804d2436003c04686b9004a176c11986470022017c0e2805d003e0b7c3f988a50076480c00a8035003a192c327803313ca000a00fc04d2436007c327801c803f020400a8090803b02340268ced0fce01ac12a803b002a00d420184b91701006e01183d300020d2c014836700f2055c2d581c5000e1372006c29515e5000600e800104d64b2c01480790b5652e400f8073038a003426e400184d652e43359651132a06a40d5932303260e8c00d81c5019a014454680010676019a00ec65109aa134c0d8866b25d602f400185e90dfa176c00e808b009e0e9c11780752596029c18e8543065e014c45388a1227a1d4403b894915d5007e1358231297219ac042877f003e17c403f401f84d608c4a5c8085259615dc4ca86390c1e08cc0148bf517ba01e42d587bd038a02ac29880a519623b4c7758ef51d1a06940fa8bd080230134007800b064e09f401181a9035619ac4c9808f015a0c6415589552792070c11080112a6d003e0228403009a486c1198047001e071419f84650062578c3f4802d00b600d4368801e809f015c007832f009a486c20184cb006a0714027805f00ba05ac01d871700c60d2c369821b0125018e007804d2436015c20184cb006a0714027805f00620cfc23295e300c61fa2027c00f0676011601c8060801f003c17a804e801f0bd402b803f021e011400789bd014d011602f802b08ca00fc18e8057021e019403084d509a60e9c0224065806a269c3f4840300c7016c016405785ea015c197803f00ae013490d92f5064e1194199805e80af018c2f780570056119202bc04d24364b7401982f50e0a53a408585db25b6015c33c88a51142480c89e897d008e0714af1803080af00d4026921b0a86152c04180810132576c21a81932a4e1a0a026c0a32c0e008402b401184fa584c19392cb0046028c335800b002a06a40d58069015a17ac0324003809a000c58c874501321d0c58a83a70176007457a800f1612022410b83690bb60c744cc8b108007025404c80110682000a04ac04d0e92008458a400380062b2c19e8021012e) (q (ReplayFast.packedGroup 3 0x1ca404c800b0e8a003a001c04d243500060e28001002e19aa000c003004a00040094003800201ac0e28011000a01e435685b1003a0004006802f004a0b0400d85af0b5609ec1738c9307a6150c003806d008611ccadd80032512015401b81cb010e1a0a002c1c503360044356801d0002003401783210c6600942ed82c1000a1424063871f112e226438487952a7617040dd837d002a043400f819702b200641338058803f027405282a700a90056993819900aa0274020400583520044356801d0002009400f82e7000a05a45eb80670bc2112c33e835107ba01bc6328ca4800b0b9c13d81c5005e001400a84630a0a) (ReplayFast.packedGroup 2 0x10006001c015800a8007000c0028007001600e45628b530d5a2b749658af304ea02640048071038a2aac59a8529101e225402d8b288013000c0028039158a2d4c356862b25962bcc17a8099007e0cbc55582130091001e01080a30132000c3a48aef007a2b0493180090389000e0018001000b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32029 : (runProg 6 (evenMask 217) (s32029,get4 s32029 0) p32029).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z230 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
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
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z5999 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6615 := (m.poolC false [33, 45] [60] 0 0 (by decide))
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
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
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
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h15 h64 h78 h79 h86 h90 h96 h104 h106 h114 h120
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s32029 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3642,Z7296,(R u1 Z4 1)⟩,⟨(R u68 Z1006 68),(R (R (R (R Z4741 u15 15) u78 78) u79 79) u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1945,Z5457,Z1945,Z1945⟩,⟨(R u53 Z2729 53),(R Z6428 u104 104),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z175,Z3840,(R Z7474 u104 104),Z175⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z4884 u78 78),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2198,Z5679,Z2198,Z2198⟩,⟨(R u57 Z2928 57),Z6713,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4110 u15 15) u79 79),Z7763,(R u65 Z424 65)⟩,⟨Z1470,(R (R Z4997 u15 15) u79 79),Z1470,Z1470⟩,⟨Z2344,Z5816,Z2344,Z2344⟩,⟨(R Z3100 u128 128),Z6844,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z662,Z4414,Z662,Z662⟩,⟨Z1729,(R (R Z5154 u86 86) u106 106),Z1729,Z1729⟩,⟨Z2461,Z6170,Z2461,Z2461⟩,⟨Z3418,Z7077,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3710,Z7349,(R u65 Z27 65)⟩,⟨(R Z1070 u86 86),(R Z4775 u78 78),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1977,Z5492,Z1977,Z1977⟩,⟨(R u117 Z2749 117),Z6518,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z237,Z3882,Z7579,Z237⟩,⟨(R u90 Z1329 90),(R (R (R Z4913 u15 15) u79 79) u86 86),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨Z2232,Z5718,Z2232,Z2232⟩,⟨(R u121 Z2944 121),Z6744,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z518 u15 15),(R (R Z4166 u86 86) u114 114),Z7823,(R Z518 u15 15)⟩,⟨Z1509,(R (R (R (R Z5015 u15 15) u79 79) u106 106) u114 114),Z1509,Z1509⟩,⟨Z2360,Z5866,Z2360,Z2360⟩,⟨(R Z3205 u128 128),Z6879,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R Z4563 u106 106),(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨Z1799,(R Z5191 u86 86),Z1799,Z1799⟩,⟨Z2487,Z6226,Z2487,Z2487⟩,⟨Z3488,(R Z7131 u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3737,Z7407,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1155,(R Z4841 u78 78),Z1155,Z1155⟩,⟨(R Z2028 u104 104),(R Z5548 u106 106),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u53 Z2818 53),Z6560,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z328 u79 79),(R (R Z4012 u78 78) u106 106),Z7623,(R Z328 u79 79)⟩,⟨Z1363,(R (R Z4934 u15 15) u79 79),Z1363,Z1363⟩,⟨Z2254,(R Z5754 u106 106),Z2254,Z2254⟩,⟨(R u57 Z3010 57),Z6776,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4246,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 Z1586 96),(R (R Z5035 u15 15) u79 79),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R (R Z2400 u78 78) u106 106),Z5998,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3263,Z6988,Z3263,Z3263⟩⟩,⟨⟨(R Z888 u26 26),(R Z4628 u114 114),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u4 Z1834 4),(R Z5274 u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2581,Z6298,Z2581,Z2581⟩,⟨Z3540,Z7168,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3793,Z7441,(R u68 Z159 68)⟩,⟨(R Z1205 u56 56),(R (R (R Z4862 u78 78) u106 106) u114 114),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u121 Z2126 121),Z5584,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u120 Z2898 120),(R Z6630 u104 104),(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4056 u15 15) u79 79),Z7707,(R u68 Z361 68)⟩,⟨(R (R Z1415 u26 26) u32 32),(R (R Z4968 u15 15) u79 79),(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨(R Z2294 u106 106),(R Z5780 u106 106),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3052,Z6813,Z3052,Z3052⟩⟩,⟨⟨Z644,Z4352,Z644,Z644⟩,⟨(R (R u96 Z1654 96) u128 128),(R Z5066 u86 86),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2435,(R Z6078 u104 104),Z2435,Z2435⟩,⟨Z3355,Z7056,Z3355,Z3355⟩⟩,⟨⟨Z968,Z4698,Z968,Z968⟩,⟨(R u117 Z1900 117),Z5312,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2681,Z6354,Z2681,Z2681⟩,⟨Z3586,(R Z7242 u104 104),Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3649,Z7302,(R u1 Z13 1)⟩,⟨(R u68 Z1013 68),(R (R (R (R Z4745 u15 15) u78 78) u79 79) u114 114),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1950,(R Z5470 u106 106),Z1950,Z1950⟩,⟨(R u53 Z2736 53),Z6453,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3862,Z7480,(R u65 Z202 65)⟩,⟨(R u121 Z1279 121),(R (R Z4892 u78 78) u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2215,Z5686,Z2215,Z2215⟩,⟨(R u121 Z2932 121),Z6727,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4115 u15 15) u79 79),(R Z7783 u104 104),(R u65 Z431 65)⟩,⟨Z1476,(R (R (R Z5002 u15 15) u79 79) u106 106),Z1476,Z1476⟩,⟨Z2348,(R Z5826 u114 114),Z2348,Z2348⟩,⟨Z3105,Z6849,Z3105,Z3105⟩⟩,⟨⟨Z666,Z4482,Z666,Z666⟩,⟨(R Z1760 u106 106),(R Z5163 u86 86),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2465,Z6190,Z2465,Z2465⟩,⟨Z3425,Z7084,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3718,Z7359,(R u65 Z31 65)⟩,⟨Z1087,(R Z4806 u78 78),Z1087,Z1087⟩,⟨Z1986,Z5506,Z1986,Z1986⟩,⟨Z2753,Z6537,Z2753,Z2753⟩⟩,⟨⟨Z250,Z3886,Z7585,Z250⟩,⟨(R u90 Z1335 90),(R (R (R Z4919 u15 15) u79 79) u86 86),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2236,Z5729,Z2236,Z2236⟩,⟨(R u57 Z2948 57),Z6754,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z543,(R Z4182 u86 86),Z7843,Z543⟩,⟨(R u96 Z1530 96),(R (R (R Z5020 u15 15) u79 79) u106 106),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2364,Z5914,Z2364,Z2364⟩,⟨Z3211,Z6908,Z3211,Z3211⟩⟩,⟨⟨(R u96 Z803 96),(R Z4570 u106 106),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1813,Z5219,Z1813,Z1813⟩,⟨(R Z2503 u128 128),Z6246,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3495,(R Z7139 u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3756,Z7418,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1161,(R Z4846 u78 78),Z1161,Z1161⟩,⟨Z2052,Z5557,Z2052,Z2052⟩,⟨(R u53 Z2822 53),Z6582,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z333 u79 79),(R Z4024 u78 78),(R Z7661 u104 104),(R Z333 u79 79)⟩,⟨Z1376,(R (R Z4954 u15 15) u79 79),Z1376,Z1376⟩,⟨Z2273,(R Z5759 u106 106),Z2273,Z2273⟩,⟨(R u57 Z3014 57),Z6783,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4314,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1597,(R (R Z5040 u15 15) u79 79),Z1597,Z1597⟩,⟨Z2404,Z6010,Z2404,Z2404⟩,⟨(R u64 Z3276 64),Z7012,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨Z935,(R Z4650 u114 114),Z935,Z935⟩,⟨(R u68 Z1848 68),Z5283,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2623,Z6310,Z2623,Z2623⟩,⟨Z3546,Z7184,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3801,Z7449,(R u68 Z163 68)⟩,⟨(R u96 Z1216 96),(R (R Z4867 u78 78) u106 106),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2147,Z5661,Z2147,Z2147⟩,⟨(R (R u120 (R Z2909 u104 104) 120) u128 128),Z6646,(R (R u120 (R Z2909 u104 104) 120) u128 128),(R (R u120 (R Z2909 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4068 u15 15) u79 79),(R Z7718 u104 104),(R u68 Z372 68)⟩,⟨(R u90 Z1424 90),(R (R Z4972 u15 15) u79 79),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2318,(R Z5787 u106 106),Z2318,Z2318⟩,⟨(R u64 Z3064 64),(R Z6823 u104 104),(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z4366,(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5095 u86 86),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2444,Z6110,Z2444,Z2444⟩,⟨Z3373,Z7060,Z3373,Z3373⟩⟩,⟨⟨(R u4 Z976 4),Z4708,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1909 117),(R Z5425 u114 114),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u120 Z2697 120),Z6370,(R u120 Z2697 120),(R u120 Z2697 120)⟩,⟨Z3593,Z7253,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3675,Z7316,(R u1 Z18 1)⟩,⟨(R u53 Z1027 53),(R (R (R Z4750 u15 15) u78 78) u79 79),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1969,Z5478,Z1969,Z1969⟩,⟨(R u117 Z2740 117),Z6493,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z212 65),Z3874,Z7514,(R u65 Z212 65)⟩,⟨(R u90 Z1317 90),(R Z4897 u78 78),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2221,Z5700,Z2221,Z2221⟩,⟨(R u121 Z2936 121),Z6735,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z461 u26 26),(R (R Z4120 u15 15) u79 79),Z7799,(R Z461 u26 26)⟩,⟨Z1487,(R (R (R Z5006 u15 15) u79 79) u114 114),Z1487,Z1487⟩,⟨Z2352,(R Z5838 u114 114),Z2352,Z2352⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6853,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z670,Z4506,Z670,Z670⟩,⟨Z1765,(R Z5171 u86 86),Z1765,Z1765⟩,⟨Z2469,Z6198,Z2469,Z2469⟩,⟨Z3445,Z7104,Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z35,Z3725,Z7379,Z35⟩,⟨Z1100,(R Z4812 u78 78),Z1100,Z1100⟩,⟨Z1995,Z5529,Z1995,Z1995⟩,⟨(R u53 Z2761 53),(R Z6545 u104 104),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R (R Z3978 u78 78) u86 86),(R Z7599 u104 104),(R (R Z280 u78 78) u86 86)⟩,⟨(R u90 Z1339 90),(R (R Z4925 u15 15) u79 79),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2240,Z5733,Z2240,Z2240⟩,⟨(R u57 Z2954 57),Z6764,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4206,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1564,(R (R Z5026 u15 15) u79 79),Z1564,Z1564⟩,⟨Z2368,Z5966,Z2368,Z2368⟩,⟨Z3237,Z6928,Z3237,Z3237⟩⟩,⟨⟨(R u1 Z819 1),(R Z4584 u106 106),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1817,Z5232,Z1817,Z1817⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6256,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3501,Z7149,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3778,Z7429,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1172,(R Z4851 u78 78),Z1172,Z1172⟩,⟨Z2083,Z5564,Z2083,Z2083⟩,⟨(R u120 (R u117 Z2836 117) 120),Z6594,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4038 u78 78),Z7678,(R u4 Z340 4)⟩,⟨Z1387,(R (R Z4958 u15 15) u79 79),Z1387,Z1387⟩,⟨Z2278,(R (R Z5768 u106 106) u114 114),Z2278,Z2278⟩,⟨(R u121 Z3028 121),Z6788,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4334,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 Z1635 96),(R (R (R Z5045 u15 15) u79 79) u114 114),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2413,Z6022,Z2413,Z2413⟩,⟨Z3331,Z7032,Z3331,Z3331⟩⟩,⟨⟨Z942,Z4668,Z942,Z942⟩,⟨(R u68 Z1860 68),Z5296,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2649,Z6322,Z2649,Z2649⟩,⟨Z3574,Z7197,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3808,(R Z7455 u104 104),(R u68 Z167 68)⟩,⟨(R u120 (R u96 Z1228 96) 120),(R Z4871 u78 78),(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨Z2157,(R (R Z5666 u106 106) u114 114),Z2157,Z2157⟩,⟨(R u57 Z2917 57),(R Z6664 u104 104),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4088 u15 15) u79 79),Z7737,(R u1 Z389 1)⟩,⟨(R u96 (R u90 Z1431 90) 96),(R (R Z4977 u15 15) u79 79),(R u96 (R u90 Z1431 90) 96),(R u96 (R u90 Z1431 90) 96)⟩,⟨Z2322,Z5794,Z2322,Z2322⟩,⟨Z3072,Z6831,Z3072,Z3072⟩⟩,⟨⟨Z654,(R Z4382 u106 106),Z654,Z654⟩,⟨(R u65 Z1689 65),(R Z5112 u86 86),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2451 u79 79),Z6129,(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨Z3382,Z7065,Z3382,Z3382⟩⟩,⟨⟨(R u4 Z984 4),Z4731,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1917 117),Z5430,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u120 Z2710 120),Z6406,(R u120 Z2710 120),(R u120 Z2710 120)⟩,⟨Z3613,Z7262,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3691,Z7339,(R u65 Z23 65)⟩,⟨(R u117 Z1064 117),(R (R (R Z4762 u78 78) u86 86) u114 114),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1973 u104 104),Z5483,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u117 Z2744 117),Z6502,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z219 65),Z3878,Z7542,(R u65 Z219 65)⟩,⟨(R u90 Z1325 90),(R (R (R Z4906 u15 15) u79 79) u86 86),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2225,(R Z5714 u106 106),Z2225,Z2225⟩,⟨(R u121 Z2940 121),Z6739,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4142 u86 86),Z7809,(R (R Z488 u78 78) u106 106)⟩,⟨Z1498,(R (R Z5011 u15 15) u79 79),Z1498,Z1498⟩,⟨Z2356,Z5846,Z2356,Z2356⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6869 u104 104),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z678,Z4552,Z678,Z678⟩,⟨Z1789,(R Z5184 u86 86),Z1789,Z1789⟩,⟨(R u64 Z2473 64),(R Z6210 u104 104),(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3470,Z7124,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3730,Z7392,(R u4 (R u1 Z39 1) 4)⟩,⟨Z1137,(R Z4823 u78 78),Z1137,Z1137⟩,⟨Z2023,(R Z5536 u114 114),Z2023,Z2023⟩,⟨(R u120 (R u117 Z2782 117) 120),Z6553,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R Z306 u15 15),(R Z4002 u78 78),Z7603,(R Z306 u15 15)⟩,⟨Z1346,(R (R Z4929 u15 15) u79 79),Z1346,Z1346⟩,⟨Z2245,Z5746,Z2245,Z2245⟩,⟨(R u57 Z3000 57),Z6769,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4230 u114 114),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 Z1580 96),(R (R (R Z5030 u15 15) u79 79) u114 114),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R (R Z2396 u78 78) u106 106),Z5982,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨(R Z3258 u128 128),Z6942,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u65 Z851 65),Z4604,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1827 4),Z5257,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6278,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3527,(R Z7159 u104 104),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3786,Z7436,(R u4 Z154 4)⟩,⟨Z1179,(R Z4857 u78 78),Z1179,Z1179⟩,⟨(R u57 Z2095 57),Z5570,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2846 117),Z6614,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4048 u78 78),Z7693,(R u4 Z347 4)⟩,⟨Z1391,(R (R Z4963 u15 15) u79 79),Z1391,Z1391⟩,⟨(R Z2290 u106 106),(R Z5773 u106 106),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 Z3038 121),Z6802,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z599,Z4342,Z599,Z599⟩,⟨(R u96 Z1643 96),(R (R Z5050 u15 15) u79 79),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2429,Z6060,Z2429,Z2429⟩,⟨Z3341,Z7044,Z3341,Z3341⟩⟩,⟨⟨Z961,(R Z4686 u114 114),Z961,Z961⟩,⟨(R u53 Z1874 53),Z5305,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2665,Z6336,Z2665,Z2665⟩,⟨Z3581,(R Z7221 u104 104),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3833,Z7463,(R u68 Z171 68)⟩,⟨(R u57 Z1254 57),(R Z4880 u78 78),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2162,(R Z5671 u106 106),Z2162,Z2162⟩,⟨(R u57 Z2922 57),Z6678,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4100 u15 15) u79 79) u114 114),Z7750,(R u65 Z415 65)⟩,⟨(R u96 Z1439 96),(R (R Z4993 u15 15) u79 79),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2332,(R Z5805 u114 114),Z2332,Z2332⟩,⟨Z3092,Z6839,Z3092,Z3092⟩⟩,⟨⟨Z658,(R Z4398 u114 114),Z658,Z658⟩,⟨(R u65 Z1700 65),(R Z5137 u86 86),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2456,Z6150,Z2456,Z2456⟩,⟨Z3390,Z7072,Z3390,Z3390⟩⟩,⟨⟨(R u4 Z990 4),(R (R (R Z4736 u15 15) u78 78) u79 79),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1935,Z5451,Z1935,Z1935⟩,⟨(R u53 Z2724 53),Z6416,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3635,Z7283,Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3644,Z7297,(R u1 Z5 1)⟩,⟨(R u68 Z1008 68),(R (R (R Z4742 u15 15) u78 78) u79 79),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1946,Z5462,Z1946,Z1946⟩,⟨(R u53 Z2731 53),Z6430,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3854,(R Z7475 u104 104),(R u1 Z176 1)⟩,⟨(R u121 Z1274 121),(R Z4887 u78 78),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2207,Z5680,Z2207,Z2207⟩,⟨(R u57 Z2929 57),Z6716,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4112 u15 15) u79 79),Z7764,(R u65 Z427 65)⟩,⟨Z1471,(R (R Z4999 u15 15) u79 79),Z1471,Z1471⟩,⟨Z2345,(R Z5817 u114 114),Z2345,Z2345⟩,⟨(R Z3101 u128 128),Z6845,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z663,Z4416,Z663,Z663⟩,⟨Z1734,(R (R Z5155 u86 86) u106 106),Z1734,Z1734⟩,⟨(R u64 Z2462 64),Z6174,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3420,Z7078,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3712,(R Z7356 u104 104),(R u65 Z28 65)⟩,⟨Z1081,(R Z4777 u78 78),Z1081,Z1081⟩,⟨Z1982,Z5493,Z1982,Z1982⟩,⟨(R u117 Z2750 117),Z6522,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z243,Z3883,Z7580,Z243⟩,⟨(R u90 Z1330 90),(R (R (R Z4914 u15 15) u79 79) u86 86),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2233,Z5723,Z2233,Z2233⟩,⟨(R u121 Z2945 121),Z6745,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z535,(R Z4170 u86 86),Z7828,Z535⟩,⟨Z1510,(R (R (R Z5016 u15 15) u79 79) u106 106),Z1510,Z1510⟩,⟨Z2361,Z5867,Z2361,Z2361⟩,⟨(R Z3206 u128 128),Z6886,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),(R Z4564 u106 106),(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨Z1802,(R Z5192 u86 86),Z1802,Z1802⟩,⟨Z2493,Z6234,Z2493,Z2493⟩,⟨Z3489,Z7133,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3738,Z7408,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1156,(R Z4842 u78 78),Z1156,Z1156⟩,⟨Z2029,(R Z5549 u106 106),Z2029,Z2029⟩,⟨(R u53 Z2819 53),Z6561,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z329 u79 79),(R Z4016 u78 78),Z7627,(R Z329 u79 79)⟩,⟨Z1370,(R (R Z4935 u15 15) u79 79),Z1370,Z1370⟩,⟨Z2258,(R (R Z5755 u106 106) u114 114),Z2258,Z2258⟩,⟨(R u57 Z3011 57),Z6780,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4248,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 Z1588 96),(R (R (R Z5036 u15 15) u79 79) u114 114),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2401,Z5999,Z2401,Z2401⟩,⟨(R u64 Z3265 64),Z6997,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨(R (R Z913 u86 86) u114 114),Z4638,(R (R Z913 u86 86) u114 114),(R (R Z913 u86 86) u114 114)⟩,⟨(R u4 Z1836 4),(R Z5275 u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2582,Z6302,Z2582,Z2582⟩,⟨Z3542,Z7175,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3797,Z7445,(R u68 Z160 68)⟩,⟨(R (R Z1207 u32 32) u56 56),(R (R Z4863 u78 78) u106 106),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R u121 Z2128 121),Z5585,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R u120 (R Z2906 u104 104) 120) u128 128),Z6634,(R (R u120 (R Z2906 u104 104) 120) u128 128),(R (R u120 (R Z2906 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4062 u15 15) u79 79),Z7708,(R u68 Z365 68)⟩,⟨(R Z1419 u32 32),(R (R (R Z4969 u15 15) u79 79) u106 106),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2295,(R Z5781 u106 106),Z2295,Z2295⟩,⟨(R u64 Z3057 64),Z6814,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨Z645,Z4358,Z645,Z645⟩,⟨(R (R u96 Z1655 96) u128 128),(R Z5070 u86 86),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2438,Z6086,Z2438,Z2438⟩,⟨Z3357,Z7057,Z3357,Z3357⟩⟩,⟨⟨Z969,Z4700,Z969,Z969⟩,⟨(R u117 Z1903 117),Z5419,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2689 u56 56),Z6358,(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3587,Z7244,Z3587,Z3587⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3651,Z7303,(R u1 Z14 1)⟩,⟨(R u68 Z1015 68),(R (R (R Z4746 u15 15) u78 78) u79 79),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1957,(R Z5471 u106 106),Z1957,Z1957⟩,⟨(R u117 Z2737 117),Z6454,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z206 65),Z3866,Z7483,(R u65 Z206 65)⟩,⟨(R u121 Z1280 121),(R (R Z4893 u78 78) u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2216,Z5691,Z2216,Z2216⟩,⟨(R u121 Z2933 121),Z6732,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z436,(R (R Z4116 u15 15) u79 79),Z7787,Z436⟩,⟨Z1479,(R (R Z5003 u15 15) u79 79),Z1479,Z1479⟩,⟨Z2349,Z5830,Z2349,Z2349⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6850 u104 104),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z667,(R Z4490 u114 114),Z667,Z667⟩,⟨(R (R Z1762 u106 106) u114 114),(R Z5165 u86 86),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨(R u64 Z2466 64),Z6192,(R u64 Z2466 64),(R u64 Z2466 64)⟩,⟨Z3427,Z7096,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3719,Z7365,(R u65 Z32 65)⟩,⟨Z1088,(R Z4808 u78 78),Z1088,Z1088⟩,⟨Z1988,Z5507,Z1988,Z1988⟩,⟨(R u53 Z2758 53),Z6538,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z3892,Z7588,(R (R Z275 u78 78) u86 86)⟩,⟨(R u90 Z1336 90),(R (R (R Z4920 u15 15) u79 79) u86 86),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2237,Z5730,Z2237,Z2237⟩,⟨(R u57 Z2949 57),Z6755,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z544 u79 79),(R Z4186 u86 86),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u90 Z1533 90),(R (R Z5021 u15 15) u79 79),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2365,Z5954,Z2365,Z2365⟩,⟨(R u64 Z3216 64),Z6913,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R u96 Z804 96),(R Z4572 u106 106),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1814,Z5220,Z1814,Z1814⟩,⟨(R (R Z2504 u104 104) u128 128),Z6250,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3496,Z7141,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3763,Z7419,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1163,(R Z4847 u78 78),Z1163,Z1163⟩,⟨(R Z2053 u56 56),Z5558,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6585,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨Z334,(R (R Z4028 u78 78) u114 114),Z7663,Z334⟩,⟨Z1377,(R (R Z4955 u15 15) u79 79),Z1377,Z1377⟩,⟨Z2274,(R Z5761 u106 106),Z2274,Z2274⟩,⟨(R u57 Z3015 57),Z6784,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4322,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1605 u79 79),(R (R Z5041 u15 15) u79 79),(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨Z2407,Z6014,Z2407,Z2407⟩,⟨(R u64 (R Z3285 u56 56) 64),Z7018,(R u64 (R Z3285 u56 56) 64),(R u64 (R Z3285 u56 56) 64)⟩⟩,⟨⟨Z938,(R Z4652 u114 114),Z938,Z938⟩,⟨(R u68 Z1853 68),Z5284,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2634,Z6312,Z2634,Z2634⟩,⟨Z3547,Z7189,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3803,Z7450,(R u68 Z164 68)⟩,⟨(R u120 (R u96 Z1217 96) 120),(R Z4868 u78 78),(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨Z2149,(R Z5663 u106 106),Z2149,Z2149⟩,⟨(R (R u120 (R Z2910 u104 104) 120) u128 128),(R Z6654 u104 104),(R (R u120 (R Z2910 u104 104) 120) u128 128),(R (R u120 (R Z2910 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4076 u15 15) u79 79),(R Z7719 u104 104),(R u68 Z377 68)⟩,⟨(R u96 Z1425 96),(R (R (R Z4973 u15 15) u79 79) u114 114),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2319,(R Z5788 u106 106),Z2319,Z2319⟩,⟨(R u64 Z3069 64),Z6825,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z4368,(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R u1 Z1663 1),(R Z5099 u86 86),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2448,Z6118,Z2448,Z2448⟩,⟨Z3375,(R Z7062 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u4 Z978 4),Z4722,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1911 117),Z5426,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u120 Z2698 120),(R Z6378 u104 104),(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3594,(R Z7259 u104 104),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3677,Z7323,(R u65 Z20 65)⟩,⟨(R u53 Z1032 53),(R (R Z4753 u78 78) u86 86),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1970,Z5479,Z1970,Z1970⟩,⟨(R u117 Z2741 117),Z6494,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z213 65),Z3875,Z7523,(R u65 Z213 65)⟩,⟨(R u90 Z1319 90),(R Z4901 u78 78),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2222,Z5701,Z2222,Z2222⟩,⟨(R u121 Z2937 121),Z6736,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z462,(R Z4122 u86 86),(R Z7803 u104 104),Z462⟩,⟨Z1495,(R (R Z5007 u15 15) u79 79),Z1495,Z1495⟩,⟨Z2353,(R Z5841 u114 114),Z2353,Z2353⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6858,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z671,Z4510,Z671,Z671⟩,⟨Z1782,(R Z5176 u86 86),Z1782,Z1782⟩,⟨(R u64 Z2470 64),Z6200,(R u64 Z2470 64),(R u64 Z2470 64)⟩,⟨Z3446,Z7114,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3726,(R Z7383 u104 104),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1129,(R Z4815 u78 78),Z1129,Z1129⟩,⟨Z2014,Z5530,Z2014,Z2014⟩,⟨(R u53 Z2762 53),(R Z6546 u104 104),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z281,(R Z3982 u78 78),Z7600,Z281⟩,⟨(R u90 Z1340 90),(R (R Z4926 u15 15) u79 79),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2241,Z5737,Z2241,Z2241⟩,⟨(R u121 Z2973 121),Z6766,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4214 u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1566,(R (R Z5027 u15 15) u79 79),Z1566,Z1566⟩,⟨Z2376,Z5970,Z2376,Z2376⟩,⟨Z3254,Z6934,Z3254,Z3254⟩⟩,⟨⟨(R u65 Z840 65),(R Z4586 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1818,Z5234,Z1818,Z1818⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6258,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3503,Z7153,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3780,Z7430,(R u4 Z145 4)⟩,⟨Z1176,(R Z4852 u78 78),Z1176,Z1176⟩,⟨(R u57 Z2086 57),Z5565,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2843 117),Z6602,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4040 u78 78),Z7688,(R u4 Z341 4)⟩,⟨Z1388,(R (R Z4959 u15 15) u79 79),Z1388,Z1388⟩,⟨Z2285,(R Z5769 u106 106),Z2285,Z2285⟩,⟨(R u121 Z3029 121),Z6789,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4336,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 Z1637 96),(R (R (R Z5046 u15 15) u79 79) u114 114),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2415,Z6042,Z2415,Z2415⟩,⟨Z3335,Z7038,Z3335,Z3335⟩⟩,⟨⟨Z943,(R Z4674 u114 114),Z943,Z943⟩,⟨(R u68 Z1864 68),Z5297,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2658,(R Z6326 u104 104),Z2658,Z2658⟩,⟨Z3575,Z7198,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3809,Z7457,(R u68 Z168 68)⟩,⟨Z1235,(R Z4874 u78 78),Z1235,Z1235⟩,⟨Z2159,(R Z5667 u106 106),Z2159,Z2159⟩,⟨(R u57 Z2918 57),(R Z6666 u104 104),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4092 u15 15) u79 79),Z7743,(R u1 Z392 1)⟩,⟨(R u96 (R u90 Z1432 90) 96),(R (R Z4978 u15 15) u79 79),(R u96 (R u90 Z1432 90) 96),(R u96 (R u90 Z1432 90) 96)⟩,⟨Z2323,(R Z5796 u114 114),Z2323,Z2323⟩,⟨Z3076,Z6834,Z3076,Z3076⟩⟩,⟨⟨Z655,Z4386,Z655,Z655⟩,⟨(R u65 Z1692 65),(R Z5113 u86 86),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2452 u79 79),Z6130,(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3384,Z7069,Z3384,Z3384⟩⟩,⟨⟨(R u4 Z986 4),Z4732,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1924,Z5446,Z1924,Z1924⟩,⟨(R Z2716 u114 114),Z6409,(R Z2716 u114 114),(R Z2716 u114 114)⟩,⟨Z3620,Z7263,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3692,Z7343,(R u65 Z24 65)⟩,⟨(R u117 Z1065 117),(R (R Z4765 u78 78) u86 86),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z1974 u104 104),Z5485,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u117 Z2745 117),Z6508,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z225,Z3879,Z7574,Z225⟩,⟨(R u90 Z1326 90),(R (R (R Z4907 u15 15) u79 79) u86 86),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2226,(R Z5715 u106 106),Z2226,Z2226⟩,⟨(R u121 Z2941 121),Z6740,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z4150 u86 86) u106 106),Z7812,(R Z514 u15 15)⟩,⟨Z1499,(R (R (R Z5012 u15 15) u79 79) u106 106),Z1499,Z1499⟩,⟨Z2357,Z5852,Z2357,Z2357⟩,⟨Z3158,(R Z6870 u104 104),Z3158,Z3158⟩⟩,⟨⟨Z758,(R Z4558 u106 106),Z758,Z758⟩,⟨Z1790,(R Z5185 u86 86),Z1790,Z1790⟩,⟨(R u64 Z2474 64),Z6214,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3471,Z7125,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3732,Z7393,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1146,(R Z4824 u78 78),Z1146,Z1146⟩,⟨(R Z2024 u104 104),Z5540,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u117 Z2787 117),Z6554,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z310,(R Z4004 u78 78),Z7608,Z310⟩,⟨Z1347,(R (R Z4930 u15 15) u79 79),Z1347,Z1347⟩,⟨Z2247,Z5750,Z2247,Z2247⟩,⟨(R u57 Z3001 57),Z6770,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4232 u114 114),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 Z1581 96),(R (R Z5031 u15 15) u79 79),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R (R Z2397 u78 78) u106 106),Z5986,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨(R Z3259 u128 128),Z6967,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z864,Z4614,Z864,Z864⟩,⟨(R u4 Z1828 4),Z5261,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6280,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3531,Z7163,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3787,(R Z7438 u104 104),(R u4 Z155 4)⟩,⟨Z1180,(R Z4858 u78 78),Z1180,Z1180⟩,⟨(R u121 Z2121 121),Z5571,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2847 117),Z6615,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z351 4),(R (R (R Z4050 u15 15) u79 79) u86 86),(R Z7699 u104 104),(R u4 Z351 4)⟩,⟨Z1392,(R (R Z4964 u15 15) u79 79),Z1392,Z1392⟩,⟨(R Z2291 u106 106),(R (R Z5776 u106 106) u114 114),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u121 Z3039 121),Z6808,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z607,Z4344,Z607,Z607⟩,⟨(R u96 Z1644 96),(R (R Z5054 u15 15) u79 79),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2430,Z6061,Z2430,Z2430⟩,⟨Z3351,Z7049,Z3351,Z3351⟩⟩,⟨⟨Z964,(R Z4688 u114 114),Z964,Z964⟩,⟨(R u53 Z1877 53),Z5306,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2666,Z6338,Z2666,Z2666⟩,⟨Z3582,Z7223,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3835,Z7464,(R u68 Z172 68)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z4881 u78 78),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2189,Z5675,Z2189,Z2189⟩,⟨(R u57 Z2925 57),Z6682,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4101 u15 15) u79 79),(R Z7754 u104 104),(R u65 Z418 65)⟩,⟨Z1447,(R (R Z4994 u15 15) u79 79),Z1447,Z1447⟩,⟨Z2334,Z5809,Z2334,Z2334⟩,⟨Z3093,Z6840,Z3093,Z3093⟩⟩,⟨⟨Z659,(R Z4400 u114 114),Z659,Z659⟩,⟨Z1706,(R Z5145 u86 86),Z1706,Z1706⟩,⟨(R u64 Z2457 64),Z6154,(R u64 Z2457 64),(R u64 Z2457 64)⟩,⟨Z3412,Z7073,Z3412,Z3412⟩⟩,⟨⟨(R u68 Z999 68),(R (R (R Z4737 u15 15) u78 78) u79 79),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1937,Z5452,Z1937,Z1937⟩,⟨(R u53 Z2725 53),Z6418,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3637,Z7287,Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3645,Z7298,(R u1 Z7 1)⟩,⟨(R u68 Z1010 68),(R (R (R Z4743 u15 15) u78 78) u79 79),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1948,Z5463,Z1948,Z1948⟩,⟨(R u53 Z2732 53),Z6434,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3860,(R Z7476 u104 104),(R u1 Z180 1)⟩,⟨(R u121 Z1276 121),(R Z4888 u78 78),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2210,Z5684,Z2210,Z2210⟩,⟨(R u121 Z2930 121),Z6719,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4113 u15 15) u79 79),Z7772,(R u65 Z428 65)⟩,⟨Z1472,(R (R Z5000 u15 15) u79 79),Z1472,Z1472⟩,⟨Z2346,Z5821,Z2346,Z2346⟩,⟨(R Z3103 u128 128),Z6846,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z664,Z4418,Z664,Z664⟩,⟨Z1735,(R (R Z5156 u86 86) u106 106),Z1735,Z1735⟩,⟨Z2463,Z6182,Z2463,Z2463⟩,⟨Z3422,Z7079,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3713,Z7357,(R u65 Z29 65)⟩,⟨Z1082,(R Z4783 u78 78),Z1082,Z1082⟩,⟨Z1984,(R Z5497 u114 114),Z1984,Z1984⟩,⟨(R u117 Z2751 117),Z6526,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z248,Z3884,(R Z7582 u104 104),Z248⟩,⟨(R u90 Z1331 90),(R (R (R (R Z4915 u15 15) u79 79) u86 86) u114 114),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2234,Z5724,Z2234,Z2234⟩,⟨Z2946,Z6746,Z2946,Z2946⟩⟩,⟨⟨(R Z540 u79 79),(R Z4178 u86 86),(R Z7833 u104 104),(R Z540 u79 79)⟩,⟨Z1520,(R (R (R Z5018 u15 15) u79 79) u106 106),Z1520,Z1520⟩,⟨Z2362,Z5868,Z2362,Z2362⟩,⟨(R Z3207 u128 128),Z6893,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z4566 u106 106) u114 114),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1803,(R Z5212 u106 106),Z1803,Z1803⟩,⟨(R (R Z2501 u104 104) u128 128),Z6236,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3491,Z7134,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3739,Z7412,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1158,(R (R Z4843 u78 78) u114 114),Z1158,Z1158⟩,⟨Z2031,(R Z5550 u106 106),Z2031,Z2031⟩,⟨(R u53 Z2820 53),Z6570,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z330,(R Z4018 u78 78),Z7648,Z330⟩,⟨Z1373,(R (R Z4936 u15 15) u79 79),Z1373,Z1373⟩,⟨Z2264,(R Z5756 u106 106),Z2264,Z2264⟩,⟨(R u57 Z3012 57),Z6781,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4250,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1592,(R (R Z5037 u15 15) u79 79),Z1592,Z1592⟩,⟨Z2402,Z6002,Z2402,Z2402⟩,⟨(R u64 Z3267 64),Z7005,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨Z917,Z4642,Z917,Z917⟩,⟨(R u4 Z1837 4),(R Z5276 u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2585,Z6306,Z2585,Z2585⟩,⟨Z3543,Z7179,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3799,(R Z7447 u104 104),(R u68 Z161 68)⟩,⟨(R (R Z1208 u32 32) u56 56),(R (R Z4865 u78 78) u106 106),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨(R Z2131 u106 106),Z5586,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R (R u120 Z2907 120) u128 128),Z6638,(R (R u120 Z2907 120) u128 128),(R (R u120 Z2907 120) u128 128)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4064 u15 15) u79 79),Z7710,(R u68 Z366 68)⟩,⟨(R (R Z1420 u26 26) u32 32),(R (R Z4970 u15 15) u79 79),(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨Z2299,(R Z5782 u106 106),Z2299,Z2299⟩,⟨(R u64 Z3058 64),Z6816,(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4362,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R (R u96 Z1656 96) u128 128),(R Z5071 u86 86),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2439,Z6090,Z2439,Z2439⟩,⟨Z3359,Z7058,Z3359,Z3359⟩⟩,⟨⟨Z970,Z4702,Z970,Z970⟩,⟨(R u117 Z1905 117),Z5420,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2690,Z6361,Z2690,Z2690⟩,⟨Z3589,Z7245,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3671,Z7304,(R u1 Z15 1)⟩,⟨(R u68 Z1016 68),(R (R (R Z4748 u15 15) u78 78) u79 79),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1959,(R Z5472 u106 106),Z1959,Z1959⟩,⟨(R u117 Z2738 117),Z6462,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z207 65),Z3868,Z7484,(R u65 Z207 65)⟩,⟨(R u90 Z1315 90),(R Z4895 u78 78),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2219,Z5692,Z2219,Z2219⟩,⟨(R u121 Z2934 121),Z6733,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z440,(R (R Z4118 u15 15) u79 79),Z7791,Z440⟩,⟨Z1481,(R (R Z5004 u15 15) u79 79),Z1481,Z1481⟩,⟨Z2350,Z5831,Z2350,Z2350⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6851,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z668,Z4494,Z668,Z668⟩,⟨(R (R Z1763 u106 106) u114 114),(R Z5169 u86 86),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨Z2467,Z6193,Z2467,Z2467⟩,⟨Z3428,Z7098,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3721,Z7366,(R u65 Z33 65)⟩,⟨Z1090,(R Z4810 u78 78),Z1090,Z1090⟩,⟨Z1990,Z5508,Z1990,Z1990⟩,⟨(R u53 Z2759 53),Z6541,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z277 u86 86),Z3915,Z7589,(R Z277 u86 86)⟩,⟨(R u90 Z1337 90),(R (R Z4922 u15 15) u79 79),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2238,Z5731,Z2238,Z2238⟩,⟨(R u57 Z2951 57),Z6759,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z545 u79 79),Z4194,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u96 (R u90 Z1539 90) 96),(R (R Z5022 u15 15) u79 79),(R u96 (R u90 Z1539 90) 96),(R u96 (R u90 Z1539 90) 96)⟩,⟨Z2366,Z5958,Z2366,Z2366⟩,⟨(R u64 Z3219 64),Z6914,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z4578 u106 106),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1815,Z5228,Z1815,Z1815⟩,⟨(R (R Z2505 u104 104) u128 128),Z6253,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3498,Z7142,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3775,Z7423,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1165,(R Z4848 u78 78),Z1165,Z1165⟩,⟨(R Z2055 u56 56),Z5559,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u120 (R u117 Z2834 117) 120),Z6588,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4030 u78 78),(R Z7673 u104 104),(R u4 Z335 4)⟩,⟨Z1379,(R (R (R Z4956 u15 15) u79 79) u106 106),Z1379,Z1379⟩,⟨Z2275,(R Z5766 u106 106),Z2275,Z2275⟩,⟨(R u121 Z3026 121),Z6785,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4328,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 Z1633 96),(R (R (R Z5042 u15 15) u79 79) u114 114),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2409,Z6016,Z2409,Z2409⟩,⟨Z3317,(R Z7023 u104 104),Z3317,Z3317⟩⟩,⟨⟨Z940,Z4662,Z940,Z940⟩,⟨(R u68 Z1854 68),Z5289,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2635,Z6314,Z2635,Z2635⟩,⟨Z3548,Z7191,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3805,Z7451,(R u68 Z165 68)⟩,⟨(R u120 Z1218 120),(R Z4869 u78 78),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2151,(R Z5664 u106 106),Z2151,Z2151⟩,⟨(R (R u120 (R Z2911 u104 104) 120) u128 128),(R Z6658 u104 104),(R (R u120 (R Z2911 u104 104) 120) u128 128),(R (R u120 (R Z2911 u104 104) 120) u128 128)⟩⟩,⟨⟨(R Z384 u104 104),(R (R Z4080 u15 15) u79 79),Z7723,(R Z384 u104 104)⟩,⟨(R u96 Z1426 96),(R (R Z4974 u15 15) u79 79),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2320,Z5789,Z2320,Z2320⟩,⟨(R u64 Z3070 64),Z6829,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R Z651 u79 79),Z4374,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u1 Z1672 1),(R Z5100 u86 86),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2449 u79 79),Z6122,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3376,Z7063,Z3376,Z3376⟩⟩,⟨⟨(R u4 Z980 4),Z4726,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1913 117),Z5428,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u120 Z2699 120),Z6386,(R u120 Z2699 120),(R u120 Z2699 120)⟩,⟨Z3595,Z7260,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3689,Z7327,(R u65 Z21 65)⟩,⟨(R u53 Z1038 53),(R (R Z4754 u78 78) u86 86),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1971 u104 104),Z5480,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u117 Z2742 117),Z6498,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z214 65),Z3876,Z7535,(R u65 Z214 65)⟩,⟨(R u90 Z1320 90),(R Z4903 u78 78),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2223,Z5705,Z2223,Z2223⟩,⟨(R u121 Z2938 121),Z6737,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z464 u26 26),(R Z4130 u86 86),(R Z7804 u104 104),(R Z464 u26 26)⟩,⟨Z1496,(R (R Z5009 u15 15) u79 79),Z1496,Z1496⟩,⟨Z2354,(R Z5842 u114 114),Z2354,Z2354⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6859,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z672,Z4546,Z672,Z672⟩,⟨Z1787,(R Z5177 u86 86),Z1787,Z1787⟩,⟨(R u64 Z2471 64),Z6202,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3456,Z7119,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3727,(R Z7384 u104 104),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1134,(R Z4819 u78 78),Z1134,Z1134⟩,⟨Z2018,Z5531,Z2018,Z2018⟩,⟨(R u53 Z2763 53),Z6549,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z302 u15 15),(R Z3990 u78 78),Z7601,(R Z302 u15 15)⟩,⟨Z1341,(R (R (R Z4927 u15 15) u79 79) u106 106),Z1341,Z1341⟩,⟨Z2242,(R Z5741 u114 114),Z2242,Z2242⟩,⟨(R u121 (R u90 Z2976 90) 121),Z6767,(R u121 (R u90 Z2976 90) 121),(R u121 (R u90 Z2976 90) 121)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4216 u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1568,(R (R Z5028 u15 15) u79 79),Z1568,Z1568⟩,⟨Z2377,Z5974,Z2377,Z2377⟩,⟨Z3256,Z6938,Z3256,Z3256⟩⟩,⟨⟨(R u65 Z843 65),(R Z4598 u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1822 4),Z5249,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6262,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3505,Z7154,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3782,Z7434,(R u4 Z149 4)⟩,⟨Z1177,(R (R Z4853 u78 78) u114 114),Z1177,Z1177⟩,⟨(R u57 Z2089 57),(R Z5566 u114 114),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2844 117),(R Z6606 u104 104),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4044 u78 78),Z7689,(R u4 Z345 4)⟩,⟨Z1389,(R (R (R Z4960 u15 15) u79 79) u114 114),Z1389,Z1389⟩,⟨Z2287,(R Z5771 u106 106),Z2287,Z2287⟩,⟨(R u121 Z3036 121),Z6790,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4338,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 Z1638 96),(R (R Z5048 u15 15) u79 79),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2418,Z6052,Z2418,Z2418⟩,⟨Z3337,Z7040,Z3337,Z3337⟩⟩,⟨⟨Z954,(R Z4676 u114 114),Z954,Z954⟩,⟨(R Z1865 u104 104),(R Z5301 u114 114),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2660,Z6330,Z2660,Z2660⟩,⟨Z3577,Z7217,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3823,Z7458,(R u68 Z169 68)⟩,⟨(R u57 Z1248 57),(R Z4875 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2160,(R Z5669 u106 106),Z2160,Z2160⟩,⟨(R u57 Z2920 57),Z6673,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4096 u15 15) u79 79),Z7744,(R u1 Z395 1)⟩,⟨(R u96 (R u90 Z1433 90) 96),(R (R Z4991 u15 15) u79 79),(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,⟨Z2325,Z5800,Z2325,Z2325⟩,⟨Z3086,Z6835,Z3086,Z3086⟩⟩,⟨⟨Z656,Z4390,Z656,Z656⟩,⟨(R u65 Z1694 65),(R Z5114 u86 86),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2453 u79 79),Z6138,(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨Z3385,Z7070,Z3385,Z3385⟩⟩,⟨⟨(R u4 Z987 4),(R (R (R (R Z4733 u15 15) u78 78) u79 79) u86 86),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1929,Z5447,Z1929,Z1929⟩,⟨(R u53 Z2722 53),Z6410,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3632,Z7268,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3696,Z7344,(R u65 Z25 65)⟩,⟨(R u117 Z1067 117),(R (R Z4766 u78 78) u86 86),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1975,(R Z5488 u114 114),Z1975,Z1975⟩,⟨(R u117 Z2747 117),(R Z6510 u104 104),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z228,Z3880,Z7576,Z228⟩,⟨(R u90 Z1327 90),(R (R (R Z4909 u15 15) u79 79) u86 86),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2228,(R Z5716 u106 106),Z2228,Z2228⟩,⟨(R u121 Z2942 121),(R Z6742 u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4158 u86 86),Z7813,(R Z515 u15 15)⟩,⟨Z1500,(R (R (R Z5013 u15 15) u79 79) u106 106),Z1500,Z1500⟩,⟨Z2358,(R Z5855 u114 114),Z2358,Z2358⟩,⟨(R u64 Z3174 64),Z6874,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R Z4561 u106 106),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z1793,(R Z5186 u86 86),Z1793,Z1793⟩,⟨Z2481,Z6218,Z2481,Z2481⟩,⟨Z3472,Z7126,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3733,Z7399,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1151,(R Z4825 u78 78),Z1151,Z1151⟩,⟨(R Z2026 u104 104),Z5541,(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨Z2806,Z6556,Z2806,Z2806⟩⟩,⟨⟨Z317,(R Z4008 u78 78),(R Z7618 u104 104),Z317⟩,⟨Z1349,(R (R (R Z4931 u15 15) u79 79) u114 114),Z1349,Z1349⟩,⟨Z2248,Z5751,Z2248,Z2248⟩,⟨(R u57 Z3002 57),Z6774,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4242,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 Z1583 96),(R (R Z5033 u15 15) u79 79),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R Z2398 u78 78),Z5989,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨(R Z3260 u128 128),Z6978,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z877,Z4616,Z877,Z877⟩,⟨(R u4 Z1831 4),Z5266,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6286,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3538,Z7164,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3789,Z7439,(R u4 Z156 4)⟩,⟨Z1181,(R (R Z4860 u78 78) u106 106),Z1181,Z1181⟩,⟨(R u121 Z2123 121),(R Z5575 u114 114),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2848 117),Z6618,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z352 4),(R (R (R Z4052 u15 15) u79 79) u86 86),Z7701,(R u4 Z352 4)⟩,⟨Z1393,(R (R Z4965 u15 15) u79 79),Z1393,Z1393⟩,⟨(R Z2292 u106 106),(R (R Z5777 u106 106) u114 114),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u121 Z3040 121),Z6809,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨Z609,(R Z4346 u114 114),Z609,Z609⟩,⟨(R u96 Z1646 96),(R (R Z5055 u15 15) u79 79),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2432,Z6062,Z2432,Z2432⟩,⟨Z3352,Z7053,Z3352,Z3352⟩⟩,⟨⟨Z966,(R Z4690 u114 114),Z966,Z966⟩,⟨(R u53 Z1879 53),Z5310,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2668,Z6340,Z2668,Z2668⟩,⟨Z3583,Z7224,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3837,Z7465,(R u68 Z173 68)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z4882 u78 78),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2194,Z5677,Z2194,Z2194⟩,⟨(R u57 Z2926 57),Z6690,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4104 u15 15) u79 79),(R Z7755 u104 104),(R u65 Z421 65)⟩,⟨Z1453,(R (R Z4995 u15 15) u79 79),Z1453,Z1453⟩,⟨Z2336,Z5810,Z2336,Z2336⟩,⟨Z3098,(R Z6842 u104 104),Z3098,Z3098⟩⟩,⟨⟨Z660,Z4402,Z660,Z660⟩,⟨Z1712,(R Z5146 u86 86),Z1712,Z1712⟩,⟨Z2459,Z6158,Z2459,Z2459⟩,⟨Z3413,Z7074,Z3413,Z3413⟩⟩,⟨⟨(R u68 Z1002 68),(R (R (R Z4739 u15 15) u78 78) u79 79),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1939,Z5453,Z1939,Z1939⟩,⟨(R u53 Z2726 53),Z6424,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3639,Z7294,Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3647,(R Z7301 u104 104),(R u1 Z12 1)⟩,⟨(R u68 Z1012 68),(R (R (R Z4744 u15 15) u78 78) u79 79),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1949,(R Z5466 u106 106),Z1949,Z1949⟩,⟨(R u53 Z2735 53),Z6450,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3861,Z7479,(R u1 Z186 1)⟩,⟨(R u121 Z1277 121),(R (R Z4891 u78 78) u114 114),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2212,Z5685,Z2212,Z2212⟩,⟨(R u121 Z2931 121),(R Z6725 u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4114 u15 15) u79 79),Z7778,(R u65 Z430 65)⟩,⟨Z1473,(R (R Z5001 u15 15) u79 79),Z1473,Z1473⟩,⟨Z2347,Z5822,Z2347,Z2347⟩,⟨(R Z3104 u128 128),Z6848,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z665,(R Z4474 u106 106),Z665,Z665⟩,⟨Z1736,(R Z5158 u86 86),Z1736,Z1736⟩,⟨(R u64 Z2464 64),Z6184,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3424,Z7080,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3716,Z7358,(R u65 Z30 65)⟩,⟨Z1084,(R Z4802 u78 78),Z1084,Z1084⟩,⟨Z1985,Z5501,Z1985,Z1985⟩,⟨(R u117 Z2752 117),Z6533,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z249,Z3885,Z7584,Z249⟩,⟨(R u90 Z1332 90),(R (R (R Z4918 u15 15) u79 79) u86 86),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨Z2235,Z5725,Z2235,Z2235⟩,⟨(R u57 Z2947 57),Z6751,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4180 u86 86),(R Z7834 u104 104),(R Z541 u79 79)⟩,⟨(R u96 (R u90 Z1527 90) 96),(R (R (R Z5019 u15 15) u79 79) u106 106),(R u96 (R u90 Z1527 90) 96),(R u96 (R u90 Z1527 90) 96)⟩,⟨Z2363,Z5872,Z2363,Z2363⟩,⟨(R Z3208 u128 128),Z6897,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R Z784 u32 32),(R (R Z4568 u106 106) u114 114),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1808,Z5215,Z1808,Z1808⟩,⟨(R Z2502 u104 104),Z6242,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3493,Z7138,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3741,Z7414,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1160,(R Z4844 u78 78),Z1160,Z1160⟩,⟨Z2032,Z5552,Z2032,Z2032⟩,⟨(R u53 Z2821 53),(R Z6578 u104 104),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z332 u79 79),(R Z4022 u78 78),Z7656,(R Z332 u79 79)⟩,⟨Z1375,(R (R Z4952 u15 15) u79 79),Z1375,Z1375⟩,⟨Z2267,(R Z5758 u106 106),Z2267,Z2267⟩,⟨(R u57 Z3013 57),Z6782,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4252,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1594,(R (R Z5039 u15 15) u79 79),Z1594,Z1594⟩,⟨Z2403,(R Z6006 u104 104),Z2403,Z2403⟩,⟨(R u64 Z3270 64),Z7011,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨Z922,Z4644,Z922,Z922⟩,⟨(R u4 Z1838 4),Z5282,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2613,Z6309,Z2613,Z2613⟩,⟨Z3545,Z7183,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3800,Z7448,(R u68 Z162 68)⟩,⟨(R u96 Z1213 96),(R (R Z4866 u78 78) u106 106),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2140,Z5656,Z2140,Z2140⟩,⟨(R u120 (R Z2908 u104 104) 120),Z6642,(R u120 (R Z2908 u104 104) 120),(R u120 (R Z2908 u104 104) 120)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4066 u15 15) u79 79),Z7714,(R u68 Z371 68)⟩,⟨(R u96 (R u90 Z1421 90) 96),(R (R Z4971 u15 15) u79 79),(R u96 (R u90 Z1421 90) 96),(R u96 (R u90 Z1421 90) 96)⟩,⟨Z2316,(R Z5786 u106 106),Z2316,Z2316⟩,⟨(R u64 Z3063 64),Z6821,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z4364,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5072 u86 86),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2441,Z6106,Z2441,Z2441⟩,⟨Z3372,Z7059,Z3372,Z3372⟩⟩,⟨⟨(R u4 Z973 4),Z4704,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1907 117),Z5424,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R Z2691 u56 56),Z6362,(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3591,Z7248,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3674,Z7309,(R u1 Z16 1)⟩,⟨Z1023,(R (R (R Z4749 u15 15) u78 78) u79 79),Z1023,Z1023⟩,⟨Z1968,Z5476,Z1968,Z1968⟩,⟨(R u117 Z2739 117),(R Z6470 u104 104),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z208 65),Z3873,Z7499,(R u65 Z208 65)⟩,⟨(R u90 Z1316 90),(R Z4896 u78 78),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2220,(R Z5697 u114 114),Z2220,Z2220⟩,⟨(R u121 Z2935 121),Z6734,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z453,(R (R Z4119 u15 15) u79 79),Z7792,Z453⟩,⟨Z1485,(R (R Z5005 u15 15) u79 79),Z1485,Z1485⟩,⟨Z2351,Z5837,Z2351,Z2351⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6852,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z669,Z4502,Z669,Z669⟩,⟨(R (R Z1764 u106 106) u114 114),(R Z5170 u86 86),(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨(R u64 Z2468 64),Z6194,(R u64 Z2468 64),(R u64 Z2468 64)⟩,⟨Z3430,Z7103,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3722,Z7373,(R u65 Z34 65)⟩,⟨Z1093,(R Z4811 u78 78),Z1093,Z1093⟩,⟨Z1992,Z5525,Z1992,Z1992⟩,⟨(R u53 Z2760 53),Z6542,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R (R (R Z3976 u15 15) u78 78) u79 79),Z7593,(R (R Z279 u78 78) u86 86)⟩,⟨(R u90 Z1338 90),(R (R Z4923 u15 15) u79 79),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2239,(R Z5732 u114 114),Z2239,Z2239⟩,⟨(R u57 Z2952 57),Z6760,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z546,Z4198,Z546,Z546⟩,⟨Z1553,(R (R (R Z5023 u15 15) u79 79) u114 114),Z1553,Z1553⟩,⟨Z2367,Z5962,Z2367,Z2367⟩,⟨(R u64 Z3221 64),Z6917,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4579 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1816,(R Z5229 u114 114),Z1816,Z1816⟩,⟨(R (R Z2506 u104 104) u128 128),Z6254,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3500,Z7148,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3776,(R Z7428 u104 104),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1167,(R Z4850 u78 78),Z1167,Z1167⟩,⟨(R Z2056 u56 56),Z5563,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u120 (R u117 Z2835 117) 120),Z6592,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4032 u78 78),(R Z7674 u104 104),(R u4 Z339 4)⟩,⟨Z1386,(R (R Z4957 u15 15) u79 79),Z1386,Z1386⟩,⟨Z2276,(R Z5767 u106 106),Z2276,Z2276⟩,⟨(R u121 Z3027 121),(R Z6787 u104 104),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4330 u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 Z1634 96),(R (R (R Z5044 u15 15) u79 79) u114 114),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2412,Z6018,Z2412,Z2412⟩,⟨Z3319,Z7027,Z3319,Z3319⟩⟩,⟨⟨Z941,Z4666,Z941,Z941⟩,⟨(R u68 Z1859 68),(R Z5292 u114 114),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2639,Z6318,Z2639,Z2639⟩,⟨Z3550,Z7193,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3806,Z7454,(R u68 Z166 68)⟩,⟨(R u120 (R u96 Z1226 96) 120),(R (R Z4870 u78 78) u114 114),(R u120 (R u96 Z1226 96) 120),(R u120 (R u96 Z1226 96) 120)⟩,⟨Z2154,(R Z5665 u106 106),Z2154,Z2154⟩,⟨(R u57 Z2916 57),(R Z6662 u104 104),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z387,(R (R (R Z4082 u15 15) u79 79) u106 106),Z7727,Z387⟩,⟨(R u96 Z1427 96),(R (R Z4976 u15 15) u79 79),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2321,Z5793,Z2321,Z2321⟩,⟨(R u64 Z3071 64),Z6830,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨Z653,Z4380,Z653,Z653⟩,⟨(R u1 Z1674 1),(R Z5108 u86 86),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2450 u79 79),Z6126,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3380,Z7064,Z3380,Z3380⟩⟩,⟨⟨(R u4 Z982 4),Z4730,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1914 117),Z5429,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u120 Z2709 120),Z6402,(R u120 Z2709 120),(R u120 Z2709 120)⟩,⟨Z3596,Z7261,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3690,Z7328,(R u65 Z22 65)⟩,⟨(R u117 Z1062 117),(R (R Z4761 u78 78) u86 86),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1972 u104 104),Z5481,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u117 Z2743 117),Z6500,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z218 65),Z3877,Z7541,(R u65 Z218 65)⟩,⟨(R u90 Z1322 90),(R (R (R Z4904 u15 15) u79 79) u86 86),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2224,Z5706,Z2224,Z2224⟩,⟨(R u121 Z2939 121),Z6738,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u90 Z469 90),(R Z4134 u86 86),Z7808,(R u90 Z469 90)⟩,⟨Z1497,(R (R Z5010 u15 15) u79 79),Z1497,Z1497⟩,⟨Z2355,Z5845,Z2355,Z2355⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6865,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z676,Z4548,Z676,Z676⟩,⟨Z1788,(R (R Z5182 u86 86) u114 114),Z1788,Z1788⟩,⟨Z2472,Z6206,Z2472,Z2472⟩,⟨Z3469,Z7123,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3729,Z7388,(R u4 (R u1 Z38 1) 4)⟩,⟨Z1135,(R (R Z4820 u78 78) u114 114),Z1135,Z1135⟩,⟨Z2021,Z5535,Z2021,Z2021⟩,⟨(R u120 (R u117 Z2781 117) 120),Z6550,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R Z303 u15 15),(R Z3994 u78 78),Z7602,(R Z303 u15 15)⟩,⟨Z1344,(R (R Z4928 u15 15) u79 79),Z1344,Z1344⟩,⟨Z2243,Z5745,Z2243,Z2243⟩,⟨(R u121 (R u90 Z2979 90) 121),Z6768,(R u121 (R u90 Z2979 90) 121),(R u121 (R u90 Z2979 90) 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4226,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1571,(R (R Z5029 u15 15) u79 79),Z1571,Z1571⟩,⟨Z2388,Z5978,Z2388,Z2388⟩,⟨Z3257,(R Z6940 u104 104),Z3257,Z3257⟩⟩,⟨⟨(R u65 Z849 65),(R Z4600 u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1825 4),Z5256,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6270 u104 104),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3506,(R Z7158 u104 104),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3784,Z7435,(R u4 Z152 4)⟩,⟨Z1178,(R Z4856 u78 78),Z1178,Z1178⟩,⟨(R u57 Z2093 57),Z5567,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u117 Z2845 117),Z6610,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4046 u78 78),Z7690,(R u4 Z346 4)⟩,⟨Z1390,(R (R Z4961 u15 15) u79 79),Z1390,Z1390⟩,⟨(R Z2289 u106 106),(R Z5772 u106 106),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u121 Z3037 121),Z6791,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4340,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 Z1640 96),(R (R Z5049 u15 15) u79 79),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2428,Z6054,Z2428,Z2428⟩,⟨Z3339,Z7042,Z3339,Z3339⟩⟩,⟨⟨Z958,(R Z4682 u114 114),Z958,Z958⟩,⟨Z1871,(R Z5302 u114 114),Z1871,Z1871⟩,⟨Z2661,Z6334,Z2661,Z2661⟩,⟨Z3578,Z7218,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3830,(R Z7462 u104 104),(R u68 Z170 68)⟩,⟨(R u57 Z1253 57),(R Z4876 u78 78),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2161,(R Z5670 u106 106),Z2161,Z2161⟩,⟨(R u57 Z2921 57),Z6674,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4097 u15 15) u79 79) u114 114),Z7746,(R u1 Z398 1)⟩,⟨(R u96 Z1438 96),(R (R (R Z4992 u15 15) u79 79) u106 106),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2330,Z5801,Z2330,Z2330⟩,⟨Z3087,Z6836,Z3087,Z3087⟩⟩,⟨⟨Z657,Z4394,Z657,Z657⟩,⟨(R u65 Z1698 65),(R Z5131 u86 86),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2454,(R Z6146 u104 104),Z2454,Z2454⟩,⟨Z3386,Z7071,Z3386,Z3386⟩⟩,⟨⟨(R u4 Z989 4),(R (R (R Z4734 u15 15) u78 78) u79 79),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1931,Z5449,Z1931,Z1931⟩,⟨(R u53 Z2723 53),Z6414,(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3633,(R Z7279 u104 104),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3707,Z7345,(R u65 Z26 65)⟩,⟨(R u117 Z1069 117),(R (R Z4767 u78 78) u86 86),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1976 u104 104),Z5489,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u117 Z2748 117),(R Z6512 u104 104),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z230,Z3881,Z7578,Z230⟩,⟨(R u90 Z1328 90),(R (R (R (R Z4911 u15 15) u79 79) u86 86) u106 106),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2230,Z5717,Z2230,Z2230⟩,⟨(R u121 Z2943 121),Z6743,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z517,(R Z4162 u86 86),(R Z7819 u104 104),Z517⟩,⟨Z1508,(R (R (R Z5014 u15 15) u79 79) u106 106),Z1508,Z1508⟩,⟨Z2359,(R Z5856 u114 114),Z2359,Z2359⟩,⟨Z3183,Z6878,Z3183,Z3183⟩⟩,⟨⟨(R Z780 u15 15),(R Z4562 u106 106),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1797,(R Z5190 u86 86),Z1797,Z1797⟩,⟨Z2484,Z6222,Z2484,Z2484⟩,⟨Z3475,Z7129,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3735,Z7400,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1153,(R (R Z4839 u78 78) u106 106),Z1153,Z1153⟩,⟨(R Z2027 u104 104),(R Z5544 u106 106),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u53 Z2817 53),Z6557,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z323,(R (R Z4010 u78 78) u106 106),(R Z7619 u104 104),Z323⟩,⟨Z1358,(R (R Z4932 u15 15) u79 79),Z1358,Z1358⟩,⟨Z2252,Z5752,Z2252,Z2252⟩,⟨(R u57 Z3003 57),Z6775,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4244,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 Z1584 96),(R (R Z5034 u15 15) u79 79),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R (R Z2399 u78 78) u106 106),Z5990,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨(R Z3261 u128 128),Z6982,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R Z885 u26 26),(R Z4626 u114 114),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u4 Z1833 4),Z5267,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2576,Z6294,Z2576,Z2576⟩,⟨Z3539,Z7167,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3792,Z7440,(R u4 Z158 4)⟩,⟨Z1182,(R (R Z4861 u78 78) u106 106),Z1182,Z1182⟩,⟨(R u121 Z2125 121),(R Z5576 u114 114),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u120 Z2892 120),Z6622,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4054 u15 15) u79 79),Z7702,(R u4 Z353 4)⟩,⟨Z1394,(R (R Z4967 u15 15) u79 79),Z1394,Z1394⟩,⟨Z2293,(R (R Z5778 u106 106) u114 114),Z2293,Z2293⟩,⟨(R u121 Z3041 121),Z6810,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R Z621 u15 15),Z4350,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u96 Z1649 96),(R (R Z5056 u15 15) u79 79),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2433,Z6070,Z2433,Z2433⟩,⟨Z3353,Z7055,Z3353,Z3353⟩⟩,⟨⟨Z967,(R Z4692 u114 114),Z967,Z967⟩,⟨(R u53 Z1885 53),Z5311,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2670,Z6342,Z2670,Z2670⟩,⟨Z3585,Z7238,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3839,Z7470,(R u68 Z174 68)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z4883 u78 78) u114 114),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2196,Z5678,Z2196,Z2196⟩,⟨(R u57 Z2927 57),Z6694,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4109 u15 15) u79 79),Z7759,(R u65 Z422 65)⟩,⟨Z1469,(R (R (R Z4996 u15 15) u79 79) u114 114),Z1469,Z1469⟩,⟨Z2342,Z5814,Z2342,Z2342⟩,⟨(R Z3099 u128 128),Z6843,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z661,Z4410,Z661,Z661⟩,⟨Z1718,(R Z5147 u86 86),Z1718,Z1718⟩,⟨(R u64 Z2460 64),Z6162,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3417,(R Z7076 u104 104),Z3417,Z3417⟩⟩,⟨⟨(R u68 Z1004 68),(R (R (R Z4740 u15 15) u78 78) u79 79),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1942,Z5456,Z1942,Z1942⟩,⟨(R u53 Z2728 53),(R Z6426 u104 104),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3641,Z7295,Z3641,Z3641⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32029 ok32029)
