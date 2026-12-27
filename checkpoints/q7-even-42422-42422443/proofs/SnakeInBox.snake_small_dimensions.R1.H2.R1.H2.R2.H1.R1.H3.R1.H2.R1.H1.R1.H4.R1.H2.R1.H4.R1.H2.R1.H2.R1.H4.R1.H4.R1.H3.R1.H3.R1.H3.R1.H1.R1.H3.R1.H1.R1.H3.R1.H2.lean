import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s36837 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 2056411) (lf 8560172037099036901396) (lf 155653)) (node (lf 123156108083344) (lf 1135009369739460666) (lf 123156108083344) (lf 123156108083344)) (node (lf 105016045559987) (lf 9371783754641110941742) (lf 105016045559987) (lf 105016045559987)) (node (lf 123709622493337) (lf 1022413881831981068) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 1384601) (lf 3178785) (lf 6936768496512700645414) (lf 1384601)) (node (lf 12416589993) (lf 1026943869403299936) (lf 12416589993) (lf 12416589993)) (node (lf 14161633475) (lf 9150503894947532996662) (lf 14161633475) (lf 14161633475)) (node (lf 1859683) (lf 1022418280818081818) (lf 1859683) (lf 1859683))) (node (node (lf 1187981) (lf 3440975) (lf 1187981) (lf 1187981)) (node (lf 97318524477583) (lf 16107044892) (lf 97318524477583) (lf 97318524477583)) (node (lf 6107521091) (lf 123159664394326) (lf 6107521091) (lf 6107521091)) (node (lf 9150666052579047833768) (lf 1130531062436134972) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 12416458905) (lf 229381) (lf 12416458905) (lf 12416458905)) (node (lf 99517816152213) (lf 12214255646) (lf 99517816152213) (lf 99517816152213)) (node (lf 14698586323) (lf 9298122900026426048596) (lf 14698586323) (lf 14698586323)) (node (lf 17114718383) (lf 5903633721598635327502) (lf 17114718383) (lf 17114718383)))) (node (node (node (lf 1335431) (lf 8523849841) (lf 7969714098252183502870) (lf 1335431)) (node (lf 55528357404707) (lf 15033491552) (lf 55528357404707) (lf 55528357404707)) (node (lf 68723570860085) (lf 8855473078959908634670) (lf 68723570860085) (lf 68723570860085)) (node (lf 14698504347) (lf 1130494775464869902) (lf 14698504347) (lf 14698504347))) (node (node (lf 13624369291) (lf 3457325) (lf 8560262135479863541828) (lf 13624369291)) (node (lf 11745452171) (lf 1117019160485757030) (lf 11745452171) (lf 11745452171)) (node (lf 125908377182403) (lf 123157785346106) (lf 125908377182403) (lf 125908377182403)) (node (lf 130307497435301) (lf 1130507970812559392) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 14161207443) (lf 3440987) (lf 14161207443) (lf 14161207443)) (node (lf 1450033) (lf 1026933971449659420) (lf 1450033) (lf 1450033)) (node (lf 15906480325) (lf 138553498501216) (lf 15906480325) (lf 15906480325)) (node (lf 1958115) (lf 7010402336126691033100) (lf 1958115) (lf 1958115))) (node (node (lf 981886983751221386) (lf 131948911755271) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 93696104730989123407855654) (lf 16643981342) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 64327135043605) (lf 9150621005030519259220) (lf 64327135043605) (lf 64327135043605)) (node (lf 974899) (lf 6493974567954688507918) (lf 974899) (lf 974899)))) (node (node (node (lf 1613957) (lf 3383707) (lf 6936696432321592819738) (lf 1613957)) (node (lf 1368103) (lf 954875280114745420) (lf 1368103) (lf 1368103)) (node (lf 1135011022429913260) (lf 136351522422836) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 6510190621) (lf 1022413882368851988) (lf 6510190621) (lf 6510190621))) (node (node (lf 918828891447050372) (lf 3424567) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 97318390292621) (lf 1008901980485435420) (lf 97318390292621) (lf 97318390292621)) (node (lf 98531217821732469624815622) (lf 9372026955618059157562) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1071984270166999206) (lf 1044959919126413348) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 954862087049461892) (lf 3506535) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1080961229026328720) (lf 1080981565829988380) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1695887) (lf 139654889193596) (lf 1695887) (lf 1695887)) (node (lf 7315693645) (lf 6493947545257412608012) (lf 7315693645) (lf 7315693645))) (node (node (lf 2214830093) (lf 11543830572) (lf 2214830093) (lf 2214830093)) (node (lf 855784546461073558) (lf 1117018059967332382) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14564384979) (lf 9298167939321234718810) (lf 14564384979) (lf 14564384979)) (node (lf 8389566565) (lf 7969849201842958352398) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 598033) (lf 3293455) (lf 6789194540624220913696) (lf 598033)) (node (lf 3288670247) (lf 1008922873824018516) (lf 3288670247) (lf 3288670247)) (node (lf 140200551866543) (lf 9372062981116543303732) (lf 140200551866543) (lf 140200551866543)) (node (lf 17114521807) (lf 792716004433461270) (lf 17114521807) (lf 17114521807))) (node (node (lf 7600842263877932630150) (lf 3547567) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8707655931444491223180) (lf 1080963973643681820) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7047028805) (lf 119860592590926) (lf 7047028805) (lf 7047028805)) (node (lf 108807751488355205487591464) (lf 1022424879364341808) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 2214797335) (lf 3539315) (lf 2214797335) (lf 2214797335)) (node (lf 12550824099) (lf 1117024657037197340) (lf 12550824099) (lf 12550824099)) (node (lf 16175079629) (lf 9298167931624653324364) (lf 16175079629) (lf 16175079629)) (node (lf 7584211023) (lf 6936768482219049484300) (lf 7584211023) (lf 7584211023))) (node (node (lf 10551816850933027127318) (lf 1026919680013271092) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 136901614280873) (lf 138550008840236) (lf 136901614280873) (lf 136901614280873)) (node (lf 66526963769429) (lf 9298276031209849946212) (lf 66526963769429) (lf 66526963769429)) (node (lf 8121032761) (lf 6789122476433113088020) (lf 8121032761) (lf 8121032761))))) (node (node (node (node (lf 155659) (lf 1024109) (lf 6789095455934860443670) (lf 155659)) (node (lf 123156108083344) (lf 13825515598) (lf 123156108083344) (lf 123156108083344)) (node (lf 103916399583387) (lf 123156980039726) (lf 103916399583387) (lf 103916399583387)) (node (lf 136904298930329) (lf 1022424876948422668) (lf 136904298930329) (lf 136904298930329))) (node (node (lf 1138699) (lf 3178789) (lf 7231970450385677025328) (lf 1138699)) (node (lf 3154485291) (lf 1144037459715145824) (lf 3154485291) (lf 3154485291)) (node (lf 55530236715075) (lf 9371900852629469298742) (lf 55530236715075) (lf 55530236715075)) (node (lf 1876195) (lf 1130507970409906202) (lf 1876195) (lf 1876195))) (node (node (lf 1204243) (lf 3408215) (lf 1204243) (lf 1204243)) (node (lf 105015105904807) (lf 954875276826345500) (lf 105015105904807) (lf 105015105904807)) (node (lf 13758980235) (lf 139652339056726) (lf 13758980235) (lf 13758980235)) (node (lf 892971) (lf 1022425980218163268) (lf 892971) (lf 892971))) (node (node (lf 32437673631771) (lf 112159112134684) (lf 32437673631771) (lf 32437673631771)) (node (lf 103915996881045) (lf 1008908577555300382) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430134467) (lf 9150566961834990714964) (lf 14430134467) (lf 14430134467)) (node (lf 7584161841) (lf 7010438366023221690382) (lf 7584161841) (lf 7584161841)))) (node (node (node (lf 1597579) (lf 8523751521) (lf 7969786155846221561878) (lf 1597579)) (node (lf 88255274378863047984037892) (lf 15436144742) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 33538661785629) (lf 9372080992216517935150) (lf 33538661785629) (lf 33538661785629)) (node (lf 8389402715) (lf 1022420479036063758) (lf 8389402715) (lf 8389402715))) (node (node (lf 42334217805837) (lf 3506479) (lf 42334217805837) (lf 42334217805837)) (node (lf 1417261) (lf 1144046255204073477) (lf 1417261) (lf 1417261)) (node (lf 8412634141899923931268) (lf 138550948364346) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1044961022799544484) (lf 1130512368859136032) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 1220629) (lf 3342685) (lf 1220629) (lf 1220629)) (node (lf 11215841098488869093392) (lf 963886874261880860) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1695823) (lf 136354743648356) (lf 1695823) (lf 1695823)) (node (lf 1859787) (lf 6493920523659648335884) (lf 1859787) (lf 1859787))) (node (node (lf 33537319477275) (lf 139646903238684) (lf 33537319477275) (lf 33537319477275)) (node (lf 101717107957911) (lf 981901273039798302) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311307415701) (lf 9372062998708729348180) (lf 119311307415701) (lf 119311307415701)) (node (lf 111830139851395718072385586) (lf 7231844330904412749838) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 319495) (lf 3260681) (lf 7969714100451206758426) (lf 319495)) (node (lf 88859811084653856798556166) (lf 1008918475643289676) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 34638576148511) (lf 8412670159695316156468) (lf 34638576148511) (lf 34638576148511)) (node (lf 8389304349) (lf 1022421578950361108) (lf 8389304349) (lf 8389304349))) (node (node (lf 43432789811215) (lf 3227961) (lf 43432789811215) (lf 43432789811215)) (node (lf 103915728511141) (lf 819754091852234780) (lf 103915728511141) (lf 103915728511141)) (node (lf 118211393151171) (lf 113263388508236) (lf 118211393151171) (lf 118211393151171)) (node (lf 62129454243941) (lf 1130504672680280102) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 84022336846697872777953286) (lf 3391851) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3691421747) (lf 1117012562409111580) (lf 3691421747) (lf 3691421747)) (node (lf 13893165199) (lf 8265096220299510841420) (lf 13893165199) (lf 13893165199)) (node (lf 16980517101) (lf 7969687071156861091852) (lf 16980517101) (lf 16980517101))) (node (node (lf 4093878293) (lf 1008900883457245228) (lf 4093878293) (lf 4093878293)) (node (lf 66524279136309) (lf 1144046255204073502) (lf 66524279136309) (lf 66524279136309)) (node (lf 14564384919) (lf 9372026973210245202010) (lf 14564384919) (lf 14564384919)) (node (lf 8523817079) (lf 6789077440436839301140) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 79791760605869320014184452) (lf 3277077) (lf 7010591498306157215776) (lf 79791760605869320014184452)) (node (lf 3825541157) (lf 1117009264881107028) (lf 3825541157) (lf 3825541157)) (node (lf 139650796044470) (lf 9297996782744185028662) (lf 139650796044470) (lf 139650796044470)) (node (lf 139653010899150) (lf 1022420479572934678) (lf 139653010899150) (lf 139653010899150))) (node (node (lf 1140973581) (lf 3260741) (lf 1140973581) (lf 1140973581)) (node (lf 1433647) (lf 1026922976333217820) (lf 1433647) (lf 1433647)) (node (lf 1646791) (lf 138552290541646) (lf 1646791) (lf 1646791)) (node (lf 136905372803303) (lf 1022420481854636088) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 3825410069) (lf 3219847) (lf 3825410069) (lf 3825410069)) (node (lf 33538930286629) (lf 1144050653250650140) (lf 33538930286629) (lf 33538930286629)) (node (lf 16175079569) (lf 9298276018015710412876) (lf 16175079569) (lf 16175079569)) (node (lf 7449927727) (lf 8560117989505461846028) (lf 7449927727) (lf 7449927727))) (node (node (lf 1318945) (lf 12214902838) (lf 1318945) (lf 1318945)) (node (lf 1116994424628740248) (lf 8855355984270085161004) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 103972048137830297584173080) (lf 9298276037806919712880) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 16712007896) (lf 7305631310497920057364) (lf 16712007896) (lf 16712007896))))) (node (node (node (node (lf 548899) (lf 139105000063164) (lf 7305604289999667413014) (lf 548899)) (node (lf 11476967587) (lf 14362386518) (lf 11476967587) (lf 11476967587)) (node (lf 9224227824150620029098) (lf 138550143057966) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9150562459341049888920) (lf 1022398488803180558) (lf 9150562459341049888920) (lf 9150562459341049888920))) (node (node (lf 9597722763) (lf 3309861) (lf 7969840217733447778360) (lf 9597722763)) (node (lf 3959775267) (lf 1117018059967332357) (lf 3959775267) (lf 3959775267)) (node (lf 55531042054213) (lf 8486529194683838267446) (lf 55531042054213) (lf 55531042054213)) (node (lf 1876069) (lf 1044959918455324698) (lf 1876069) (lf 1876069))) (node (node (lf 5570207763) (lf 3178841) (lf 5570207763) (lf 5570207763)) (node (lf 131403384938639) (lf 1026932871938015260) (lf 131403384938639) (lf 131403384938639)) (node (lf 14698504331) (lf 131956025983066) (lf 14698504331) (lf 14698504331)) (node (lf 811051) (lf 1022435875957178438) (lf 811051) (lf 811051))) (node (node (lf 32437673615379) (lf 117653515763717) (lf 32437673615379) (lf 32437673615379)) (node (lf 846776247694688404) (lf 1144016568389681182) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 8043744303020015894674) (lf 9298167936022699835476) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16175177905) (lf 5903651735997144842254) (lf 16175177905) (lf 16175177905)))) (node (node (node (lf 7158066364012550996100) (lf 8121098337) (lf 7010609507207108591638) (lf 7158066364012550996100)) (node (lf 125905692565667) (lf 16644104312) (lf 125905692565667) (lf 125905692565667)) (node (lf 103916399665325) (lf 102266661453876) (lf 103916399665325) (lf 103916399665325)) (node (lf 6107602973) (lf 1022435872199081998) (lf 6107602973) (lf 6107602973))) (node (node (lf 81000834017453136196747268) (lf 3244337) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 33538124849165) (lf 123151745007644) (lf 33538124849165) (lf 33538124849165)) (node (lf 1630279) (lf 8855401027962940342330) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118798918) (lf 1022408385884373028) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 83418980840614172431630340) (lf 3424613) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11216124826914660876304) (lf 1035944469373550620) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 12322920480632667160590) (lf 136354877866086) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1663147) (lf 7305577262904345001996) (lf 1663147) (lf 1663147))) (node (node (lf 1946378261) (lf 119855827861534) (lf 1946378261) (lf 1946378261)) (node (lf 105015642841255) (lf 1144030862041055262) (lf 105015642841255) (lf 105015642841255)) (node (lf 117112082825364) (lf 8486529212276024311894) (lf 117112082825364) (lf 117112082825364)) (node (lf 1859795) (lf 6936768483318561112078) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1368199) (lf 3195149) (lf 7969840201240773361690) (lf 1368199)) (node (lf 127005875364007) (lf 1117004866700378188) (lf 127005875364007) (lf 127005875364007)) (node (lf 69823216705567) (lf 8855464075059188760628) (lf 69823216705567) (lf 69823216705567)) (node (lf 15101288655) (lf 1022435872601735188) (lf 15101288655) (lf 15101288655))) (node (node (lf 81605370651179753903570950) (lf 3359035) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 130304812916909) (lf 981883680853491740) (lf 130304812916909) (lf 130304812916909)) (node (lf 8486430125394151096454) (lf 123158993305676) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66528037642343) (lf 1130507971215212582) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 118209782145171) (lf 3539307) (lf 118209782145171) (lf 118209782145171)) (node (lf 3959873587) (lf 1080987063388209180) (lf 3959873587) (lf 3959873587)) (node (lf 13893214353) (lf 9298113888429124780108) (lf 13893214353) (lf 13893214353)) (node (lf 15906676941) (lf 6936696424625011425292) (lf 15906676941) (lf 15906676941))) (node (node (lf 34636831121435) (lf 1008901983103090734) (lf 34636831121435) (lf 34636831121435)) (node (lf 94300641405253634983526424) (lf 102266124582956) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 118211661586583) (lf 8855464099248444571744) (lf 118211661586583) (lf 118211661586583)) (node (lf 8523800663) (lf 5903651739295679725588) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1646727) (lf 3211543) (lf 8560136014899087638560) (lf 1646727)) (node (lf 7046897705) (lf 1026938371845161046) (lf 7046897705) (lf 7046897705)) (node (lf 1597507) (lf 117659958689846) (lf 1597507) (lf 1597507)) (node (lf 794713) (lf 972859989528608790) (lf 794713) (lf 794713))) (node (node (lf 3288473613) (lf 3211591) (lf 3288473613) (lf 3288473613)) (node (lf 34637770711055) (lf 13690830876) (lf 34637770711055) (lf 34637770711055)) (node (lf 14564270277) (lf 123159530176596) (lf 14564270277) (lf 14564270277)) (node (lf 136904835899593) (lf 1022435875017654328) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 5973155865) (lf 3441023) (lf 5973155865) (lf 5973155865)) (node (lf 93091568025198314593337380) (lf 837765192095219742) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1080987069697327248) (lf 8855419053356566134862) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 16175194343) (lf 5534689832924518449166) (lf 16175194343) (lf 16175194343))) (node (node (lf 53328528793625) (lf 1008906381149601846) (lf 53328528793625) (lf 53328528793625)) (node (lf 1531963) (lf 6863008546213539004462) (lf 1531963) (lf 1531963)) (node (lf 123709622509781) (lf 1022398488668962828) (lf 123709622509781) (lf 123709622509781)) (node (lf 136904768684216) (lf 6936768486617095995412) (lf 136904768684216) (lf 136904768684216))))) (node (node (node (node (lf 1335429) (lf 14093884496544902529086) (lf 6936696430122569564182) (lf 1335429)) (node (lf 12013887651) (lf 14630469639) (lf 12013887651) (lf 12013887651)) (node (lf 9224227823600260169882) (lf 8855401021365870575662) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6107586587) (lf 1022401787338113038) (lf 6107586587) (lf 6107586587))) (node (node (lf 10403045515) (lf 3260711) (lf 7969876246530466807864) (lf 10403045515)) (node (lf 12550774955) (lf 1144039658604183652) (lf 12550774955) (lf 12550774955)) (node (lf 97926681115941660810297348) (lf 9372080996614564446262) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 107598678076771388835266596) (lf 1022418281220735008) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 12013707411) (lf 3293529) (lf 12013707411) (lf 12013707411)) (node (lf 8781442908838841073806) (lf 1144026463994478620) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12249124496039062568972) (lf 125359358771296) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1941731) (lf 5682236762817187397644) (lf 1941731) (lf 1941731))) (node (node (lf 102264984453258) (lf 125351036682247) (lf 102264984453258) (lf 102264984453258)) (node (lf 34638441930791) (lf 14630469662) (lf 34638441930791) (lf 34638441930791)) (node (lf 7852466261) (lf 9150611997831264501844) (lf 7852466261) (lf 7852466261)) (node (lf 958563) (lf 7010456380421731205134) (lf 958563) (lf 958563)))) (node (node (node (lf 565253) (lf 3326211) (lf 8560181045397803286550) (lf 565253)) (node (lf 8412490009117514285188) (lf 17046741118) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 103916332548268) (lf 117659824472116) (lf 103916332548268) (lf 103916332548268)) (node (lf 6510256205) (lf 1022405086275698708) (lf 6510256205) (lf 6510256205))) (node (node (lf 112711552868493) (lf 3391797) (lf 112711552868493) (lf 112711552868493)) (node (lf 90673421238057828838834188) (lf 810742494416699420) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 47834057990211) (lf 8855419042361449857082) (lf 47834057990211) (lf 47834057990211)) (node (lf 131407277777063) (lf 1022421580024102948) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 117110136316053) (lf 3359079) (lf 117110136316053) (lf 117110136316053)) (node (lf 132503030833321) (lf 1144030862041055260) (lf 132503030833321) (lf 132503030833321)) (node (lf 1695943) (lf 138554572243056) (lf 1695943) (lf 1695943)) (node (lf 8389533805) (lf 5903633720499123699724) (lf 8389533805) (lf 8389533805))) (node (node (lf 18143888187405) (lf 139646903238686) (lf 18143888187405) (lf 18143888187405)) (node (lf 855785096552530086) (lf 1026940568519524382) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 48934106488855) (lf 9298239994716249522262) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389599349) (lf 7969822180245194080270) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 335877) (lf 3326221) (lf 6936714450018637217824) (lf 335877)) (node (lf 8486322024707362447494) (lf 1144026464598868044) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 69823216607263) (lf 9150620987438333214772) (lf 69823216607263) (lf 69823216607263)) (node (lf 17114603727) (lf 1130491477466808342) (lf 17114603727) (lf 17114603727))) (node (node (lf 113811198713999) (lf 3506491) (lf 113811198713999) (lf 113811198713999)) (node (lf 130303739076749) (lf 1116991671687872540) (lf 130303739076749) (lf 130303739076749)) (node (lf 4899528773) (lf 136353133035596) (lf 4899528773) (lf 4899528773)) (node (lf 66527500738633) (lf 1044959919260631078) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 963870386017198214) (lf 3391859) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 12148170899) (lf 1117018059967332380) (lf 12148170899) (lf 12148170899)) (node (lf 15101190289) (lf 9298140910026889052236) (lf 15101190289) (lf 15101190289)) (node (lf 15906480301) (lf 7969714092754625363980) (lf 15906480301) (lf 15906480301))) (node (node (lf 17044242358287) (lf 12080685108) (lf 17044242358287) (lf 17044242358287)) (node (lf 101717107974297) (lf 123156845821996) (lf 101717107974297) (lf 101717107974297)) (node (lf 53332287348821) (lf 9298240000213807661152) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986667575) (lf 7010456383720266088468) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1646725) (lf 3326231) (lf 8560145022098342395936) (lf 1646725)) (node (lf 15637749927) (lf 1035947770123173978) (lf 15637749927) (lf 15637749927)) (node (lf 13624713411) (lf 136351656640566) (lf 13624713411) (lf 13624713411)) (node (lf 1843417) (lf 1130491477735243802) (lf 1843417) (lf 1843417))) (node (node (lf 11879456911) (lf 3342663) (lf 11879456911) (lf 11879456911)) (node (lf 97318524510375) (lf 14630469660) (lf 97318524510375) (lf 97318524510375)) (node (lf 15638143177) (lf 136353669906516) (lf 15638143177) (lf 15638143177)) (node (lf 9150666052579048063176) (lf 1022425979681292348) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 14563877015) (lf 94566925828124) (lf 14563877015) (lf 14563877015)) (node (lf 101716973740197) (lf 1116988373152940062) (lf 101716973740197) (lf 101716973740197)) (node (lf 5839167571) (lf 8265105231896812109908) (lf 5839167571) (lf 5839167571)) (node (lf 17114718439) (lf 6789068429939049660430) (lf 17114718439) (lf 17114718439))) (node (node (lf 10625756950164884652056) (lf 12483338298) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 94905178124558541550665754) (lf 102266258800686) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709622509721) (lf 1022405085738827788) (lf 123709622509721) (lf 123709622509721)) (node (lf 1007707) (lf 7010609506107596963860) (lf 1007707) (lf 1007707)))))) (node (node (node (node (node (lf 286725) (lf 2056379) (lf 8560262109091584475156) (lf 286725)) (node (lf 15033704600) (lf 1144016568994218042) (lf 15033704600) (lf 15033704600)) (node (lf 105016045559979) (lf 112161863598126) (lf 105016045559979) (lf 105016045559979)) (node (lf 136903762026697) (lf 1022418279878557708) (lf 136903762026697) (lf 136903762026697))) (node (node (lf 1646745) (lf 3211553) (lf 7010609516003201613862) (lf 1646745)) (node (lf 15637815465) (lf 1035951068658057312) (lf 15637815465) (lf 15637815465)) (node (lf 8338874188302428700867) (lf 9298077847537477845046) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 827491) (lf 1022420479841370138) (lf 827491) (lf 827491))) (node (node (lf 11879587985) (lf 3457359) (lf 11879587985) (lf 11879587985)) (node (lf 131403519221927) (lf 16643981340) (lf 131403519221927) (lf 131403519221927)) (node (lf 13893214411) (lf 131955757547606) (lf 13893214411) (lf 13893214411)) (node (lf 9150666052578913616040) (lf 1022424880303865918) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 14563942553) (lf 1089564) (lf 14563942553) (lf 14563942553)) (node (lf 103916265447589) (lf 1135007169977434142) (lf 103916265447589) (lf 103916265447589)) (node (lf 14295916739) (lf 9371909876321398472788) (lf 14295916739) (lf 14295916739)) (node (lf 16040714415) (lf 6493929531958414721038) (lf 16040714415) (lf 16040714415)))) (node (node (node (lf 1597575) (lf 8523849825) (lf 6936714444521079078934) (lf 1597575)) (node (lf 55528894308389) (lf 15301910628) (lf 55528894308389) (lf 55528894308389)) (node (lf 33539064438813) (lf 9298239972726016966702) (lf 33539064438813) (lf 33539064438813)) (node (lf 1126020317460381850) (lf 1022413881966198798) (lf 1126020317460381850) (lf 1126020317460381850))) (node (node (lf 7453250302387237781643) (lf 3522861) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12550758563) (lf 1135033558995271782) (lf 12550758563) (lf 12550758563)) (node (lf 117111747322053) (lf 126456320278586) (lf 117111747322053) (lf 117111747322053)) (node (lf 1062977070778040516) (lf 1022424878290599968) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 12013756563) (lf 3473755) (lf 12013756563) (lf 12013756563)) (node (lf 62125695688749) (lf 1035941170838618140) (lf 62125695688749) (lf 62125695688749)) (node (lf 13758931085) (lf 139653010145376) (lf 13758931085) (lf 13758931085)) (node (lf 2056431) (lf 5682263784414951669772) (lf 2056431) (lf 2056431))) (node (node (lf 981886983751221386) (lf 136348368306204) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 93696104730989123407855638) (lf 16912449566) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311307530437) (lf 9150666041026793046100) (lf 119311307530437) (lf 119311307530437)) (node (lf 811091) (lf 6789122473134578204686) (lf 811091) (lf 811091)))) (node (node (node (lf 1105927) (lf 3178761) (lf 7010483408616565243930) (lf 1105927)) (node (lf 56628540153895) (lf 954875280248963148) (lf 56628540153895) (lf 56628540153895)) (node (lf 138551150149804) (lf 138550545711156) (lf 138551150149804) (lf 138551150149804)) (node (lf 8389402653) (lf 1022418280415428628) (lf 8389402653) (lf 8389402653))) (node (node (lf 918828891648401540) (lf 3473719) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 103915460059301) (lf 1026916379263352860) (lf 103915460059301) (lf 103915460059301)) (node (lf 98531217821735768226848774) (lf 9298276008120105762874) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1044962122311188646) (lf 1022413883576811558) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 954862087250813060) (lf 3539303) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1080961229026295952) (lf 1135024762163740700) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 16040714383) (lf 8043708269816829296716) (lf 16040714383) (lf 16040714383)) (node (lf 7315693613) (lf 6789095450437302304780) (lf 7315693613) (lf 7315693613))) (node (node (lf 4093911069) (lf 918828890909671468) (lf 4093911069) (lf 4093911069)) (node (lf 1515577) (lf 1135032458745249822) (lf 1515577) (lf 1515577)) (node (lf 119311441748167) (lf 9298185953719744233562) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389566517) (lf 7969876223440722624526) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 335897) (lf 3178773) (lf 6936768493214165762080) (lf 335897)) (node (lf 3825541159) (lf 1026937272199315540) (lf 3825541159) (lf 3825541159)) (node (lf 140200551833775) (lf 102266795671606) (lf 140200551833775) (lf 140200551833775)) (node (lf 1144037465285902542) (lf 1022413882503069718) (lf 1144037465285902542) (lf 1144037465285902542))) (node (node (lf 927837190414786694) (lf 3359043) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 8707709976289488486540) (lf 1135007169977434140) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7047159881) (lf 123159127523406) (lf 7047159881) (lf 7047159881)) (node (lf 108807751488355205353373736) (lf 1022425978875985968) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 3825410071) (lf 3252619) (lf 3825410071) (lf 3825410071)) (node (lf 12550824083) (lf 1135039055815114780) (lf 12550824083) (lf 12550824083)) (node (lf 15101173905) (lf 8855473095452583051340) (lf 15101173905) (lf 15101173905)) (node (lf 7584210991) (lf 7010555458514021908492) (lf 7584210991) (lf 7584210991))) (node (node (lf 10551816850933027127310) (lf 1116991672560844852) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 136901614280857) (lf 139649520484396) (lf 136901614280857) (lf 136901614280857)) (node (lf 66526426865737) (lf 9372063007504822370404) (lf 66526426865737) (lf 66526426865737)) (node (lf 8120901689) (lf 6936696429023057936404) (lf 8120901689) (lf 8120901689))))) (node (node (node (node (lf 286731) (lf 8389500989) (lf 6936669408524805292054) (lf 286731)) (node (lf 1335331) (lf 13825531982) (lf 1335331) (lf 1335331)) (node (lf 105015911276715) (lf 125356003328046) (lf 105015911276715) (lf 105015911276715)) (node (lf 9150593986187843240136) (lf 1022425976460066828) (lf 9150593986187843240136) (lf 9150593986187843240136))) (node (node (lf 1006739467) (lf 3195173) (lf 7305757426680649449520) (lf 1006739467)) (node (lf 3959791659) (lf 1035953267547095140) (lf 3959791659) (lf 3959791659)) (node (lf 55530505150531) (lf 9150548930943806783542) (lf 55530505150531) (lf 55530505150531)) (node (lf 1892579) (lf 1022424877887946778) (lf 1892579) (lf 1892579))) (node (node (lf 1543675923) (lf 3424599) (lf 1543675923) (lf 1543675923)) (node (lf 96218744414351) (lf 963882476215304220) (lf 96218744414351) (lf 96218744414351)) (node (lf 14698537163) (lf 123159932829786) (lf 14698537163) (lf 14698537163)) (node (lf 909387) (lf 1022435875822960708) (lf 909387) (lf 909387))) (node (node (lf 50029859676187) (lf 112159246352412) (lf 50029859676187) (lf 50029859676187)) (node (lf 846777897163571364) (lf 1026922976333217822) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14430134419) (lf 9298140914424935563348) (lf 14430134419) (lf 14430134419)) (node (lf 16175194345) (lf 7231799294908138962958) (lf 16175194345) (lf 16175194345)))) (node (node (node (lf 1335443) (lf 8389599345) (lf 6936804516513626652694) (lf 1335443)) (node (lf 88255274414891845003001860) (lf 16107217008) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 68723570810925) (lf 100067638165556) (lf 68723570810925) (lf 68723570810925)) (node (lf 6510305309) (lf 1022421578547707918) (lf 6510305309) (lf 6510305309))) (node (node (lf 80999653353768227677749252) (lf 3522863) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 33538393350181) (lf 1144052852877934716) (lf 33538393350181) (lf 33538393350181)) (node (lf 8412670170696942895236) (lf 139650460008506) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1062975421309026468) (lf 1022435873407041568) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 46732801187861) (lf 3318163) (lf 46732801187861) (lf 46732801187861)) (node (lf 11216124826914795126824) (lf 981901273039798300) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1504262753983479878) (lf 138553766936676) (lf 1504262753983479878) (lf 1504262753983479878)) (node (lf 1859755) (lf 6789068428839538032652) (lf 1859755) (lf 1859755))) (node (node (lf 2214830107) (lf 139647037456412) (lf 2214830107) (lf 2214830107)) (node (lf 105015777091751) (lf 1026937269984591902) (lf 105015777091751) (lf 105015777091751)) (node (lf 118761551708356) (lf 9372081013107238862932) (lf 118761551708356) (lf 118761551708356)) (node (lf 2056419) (lf 7305631307199385174030) (lf 2056419) (lf 2056419)))) (node (node (node (lf 581639) (lf 3293449) (lf 6936768489915630878746) (lf 581639)) (node (lf 88859811120682653817520134) (lf 1026932874152804428) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 69823216705591) (lf 9298113875234985246772) (lf 69823216705591) (lf 69823216705591)) (node (lf 8389238813) (lf 1022424877485293588) (lf 8389238813) (lf 8389238813))) (node (node (lf 43433863553039) (lf 3277113) (lf 43433863553039) (lf 43433863553039)) (node (lf 97318390243469) (lf 837768490630152220) (lf 97318390243469) (lf 97318390243469)) (node (lf 127008023044291) (lf 116561923440716) (lf 127008023044291) (lf 127008023044291)) (node (lf 66527500755045) (lf 1022420480646676518) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 84023517438318590189256710) (lf 3441003) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3959857203) (lf 1135026961187029020) (lf 3959857203) (lf 3959857203)) (node (lf 131405532684431) (lf 8412670172889455689804) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175177933) (lf 8559982881516640485388) (lf 16175177933) (lf 16175177933))) (node (node (lf 4093878285) (lf 1116987274514333740) (lf 4093878285) (lf 4093878285)) (node (lf 66524279119913) (lf 1135043453861691422) (lf 66524279119913) (lf 66524279119913)) (node (lf 119311441649815) (lf 9298276025712291807322) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121147479) (lf 6936651393026784149524) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1187975) (lf 3293461) (lf 7969822190140798730272) (lf 1187975)) (node (lf 7046766629) (lf 1135023663256404052) (lf 7046766629) (lf 7046766629)) (node (lf 139650796044462) (lf 112162400469046) (lf 139650796044462) (lf 139650796044462)) (node (lf 139653010866382) (lf 855766399216762902) (lf 139653010866382) (lf 139653010866382))) (node (node (lf 2214731791) (lf 3293509) (lf 2214731791) (lf 2214731791)) (node (lf 34637904994343) (lf 1080966172666970140) (lf 34637904994343) (lf 34637904994343)) (node (lf 14564270279) (lf 139651802185806) (lf 14564270279) (lf 14564270279)) (node (lf 132506789404841) (lf 1022421581366280248) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 5972893717) (lf 3416479) (lf 5972893717) (lf 5972893717)) (node (lf 33538930286613) (lf 1144052852273938460) (lf 33538930286613) (lf 33538930286613)) (node (lf 1080987069697327304) (lf 8043735292514105196622) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 8523735119) (lf 7969840193544191967244) (lf 8523735119) (lf 8523735119))) (node (node (lf 18144022470681) (lf 12214919222) (lf 18144022470681) (lf 18144022470681)) (node (lf 9150418326558640242840) (lf 9298077842039919706156) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 103972048106303450790821912) (lf 9372081032898448162936) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 16712007864) (lf 7969714097152671875092) (lf 16712007864) (lf 16712007864))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16980590780) (lf 6125039690877872898070) (lf 77978150488493595035746308)) (node (lf 12013838499) (lf 14362402902) (lf 12013838499) (lf 12013838499)) (node (lf 9224227824150620029082) (lf 139649654702126) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9150593986187843141784) (lf 675618016075104270) (lf 9150593986187843141784) (lf 9150593986187843141784))) (node (node (lf 10403029131) (lf 3162407) (lf 8560136028093227171896) (lf 10403029131)) (node (lf 3959775243) (lf 1117018060839911524) (lf 3959775243) (lf 3959775243)) (node (lf 55531042086981) (lf 9150611981338590085174) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731139018789) (lf 1022407286104293408) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1812127763) (lf 3211609) (lf 1812127763) (lf 1812127763)) (node (lf 131404458745999) (lf 1035940071326973980) (lf 131404458745999) (lf 131404458745999)) (node (lf 8043708269824413548682) (lf 136354072559706) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 614443) (lf 1044959921408114758) (lf 614443) (lf 614443))) (node (node (lf 50031738740763) (lf 117656804573212) (lf 50031738740763) (lf 50031738740763)) (node (lf 846777897163456660) (lf 13690830878) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1744981) (lf 9371954912317672259668) (lf 1744981) (lf 1744981)) (node (lf 16175145137) (lf 6493947546356924235790) (lf 16175145137) (lf 16175145137)))) (node (node (node (lf 106501) (lf 3162371) (lf 7305766419586253045782) (lf 106501)) (node (lf 99517413531813) (lf 16912523388) (lf 99517413531813) (lf 99517413531813)) (node (lf 139100906021045) (lf 112162266251316) (lf 139100906021045) (lf 139100906021045)) (node (lf 8389353549) (lf 1044959917650018318) (lf 8389353549) (lf 8389353549))) (node (node (lf 81000834017453136398098436) (lf 3260721) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 90671650296583557193433100) (lf 125351036698652) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 56629748359235) (lf 9150548933142830039098) (lf 56629748359235) (lf 56629748359235)) (node (lf 108203214782563847118798886) (lf 1022413883442593828) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 83418980840616371656237060) (lf 3457381) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 97318524526737) (lf 1080980466318344220) (lf 97318524526737) (lf 97318524526737)) (node (lf 13893198023) (lf 138553901154406) (lf 13893198023) (lf 13893198023)) (node (lf 9224444023323630321834) (lf 7969660049559096819724) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 33537051025421) (lf 123154362794014) (lf 33537051025421) (lf 33537051025421)) (node (lf 105015642841239) (lf 1026938369496236062) (lf 105015642841239) (lf 105015642841239)) (node (lf 118761551593620) (lf 9150611998930776129622) (lf 118761551593620) (lf 118761551593620)) (node (lf 1859763) (lf 7010555459613533536270) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1630343) (lf 3244301) (lf 7305766421785276301338) (lf 1630343)) (node (lf 6715398561535624495238) (lf 1117004866834595916) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 34638307647519) (lf 9150611980239078457396) (lf 34638307647519) (lf 34638307647519)) (node (lf 17114603739) (lf 1044959918052671508) (lf 17114603739) (lf 17114603739))) (node (node (lf 81605370723237347941498886) (lf 3391803) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 130304007577741) (lf 1026919677798285340) (lf 130304007577741) (lf 130304007577741)) (node (lf 8486466154191170060422) (lf 125358016593996) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500755017) (lf 1022424878693253158) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 819738705199775878) (lf 3285391) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12282405043) (lf 1117015860944044060) (lf 12282405043) (lf 12282405043)) (node (lf 15101190345) (lf 8486466156383682871372) (lf 15101190345) (lf 15101190345)) (node (lf 15906676909) (lf 7010483400919983849484) (lf 15906676909) (lf 15906676909))) (node (node (lf 18144022421519) (lf 1035923580867362862) (lf 18144022421519) (lf 18144022421519)) (node (lf 11511308765289750265880) (lf 112161729380396) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 14430036119) (lf 9298185957018279116896) (lf 14430036119) (lf 14430036119)) (node (lf 8523800631) (lf 6493947549655459119124) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1187973) (lf 3227927) (lf 7231979448788838760480) (lf 1187973)) (node (lf 11342766245) (lf 1080981567373705302) (lf 11342766245) (lf 11342766245)) (node (lf 4765294659) (lf 119858981978166) (lf 4765294659) (lf 4765294659)) (node (lf 6510288929) (lf 1022435872735952918) (lf 6510288929) (lf 6510288929))) (node (node (lf 3288604689) (lf 3227975) (lf 3288604689) (lf 3288604689)) (node (lf 91277957943850287122169894) (lf 13825064988) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15638012101) (lf 125358553464916) (lf 15638012101) (lf 15638012101)) (node (lf 136904835899561) (lf 1044959920468590648) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10268893333) (lf 3473791) (lf 10268893333) (lf 10268893333)) (node (lf 93091568025196665124454420) (lf 11677319198) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1080987069697294480) (lf 9298140911126400680014) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 17114734831) (lf 5682263785514463297550) (lf 17114734831) (lf 17114734831))) (node (node (lf 53328528777241) (lf 1035927978913873974) (lf 53328528777241) (lf 53328528777241)) (node (lf 34638710399003) (lf 100067235512366) (lf 34638710399003) (lf 34638710399003)) (node (lf 136903762043093) (lf 1022399588180606988) (lf 136903762043093) (lf 136903762043093)) (node (lf 2056315) (lf 7231916391796985692180) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 1597573) (lf 17114718399) (lf 7010483406417541988374) (lf 1597573)) (node (lf 8338730055520019054755) (lf 14630838362) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1548349) (lf 8855419035764380090414) (lf 1548349) (lf 1548349)) (node (lf 12765696388194831515674) (lf 1022405085873045518) (lf 12765696388194831515674) (lf 12765696388194831515674))) (node (node (lf 11476787339) (lf 3309863) (lf 7969876248729490063420) (lf 11476787339)) (node (lf 11611234443) (lf 1144039658738401380) (lf 11611234443) (lf 11611234443)) (node (lf 97926681115943860034904068) (lf 112162668904506) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 130307766132933) (lf 1022420480244023328) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 14161191059) (lf 3342681) (lf 14161191059) (lf 14161191059)) (node (lf 8781505959783715651726) (lf 954876376337989660) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 13758980293) (lf 126458870415456) (lf 13758980293) (lf 13758980293)) (node (lf 2056429) (lf 5903597691702104670220) (lf 2056429) (lf 2056429))) (node (node (lf 119857170497674) (lf 125353386082332) (lf 119857170497674) (lf 119857170497674)) (node (lf 34638441930775) (lf 15033171998) (lf 34638441930775) (lf 34638441930775)) (node (lf 5973385237) (lf 9298185950421209350228) (lf 5973385237) (lf 5973385237)) (node (lf 958547) (lf 7231817309306648477710) (lf 958547) (lf 958547)))) (node (node (node (lf 1155205) (lf 3416479) (lf 6125039693076896153626) (lf 1155205)) (node (lf 8412526037914533249156) (lf 17046683655) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1135011022429913260) (lf 119858847760436) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 8389402709) (lf 1130491477332590612) (lf 8389402709) (lf 8389402709))) (node (node (lf 774698310208405636) (lf 3473717) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 90673421238059478307602444) (lf 11543085084) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 56630687948871) (lf 8855446063959214129210) (lf 56630687948871) (lf 56630687948871)) (node (lf 128108608413863) (lf 1022424878559035428) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 810731505810817156) (lf 3408231) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 132503030833297) (lf 981902372551442460) (lf 132503030833297) (lf 132503030833297)) (node (lf 16040714439) (lf 139654083887216) (lf 16040714439) (lf 16040714439)) (node (lf 7584194637) (lf 6936651388628737638412) (lf 7584194637) (lf 7584194637))) (node (node (lf 33537319477269) (lf 139647037456414) (lf 33537319477269) (lf 33537319477269)) (node (lf 855785096552530070) (lf 1080983764853276702) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 12618104419557713788998) (lf 9372026971011221946454) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 8121131109) (lf 7010609502809062080526) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 598021) (lf 3162383) (lf 7010501426313609642016) (lf 598021)) (node (lf 8486322024707295297670) (lf 1008919575289135182) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 11732696719070564040734) (lf 9371981916323250487348) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 14698602703) (lf 1022407285433204758) (lf 14698602703) (lf 14698602703))) (node (node (lf 113811198697611) (lf 3522875) (lf 113811198697611) (lf 113811198697611)) (node (lf 130304812884109) (lf 1135006070465789980) (lf 130304812884109) (lf 130304812884109)) (node (lf 5973286983) (lf 138552156323916) (lf 5973286983) (lf 5973286983)) (node (lf 66528037642313) (lf 1022418282294476848) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 963870385950048390) (lf 3424627) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12550856883) (lf 1135032458745249820) (lf 12550856883) (lf 12550856883)) (node (lf 16174932113) (lf 9371927886321861476428) (lf 16174932113) (lf 16174932113)) (node (lf 9298240007367613317292) (lf 8560009903114404757516) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 34636696870935) (lf 12080701492) (lf 34636696870935) (lf 34636696870935)) (node (lf 136901614297269) (lf 125355869110316) (lf 136901614297269) (lf 136901614297269)) (node (lf 48934106603593) (lf 9150621013826612281444) (lf 48934106603593) (lf 48934106603593)) (node (lf 2039929) (lf 7969687075554907602964) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1253521) (lf 3408159) (lf 7969876233336327274528) (lf 1253521)) (node (lf 11879653541) (lf 1080983766396960858) (lf 11879653541) (lf 11879653541)) (node (lf 14161584323) (lf 138550679928886) (lf 14161584323) (lf 14161584323)) (node (lf 15101272225) (lf 1022407285701640218) (lf 15101272225) (lf 15101272225))) (node (node (lf 1187983) (lf 3375433) (lf 1187983) (lf 1187983)) (node (lf 105015240155307) (lf 15033171996) (lf 105015240155307) (lf 105015240155307)) (node (lf 5302231115) (lf 138552693194836) (lf 5302231115) (lf 5302231115)) (node (lf 9150666052579048063144) (lf 1130512370738184252) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 10805780629) (lf 95666571690012) (lf 10805780629) (lf 10805780629)) (node (lf 101716973740181) (lf 12080021534) (lf 101716973740181) (lf 101716973740181)) (node (lf 6107603027) (lf 8412679184486756958292) (lf 6107603027) (lf 6107603027)) (node (lf 16040911055) (lf 6936642382528994508814) (lf 16040911055) (lf 16040911055))) (node (node (lf 10625756950164884619280) (lf 12483354682) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 94905178124558541550600218) (lf 7600896323561772761134) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 136903762043081) (lf 1130491476795719692) (lf 136903762043081) (lf 136903762043081)) (node (lf 1007675) (lf 7231970434992514236436) (lf 1007675) (lf 1007675)))))) (node (node (node (node (node (lf 548869) (lf 2072701) (lf 5903651740395191353366) (lf 548869)) (node (lf 15033704592) (lf 13691297868) (lf 15033704592) (lf 15033704592)) (node (lf 105016045559963) (lf 116559910174766) (lf 105016045559963) (lf 105016045559963)) (node (lf 136903762026649) (lf 1022420478901846028) (lf 136903762026649) (lf 136903762026649))) (node (node (lf 1646761) (lf 3244321) (lf 6936804530807277813808) (lf 1646761)) (node (lf 15637881001) (lf 1135030260326170720) (lf 15637881001) (lf 15637881001)) (node (lf 1613893) (lf 8412670160794827784246) (lf 1613893) (lf 1613893)) (node (lf 843875) (lf 1130506870898262042) (lf 843875) (lf 843875))) (node (node (lf 1319057) (lf 3490127) (lf 1319057) (lf 1319057)) (node (lf 105015240155279) (lf 16912449564) (lf 105015240155279) (lf 105015240155279)) (node (lf 13758980291) (lf 136353804124246) (lf 13758980291) (lf 13758980291)) (node (lf 893027) (lf 1022435875420307518) (lf 893027) (lf 893027))) (node (node (lf 14564139161) (lf 229383) (lf 14564139161) (lf 14564139161)) (node (lf 103916265447573) (lf 1144014369366392862) (lf 103916265447573) (lf 103916265447573)) (node (lf 14295916691) (lf 8265123246295321624660) (lf 14295916691) (lf 14295916691)) (node (lf 1974385) (lf 6789077437138304417806) (lf 1974385) (lf 1974385)))) (node (node (node (lf 1204363) (lf 8523817073) (lf 6936768487716607623190) (lf 1204363)) (node (lf 55528894341157) (lf 15301927012) (lf 55528894341157) (lf 55528894341157)) (node (lf 68723570860077) (lf 9372026949020989390894) (lf 68723570860077) (lf 68723570860077)) (node (lf 6510305365) (lf 828740403405979662) (lf 6510305365) (lf 6510305365))) (node (node (lf 1155085) (lf 3440943) (lf 1155085) (lf 1155085)) (node (lf 12550758539) (lf 1144040758250029158) (lf 12550758539) (lf 12550758539)) (node (lf 125908377247941) (lf 131953878499386) (lf 125908377247941) (lf 125908377247941)) (node (lf 1062977070778040484) (lf 1130511269347491872) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 14161240211) (lf 3490139) (lf 14161240211) (lf 14161240211)) (node (lf 62125695688721) (lf 1080977167783411740) (lf 62125695688721) (lf 62125695688721)) (node (lf 15906480269) (lf 126459138850916) (lf 15906480269) (lf 15906480269)) (node (lf 1958091) (lf 5903624713299868942348) (lf 1958091) (lf 1958091))) (node (node (lf 18143888236565) (lf 136347495137287) (lf 18143888236565) (lf 18143888236565)) (node (lf 93696104730988573316399126) (lf 17046683678) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 119311307530389) (lf 9298239993616737894484) (lf 119311307530389) (lf 119311307530389)) (node (lf 811059) (lf 6936696425724523053070) (lf 811059) (lf 811059)))) (node (node (node (lf 122887) (lf 3211529) (lf 7231844337501482516506) (lf 122887)) (node (lf 56628540203047) (lf 963882479503720524) (lf 56628540203047) (lf 56628540203047)) (node (lf 1564735) (lf 139650057355316) (lf 1564735) (lf 1564735)) (node (lf 8389304397) (lf 1022420479438716948) (lf 8389304397) (lf 8389304397))) (node (node (lf 1171471) (lf 3522871) (lf 1171471) (lf 1171471)) (node (lf 95119232770189) (lf 1035923578652311580) (lf 95119232770189) (lf 95119232770189)) (node (lf 98531217821735768159698950) (lf 9372062984415078187066) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1071983720075411622) (lf 1130500274633703462) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1237015) (lf 3309929) (lf 1237015) (lf 1237015)) (node (lf 1080961228892078224) (lf 1008926169741606940) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 13893197967) (lf 9298086866831360507980) (lf 13893197967) (lf 13893197967)) (node (lf 7315497005) (lf 6936669403027247153164) (lf 7315497005) (lf 7315497005))) (node (node (lf 33537050976269) (lf 954857687928700972) (lf 33537050976269) (lf 33537050976269)) (node (lf 31339772813353) (lf 1080990361923141662) (lf 31339772813353) (lf 31339772813353)) (node (lf 119311441748119) (lf 8855473103149164445786) (lf 119311441748119) (lf 119311441748119)) (node (lf 7852564533) (lf 5682272796012252938260) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 598041) (lf 3195157) (lf 7010555469509138186272) (lf 598041)) (node (lf 7046766631) (lf 1026937272333533268) (lf 7046766631) (lf 7046766631)) (node (lf 105015844192430) (lf 8264979114614571089974) (lf 105015844192430) (lf 105015844192430)) (node (lf 123159933796558) (lf 792716006044074006) (lf 123159933796558) (lf 123159933796558))) (node (node (lf 927837190347636870) (lf 3178821) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 8707709974640019669132) (lf 12482723868) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12101532535098123534404) (lf 131955220676686) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 132506789404901) (lf 1022435874480783408) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 5972893719) (lf 3449251) (lf 5972893719) (lf 5972893719)) (node (lf 6863008549520194945170) (lf 1144046255204073500) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16174915729) (lf 9150621000632472748108) (lf 16174915729) (lf 16174915729)) (node (lf 8523735143) (lf 7231916387398939181068) (lf 8523735143) (lf 8523735143))) (node (node (lf 10551816850933027094542) (lf 1144013270325116980) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 833265998702641304) (lf 8043699245025388494892) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 66526426865689) (lf 9298240003512342544486) (lf 66526426865689) (lf 66526426865689)) (node (lf 66527500640313) (lf 7010483405318030360596) (lf 66527500640313) (lf 66527500640313))))) (node (node (node (node (lf 286739) (lf 1024061) (lf 7010456384819777716246) (lf 286739)) (node (lf 2617548835) (lf 14228168788) (lf 2617548835) (lf 2617548835)) (node (lf 105015911276699) (lf 131953073193006) (lf 105015911276699) (lf 105015911276699)) (node (lf 8265118743802991411352) (lf 1022435872064864268) (lf 8265118743802991411352) (lf 8265118743802991411352))) (node (node (lf 1812045835) (lf 3227941) (lf 7969840213335401267248) (lf 1812045835)) (node (lf 3020251147) (lf 1035953267681312868) (lf 3020251147) (lf 3020251147)) (node (lf 46734412161093) (lf 9298122883533751631926) (lf 46734412161093) (lf 46734412161093)) (node (lf 1859779) (lf 1022425977399590938) (lf 1859779) (lf 1859779))) (node (node (lf 1812111379) (lf 3473751) (lf 1812111379) (lf 1812111379)) (node (lf 105015105904783) (lf 981896874993221660) (lf 105015105904783) (lf 105015105904783)) (node (lf 13893197963) (lf 125358956118106) (lf 13893197963) (lf 13893197963)) (node (lf 909355) (lf 1130522266879852612) (lf 909355) (lf 909355))) (node (node (lf 50029725442067) (lf 113258757996572) (lf 50029725442067) (lf 50029725442067)) (node (lf 846777897163571348) (lf 1080966172666970142) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 14698569923) (lf 8412724220483030745172) (lf 14698569923) (lf 14698569923)) (node (lf 16175194289) (lf 7305586271203111387150) (lf 16175194289) (lf 16175194289)))) (node (node (node (lf 1597587) (lf 8389599329) (lf 7010591492808599076886) (lf 1597587)) (node (lf 88255274414894044227608580) (lf 16107233392) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 68723570810909) (lf 7822239241346715402292) (lf 68723570810909) (lf 68723570810909)) (node (lf 6107603021) (lf 1022424877082640398) (lf 6107603021) (lf 6107603021))) (node (node (lf 81000833945388945089052676) (lf 3178801) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26941055082509) (lf 245788) (lf 26941055082509) (lf 26941055082509)) (node (lf 8412670172895966150788) (lf 8855364999165921312826) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892455) (lf 1130522264463933472) (lf 1892455) (lf 1892455))) (node (node (lf 83417800140907063963435012) (lf 3514795) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 91882494582086001678942224) (lf 1008922871206674460) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1504262753983479822) (lf 139653278580836) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 2056395) (lf 6936642381429482881036) (lf 2056395) (lf 2056395))) (node (node (lf 15944730714125) (lf 1089566) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015777091735) (lf 1117009263874179102) (lf 105015777091735) (lf 105015777091735)) (node (lf 118761551708308) (lf 8855419057754612645974) (lf 118761551708308) (lf 118761551708308)) (node (lf 2056403) (lf 7969714093854136991758) (lf 2056403) (lf 2056403)))) (node (node (node (lf 1171591) (lf 3326217) (lf 7969822186842263846938) (lf 1171591)) (node (lf 88859811120685952419553286) (lf 1026932874287022156) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 34638576082975) (lf 8486511179185817124916) (lf 34638576082975) (lf 34638576082975)) (node (lf 12839492374437837766684) (lf 1130511268542185492) (lf 12839492374437837766684) (lf 12839492374437837766684))) (node (node (lf 43433863667727) (lf 3309881) (lf 43433863667727) (lf 43433863667727)) (node (lf 130304007577765) (lf 12080021532) (lf 130304007577765) (lf 130304007577765)) (node (lf 127008023109831) (lf 117661435084876) (lf 127008023109831) (lf 127008023109831)) (node (lf 57731273498697) (lf 1130506871703568422) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 84023517546404981246148614) (lf 3457387) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3557187619) (lf 1026943867054456860) (lf 3557187619) (lf 3557187619)) (node (lf 15101190349) (lf 8486457149184428113996) (lf 15101190349) (lf 15101190349)) (node (lf 16175177901) (lf 6493974566855176880140) (lf 16175177901) (lf 16175177901))) (node (node (lf 18144022454295) (lf 11678031918) (lf 18144022454295) (lf 18144022454295)) (node (lf 11511025036863824265240) (lf 1144050653250650142) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14430134471) (lf 9372063002007264231514) (lf 14430134471) (lf 14430134471)) (node (lf 8121147447) (lf 7010438369321756573716) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1253511) (lf 3326229) (lf 7010609512704666730528) (lf 1253511)) (node (lf 3825606697) (lf 1144030862645379156) (lf 3825606697) (lf 3825606697)) (node (lf 139650796011694) (lf 113261912113206) (lf 139650796011694) (lf 139650796011694)) (node (lf 139652608213198) (lf 1022424877619511318) (lf 139652608213198) (lf 139652608213198))) (node (node (lf 3288473615) (lf 3342661) (lf 3288473615) (lf 3288473615)) (node (lf 26941189316623) (lf 1116994970222805020) (lf 26941189316623) (lf 26941189316623)) (node (lf 15638012103) (lf 117661971955796) (lf 15638012103) (lf 15638012103)) (node (lf 136904835915945) (lf 1022424879901212728) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 3825475609) (lf 3383707) (lf 3825475609) (lf 3825475609)) (node (lf 31339638464533) (lf 11543085086) (lf 31339638464533) (lf 31339638464533)) (node (lf 1008919579920498832) (lf 8265096221399022469198) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 8523735087) (lf 8560136003903971360780) (lf 8523735087) (lf 8523735087))) (node (node (lf 18144022470673) (lf 918834388602028086) (lf 18144022470673) (lf 18144022470673)) (node (lf 1116994424628641944) (lf 9298140892434703007788) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 103972048137830297584074776) (lf 124807724097604) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 16711876792) (lf 8560009907512451268628) (lf 16711876792) (lf 16711876792))))) (node (node (node (node (lf 1138821) (lf 139105000063164) (lf 6493974572352735019030) (lf 1138821)) (node (lf 11476983971) (lf 14630469637) (lf 11476983971) (lf 11476983971)) (node (lf 9224227824150619963546) (lf 8855364992568851546158) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9150593986187708924056) (lf 1022399588314824718) (lf 9150593986187708924056) (lf 9150593986187708924056))) (node (node (lf 11476770955) (lf 3211559) (lf 7969849224932702535736) (lf 11476770955)) (node (lf 11745468587) (lf 1117018060974129252) (lf 11745468587) (lf 11745468587)) (node (lf 97926090784102505085681668) (lf 9150620988537844842550) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 107598678076773038304280644) (lf 1022408385615937568) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 10134659219) (lf 3227993) (lf 10134659219) (lf 10134659219)) (node (lf 7010555477762724118670) (lf 1117004865827602460) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1679437) (lf 138553095848026) (lf 1679437) (lf 1679437)) (node (lf 109412288176133264657432618) (lf 1044959922616074328) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 120409073868947) (lf 123154362794012) (lf 120409073868947) (lf 120409073868947)) (node (lf 1499191) (lf 13825064990) (lf 1499191) (lf 1499191)) (node (lf 5973385299) (lf 8486529211176512684116) (lf 5973385299) (lf 5973385299)) (node (lf 1085498367919587504) (lf 6789095451536813932558) (lf 1085498367919587504) (lf 1085498367919587504)))) (node (node (node (lf 172037) (lf 3195139) (lf 7969849206241004863510) (lf 172037)) (node (lf 125906229502117) (lf 16912539772) (lf 125906229502117) (lf 125906229502117)) (node (lf 139100906021037) (lf 113261777895476) (lf 139100906021037) (lf 139100906021037)) (node (lf 6107537437) (lf 1022399588717477908) (lf 6107537437) (lf 6107537437))) (node (node (lf 95117487743115) (lf 3309873) (lf 95117487743115) (lf 95117487743115)) (node (lf 90673421238059478307651620) (lf 138546786844700) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 47834058006599) (lf 9298122885732774887482) (lf 47834058006599) (lf 47834058006599)) (node (lf 108203214782563297027211302) (lf 1022418281489170468) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 99516071190675) (lf 3506533) (lf 99516071190675) (lf 99516071190675)) (node (lf 132503030849709) (lf 1117009263874179100) (lf 132503030849709) (lf 132503030849709)) (node (lf 1695947) (lf 139653412798566) (lf 1695947) (lf 1695947)) (node (lf 1941613) (lf 8559955859918876213260) (lf 1941613) (lf 1941613))) (node (node (lf 1946378253) (lf 136348502523934) (lf 1946378253) (lf 1946378253)) (node (lf 100617327796375) (lf 1080981565829988382) (lf 100617327796375) (lf 100617327796375)) (node (lf 1761367) (lf 9150621006130030886998) (lf 1761367) (lf 1761367)) (node (lf 1728691) (lf 6936804512115580141582) (lf 1728691) (lf 1728691)))) (node (node (node (lf 139271) (lf 3260685) (lf 6493992592248802672672) (lf 139271)) (node (lf 8486285992611741450374) (lf 1135019265209892940) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 69823216672815) (lf 9371972909123995729972) (lf 69823216672815) (lf 69823216672815)) (node (lf 15101255887) (lf 1022401787874983958) (lf 15101255887) (lf 15101255887))) (node (node (lf 81605370723245044590043142) (lf 3440955) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 103915460010125) (lf 1035926877187244060) (lf 103915460010125) (lf 103915460010125)) (node (lf 8486466157489772093574) (lf 126457528238156) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 66527500754985) (lf 1022425978204897318) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 963853893275631750) (lf 3482023) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12550840499) (lf 1135030259721961500) (lf 12550840499) (lf 12550840499)) (node (lf 16174932169) (lf 8265123241897275113548) (lf 16174932169) (lf 16174932169)) (node (lf 16980484301) (lf 7231844329804901122060) (lf 16980484301) (lf 16980484301))) (node (node (lf 34636831121431) (lf 1135002772669693998) (lf 34636831121431) (lf 34636831121431)) (node (lf 11511308765289616048152) (lf 116559775957036) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 972895731106496662) (lf 8855473106447699329120) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 7986798679) (lf 6789095454835348815892) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1253509) (lf 3277079) (lf 7305766425083811184672) (lf 1253509)) (node (lf 11879653543) (lf 1144031962157006934) (lf 11879653543) (lf 11879653543)) (node (lf 97322144410151951708749891) (lf 123157516910646) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 794657) (lf 1044959918186889238) (lf 794657) (lf 794657))) (node (node (lf 9731956877) (lf 3260743) (lf 9731956877) (lf 9731956877)) (node (lf 91277957943850287122169870) (lf 14227767324) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1777865) (lf 126458065109076) (lf 1777865) (lf 1777865)) (node (lf 136905372803273) (lf 1022421581634715708) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 10805780631) (lf 3506559) (lf 10805780631) (lf 10805780631)) (node (lf 93091568025198314593222676) (lf 954858784151683102) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1080987069563076752) (lf 9298239990318203011150) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 16175194319) (lf 5903624714399380570126) (lf 16175194319) (lf 16175194319))) (node (node (lf 10625473221738958618640) (lf 1135007170716205110) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 34638576115755) (lf 8264961095818015064110) (lf 34638576115755) (lf 34638576115755)) (node (lf 119311441764505) (lf 1022401787203895308) (lf 119311441764505) (lf 119311441764505)) (node (lf 1024123) (lf 7231952420594004721684) (lf 1024123) (lf 1024123))))) (node (node (node (node (lf 1138823) (lf 140204511707326) (lf 7231844335302459260950) (lf 1138823)) (node (lf 1351717) (lf 15033475168) (lf 1351717) (lf 1351717)) (node (lf 33539064504365) (lf 8486511175887282241582) (lf 33539064504365) (lf 33539064504365)) (node (lf 14698569931) (lf 1022407284896333838) (lf 14698569931) (lf 14698569931))) (node (node (lf 13624270987) (lf 3375405) (lf 8560262131081817030716) (lf 13624270987)) (node (lf 11745452195) (lf 1080990363466727526) (lf 11745452195) (lf 11745452195)) (node (lf 117111747289283) (lf 116560715481146) (lf 117111747289283) (lf 117111747289283)) (node (lf 130307766132901) (lf 1130506871300915232) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 10403111059) (lf 3359067) (lf 10403111059) (lf 10403111059)) (node (lf 8781505959783715618958) (lf 981897974504865820) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 13758980237) (lf 131956428636256) (lf 13758980237) (lf 13758980237)) (node (lf 1941707) (lf 6493893502061884063756) (lf 1941707) (lf 1941707))) (node (node (lf 119859250946194) (lf 126450682527751) (lf 119859250946194) (lf 119859250946194)) (node (lf 31339772698647) (lf 15301640222) (lf 31339772698647) (lf 31339772698647)) (node (lf 48933972254741) (lf 9371972926716181774420) (lf 48933972254741) (lf 48933972254741)) (node (lf 958515) (lf 7305604285601620901902) (lf 958515) (lf 958515)))) (node (node (node (lf 1220741) (lf 3514795) (lf 6493974574551758274586) (lf 1220741)) (node (lf 8412526040113556504708) (lf 17046757502) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 138551150198964) (lf 123157382692916) (lf 138551150198964) (lf 138551150198964)) (node (lf 6510256157) (lf 1022407285298987028) (lf 6510256157) (lf 6510256157))) (node (node (lf 918813498284261508) (lf 3522869) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 97318390292645) (lf 1035922479140667420) (lf 97318390292645) (lf 97318390292645)) (node (lf 98530627489893313900199942) (lf 9371954898024021098554) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407143297191) (lf 1022425978070679588) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 954846693886673028) (lf 3424615) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 797232803100295312) (lf 1008923970718318620) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 13893165199) (lf 138555109113976) (lf 13893165199) (lf 13893165199)) (node (lf 7584194605) (lf 7010438364923710062604) (lf 7584194605) (lf 7584194605))) (node (node (lf 2214830101) (lf 810742494416699399) (lf 2214830101) (lf 2214830101)) (node (lf 828762948696850582) (lf 1135026961187029022) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 12618104419557713788950) (lf 9298276023513268551766) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8121131093) (lf 7305757407988951777294) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 204817) (lf 3211535) (lf 7231862355198526914592) (lf 204817)) (node (lf 1384489) (lf 963886877550231636) (lf 1384489) (lf 1384489)) (node (lf 105015911309487) (lf 9150666023434607001652) (lf 105015911309487) (lf 105015911309487)) (node (lf 17114554583) (lf 1022408384944848918) (lf 17114554583) (lf 17114554583))) (node (node (lf 783705509597364358) (lf 3162431) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 6936768500368374268044) (lf 12214255644) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7047028807) (lf 139651667968076) (lf 7047028807) (lf 7047028807)) (node (lf 108807456308923179341512744) (lf 1022420481317765168) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1253401) (lf 3473779) (lf 1253401) (lf 1253401)) (node (lf 12282388643) (lf 1080990361923141660) (lf 12282388643) (lf 12282388643)) (node (lf 15101173961) (lf 8412724216084984234060) (lf 15101173961) (lf 15101173961)) (node (lf 1957999) (lf 6493992581253686394892) (lf 1957999) (lf 1957999))) (node (node (lf 34636696870927) (lf 918833288956182580) (lf 34636696870927) (lf 34636696870927)) (node (lf 136901614297257) (lf 131952938975276) (lf 136901614297257) (lf 136901614297257)) (node (lf 66526426882133) (lf 9298194966416557129828) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121131097) (lf 6051252713483388846100) (lf 8121131097) (lf 8121131097)))) (node (node (node (lf 1384593) (lf 3490079) (lf 6936768495413189017636) (lf 1384593)) (node (lf 12416524453) (lf 1135026961791287386) (lf 12416524453) (lf 12416524453)) (node (lf 13624729795) (lf 139650191573046) (lf 13624729795) (lf 13624729795)) (node (lf 1843361) (lf 1022408385213284378) (lf 1843361) (lf 1843361))) (node (node (lf 10805715085) (lf 3490125) (lf 10805715085) (lf 10805715085)) (node (lf 97318524510351) (lf 15301640220) (lf 97318524510351) (lf 97318524510351)) (node (lf 6107537483) (lf 139652204838996) (lf 6107537483) (lf 6107537483)) (node (lf 8855486620552901755048) (lf 1022435875286089788) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 12416393365) (lf 98964972404764) (lf 12416393365) (lf 12416393365)) (node (lf 103915996995749) (lf 1080962874132037662) (lf 103915996995749) (lf 103915996995749)) (node (lf 6107619411) (lf 8486466160781729382484) (lf 6107619411) (lf 6107619411)) (node (lf 16040911023) (lf 7010429358823966933006) (lf 16040911023) (lf 16040911023))) (node (node (lf 10625756950164750401552) (lf 1008908580172857402) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 94905178115550791936065562) (lf 8264979110216524578862) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 136903762043033) (lf 1022407284762116108) (lf 136903762043033) (lf 136903762043033)) (node (lf 2072827) (lf 7969840197942238478356) (lf 2072827) (lf 2072827)))))) (node (node (node (node (node (lf 155655) (lf 1024117) (lf 6493947550754970746902) (lf 155655)) (node (lf 123156108083344) (lf 13691314252) (lf 123156108083344) (lf 123156108083344)) (node (lf 103916399648923) (lf 119858445107246) (lf 103916399648923) (lf 103916399648923)) (node (lf 136904298930377) (lf 1022421578413490188) (lf 136904298930377) (lf 136904298930377))) (node (node (lf 7379454317793767374980) (lf 3277089) (lf 7010609521500759752752) (lf 7379454317793767374980)) (node (lf 1400875) (lf 1135030260460388448) (lf 1400875) (lf 1400875)) (node (lf 42336097181763) (lf 8486457137089800208438) (lf 42336097181763) (lf 42336097181763)) (node (lf 811075) (lf 1022421579353014298) (lf 811075) (lf 811075))) (node (node (lf 1450129) (lf 3539279) (lf 1450129) (lf 1450129)) (node (lf 131404458762415) (lf 17046683676) (lf 131404458762415) (lf 131404458762415)) (node (lf 14698520779) (lf 138552827412566) (lf 14698520779) (lf 14698520779)) (node (lf 1007725) (lf 1044959920871243838) (lf 1007725) (lf 1007725))) (node (node (lf 1269787) (lf 1105948) (lf 1269787) (lf 1269787)) (node (lf 101716973625493) (lf 12482723870) (lf 101716973625493) (lf 101716973625493)) (node (lf 14698602707) (lf 8412697198885266473044) (lf 14698602707) (lf 14698602707)) (node (lf 7584210993) (lf 6936651389728249266190) (lf 7584210993) (lf 7584210993)))) (node (node (node (lf 1335435) (lf 8523817057) (lf 7010555464011580047382) (lf 1335435)) (node (lf 88253503491431971867082756) (lf 15436128358) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 68723570860061) (lf 9298276001523035996206) (lf 68723570860061) (lf 68723570860061)) (node (lf 6510305357) (lf 1022418280012775438) (lf 6510305357) (lf 6510305357))) (node (node (lf 42333143965709) (lf 3457327) (lf 42333143965709) (lf 42333143965709)) (node (lf 6862972516324592599178) (lf 1135039056553410672) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7822338331541218279556) (lf 136351925076026) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8707908163813707907236) (lf 1022425977802244128) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 7748434236364146507923) (lf 3539291) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 62125695672361) (lf 1135020364117164060) (lf 62125695672361) (lf 62125695672361)) (node (lf 1062962225558880396) (lf 131956697071716) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1958059) (lf 6051198665889813790732) (lf 1958059) (lf 1958059))) (node (node (lf 18143888236557) (lf 136348502523932) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015777091763) (lf 1080977167783411742) (lf 105015777091763) (lf 105015777091763)) (node (lf 117112149942421) (lf 9298276022413756923988) (lf 117112149942421) (lf 117112149942421)) (node (lf 679987) (lf 7010483402019495477262) (lf 679987) (lf 679987)))) (node (node (node (lf 188423) (lf 3227913) (lf 7305631313796454940698) (lf 188423)) (node (lf 88858040197222780681601030) (lf 981896877879017548) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 34638576148527) (lf 8265096207105371308084) (lf 34638576148527) (lf 34638576148527)) (node (lf 5704884253) (lf 855765299705135124) (lf 5704884253) (lf 5704884253))) (node (node (lf 25840603766799) (lf 3178809) (lf 25840603766799) (lf 25840603766799)) (node (lf 103915460059277) (lf 1080959575597105180) (lf 103915460059277) (lf 103915460059277)) (node (lf 127008023060679) (lf 9372080998813587701818) (lf 127008023060679) (lf 127008023060679)) (node (lf 1908841) (lf 1022418281623388198) (lf 1908841) (lf 1908841))) (node (node (lf 47832447049751) (lf 3359083) (lf 47832447049751) (lf 47832447049751)) (node (lf 1466419) (lf 1026940568519524380) (lf 1466419) (lf 1466419)) (node (lf 16040714439) (lf 8043735291414593568844) (lf 16040714439) (lf 16040714439)) (node (lf 16175177957) (lf 7010456379322219577356) (lf 16175177957) (lf 16175177957))) (node (node (lf 1946329101) (lf 981879285827190828) (lf 1946329101) (lf 1946329101)) (node (lf 31339772813337) (lf 1135039055815114782) (lf 31339772813337) (lf 31339772813337)) (node (lf 14564384967) (lf 9298239996915272777818) (lf 14564384967) (lf 14564384967)) (node (lf 7852433461) (lf 5903633724897170210836) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 598057) (lf 3227925) (lf 6936804522011184791584) (lf 598057)) (node (lf 3288670245) (lf 1035944471588290644) (lf 3288670245) (lf 3288670245)) (node (lf 1144019321196298414) (lf 9150422830154240180278) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 139653010899158) (lf 1022418280549646358) (lf 139653010899158) (lf 139653010899158))) (node (node (lf 1187857) (lf 3195205) (lf 1187857) (lf 1187857)) (node (lf 8707709976289488437388) (lf 1008908577555300380) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13490512069) (lf 136353267253326) (lf 13490512069) (lf 13490512069)) (node (lf 136904835916005) (lf 1044959919931719728) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 2214797333) (lf 3187075) (lf 2214797333) (lf 2214797333)) (node (lf 1482805) (lf 1135043453861691420) (lf 1482805) (lf 1482805)) (node (lf 16175079625) (lf 9150666036628746534988) (lf 16175079625) (lf 16175079625)) (node (lf 7449927759) (lf 7969822179145682452492) (lf 7449927759) (lf 7449927759))) (node (node (lf 10551816850382935736334) (lf 1144013270459334708) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1116994424628740264) (lf 8265060173910305767468) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 103971162662587912732344344) (lf 9298276032309361573990) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 136904835801273) (lf 7231844334202947633172) (lf 136904835801273) (lf 136904835801273))))) (node (node (node (node (lf 548883) (lf 16980590828) (lf 7231817313704694988822) (lf 548883)) (node (lf 11208532131) (lf 14228185172) (lf 11208532131) (lf 11208532131)) (node (lf 105015911211163) (lf 136351119769646) (lf 105015911211163) (lf 105015911211163)) (node (lf 9150593986187843240088) (lf 1044959917515800588) (lf 9150593986187843240088) (lf 9150593986187843240088))) (node (node (lf 1812062219) (lf 3260709) (lf 8560136023695180660784) (lf 1812062219)) (node (lf 3959808043) (lf 1080989263955099748) (lf 3959808043) (lf 3959808043)) (node (lf 55530505183301) (lf 9371954895824997842998) (lf 55530505183301) (lf 55530505183301)) (node (lf 1859747) (lf 1022435873004388378) (lf 1859747) (lf 1859747))) (node (node (lf 3422724115) (lf 3490135) (lf 3422724115) (lf 3422724115)) (node (lf 105015105872015) (lf 1008918473160097820) (lf 105015105872015) (lf 105015105872015)) (node (lf 14698504387) (lf 126458467762266) (lf 14698504387) (lf 14698504387)) (node (lf 811083) (lf 1044959921273897028) (lf 811083) (lf 811083))) (node (node (lf 50031738724379) (lf 116557158711324) (lf 50031738724379) (lf 50031738724379)) (node (lf 828761849185206420) (lf 1135009369000722462) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14698569875) (lf 8486511196778003169364) (lf 14698569875) (lf 14698569875)) (node (lf 16175177961) (lf 7969669057857863204878) (lf 16175177961) (lf 16175177961)))) (node (node (node (lf 1597603) (lf 8389533793) (lf 7969822184643240591382) (lf 1597603)) (node (lf 99517413499043) (lf 16644087928) (lf 99517413499043) (lf 99517413499043)) (node (lf 68723570745373) (lf 9150404814656219037748) (lf 68723570745373) (lf 68723570745373)) (node (lf 8389353557) (lf 1022425976594284558) (lf 8389353557) (lf 8389353557))) (node (node (lf 81000834017446539126980612) (lf 3211569) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 33538393350157) (lf 119852807471132) (lf 33538393350157) (lf 33538393350157)) (node (lf 8412670172896167501956) (lf 9371900854828492554298) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 57731273252903) (lf 1044959918857977888) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 83418980732527781374738436) (lf 3375461) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11216124826914795094032) (lf 1026937269984591900) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1504262753983447054) (lf 131956831289446) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 2056363) (lf 7010429357724455305228) (lf 2056363) (lf 2056363))) (node (node (lf 33537051025429) (lf 1105950) (lf 33537051025429) (lf 33537051025429)) (node (lf 101717107859607) (lf 1135023662652096542) (lf 101717107859607) (lf 101717107859607)) (node (lf 972894631594852500) (lf 9298140915524447191126) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2056371) (lf 6936714440123032567822) (lf 2056371) (lf 2056371)))) (node (node (node (lf 1237127) (lf 3178765) (lf 7010609509406131847194) (lf 1237127)) (node (lf 100617059360931) (lf 1035940073541779532) (lf 100617059360931) (lf 100617059360931)) (node (lf 69823216705583) (lf 8486529193584326639668) (lf 69823216705583) (lf 69823216705583)) (node (lf 15101288663) (lf 1022425976996937748) (lf 15101288663) (lf 15101288663))) (node (node (lf 81604190059559036492267526) (lf 3326265) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 103915728511117) (lf 954862082686615580) (lf 103915728511117) (lf 103915728511117)) (node (lf 7896134315035445444742) (lf 119860458373196) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 57731273498665) (lf 1022421580158320678) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 118207768879251) (lf 3506539) (lf 118207768879251) (lf 118207768879251)) (node (lf 3557187603) (lf 1035951066443415580) (lf 3557187603) (lf 3557187603)) (node (lf 16174932173) (lf 9150539935839179931724) (lf 16174932173) (lf 16174932173)) (node (lf 16980484325) (lf 6789122472035066576908) (lf 16980484325) (lf 16980484325))) (node (node (lf 18144022454287) (lf 11678048302) (lf 18144022454287) (lf 18144022454287)) (node (lf 11511308765289750364200) (lf 98967589650476) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 14430134423) (lf 8486529217773582450784) (lf 14430134423) (lf 14430134423)) (node (lf 8523800679) (lf 7969669061156398088212) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1384583) (lf 3162391) (lf 7969840204539308245024) (lf 1384583)) (node (lf 7046832169) (lf 1008923973335646294) (lf 7046832169) (lf 7046832169)) (node (lf 1144019321196298414) (lf 116560447045686) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1843297) (lf 1022425977131155478) (lf 1843297) (lf 1843297))) (node (node (lf 2214731789) (lf 3162439) (lf 2214731789) (lf 2214731789)) (node (lf 34637904994319) (lf 1135009369000722460) (lf 34637904994319) (lf 34637904994319)) (node (lf 1646789) (lf 119860995244116) (lf 1646789) (lf 1646789)) (node (lf 136905372803301) (lf 1022425979412856888) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 5972959257) (lf 3408255) (lf 5972959257) (lf 5972959257)) (node (lf 33538661720085) (lf 819750793317302302) (lf 33538661720085) (lf 33538661720085)) (node (lf 1080977173958426768) (lf 9298113889528636407886) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 7449731119) (lf 8560262104693537964044) (lf 7449731119) (lf 7449731119))) (node (node (lf 53328528793629) (lf 954863185621057590) (lf 53328528793629) (lf 53328528793629)) (node (lf 1116994424494424216) (lf 98967723868206) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 103972048137830297449857048) (lf 1022395190134030348) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 136904768684216) (lf 6493992585651732906004) (lf 136904768684216) (lf 136904768684216))))) (node (node (node (node (lf 1204357) (lf 2089087) (lf 6789122477532624715798) (lf 1204357)) (node (lf 12013854883) (lf 14630821978) (lf 12013854883) (lf 12013854883)) (node (lf 9224218816401005428890) (lf 9298086850338686091310) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1794139) (lf 675618017685717006) (lf 1794139) (lf 1794139))) (node (node (lf 13624254603) (lf 3227943) (lf 8560145035292481929272) (lf 13624254603)) (node (lf 11611234467) (lf 1135032459483644004) (lf 11611234467) (lf 11611234467)) (node (lf 97926681079912863791333380) (lf 9298276005921082507318) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 107598678076773038304280612) (lf 1022413883174158368) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 10403094675) (lf 3277145) (lf 10403094675) (lf 10403094675)) (node (lf 8781505959783715651750) (lf 1135019264605519900) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5167947789) (lf 139652607492186) (lf 5167947789) (lf 5167947789)) (node (lf 1958125) (lf 5460875833932270125068) (lf 1958125) (lf 1958125))) (node (node (lf 120409073868939) (lf 125353251864604) (lf 120409073868939) (lf 120409073868939)) (node (lf 31339772796951) (lf 14227767326) (lf 31339772796951) (lf 31339772796951)) (node (lf 5973385285) (lf 8855464092651374805076) (lf 5973385285) (lf 5973385285)) (node (lf 974965) (lf 6936669404126758780942) (lf 974965) (lf 974965)))) (node (node (node (lf 303109) (lf 3293443) (lf 7969876227838769135638) (lf 303109)) (node (lf 6641602578041397330052) (lf 17046683653) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 139100905971885) (lf 116560312827956) (lf 139100905971885) (lf 139100905971885)) (node (lf 8389353501) (lf 1022401787740766228) (lf 8389353501) (lf 8389353501))) (node (node (lf 112711552835723) (lf 3375413) (lf 112711552835723) (lf 112711552835723)) (node (lf 90673421238059478307651596) (lf 139646432690204) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 56630151028807) (lf 8265123232001670463546) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407277777095) (lf 1022420480512458788) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 117110136283283) (lf 3539301) (lf 117110136283283) (lf 117110136283283)) (node (lf 132503030849681) (lf 1135023662652096540) (lf 132503030849681) (lf 132503030849681)) (node (lf 13893197967) (lf 136355548954736) (lf 13893197967) (lf 13893197967)) (node (lf 7584194661) (lf 5682272791614206427148) (lf 7584194661) (lf 7584194661))) (node (node (lf 4093878299) (lf 138547525812254) (lf 4093878299) (lf 4093878299)) (node (lf 105015642742935) (lf 1008926169741606942) (lf 105015642742935) (lf 105015642742935)) (node (lf 48934106587207) (lf 9150666042126304673878) (lf 48934106587207) (lf 48934106587207)) (node (lf 137454121795762) (lf 7010591488410552565774) (lf 137454121795762) (lf 137454121795762)))) (node (node (node (lf 598023) (lf 3293453) (lf 6789140497428692369440) (lf 598023)) (node (lf 8486322021408760414342) (lf 1144026464464650316) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 69823216672799) (lf 8855473082258443518004) (lf 69823216672799) (lf 69823216672799)) (node (lf 17114603735) (lf 1022405086409916438) (lf 17114603735) (lf 17114603735))) (node (node (lf 96216999387275) (lf 3473723) (lf 96216999387275) (lf 96216999387275)) (node (lf 130304812884133) (lf 1080962874132037660) (lf 130304812884133) (lf 130304812884133)) (node (lf 1646665) (lf 131955086458956) (lf 1646665) (lf 1646665)) (node (lf 66528037642341) (lf 1022435873809694758) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 7896026202252887867526) (lf 3359091) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12148170915) (lf 1080989262411497500) (lf 12148170915) (lf 12148170915)) (node (lf 16175079631) (lf 9150566957436944203852) (lf 16175079631) (lf 16175079631)) (node (lf 16980484269) (lf 7305631306099873546252) (lf 16980484269) (lf 16980484269))) (node (node (lf 34636831121423) (lf 1144009971924451374) (lf 34636831121423) (lf 34636831121423)) (node (lf 101717107974313) (lf 119858310889516) (lf 101717107974313) (lf 101717107974313)) (node (lf 1777753) (lf 9298194964217533874272) (lf 1777753) (lf 1777753)) (node (lf 7986798647) (lf 6936669407425293664276) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1384581) (lf 3293463) (lf 7969849211738563002400) (lf 1384581)) (node (lf 12416524455) (lf 1008926172358901850) (lf 12416524455) (lf 12416524455)) (node (lf 13356277955) (lf 131953610063926) (lf 13356277955) (lf 13356277955)) (node (lf 6510288929) (lf 1022405086678351898) (lf 6510288929) (lf 6510288929))) (node (node (lf 10805715087) (lf 3293511) (lf 10805715087) (lf 10805715087)) (node (lf 91277957943849737030778894) (lf 14362001436) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1908937) (lf 131955623329876) (lf 1908937) (lf 1908937)) (node (lf 136905372803241) (lf 1022424880169648188) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 12416393367) (lf 3539327) (lf 12416393367) (lf 12416393367)) (node (lf 103916265447603) (lf 1080959575597105182) (lf 103916265447603) (lf 103916265447603)) (node (lf 1728595) (lf 9298276019115222040654) (lf 1728595) (lf 1728595)) (node (lf 16175194287) (lf 6493920524759159963662) (lf 16175194287) (lf 16175194287))) (node (node (lf 87046200935750735069642768) (lf 1144014369970962486) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 94905178124558541550665770) (lf 9297978763947629002798) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 136904298930391) (lf 1130488178260787212) (lf 136904298930391) (lf 136904298930391)) (node (lf 1040507) (lf 7969822183543728963604) (lf 1040507) (lf 1040507))))) (node (node (node (node (lf 1204359) (lf 8523849849) (lf 7305631311597431685142) (lf 1204359)) (node (lf 29140078338083) (lf 15033171975) (lf 29140078338083) (lf 29140078338083)) (node (lf 33539064504349) (lf 9371954891426951331886) (lf 33539064504349) (lf 33539064504349)) (node (lf 14698569883) (lf 1022408384407977998) (lf 14698569883) (lf 14698569883))) (node (node (lf 11476885643) (lf 3440941) (lf 8560262132181328658494) (lf 11476885643)) (node (lf 12550791339) (lf 1117019159478976517) (lf 12550791339) (lf 12550791339)) (node (lf 125907840311491) (lf 119859250413626) (lf 125907840311491) (lf 125907840311491)) (node (lf 128108474179749) (lf 1022421579755667488) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 12013723795) (lf 3391835) (lf 12013723795) (lf 12013723795)) (node (lf 8781505959233624260750) (lf 1008919572671741980) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 112713566560397) (lf 136354475212896) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941675) (lf 6936615359831718608908) (lf 1941675) (lf 1941675))) (node (node (lf 119859250946186) (lf 126452897726492) (lf 119859250946186) (lf 119859250946186)) (node (lf 34638307581975) (lf 16107044894) (lf 34638307581975) (lf 34638307581975)) (node (lf 5704818709) (lf 8855473099850629562452) (lf 5704818709) (lf 5704818709)) (node (lf 974947) (lf 6125039686479826386958) (lf 974947) (lf 974947)))) (node (node (node (lf 1351813) (lf 3547567) (lf 6789122479731647971354) (lf 1351813)) (node (lf 8412526040113757855876) (lf 927853682484691020) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 138551150198956) (lf 131953475846196) (lf 138551150198956) (lf 138551150198956)) (node (lf 8389402701) (lf 1022408384810631188) (lf 8389402701) (lf 8389402701))) (node (node (lf 7527046280383705464964) (lf 3408183) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103915728511147) (lf 11677319196) (lf 103915728511147) (lf 103915728511147)) (node (lf 98531217785703672605851654) (lf 9298239979323086733370) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1071984270166999238) (lf 1022435873675477028) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 7822230218758660702340) (lf 3457383) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1080961229026328744) (lf 1035945568885194780) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1958095) (lf 139654620758136) (lf 1958095) (lf 1958095)) (node (lf 8389501029) (lf 5903651734897633214476) (lf 8389501029) (lf 8389501029))) (node (node (lf 33537319477261) (lf 11543814188) (lf 33537319477261) (lf 33537319477261)) (node (lf 855785096552431766) (lf 1135030259721961502) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 12618104419007622332438) (lf 8412724223781565628506) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8121131061) (lf 7305766415188206534670) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 335889) (lf 3244303) (lf 7010510433512864399392) (lf 335889)) (node (lf 2751782949) (lf 981901275925528660) (lf 2751782949) (lf 2751782949)) (node (lf 140200551866551) (lf 9298239976024551850036) (lf 140200551866551) (lf 140200551866551)) (node (lf 17114554575) (lf 1130494776001740822) (lf 17114554575) (lf 17114554575))) (node (node (lf 927820697673220230) (lf 3350935) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 8707709976289488486564) (lf 1008906378532012060) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5973286981) (lf 116562057658446) (lf 5973286981) (lf 5973286981)) (node (lf 108807751456828358694338600) (lf 1130506872374657072) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1677910037) (lf 3506547) (lf 1677910037) (lf 1677910037)) (node (lf 12282388627) (lf 1117019159478976540) (lf 12282388627) (lf 12282388627)) (node (lf 16174915785) (lf 8486511192379956658252) (lf 16174915785) (lf 16174915785)) (node (lf 8523751535) (lf 6936714439023520940044) (lf 8523751535) (lf 8523751535))) (node (node (lf 34636696838159) (lf 954862085975212084) (lf 34636696838159) (lf 34636696838159)) (node (lf 136901614297241) (lf 136350985551916) (lf 136901614297241) (lf 136901614297241)) (node (lf 66526963769431) (lf 9298240002412830916708) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121032793) (lf 6493974571253223391252) (lf 8121032793) (lf 8121032793)))) (node (node (node (lf 1646737) (lf 3522847) (lf 7231916400593078714404) (lf 1646737)) (node (lf 15637749925) (lf 1144034161180262490) (lf 15637749925) (lf 15637749925)) (node (lf 14161600707) (lf 8043699250522946633782) (lf 14161600707) (lf 14161600707)) (node (lf 15101272225) (lf 1022413882771505178) (lf 15101272225) (lf 15101272225))) (node (node (lf 11879456909) (lf 3408207) (lf 11879456909) (lf 11879456909)) (node (lf 105015240155303) (lf 15435874332) (lf 105015240155303) (lf 105015240155303)) (node (lf 6107553867) (lf 119861129461846) (lf 6107553867) (lf 6107553867)) (node (lf 9150634525732254580904) (lf 1044959920737026108) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 14563877013) (lf 98959536390151) (lf 14563877013) (lf 14563877013)) (node (lf 103915996995733) (lf 837769590141796382) (lf 103915996995733) (lf 103915996995733)) (node (lf 14430150867) (lf 9150548947436481200212) (lf 14430150867) (lf 14430150867)) (node (lf 17114718415) (lf 5682272792713718054926) (lf 17114718415) (lf 17114718415))) (node (node (lf 10805772432) (lf 1116994971229945914) (lf 10805772432) (lf 10805772432)) (node (lf 94905178124557991190806554) (lf 9297996778346138517550) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 136904298930389) (lf 1022408384273760268) (lf 136904298930389) (lf 136904298930389)) (node (lf 2089211) (lf 8560136008302017871892) (lf 2089211) (lf 2089211)))))))
set_option maxRecDepth 524288 in
private def p36837 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e4c4e051a7a36234cc608824518f54696654844b18f545268a48818a27724fc46b45bb8faa16ec89d86b0a18f25a44284ecd99f618b466d49c1a37a1c8c3ca87eb236a0a0408389c114662a6e51a808693831fa43ff89c11472208c33c8a1c9383041c3f591b50e461eac88086c10502021c02987ff0fe6200c51e89fb14521d943e78ed1066a2a6c4e0844505161094766843b07b627ac86391389da31ffc51e87cf0eca200c4fd87f3139e113c1478ed107b6276c210834b218e0fda768c7ff147a200c4fd89cf089e119c4f582451da13c068de87ab0e46200c8d291b3234e1bbc3ca86a30fd61a9414081070082021c88080530d8228d44fd8a291d9a109421089c1046a276a766cf011d9a1abc77d51a7a37a1c8c8d391ad05021bdc3ca51bd8dea46ee27a87e8a35b46cc8d651b9820a021a8d3c7ed1a5620043ff8d0d234e17fc3178cf2a35b1ffc8d68d2aa36f10845ad51b3a36a1bbc8d951b58fd206143f551b39a561ffc69688011046346468685610c66334a8d3cd2d104634628d2d1a70fd61bd437b87ed234a34ac3ff91b31046346430491aca3671ffc69651a7a34a34ac3ff91a7050a1bd48d68803236546c63ff880308ce46c28d9c3e3087946c612c8ed0a35b34b44118d19144615a48d651afa15a22fa8d6ca25010d46ae2f7884980d2212448b51a7a34a34ac3ff87230f2a1fa4140810709ea06148d38a9895371cbc3919101010e013418f488d92c6223254cca991536021a8d3c8231a32288c51291a6a34b1eac39188030dde46943ca86a5059210ea8d4c0fb010d469e14087930ace15a43f4819f830a021a0cec19f004a06728d2c7ab0dde1fac1c186a4a3470cd48d0c7770635465e1fd91970c35467e1e083b9023a05dc0aa519d84ce089a8cdd1810c461ccc2c7858d05360a5c0185199820a081c0418572a2b31ffc3c09158a32f236c4708926a32b1ffc3bc881ca2ff1f648bf480f9002203a8c9c7fd101d242e4b2890aa3231d844a4c715129214aa482c92d1209463e0c28281020e021a8c6c8e111b5462e461893f92aa24fa89cc7fb089644e28c4c7fb06a211241fb5187820e15d40428344a30b451c399513d8d0a44f28c1c0f901bd460639487b10c4545fe0a383a4a2fb12ec358517b86c216ac24e8030a2f31d244085177835606f47ec517589e6021a8a7c5070b02188a853c803214a105c853836106c6453a8b9c88722e3212403450a590061cc415182a5214945be44288c992c623224a4c94912d623fa48cc919119b24ac466516d8afa16f28b5c6bb0dfd2106420889c929b253438a51698e9a457e285915ea2cf0a7c399515da2ba242a48ec96d1239459640182a5032e105a8b1c07f010608028b0c7752209183e08e815a8c17182c041860e8683160c2c28030867f0d0403e833ea24b0694892515f8eea1cca8aec96512e11ad634286b4a2b7140c8a2515988c220728abc4631039455613c82730d49251e345868f04a9249642089470e2920f641e8924a2a725ac48f514f8a22453a8a8c0a1032a453e2878030a29b14242828030a29700b40cd4481814212040928030a29344fc4b851478d1a1a3c01851458eb244128a1c29f063522ae3448753220920ee3428715129220ec4b78818907f20fc4555141914a44fe4b2893ca27b12ec35a513b927e2554486513986a20fda89bc28f06a20ffa453c955114d44d6129877d04ad44ce08a813ea2630144129877d21a944be1e98069119621264a98848a25b0d7c3db8121077544ae23b84d0a25300fc139820f0475449e0818208817700ec16780baa24b059c086812d03f22194891c9691105046608d81190f6d44861aa8410a23f0d4c1dd511d807a0d4c1af813aa23717043db5119824a168c30f8590a22f00f40be80868d7b1a2c35e8732a22b083c11c511384fe1bfa23ec05308fa140c26751118a6a19e42b6510f80a20a5414b8254a21b1a2434684a8a21741d426e9078a2131d443a586fc86130c242078215054d441e274853909a9441640182990e65440e01d82d90a4a02fa880c05104ee021a87fc117027543f613683cca1f706640cd840f21f3188439950f7822e05f409d50f5852a1d64879c5070e6517362e687b6a1e306040ff50ef89d214e42b950ed80a613b404350eb87d61b9c11d50e98b02066a873c68b21cb1ffc3db50e387220f92870d0db017a1d6416f50df880a066286ec0fd03fd436e01d80baa1b322bc445c9691115435613990d4a1af060410350d580a2083c12b50d385fe014413a825891df259c47748d38aba021a43dc8d312d621ea868c44d019a078a867c7fd0e9e2042866c7f70fa6115c40c50cb89ee021a382c7050e121ea41fb90c992b6259446a50bb8fee114485d90c7a15e2062862c07b0c1915c64b688d08ad715ac03f8570a1571d1485543e98d061f143a183e8a1870d541c850c18d121a8a85fc87312c6217a85ec8010a0e188a40ac7fd0eaa205285dc7f708a20624211828b07f542e627887e8a16f064c1ff50b5828e0782859c233010d42c634484a50d5542be4b790ad92d6234a855c0a905711a661a583f687d3089434c43e787d202041f350a986b60d8412b50a78c461ed420b50a58c4616342c78030840b1a2c3be82510d89080e101807b0409428e27d84bb0a551bee03d808106891be637c80850df5) (ReplayFast.packedGroup 6 0x1a2435548118ffa2042901c04d2405453e400914e804300fc010472d8e8e1cb2786c74d1e1946064009180928f01444a3510d80824432419c8330025487606e809b2437027439952198ca6067290bcd3918220c8c5f0521589a61a3423f87b6a4273ce47e381ad200948463db81272411483e39582a5054648363db920b8b12162c01852098e56482272fc16b0072397a904c7290146451a903d081210a0e7481252058a6a15b43298512a40703ec29b91fea4030a5407d81010632435417051ff813a037a8fec04d00a20c628fdc6ef0fd10ad63a18225056947e6347872b04760b828fbc4fb0a5947d630287eca3c70f7c8f146a3a1721a8a8f9c5610c9e144a8f8c5f30fd947be2bf85ae8ecb060c10446078c0e1d928f6c17902ee1fb28f5c7e90fd647a60c283e4a3cf16043db51e5a03a00ac08e82550781478e1ee8086a3c31bdc1ee87ea804301bc010823aa08b3d4c0e38fe4a03b013c02883c09f533ea480e81d92089477e00e801f033547765d18d2103de2c128edc6030fd1474634287690fae091435948d1807a01048e84841908223428ecc5c50fd9475e341892f116e1a5c1b886c707861faa8e2c68b2389475650b86531439474e8d38fd69143255445051d18bfe16ca8e7c1ad1ced473601e803f1c8a3adc1b68ee8a39746b451951c9807a00fc86151c7a07a3f7c0d68f4ca35b260c8d6864314391a661478698a38b1ba452b51c3857e1cca8dec6e923671dc43ca51b188be297a8d6c64b0ac22812481c9551205469e8d28f51035a41028d2c1a503723d12864c3ab0fd5397e2ce8e5e92671fec147844707ed22ee1b8893312aa22ea786c03b007e0cd414a82e0913f24c44b2889e9e03229c46b4ed1a1921ea2764c03d007e3ab61a983db071d3aa61128eb69d4b097c76c483b907601a217ec2fd060a1062542c069107602ca53ec335088529ae03980770679297e3b9881c94af1dc4360472d8d121cb249ec93d12ca2402523c35b07711cb637786a2872f0e5c01d80410e5a149c5234a5590462872523c03d008220043ff87ad148e295453e8a571cb218b45354a578c4e2a1252ac03d008220043d686450b62297a524c9551265291e01e804114ae29545238823149239643178a5f948218cc52f4e598bfe16ba726c45718c5280602280d108b2034a423c963108e01a24e0cb73089e2e1a4acc8010ffe199a45cc2ff04a921be48887cf92ce21ba3b2c609010d1c8e4b589590f510e5e780876513821ba437b91bd0e5e1c8c3c983970fda1f3c45c8a010fda1eb471dd1170b5935e66bc8bd108422f3a6bcc425085630c26adc1f7236621ca45cc3970f261ba437b88b90fda1cbc3918a010fda1a440439117030205dc71d8ead1ab612ac25785610b3619c423b8e591d5a1eb42ea8ea90b7235e26adce3b1d5a3a942ce87ff19fa208c67885611c9922e61cb87ed0f261ba437b8691117215842578d5b222e39364008e4d1d8b33bc3198cca9c9b200472684930c5e333a726cf0d0b36393272fc9d1025e3886489886592d221926adc72f0e462806026805106323b4451448b9900222e24e8c4df0bdd20ee86388448fe722140fe4397872e1f3e2b4855b10021ffc33443978fce1e4c37486f70d8e19e43e086830ffe1fcc3d7872f0e461f3c2f98605010e013c026805110760c641de89d11402356c3b487d7048a1acc7108ec91d8a397c49d893d05de0e5c4b5896512b225c43d4857d103229d26adcaa510462a0a500c9f1104627da3e7c73f0f9e27f44008a0114b736143228d54940320043ff863f1046356a4fec6290c6618bc6a4483b90021ffc41d47cf90021ffc3f9872f0e46200c2a78a01009a014418c87cf107729dc4118a7e8f9f27443148a891506296c4fe844f0eda1f3c27f828f107527464eb882313a14526085814a940320043ff80870bfa198a45cc6751a1618bc678476593821ba437b86c71e0246f440087ff0fe61ebc3978723235a22e43f68a010eca2a6c8d280870bfa18148a4854f0cc546963f688010ffe156c2b291490be6198a8a4c8011d9935468a48d511ac218b46c84d518c4a189c6a851499b82356431c8d8aa24705e40a94efb865e0f4c555c8c9116121468918850953718244eac569010d1d96341804f009a01445558aa306320ef43b287cf13aa27d412291490d6528063ff87af100611145008efb010e05e41dd8a9a9df711143978723234922e639191ad13821bdc8de872f117211145008efb07be021c8d2c0fb06361ffc4018ca91a82113c6084efb8ffe200c54dd1a51a81280622287ff0f5e200c0278051155628041e0844b13e923064b288c0917327043f391ad0dd21bdc78091bd1172470c54d806d07c605f40bb83df234e46c412b802f1df61a4440087ad0a9e12a42d78ecc9df7469c8d88257005e34cc3d684d10baa341c401843b19522f846748c430976107477d51c3900215a42b28d15238334843138cdaa37f200c21f48b9938246b437486f71e0246f43ff87f30e5e200c8df88b892b725944ad87a891730f0c51a8d41195234cc04387650f9e040417182e1083608741c18c4310320d2c3e2896f06e225ac45c51bf8e5e200c03683e307be469c8d88257041e10f416f4ecd9d9a345248ac9631229216e4b3885aa36b24548d9c963110946c63ff872f0e46200c2348316a35b)) (q (ReplayFast.packedGroup 6 0x4a9e4168d36a54b07bc58052a3918a1ea238ac83f0e294a8646483d4a53f483c20b529d812200c294dc76b21994a660a385dd0b794a5e0b98152a52b0d5420b5293846a1a928c5d18b074133062248cc085eb03343b782f4a523219c0965173a2e607d2947c35122fd4a3604280810c29247e48f85bca5171cc41715289828e1f648b6452d89fe03343b7852ca50f0d441fc528582f20562941c5030cc94a0603e8081040149fe38b881ca4fb1e0440e5185832e06542079184a4f715fc2d6527983020fb293bcaab066149d603d8574a4e706241fc527186aa0e32937c40503390b5e16b8732a4db05d40a9526b846a49a63a986aaa4cf01ec30a5265880a11a2875c581229e065c875526386aa1eda930c29f08d9497e04d80e4a4bb0a64890525b854649661528340a4af025486d5255845e0b7a929c6e7234949463db847b094d45768ae85bca3af13f40c991d68efb1b9c3be51f38cf247ca3bec6bf0d861c5c3be9249a2aa4924129524f8b0216aa926c213046d492e07d831aa493083c352524788ee133a922c58123e6469425284f90c2605fc2d8491f921e247a921c7790d8a1afc13c8702a48315fc2d540d78542035c18d523f895216aa91ec68b0b8e446c35f86c5042e48ee13c8252a47305f41f2523782320dec09d5235892a23b403452338b02128c2d546a38de21a8a918c09901b948be3f5922d89f21fb2915c11502a548a608e922782ee054a912c2850df9488e14083e4928313fc2be893b1282454c482890f0c3614c40ec85bea4430c6c18e829d04ad487e0be813a91b70a7c20847a188a2236c3d0521d844a441a900c09901c947e608c813aa3e7160425285aaa3cf05343e78838a30702648c151e58132037a8ebc28b21bd46c604880dea34b1d4425290c0a33f1d3c8c9519d81f6038a8cdc9031245465e3aa9192a323171c309517d85061bf28bdc84522af22d41985149851e0ffa89bc0f901c5446623b84d2a22320cc41c51078f8a475a875c36322f52a160198a84a1c320048cd50df8ff6465a85bc4fb2321428e13e90ea9537013490e4333866648024b6c68923f125ae29a91f292d30d7c8f245bb8d0a16ea4b3c5671535259680e919e8e0f00ec87047058e0e1c12351c6890d45258e3ea917c92c3014c883495f8ff642da4aec7672145255e40091e692ab1ffc8d849538ffe455a17ec80305f925460dd91a48d331fec34c494f808e452245cc0511171253601b919c9297111c89b494589ea444249cc5c1223124b604990de87f71fec1fd46958d061a52096c03502591ac634286b0845300dc114422b806e08aa113c037044d125e01c8496892b00e424a449980721262057c033015d02c601980b0815700cc05540ad806602b2059c03301650536023814c8297011c0a54149808e0522098c0350261033e02280ce81a7011406940d1808a034206ac04501a9092602482488497012412542478092091a099c0350265126e01c849a845b00dc116424d80920932097c035025d12fe02584be8983012c26044bd809612f2262c04b0989130e02584c28d671a1435948e392da238a23ac96d08e923d64b6893891d3254c474489992a62262447c953111d21564a988549167254c45948f392a623d244bc963112d21ce4b1887290cf258c43348e192c623ca462c8e1118922f647088bc91472384451487f91c221fa487c92d121d23f649688fc90fb24b443e493192aa2532494c9651261237e46f892891db237c476491b91be246a47cc8df11f124ae4958944916b24ac45a489b9256226a448c92b112120d64b4883491cf25a4473483392ce20ca46ec96711b9224e4b388928f5325843d4491f92be1ea247dc95d0f51238e4ab87a88e2b254438a484d929e1c52425c94b0e29139647d84e488eb238c23a4069909a01a2422c84b00d1210e42280689073210c03440139072004a41bc837002520d641a801291b7236c470897710311e86228819307f21e9c3fb83fb0e261e84386881912de25ac48f861a87ef1fec1fb43ff8ff60ffa1fcc7fb07f10ff63fd83fc90331fdc40c461b8ff2186a34bc6830d2d47fe02691fea247013c8914a5f8ffe297a8c1c04d2305295e3458a56872f1ff41cb51a3852a468a8bcc7fd22f144c61399130a26b014489a40bb81fe02ea8aac68922a944ce01e9132a257014c895460f809e183a890c8032241445613991148613027c18450f7807a43da87fc03d21fd440e080910284a70144129425580a2095212bc05104ad096e028825a89a7014c26944d180a61342267c053099d135602984d4903b1ffc40e425980a2096211cc03f047142a602890a88833200c20c46239002188a409c7fd1025030601d80c0817b00ec05e421b8d1e086a241c68d0905050601e8140827b00f409e413b807a04ea070c04d01c1039602680e48d8b1a2c3624155809e05520abc04f02ad056e027815a82b3013c0ac40e3809a038a06ec04d01b9037e02680de817f00ec05f40c38076030a09fc03d027d054e0278152828700f40a146a58d121a92354c6890d511b0e34586c28d831a2c36046bf8d161afa11bc03f046d08fe01f823e847700fc11d423d807e08f2254c0410951129e02084a6895b010425644ab808212aa257c041095d104640184108827200c20944159006105220bc803082d1a9e34486a68d57) (q (ReplayFast.packedGroup 6 0x11dc271907900f6135c25291578a7233ca6cec09f033533ce26886e50add2176102907709be41cc26d907508ee138c83c806709ae3a7c75084a709561534348869f09a2416c35686bb20be083442e8fe502e605f408c901b20d20e741258895111608ac1b3814090bb081483b84db20ea138c83c84d709be41cc23b84d10d76417c106851b1d423a7c29086b70e66148c7a9807b0252071c2cd84c506da41a40bb901b021648f47d386018136037a262c06500ce08ac1538132891b224c44442a7912221aa102c2a7040a01ec26b8601268a13148ab8cf30cf23674996885d091933ce6799157898a0a9c30084d70d22367425790730922123c6654d9d8a46455a679c679098a05fc1538601268a08147f2807b0102135c9a38d9d095e12368398cd3091a33ca6cec4d70a9e148c37e9073232a167c6ce8d8d1052365a9a3c85d0a46149435544c582fe05e480d82a70c024d14102818520d201ec04084d70a7241d426c9073098a12bc33c885d8c161bbc2ba45f580ca016c02b87cf10660534106839504ae417a262c53920ea136483985151ea64d147f2810b00ca018426b9045098a12ac01785411f4e022c2fa80ac898b019403080670989034604580d1015a431c42e4601854e18049a2c53922154a463a98733058a1a9291ecfe500ca018428a85231ea64114045812f21b34bc405646018c021814153807b0102135c86c85750e0612948abd07309b214e483a50d98eea153c3c79193093e0d9440e8d2319ba18fc6a0449f9a3e336431f8d3c86cb207c4138d20854f08140c2906902f2406c26b82a720e6138426c907920ea135435d905f077e0e741b286050c02465463c8c7d104e31d21b2c36500f6127c33c8572893f1584374860a86cb05fc7f2807b0ada18042cf8c6e854f08140bf8fe5030a41a403d84d7248e442c153856d0ade18043c28793265a419482d836d21b10a9e153802f02f2406c0bf8fe502160614834808100ca148c24f904506ca17d64298867025a0d9c1b6823b20b50d960bf8523208a3d4c1538515005201ec03080ad0116037c7d342a789ae0814923910b02f2406c0bf8fe502160614834806500c2019c15385150a463d4c822836509561316348869f20b612de1b6812d10d2215444780ad001608aa1b2c17f040a148c8228f530a2a135c923910b02f2406c7f2810b00f60204032806100ce164c2528605025e1c0c43487850f2622cc42a9065015a0224045832f1f4e0ba407042a780f615b430084a6840b05fc7f2818500f6135c2fa85f9040a4d1c2b642058bfa05e480d817f1fca042c0c2906901024d1483982050a464114153854f0a5216d4032806709ae4d24380870320ea1ab4348869f20b60db4096886310d223bc44784c5002208aa102d34520e617e42fa85fd02fe3f940bc807b0102135c2918573208a0814153c5c722150866036807501020a54150823706b200c2102c5210a363a7c75087930f1641943998205103a4d2a102c7852036135c74f8ea10b8e41d425b9193040a12ac3728d1b19ea18ec69942058b821edc10c85c70b6a042c032806100ce135c014802d093e1bfc1b28395040a4b340a682a710ee0aa48ab4365843201940308067247a0ba414f832f06ca22c41b39290a69b20b46a0534b99ce338c4138ceaa69313342a78700a68f135c9a5934920b64cb49a3534b89ae41e488584e10992129c839534989ae15d43c2906906da1e4c83290d9268f41cc9a2c4d90b8e41d286cc4d7095e129c348802921b20aa415680bf1ea543660308067045a436419853438116034a157c06100ce0abc194534189ae138426f84d920f241dc83a85c709aa1ba4309533f8b8e133a99ec09101ea037a99dc7b307794ce604a810101794cde13d823aa66b09f411c53338c6618dc58753318206435a997c20d0456092c34886ad0dfd45d60209174801f45c4034887511f2053400784bca65b1a7c257532b98862f8420e8ca8a653023c068532782fa0e42992cf111dae1abc78a5323875a0562371c84512561b8a990c3ad02ee0fb288cc4e722314c7e1068226a63b0b2c11c531b88462b3298cd319083a107c55d531997a210a45725317860a03e419e5315885a2aea1fdc44d051e434443d83faa627208c69c52cd90064b321a6c17f0285087e1a6821f06e54b2e9658d38a5db0d6c976531186c6105a987c0fd01854c360ba8158a61703dc071530990ca21c2983c77b0e654c16049819aa60702640cd530188b24bfe3b68818a5fb07647d352fb88660d54408871f082d4be620c836302b54bde1ad83baa53315e494c52d786b6117c96b92d8a5eb1054393881ca5e70d6c22f8412a5e3215443452ef80f60d0a976c45d25d70a7c20c52e990de17aa973c1250b2200a40cd52e58eae10d440852e3823a05524b4c96904aa009c0cd52e186920e8a96fc28905e94b761ed92c0a5b7051c1d152d988be207296bc72708314b56232881ca5a710cc40852d188a23292967c75710214b361ad87b6a597208c68e52c980f604f2963c82716a14b1611287c50d2d4b0e2108698a5830d4c1c649538f02254a95fc44d051e257a95ec3db0fd94aee1a983db07154ae614a82e2a56f0a5418d52b5852a1cca1b8c22506e14ace2bf87b6a56317fc3f452af86aa483c89052ad89fe1dbc29852ab8ef21b12954c4070f6d) (ReplayFast.packedGroup 6 0x41dc032848710d244ce097810b2036172c0aa448780c2019c42a888f0166123c11442a780ca019c13c828520be41a4106836d02660a9c1134471865a0ab4052848d20ee0194030806709ae41e488584e120e611dc23885930b523f94822848710a602ac05980090016145409784a910d21a444478228890f0294246907709c241cc2d490451fca164c020820500ca019c26b8867112e04bc099810900120034085836d269e406c83486cd0b9644040ab905f072a092a238d10b20f213848398477043a135c243432d855a087426b832d20f2442c270907308ee11c4243c4ab094e1d44352447181f63e9c0458477091a41dc26b85a90c024d3c7f2810b0d22406c25485cb0aa2491a196c2ad08e203ec7d3832d1fca121c9a8913320e6136483a807d043a123483b806709ae08a4116820d06da417c83486bb0fce17d4380878f0d554d46243847120e603ec7d384d920ea0ab4246907709ae1a4424785f50d5a1aec82f820d2695121e1968fe508e241cc07d8fa70116136483a807d055a123483b820500c2135c243848f015e214c42b884f111a22d49ae800d0216253480d836d0b9641a43f38610890f11c483980fb1f4e022c156806100b6015c033935704524d44444888d021220cc4298487015d4d5e1968fe508e241cc07d8fa709b241d403e82ad091a41dc102806709ae083482f86bb226608b41b690690fce18542b48700a267022c0528061111a214c82280aa865b11c483980fb1f4e022c03e82ad00c20cb4084800d2266223442980af0156123c9ad9350a26701f4238907301f63e9c196800d0212136483a82ad091a41dc102806709ae253411483670d22123c09f85f50d5a1aec9a5905e8beb01f437e86ff0ab617cc26a432d8116136483a82ad091a41dc030806709ae4d5c055885310ae213c44688b510b64d74114822d04160044106836720be1aec12a82e926860cb42fa85290f0a13542f987008beb081426b813f226600b480d84d30b6a17d29aec4d920ea018402d805700ce135c34884891066082c106905f0d76095437e82e90f0a0cb29abd35726b7123483b82051d3e3a842d281cb036a41b482190ff26b30dfc3db5357840a04f408b9353836a410a238c47101164d52439c117027911c603e82ad014a123483b820500ca018474f8ea108e2164c2d485a30c023f94822810b0156406c429886702660d9c1b690690fce0fac1d4c3a90f6d11c623882ad091a41dc102806500c2019c26b84ab095e00b428a80af10a623242b186150fb61f9c83483d506ce0db409f8fe488e301f4156806100ce1a449a784710a2a02bc429888d0452082c0068011041a417c2b1848d20ee081426b8e9f1d4221cc306901b0b8a4d4a9aac0fb1f4d11c626b82ad0d224d3c253847b005e00b403e848d20ee081474f8ea108e2406c9a8820d20be19e49a9c6150dce1edc1da8256a6a30ab4052820500c2019c114888d10a602ac09e9044a69f0294246907700c2019c2d48601208a003471dc0ab0452224442b44718d220ab4052848d20ee01840338e3b045222244468853015611c42d4904488e3081402d805709ae129c0168471027a20cc0858fe49c7701f4156848d20ee082c0068011041a417c300867910e7123483b820500ca019c26b860d0c2a16d43ed87e70dce17d48348257118e0e541e94601814a123483b806500c2164c2d48fe5208a169e05592f1025d123626d90750c0203ec7d385a70a7212322d3c60102023d4c07d8fa70116041c832807d0b4e406c26f90730082136c83a847700a6138c83c806500c2135c74f8ea10a2a146c2908551099e13442da86ad0d6e1aec399905f1c764d2c057820b001a0834429905b10e61a7c11c814b09560a6c0ec857f00621edc09190429c770aa4156905b0d3e084411c46018b4e406c26f907309b641d423b805309c641e410284d71d3e3a848ba827904fe0a14141905f20b641a4832820d073a4d3c28a85230a3614847a982ad1c763e9c29e84d10d6e18043994e3b80c2019c176808b1c76091a9a7c47722ae12a2246c4e320f2137c83984db20ea11dc26b84a90d3e416c348806709a233cc35686bb0202041c82f8f5320ca0834176848c8b4f135c26d907509be41cc23b85a6891b0ab4124848d04514d2e030806705da022c1248e3b815e217686388948b4f14e42e984ce840b135c102907709be41cc26d907508ee4d3c255807b09c641e442e93510b4e01b404085390ae61ba43388e3b26954d3e102907709be41cc26b807b09c641e426d907508ee21749a75351840a41dc26f907309b641d426b853922554d2e83485d18fc6347a2d3c85d040a41dc26f907309b641d423b84e320f201ec26b85a7094e4d2c2bf91188b4f2174102907709be41cc26d907508ee138c83c807b09ae17442d384ab269f14e49a3c4d10dca15ca2e8c20520ee137c83985d12036217426d907508ee138c83c807b09ae3f94085859b247a3e9c29e84d1268e15cc37284aa8ba31ed4102907709be41cc26d907509c641e40bb85d10242446435d83b902b54d2e2ba86e509514d268228523268b024c05e485d840a41dc26f907309b641d426b885d268a14e49a3c47724f6133a9a2c85d040a41dc26f907309b641d423b84e320f2020426b817d268a12a42b091f50e054d1642e820520ee137c83984db20ea)))) (q (q (ReplayFast.packedGroup 6 0x41c02b906500ca41cc27084d920f241d43c990ef091a19e483b40658082015c832848d20ee081426b806505061e4c043804f009a406c7d3820b0b2616a47f2810b247a19e42ba420b80a2417c26b848d20ee008c027901b040a129c29086790c2a464c3f383bf20d20e744f78051009e0f0c1ce83bf13e218ec4fa4065891a41dc10284d7221611dc29d82af221614ec28a805720ca135c020820500a6021c13d905b04ea417c106828120d2082c7a99079091a41dc032806100ce164c2d48fe50db60db426281330d9a218c434889310aa092405682e90112022c7d386ed8a7a038229dc05720ca135c020820500a6021c13d905b04ea417c106828120d211dc2469077094e12a42c985a90d223f9436d86ec80af14ec83a80571ea6136483985230202082c2469077040a135c74f8ea10cf225142ba856d0f161e3c2a087331f4e025405f82c7234641b4408880d146a30448ba82ed04f2417a376c36d09891b6e7f293490362410a300c523020200a405e45c386be0d641f5453b8a72123483b85c700ae3d4c105820500760404876848d20ee135c26a86ed065b19e4309420b891a41dc26b8e9f1d4241e488584e120e6040429184770952082c29d85332522030a105c477094e491c2f8856c80af123483b820509ae082c02b9079221613848398477094e0abe2e3860d0a9a133a02bc20b065a015c82d803f014a123483b820500ca018403384d704fe0abc839869f265a08a4011802f010e08ec11c8367055203ec2b18fa7208a185404580ab0fb61f9c42992a120d10abe02b905b04fe082c01f8321040a136483a90ed01f63e9c2e182af0d6e1aec82f831d05da30142488c0a855f170c24690770416015c82d827f040a00fc26c907521da0abc02984d70dfa259c2ad93408b87123483b820b00ae416c13f8205007e136483a90ed01f63e9c15787e720d21f6c26b806500c2019c74f8ea10b861edc10986010dce1b6c42f8861119222d41ea832906ce0aa411b46db891a41dc03084d7268614a42e384d4855f136483a848d20ee081426b82af0c21180617482ed20be1aec12a42298d3e12aa105c32d00ae416c01f820509ae082c00f822904fe021c9aa84d7021200b42c9860120ea1364839869f247a12a2300c585091a41dc10284d71d3e3a8415786008d43048c3db4601803e00fc13f8087005600b426984cf0ab2184c37385f58f6e0d6411d422989ae41e488584e120e60abc29c92468417164c196805720b60c842469077041641e427090730b4608a4139907909c241cc88584d7055e446492385a78ef61b02243c10b025d08a6885907909c241cc23b8053007e081426b8e9f1d42021c11484a90d420abc88c92470ef614cc399821100621edc36080d70536094c1a98236855f12342e39076845303ec7d38fe5091a41dc26b8551247a491c08585cb2035082e02b905b04fe164c1968fe5014a123483b806500c2019c74f8ea1041641d426c90730b461a7c82287b7042608ec11c836706f20aa4099906910d221ac45988cd066208a41ea420b80ae416c13f8205007e43b42c9832d091a41dc26b8e9f1d42121c1b3860120e603ec7d3820b0b4e170c3db8353055e0ba4176825320bd170e02987b508fe170c90a84cf0dce156430945a780ae416c13f8205007e43b407d8fa70416164c1968fe5014a123483b84d70bea08e435686bb0552417c82285170b4e4d2a157c367065a3f9402b905b00ca0df483681c5055e04cc43388b08c03014c13f85931fca00fc052848d20ee01940308e9f1d42168c34f8477208a1edc099821310d208e4018885505520224055448780ae416c13f848d20ee3a7c750848720e6168c34f87b70913084c11d448780ae416c13f8205007e43b42c9832d1fca029407d8fa7041608dc15490450116123483b820500ca0184055885310ce44ca105c08b065a015c82d80a5091a41dc030806709ae3a7c750802f0416083c109905f0f6e0bb42e1904509a6145c35680ad10ba0922196c05720b6123483b82051d3e3a8419685a502321edc238c38102750cb61028e9f1d420a9e08c813c84531e1426b87db0db641e413f869f0e05016e1c087b680af123483b82051d3e3a841538fe500ae016c1149043022e04f42d281cb26b241b2114c1b500ad016e10290ff26a5015e243907308e20ab419682a71fca180413c905f041a018403385170166214c427888d129a08a41b38489040a016c02b813b21fe0424419808d2085121e23882ad065a0a9c7f2860104f2417c106848d20ee16a4102806100ce135c09e8143005a045c1b384a72086089c28a808d111a121a300c03d091a41dc10284d721da021c83a801f09b241cc2d4813c854f02940949045054d121e42980ae854f11c419682ad040a0a9c10685a720be014413c91750b3e41ca153c60108e20cb41568205054e4d3c1b69069050a167c839848722e94d3e032806100ce089c448886b10ae38ee09680090155121e030806709ae01340118fa70956022c3488e3a854f18040948471065a0ab410284d7054e121c83a84d920e645d4027804d0046406c7d384a7021648f2300c471065a0ab41028593054e169c243907509b241cc8ba804f009a406c7d3810b011618022d3c06500c2002c00685a6890f0cb4238820500a60ab4153917520e6135c0438017091a) (ReplayFast.packedGroup 6 0x51262dc8e74a65b03bc99654478b723402a22c17f0fdd510e04c914696a32d445a65441a85a4ef26b2c72b1ac950ce1ed8dd49b33013c028933a9b2b32842258c749acf50d475a8ee906de390a6b2c2e5266e0b8a6b1c6d11b29314e085814898a31a2c6288d990926359c3648d6498a31b5c3658d630926367a627c6890d16313c62986d118a13a96a198ea51d8150fe8b88869025d50f607a809101b950ee74181a71c0936de39587b30d121a3c17182df16c236daa1cc08d01554cde344868f266d36de1c6823a90bb1a243458db710ba36caa1bc173022a04f262ec17b0411316662e8c58a86b50d472283691c7950d61b5836d1d6d4c9e1f3932707d950ce13582651d6150c601c80371d7538ee71d81bb035238da71dce45034a3a0a5a9cdd116a52c4e4328e3a96232c4c3658b109af735ec6bf542f806a00e47255425a84a38140dc8e44a84b06eca12542d803a01ac05e542b870e3752a14c049008a387aa13c09101c150960df8df0a847508c77382611db1508e13782651d854f9627593e4a8431e4c912541f9c9e16e471a4e5f834a043472f541d80fa01ec1f7541b9db23b9c1768e32a833020c04283ee96b31a245ac541782c2059c73994091ca150560ba81fea77301cc9dc541382f6050a6ccc6890d16368c6a6cd990d9236826a5cd4f1a9a1b2c6a5486f829621bc2f353f3822e05025accb5927e61b5c57e4c5d8d923172a08d0ff00da2d82a07caf115ea124c57e540982e65022a06c85b019d502e42881f6a813045409d53c78d121a2c14286ff01060fba6eac6890d1e4f1a6e8c6890d162d3c3658b4c9b9f37446e786d71ba9374636586d11ba122de2b888b6a80f009405e54059d0239ec1b68e36a80714f426854018d263a8a9ffc16102954ff64748874a7f703cc8bd53f98096011c7374d7d8c5633ba598cb310d962cba6bdc6890d1635f43658d7aa7ef1ec4345868d0baa14e426853f5a7ea1f7c3f08ef0a7eb3bcc3f18f14a7e71a243458b5d0d962d5a952d2a5173d4fc6344868f04fe08ea9f7c27f05c14fb62a0933ca7d738e433b8e50a21b465c88653e980e601f4080810712d94f9e4958844a7cb1a2c34685c709a54f8e27784a8a7c30ce49efc2850f294efe1ce8e5696c300f49df4b5f9d82394c1b68ef296b31a243458b5916c21b245af53db82fa050a599c6890d164f6c59953dd80d223b424d53db96621b245974ad78d121a2c56b8ad50d922b4a9ecc4ef0202148c2ba53d792de42b41fc53d58d121a2c038806f0df94f4e75781ab037a4f047488e5300da43fa9e8c1bd038237c29e7d3bb0fdd4f3675a86931dd94f2e9e58df9035606f46fa939d1be14f2e0e081b5038e39dc9ce8e3896a32d3c3648b50a78306ac9e053c9830a021c140827d05c146ee27b91baa78f09f411d53c59d323a4c1b68e38a7870cd43ca53c19d2206f40e08e531c1e4efe08b93bd8126451a9ddc6890d16020c04086fca77301f408180fd12d94ede3ab9192a76b13dc3c993b3820e15ca8b5c4ed22d54ba61f283ef072a1f6c974814c909321242f353b18e2e1c7c18d53af89b611cc2ce84c10bd623cc48b53ad8ea643028b5c27922d54eae4748916a75309dc12b53a7841e08da9d2c0ff21b54e8e1b082a3082148ee362923b0d7d4e86355827f218143ae875914ea73f1d6417250eb80360d543da90eb093a16c49cec17f21fd4e6e3c8878d0e654e660818764a72f15f430d539584fa08fa9c3d1c5237a09d49c353938d164aca969c74925a5258e3428962a723077c7d2538f8f6a187c8528418a71b05dc0ac538b8c3e429a3f9c8470fe54e2612a83b8a70f041c19e538586b6104247dc93111f542e625784f321714e0e2d585b30b0a487c3f653818b061fa49bfc4f309511e7637387ee8f37240c29547978e8e1bbc35283870fe116f63ce87970f36230448583a30b7a0f0c2eb87eca6fb1ffc9bdc3530f6d4de614583f6a6ef083c12952598f6a4d5c92c8416a16b115c85a537386aa4dca9bac87d03c14dce861838b02fa04f29b8c69f0b5d4dbe11a875305bd081e0828206a6db1d4429390c102021bcc3788086a6d70b9c171822f053600c29b4c3db223d4d9e25285b0a5271d4c94952af90064aba462d1d1048a250c46283a4a6cb047c0bc8155224617149b1c3b30f6d4d8637b91cb010d4c1e1b6822688fb134c267847d260d047e090811f0f6d4d7e04880f521b602f499e80dd26bb140c3c18944a6b716740858130a6b31b1437e535786c20a8c20b5355825a0f34466886a90c31364239812f10c212529a9c17b02794d463578248a697224c12382e901b94d2627985370e661a6e34d85210951152e35b854b09a14d060778033008e042c421886525694cb60dc80b2a5df1e3c3c58732a56b06e409752a1821a0694097422384461262948c8f910f148f62ce847309293126094836d0b3a16bc1c78c48a2670204309510b89ee13d483cc085010641d63f483eca0e7041c2ba4ea180f6184a6dac1010ae5302e157857493eb020497749ef86860a0414187f0929b13b426a49458eb24ad2446d0c701612186476886c90bb1b246da477b810a01f42b946db8fce1c0229dc4dd108d13161a983b8891b1c7439882de855f14742928732841709a401b804702c645c2102c16b021616e40a640658b461eda02bc05720ca)) (q (ReplayFast.packedGroup 6 0x19c12e802b005a3b7476f84c7211a16e4111869111e2095c840825f20fa08a4844847302323fc42ce849911ca23bc3e784c104860812479d3ab0bcd23c6378877d07cd088ea5b902504ba00ac0168edd1dbe08ec83e825f2102095c35681191fe2088ca6344c7830a1f9c1f5422388e6019c2dc84c111e22194473822283f7097484782652102095c89a86be81b30974378802b098e423c132908104a609ac83e88f31dba3b7c08c80d9046e08eca618753052a139ca5682e30172521206ccff103f60974378802b098e423c132908104a609ac83e88f3003e005c0168edd1dbe0d9ca40858b024a412c06c908d09d61834a3b84ce81b313a406c454983fe418a06cd4b7204a018c02f825d021200b4a4284cf0a5203647d8932910be219c2cd8130898f23cc0fd87db0de252dc812806700c6097400b802b005a3b7476f84ed0fce533c08c908d21023fc412f907d045242242ce84c70dce428ca3d836726b6218c436885b123646d42f544c7a11a52dc812806700c6017c012801f002e00ac0168edd1dbe134426985290b6a482c2f587b70a9224440918fb110b6131a479c1fb0de209740158083030a05f40c083e3211a3fc483188f3299e19dc8408e5f2975533e35d82569cbf00b43ed8025003e005c0158edd1dbe08ec11486e72112134c72f920b0d42412a479c1fb07c61bc412e802b1dbe423c135826520fa420411b823b2986095c1298753052a23cca5641fb8de2097410c8ff124f207ec83151b5a96e409402f802d1dba3b7c2da84cf0a5251643db8fb1024a131e994904a84333b7476f811883f71bc412e8025003e005c015802d1dba3b7ca67920b098e07ec840825704a61aec84787b704d6170c1ac907d046e08eca6182190ea6129c479c2e30a3e1af20fdc8f3211a533c2da94b7204a019c031805f005a099412f908f20fa08a4844859d0cee46d40fd44c784ba13b4263908f04ae099484054cf805a53362749490a99300b4a48c539099d07ee0fe81fb037252447b048f38de209740c283ec8de31bc483e825f21020eac843826b211e0d7c1ca94c90fce23cc84654c98de241f4135908f06be009400f801700563b7476f94c9241a4ba2a64d4c92119532e033825d08e6130435684f70dfd53261ca86f120fa097c84083ab210e0d7c479422380ce018c9ad859d044523cea5b90251dba3b7c08c87b71fe2049482581db11e5531e84484f30955531627684d2a5d3061427c832c8de30d7c76e8edf0de24ba43db54c18fbe17aa974d08f04ca42041d59087072a52dc812806304ba0424015811b0b1616140928ff12096076c0a4887110ca23cc84694c125d2530e11b93ad047553060c2825d003e005c01684f1010e18342b184a6a5d30d9c0d8812c91e7166ca5b9025021206c447946f1a5d21bc2a5fc1850fce52fa974cedd1dbe04647f88395005a0d9ca4083db07b2162c2c281250452412c84492e9211a52fe27c8610a5d352dc8128063021200b49ad88630f9e08140a4908b03b213b4a2c8fb08de33b7476f81191fe20d7c1ca94b7204a0974084802b04761a7c3db90890b16049482586f1030a060484690630b3a06940e688f28de352dc812806700c60974084802d07de1b9c3f386f1211a134c2ce908b0b724ba2a5ec01f002e13bc8dc54bb84be41f2a4ed49d1f6152e607e90daa96f3b7476f811ea96b037c7d854b3817a3d82a58c1d3039e409408e904aa95f164c2ce84a7211152b623b84e7094d52ae291856ca95313c430654a7811a02b2a52c285010d528e2c0862298a705241e988cd10ed23ce0af88f318a5528633286670efe2072a4fc27707c952761879086a9371bbc3a38794a933061488054979ec24fb47d8549589d6133aa49c88303f9524676e8edf03a64d7c7d8548f812203d405e548d8a4602f21d3c3a70f6d26ee13f90ec937326ec4dc8086a9170a141f7548981261c1aa43c04b0a75521600b801f010d520e00a801d010d52061bc87b69627431c589547f823e518249dc72312761ad299fc4f50a724cfaa3ec04b08e648d2a3dc379047551e614286fea8ef156430352a182ce4a82a3ac38521ed51ce04a80970e6551c62e49468a8df13d40bc85c90c1924662f7891907a908a627982288c9b203432653a784e64e9aa36c1d905da033a994c1d9265150fe08f8154a36f00d4a1f4ae995d246dc569546b88e61abc25f546982f24b8a766c0f521b5150e01d80fd010d14de29b85430e65354626c8473097a125447388f09a8f10dc9674a5b88f612b24fec9fd1aa2296c31d863f1a8d27f64fe8d509d8b3b34584cb091d8a19243228b0c961318dc31786331611519e2cf8860a8cb16e40a5546380ba017c3f183d312322742384c10d06da04b2057c2ad015d0aee03d80830ae61d2c2b642b385661c2415d51b5a36a179aa30c1790b920552a2fc04909ba1abc42291ff9136092a6adc161022607346ad81488243173c09081548a8b15148ff545d823a448aa2dc26907360f32a2cc549099d431603f90c4a8af199c335850b0c45515612f820d04554c26142827d0d4923ce984812e800b23cc8b880050979514e2b9856d0e96149a865c1072195514601c84df22e1513e04780ce92a3254479181a91e5950eea1d81bf035237d2a26c2df05ca03fc05e544b8e561a243478d65017a01f407f823b05bd) (q (ReplayFast.packedGroup 6 0x1241e5908b2102054427686bb09a50f2e02580492116533c840406380c6052ea5b902481b33b7476f87b680c700b476e8edf00c6422c06c90890296137c99f908c8453060c08294848297018c8458ff102be011c01a8059029608a403d80e710721f3c1e58235020a418a1e5c025003e005c0158edd1dbe1f9c26392e9072a482ca4083ea845313b40af8047006a016400b802b005a43b40c29085079621dc43a88cd22e212fc114823b06ce0f321e5c18320c6061411ac4ed028a042401685c709a6516435d8fb1240e52c40a442298306418c27680eb1f6214f426785f9268d052e76f8edd00c6422c06c90891fe200ac846859d029608a411b8235210a0f2c34e86910b3a13b40af8047006a01640848025005a3b7476f84970936239447388ed0f9e244c421886d26b612f416280bd08fa16d40a683c90bd512f67b082e301d20a543768fb0892f13b4016851522ad0f2e2ce815f008e016408480e7236e041483181b902023d8211ac02b046e1a440af8047006a0164084823500d246dc476849b0a2a0f2c0829063034a125c091904a892f3b7476f81a5209604943db43cb82be0164012801721da02f40c08f612682418a11ac4ed002e00b476e8edf01ce43b40c0906301de03ac7b08fb1058a14f42a582af19e508a60a586911fe23b7c76e806321160364844859d02be011c01a8059004a005c1b38359046a4d6c1c6886911d245c424d80e70a2a43b405f81811ec203bc831414b9dbe3b74031908b01b242247f8815f008e00d402c802b04760d9c1ac935b10d245c41c6801701ce43b4015823b09da00b476e8edf0302418c0758fb1290214f42c584ce81b3009400f8017005600b4114869f068217d2031cff1004a007c00b802b005a0f2c031908d00ce4224478822880cf16e40af8047006a01640848025005611cc2ce80c926b60d9c11d86910932239447388ef0f9e019c42140c98b72011c02c8109004a218c43488ef0f9e45c4033c4bd28ca039c29480c92969018e1e580631fe200ac76e8edf09f2019c84484bf092e08ec06c8359029512fe1ca8145003e005c01580e7010e06140c19085240e418c1cd825301d6527224bc69108e60e540af8047028a00d402c802b107201a447788ed092e126428a8593097e1df412b8e5f240d1df627c86ad0dce13042da8610897f13e41ca814500f6061490382570d5a1b9425f85290add0f2e26d84d9211a019c84440639fe2057c023803500b2018c84684f900ce4224239877d00d223b41e586910b3e12621e5c02b079608ea3bec025003e005c07380870306418c07586b99f62150406f44c789f2011c02c8109030a1f9ca4292e901ce16d48f343cb86b23fc4031908d1dba3b7c06c814b82960e32111c14d252213020a5c359004a007c00b802b241a52fa06cc359004a007c00b802b1dba3b7c1a087b680cf00ac0168edd1dbe08a434f823b06b20192031c15f021200ac016820510e22194031908904521a7c2c9823b06ce04c2031c20510e221940af806726b61a441b3823a80b303648428271211e13dc76e8edf023203648428263210209740158edd1dbe016412b825506be1edc174839501b242141319081296e4094031805f02123b7476f8125225a412c1878fb103b2513c85f814880cf1674239820527fa126202cc02d01b24214134907d04e2423c263822921123fc41319081296e409403186ad0d76422c02c908d0efa16e41e593ae80b300b406c908504d241f4138908f098e08a4844826321021aec84584730056097435c823b0dce1ab47f894b7204a017c02c8edd1dbe019c308860b030619bc83182230f6e04940a5422381b24214a5b902500be0164091814ba09606940e68d5b078a4492033c0d9210a09c4847826920fa00ac12e823b0d3a08dc1319081296e409403380630212009400f80171dba3b7c2da920b0982088c3db88f905c6048c43c904b0296073483186f18306150a35cc0d90d71131e06c84c70d730d641c644c7803e005c0158025068203648428271211e09a483e825d04761a7c2d8422380560a54129835f0f6d07ee35c82550eee1c0206cc1fb211e09ac83e802b04ba088c11b823b0ea61bc4132908104a60a5417180d9234a009426390a300f602f2851c7e907d5131e12e82230de247a2111c02b03f6423c135907d003e005c01280d906823b7476f948083f7007c00b802b004a03641a086f104ba3b7476f81191fe207ec84594cf2102097c83e9481098e4dc411d41fb83f60d9c12e86f1098e04a400f80170056009447880d883f704a406c86f104ba07ec8448223003e005c015802511e30d042d6422389e63b7c0c287e725d2131c2e1839127261a7c37f41fb8212018c06c8593026221a447494b7204a019c12e8edf08e61df424c908d0d2206143f392e909f21bfc2e1939281b31bc4a5b902504ba00b406c908b04460d9c1ac81fb11e23fc41c8822921121df484681851cbf1f9c1f6477d88e6019c031877d26b61674348886911d21262478c22306b23b7476f811b0f6d1df62dc806700c64d6c2ce886310da23bc48d85eb0fb6532a0fdc0d90de200ac0fd451f804a436a111c0d90de20974015802d1dba3b7c111908f04d6099483e9081046e08eca61825704a644d43a9877d052a0fac17187330106147c253422381b2422c37894b7204a) (ReplayFast.packedGroup 6 0x53e00f8017005a012c022908b1f6214f407d84cf029e021a1e5c12f00ce004484780d5211a138c0318ff100b2042401690890b3a46dc02580f7211508167f88067023a412c83181a5025e004484780d5211a138c0318059021200940808205211216748db804b008a422c3088fb0840b040425b412f81ce019c00f8017025e021c0ba906301d603bca4b412f810600940978f6101ce4fb47d880eb0a9104be07380e90d7103de2e994cc80cf004484780d5211a018c7f88109005a409403380f72112167409785b50b725334845412f89c61f7c23e40f780ce409406a908d00c63fc4084820501ee418c2cd812f10c61f3c1e5894e840b00b42da85b92116139ca4840f780ce004484780d5211a138c0318ff10212007c102908b09ce03dc7b085430302166c84287e508f903de102908b09ce019c81280470022423c06a908d09c6018c7f8803500b2042401684b5210a0604a4280e701ee210c8db8fb1218e0faa25ac4e302121f942cd847d825e38842f5420580ce409406a908d00c63fc4084847d040a21c4432859b025d11f67f88011211e018c06a908d204a011c033847d096a3d8425bc025291912d60158011211e0e54033902501aa42340318ff1096a094c25b80e91f6252f41878181210e0e6c84244b7808e138c02c81090b3646da25ac4c7297911f6271803500b20424016807f01ce03f407b9487236e3d847d8885307d752bc04582358a2a02b2033d0251fe208d484581bd20c6019c844810507d5019e06a908d0b72004484784e300c63fc42ce847300ce41f4349849911ce244ca6043eb9fe20094a46847c846b13a47f881bd20c653242da90250022423c06a908d09c6018c7f88109004a007c0158edd1dbe166c0e38f610a8603f40c090db017a42143f285eb12221f3c0a68395098e44d4129851d128904c68b8888703ed035606a908b005a4cfa06ac0c920c6018c008908f1fe200d402c81090096137427a81bd026240940bc948501ce521c8db88850b260354a374131804a3fc40649063037a13d40318011211e0164084801f002e00ac76e8edf079604c407380ef097e03ac0438f6102923ec40c2887710e2421444d8865025a0d9c1b6907d220608dc1628537284e0ba41f5831104690fae27a82af0f2a15ba098c0c920c60f2c7f881bd02610f2e01294b11f620c2e2a080fb01bd08d684082298d5e0932098c04b00b2004484784dd00c63fc401a80c922e6418a06ac66f0192418c0318ff107d607f2064c67b0405018e7f8816702d6418c84684f5045100467f8801f019200440b3816b20c612f48464011819204c4031907d1fe2007c00b830b0022423427c80d50202021a06ac01f097a418c27c83cb006a0164084802b02f20614812908506da04b4431886910d6216c3e78893111e233411a945b2116421c25b85e9072a12fc129917105d20c3c7d894b101aa12d44a745e98212421402c9354896f4204903932e80230c2c06483cb02623fc402c8109002e166c097886310d2224c4748101096e1454291908909be514491e849b092a422c348801109da43b48b586ff21021ab4124824b05d2131c83180eb1f6214f4a1344c782ea060490344b781920404a03430b8262018c83e8ff10616131c3ed8059021217d2185c7db0262018c83e8ff100b20424097886b119a12dc84687e7061512de09881091fe204bc436891b0fb6032401684b7211213cc2fc85ef0bd2136c2da908b298a148c37384a88bf312dc84484f3019200b4337852327b21bbc25444b79fe2018c0988109025e21b448d85d70fb6032400f89d1096e19dc27b90630302150a25bcff120fa009400f8017005642141c9836d11e22b3a185d08506da0f520fdc565095103267f88edd1dbe03240af811f204903267b084b702623fc4084801f002e04bc2fc80e700c203bc07490631f6213dc1148087211a05d40c080c90d3e422a064d02509ee21b448d88630f9e00d4012802b005a3b7476f85b9040a03242f5920708e61f6c06f80dd03f60c2c9a490888d3f0094308c53d01bd17e67b084b7026204247f883cb00b2009400f8017005600b48db84d70bf2145430885d709be422447884a68c233fc40988f61096e0f2c0848059236e135c09788651106423411490630cea07f22fcc109025e21a442a8edd1dbe02b4046904b0b87049435044b79fe212dc26343cb808e0f2c81244b78b2604c4031907d1fe20164084802d1dba3b7c27c859f211212ac25386910a2a12dc3ed811f0fce4094842815f06da04b4434886b10aa223c466822b07a2002c25f80ac896f1454098806320fa3fc402c81091dba3b7c08f902502be170c0c1818520c6421407784b68b873fc476f8edd09f2047c812815f0a2a04c4031907d004a007c00b802b290a1844073920b0f6e048c2e1904b210a023486c87088beb1f9c842836d025a21ac46683d48a970614a4541319fe204c424b847d003e12f4263c59b211912f627c86f082633fc40988497837a418a098cff109ee0fac8128063026211f60e38f6085cf0e543ed83d08193136c06442dd85ba1c7c173413182be41f402c8109004a007c015854301fa436c0c181810e0e0aa48469085052a0db4098886310d21f3c447931f2102094c88783950d76081484543eb803e047482581a5035a418c7b081750a850f2e015802d0096))))) (q (q (q (ReplayFast.packedGroup 6 0xec16e544d805200b40cc455d8aba12aaa25c5c3034551063d28930a1e71d2c87947458e8a24c2a13c2810679426608e814a9fef166c2cf90989feb3fd42cb8ff6a82f05f4439540d85320d542188416a4bb10c492e540b8af613fc30d4de980fa01ec1f64ddf9bd2377c3658de49bcf1b5c6f352eb88c24baa81cc4bb20714ff6a3980bca7d3513404982e4a7c303fc061538585020fb29c0d381037a4e129dcc6e70d81174e22e85d2a29700a48a553af88f2129a9d5c07f010607fa9c2d381036240f2822d045037a070479753819fa606ac7ef413f82fe04fa265c053099600c29bcc27704a94dde0808542a6e3040c0ff536185060d129adc5c303354d56171948f06294d46171948f256d4d261b0929f083145568aa8254856f1cf415b53478ece12ec4a086b48b2300a42c8534387da0e3a487c90f0b7d4d0635593a1046d4cd649f86b4a6670d6c9768587032e16344b2824f00611e1e45089310f0e0ada997c09301814ca61aa9329022e430c99a838ca6530d549b98239010209f409e838ca64709141d082f3263f229c4615255852e49520aac11502a94c76283874b23094c6e3ac8526a28b141c8a25315a64e0e2a10dc22f04354c4e3458a67228d234e2b188d28e2b13fc38a82f4a1570a6416f4925a53e4d5a44ec7410d0608941448429124a22748555307a5b21c9c84452e9852a1d3439952b989da133a8b0c74d0a1645820f1c76d019a078c40c52b586b6105a94fc0270056066a7afc0a908523d7a4eac56713a9462e3eb824523161b248e852998696107c9395263869610749bc4d638dae358a4b4c96904b124ee342893a923305c448c4c0b8202302a923c6f526c100060238000a47b200c94f518590064612595c28316551bb626f86ec88fb05ac23e521b89b251f290ac26528bd36de38c8db68b47168c9c0520f82d24d52906c803241d42de02992148e771cec85b4e2189c6388210cc2650431482e047946ca40f1c64a2548c58fae23128f4c7d9253125b638c896ca1170d4484551e78ef248ea002c1650009356e2718d5a93a305a44e846f1809e1bc28dcc0f1015d46d6270946a896b190c25a45498a1e15228d7c16f282d45ce01d9440a2d71d349f0515782ce4ad2068c0e901a144d61329350a26309a498346db850a1b6a896c829262544ae20e931aa24b18a4999468788564c5223ac68708e9421607f9084a22b15048ce469b89ee1a6a308c4330c2112f628484bca21f09f4a3d51038cf251ba12fc25f263d43b638c93b8a1b31c649f44d658e323592262c3db0989258e3b38962a19703a49a150bf84f64c724a5c177264522e613a88b892731fec4a5447b88f624e285ac0ed065e50344564ecd81223b32858c27326ed03d607a94268e37139c92343978e360e5a851c20f2261423e273912aa11b00fc88a508b8516112c1fb508988be4e12436c35910d9421e19a92b8833f0a040cf508584f60b2c1a250818e4622fc1d04edf82fa0a9a007c101018500162dc8113029900060078005000221d40a64ea1808e0594423431185420c4490d4e5f81f615048f24e2184e236460b888469ab705c43f285ee9a9303fc2a14cf381f248c2595c79320e608a438149d186da04ca4a7c20510a321440fe48f3a4861be2478c7170e4e0b7a476c107068923a61e58b45165618ec5a548e78506432a440c0a1013e1cca43cc101291921c60bf82a690db0d5c018479b8a8203ec2b6477d8eea140c386c74b0e651c260ca80308de305d48dc43a586a20e948d783f68ddb23cc24a46c39006498a35cc7130e1a1e6a356c4e909a11a860bd81fe8d3f1d248c9431d80fe3a8218ac31d0e4e0c52308d1210e3e20422fccf7103623dfa2fad0b510fe25dc86645e990021494049918128e5174e1ad88da8b4f1a3434484aa83c7169c0f145bb82424b8c31145a790fa25d22a4c029005a16340cc86228a87024c86d43cb879618943158629166d131e5a28d85097f19246e044bd816e0a6c05144b7896a2cb43228b0e896b192c3248d48890f1dc435f43eb89761b2c2dd43cb87962d543178b2c879718dc3188d90865b057c243414b82ee0eb40a940d9a2e2245c2f640598e8e1a92008c14b1dba3b7c008815f02323fc2008c3eb210a03642da8011010a02041e5908d065a1f6c0a2807d00b204240128edd1dbe12d413c827f2102481c83e81190b8608347f8904b06da0f4446387cf269605240ec8fb0896b03641f585b50022021404083cb211a1fac19643eb81b216d4008808501020f2c846807d005a3b7476f8277050a0464840908f1fe2170c82583eb21161b0c35786790412418c0d28afe87d7133c2d384d2879703642da8011010a00b42dc9491211508160458204846b1f942f542298ea242c210cc2f10451081607480ac83f30b1439940d981b2418c008814f810201f40ff40d9829e412c091812501b1053e08481cd27fe1f3c44081ab02c219d40fc412f855e02f206ac01f002e05fc27a808680cf502c056406389d6021a008c21900b20424012801f002e3fc401a8011211e018c06a908d09c6019c08e904b025e053c0ba8105297a021c84484e90b3a422c025947d236e14540d694b2829f3fc4033811d2096418c0d2812f0022423c06a908d09c6018c01a8059021200b41028f61011a0f2c277814f108646dc8638235295d) (ReplayFast.packedGroup 6 0x34b45f186830516536c05488d70f0e13f427d8d170ca233aaa6dc42329b553463bb8295066a534418c550d8b66160c25454f7821646da498c4fd12614d262108c44a2d70ce48b551679006459a87ac80121e949161519348a1e72004879520b81da482a875c02321d547ce8f99244a58b1f44a7b510f8e864b1236dc4f90db5084e109910e98930f0c62448bb8e864b1411288baaa131d2c3ca55078dca4692a6dc905174924264158d3a8af715ec48494db29b92426a83865312110e861a883a11265541e2bd821d19ba191c5834b098836204a484c9090af6164c58449099212542468a49098d3e5424a83890929b9541e4188d1092135434a8495071732195c4848cfeaa1b5434a84841f0846345461d8d4717ad5436a848af8aa17467c57e55098c5a18c42bd8af0aa0f15ec10e8d170c5a3372a82c3c91889434627a856c956b20c469d493983de062449c887b21a115ee2bd94dd0c7a15eca6e882d232e2c122bdc57b156a18bc329864915f12ad62bd821d0c922c1a2bdd1972a0a15ec3298d148af71ef43e686310af62ad2388c921124e256c8c6871107f954168cb821d1a81242622487bd0f9a2422a81c6310c8e333a5a1cdaf0c622d0aa80c6250c7a2be2a7fcd150c622c12851c0832145539e31d8cdaa6df4dbc324864515e1536e31e93c38c722bc29b7ccdb0c8e2c1294dc74f293949ce03d856ca4cf01fc93350a380f615ba482c351089249ca454c52f120a22a27e0d07703a63f02845c83f05ed2fbe61f8bef06462f3a695c3c917dd24ce1a8893297cb34b436b8d3a94931c74408497788ee12a2437c74d0eee4f0a41ec6290c7e2f923a2c16510dd1d062d585ad0946422a385c4a90b610ffe3928526850f072c0e18f52843b20f440f90a31a2a209c690844b0f9a540410e918d0e1625dc683865529fd087641e881f2146540458288251a72209c690874508961f341a894e707fe24e49438be1050e304420f874d0eee0cd4621855705be1e549b794ff043a1b1c2b08d2b12e6336c5248740a147209440f883d1a72209c690881707e20e542348ba30ac220f440f8b050312209469c88271a421d141ca94db0e9a428c6088939231a25dc328929b19d1536e41e881f160a209c69087cd06a22f84211865129b633a2845c139010d2f7624285b08e831eec3a08696907b204c3a2c74506ca207c3a2841b08962f74328950317ba207c3a287cd0ca234542258b05031e422c385d18d12ee236441e857d10321c2c30d5503a50e540668a818f16092f7640f87450f9a0d4420d8ce917ba2c12a7fd4f719d153ee3bb83188e8b1d14a7d54fd8d3e3472a7dc8250d3e53e6688919719ae18d458047458e8a1d5c4074745904a209c20d880f0e9234743288744a11719546834bdda9b62e8a3a2c825232e467c6728d2717ba335c3b5868321161d1446b54f78ed6206260bc76d182d53d614a8318a5c31c743928794857b0af41668732982f1dac60b4ff99fca070c7fc52df86464b7a420c0cd25590fde1e492e0867b0a6419e42b7851e108c054832307ee210415b54f386ca348aa78c621230953be0c78bb6a9db1d343ca54418ee25102a75c281222d53a61aa8391022e4dca264c4c90905539e211908aa2d709f4478916a8743091446a88c1074153960158198a9c7047c0ad5335a66a2432a68d48f05c144ee49c913b23a1488618a8279244151063a394d09da313dc2b6495fa882342a3a2c7fb051613ec3a2457b88920d443fd857b0326538430d870f8e261c3c768895ea9c311241a881931fed51063188afa8e7b108c145873d2881227e84683bc8e6f1cdc19192c5113e0ad2a6fc8251a45537657d94dd0c8e3342a6ed197299d536e3b5818908a24f5c40c48b786960a2c11283fd116e0dcaa6cc5872599535e4408198a9ab248ca69c9030a59533ea678d20a9a31b943ca54cf8c922beaa36c4ff28d9532e40e877f0cc9532639382e2a1831d1c86054c78e9a0b82a45c74d05c54d561ae9354a1470cd485151e981824cbc04b862292130d448f4857929162422a62c37d0f6d5306400858726f5409e01f803d072105560b981549f67419481381d31f651ad612286b4a9171fec856948aa8b74604a2d8622a97f20043bb90f4a2cf1ddc8b352e98eee4ba225fc593079612fc4744195832e06548a354bd8ffe1e0487a54bb83120feaa48d491083152de2048732a917522c391545b8b1a163ca2d8732a96b13bc25754b383124102a25c881289552c60e28f3e8997132c91d54af8532422246dc46111b552b627884aea93b010401f86aa8bcb19143248b188bc71ddc23641318bc61794098455d8aba149aa4bc4e301b1524614c8442a88351041fe548d90da1edaa45c7110f4a0fdaa3ec14504820f02a3dc3db0fdd51de20c841506aa110aa37c83b04094b6e3ec92daa8db1dbc498546b80a2014c36254658e620b82487c20f04a9019e04680ef034e019a353c7510d4d21363ea868509fe12ec487884ca80f01eca03545f8232050241bc89b106d516e150829d006151662c387b6a6ab0d7c018425184a20ef29a8c08301021c0a851c29526aa4d4485182dea2830bcc8a086b284370d5c10d54518ef21b027fbc7fb1242249c4ad918d0e220ffa4a0c4bb1282258a7facff71fe9086e14b821aa1bf064c27f90de8b2316440d1544f807e)) (q (ReplayFast.packedGroup 6 0x2aac19546f189ea05e437880871d323a5c0739277079d56c6395871905be311459c8be2ab5f148c25445cb8d161a342e584d2ab573ac43498ed29bc71a24ad58de2ab5b16a4ac555ab8d1656aaad3c7b3066a0ce416789472b1a0ee2859c7210e321e5205ad1470e321a349b580b521653aa636386070e421c64ad38794967310ac75445e5808207ea25ac7b10b5612d42f28b3883f71a2434684ef03f6478aad3d5a70d1656acad386891bc71a2c6308de2ab5734d43658d3eab4f181c51e91cb2b4d56a60f78b06ab4f46ec08391e2ab4b1ecc345868f077622e499d5401a8023a4aac6c72b0e320b8419a846aaaff00dc13487f2937709fc4dd935989f24d62a31c7ed0df150ce0b884df28c644ba303d58d1a761c6430383db232655fa303d58d1a7656949db957f07ba28f451c94332b4e1fa486c8606ab4f5674ac655a5988a3754ac486891a5a1a2c5f182252b2e3b02ad0d5a11889568e720859d1dc156861128ec0a867563469d86891a5a348cac4959d263e20bc1ed94331a82311476093b72b3f08945f1559d8d121a2cacbc4f72449563669d958d2b2e348c38c959ba32656664178d40ab2f1a2434586f90cf21fb2acac279128d564e344868b2b2301fc03e86fcab1f1a2c3469534ab1b1c648c99584ab1713c42d355898d121a2c69686c91a69561e609832317c556163f592aea63f20c498f42c98d121a3c164958384f608e2426c57d109956061db831aaaff34fc4158d40a1db43b487851578012455aabec7ed09f245f2abdc1d703a238cc7489443823a510aabcc6890d161be413c922da45a1bf2abbce331e0e0bbc77355758d121a2c03e855b0df955ce933957189ea15ca1b2c3651a451cde1448736aadf13dcaa3556da29e141c3a585270aca150aab5cb0719fa04ac6224c619a6a1b2c6964c5b8afe17c42d64c5598c231543658c5aaad31c7c3938794a55f350469d882b1a7d409e81392aeaa57207ca954da59b4a369aa9ccd1f105234da6c9d4dd1b2553ce41391a8a69b0d94a798d1e86cb0d9469e88231a7d0d961b2934ca353537467844fd89fa13fc6644d8b89ea46a2474d539079623a431e8d8aaacf208c68a552599f6208c67854ffa9fe5492a80c95f15ea35f66be8cf092bf54044af5565980e0c8c5eb54919a3a20846904413a922104aab1c821145555862bf92cc892f125c7f8555f8be61fa2aaec38507c925764ae893d12c5556e37a86f7010d55663bc946a8d7f1ba435f5557994a32a44158ca6937700fc4dd53b984ee094a924d3b90ea61b9c9244a0f82563df20f1c45903c528365068a0f010d555605e80c30e9a51ca94bc115252d018e0298062a63f20a469f4efba2fe4c7c17b487b84da3bea0f0c87b03c1554e0bb92e285e71da4179528f88924a3aaa8c8231a3d553e3a4880eaa9b13a426948198fa22062aa5c147074944f63ea913ca91b20043948511291955268c088010c46143c28893550f6d0e863eb83a0aa8f1a2c34486feaa8b19743094f01820a435a179c4471266091478082f2aa8709fc11c554186c20a8c20c53279f7641b40e99030a0570e2c13b93269f6b3ed40e9902aa27b1d9c89e531182824fcc988553f812600c2663c431198d51664009458aa7b114440c49498ece12ec3428948aa7700fc01e838e8d231a4463e534380ee00fc01e80752685426e1c58edf0721331e1aa9027198d3ff67fe859f21354afe7d681df20410fae3b383ea996b07bc57c4c8d991a15ec65a51118ff64afa248c4910db21a52245c48f09164442a9cc64311d154de2be81930c3551b6a9b861aa57f064c27f946d11ae248ca9c92bea29311340c984ff29a6235c4919148aa731e9c30d51498c361e9c8a44cc7998e5032a9bc92710fe079aa9ac4ed09a1421e3a69086aa67141c29385630a8554c66558da3884e2c1a663cda324b93266663857b193154be32c8cc898c7113c22a8c62aa5b207c5d155278bc253725fdc76b0eda2fea8b7c16d03fa45bc1e64da5904a36926a7d527166a192c6a7547da8fa16faa36c28f28d93fde7fb861aa66b4cd42df552b904234da48fc5790bb21fec1a881470fb2247a4a0c7d5128154a6083856eaa4f19143248b14a7d320bc68f48a98ec6033445492dea2a31ddc8794da3881e46149f4822f22a1367e3a591669b2f18bc5a34d639b2e368c3658d9e9a9b358c6a6552599f62bd431b8ceea9ff53fc324862f15f1378636886c91bc1548e2ff87eca7cf1dcc35146e1a7ce1b82a90c4eb09a5463e04c81988d471d1c377949b23f61a8c8c787eaaa3f02640d154a589ee52923e3c3490f8e1c8a17cc275042a0be41294531920614c2a8ec08b019d546e16493a6aa33047c0a9551789e2010402680f9033d54561678d48aa2710cca26551186c61062a87c0c101864cbc9f0930f004a01ec09d9380aa0b3d3c0e38fe09213030499782a5082d1a464848d410d22467c69654db804a2f9603d813a8f77091469a4691960e24246a087871956536ca828c4506921a7c3dd869117ca22ec9728be2917710a445d54db921235043c38cab0866204a484cb071212543c4168d228f0f08743c38d41105634eca6d8d23160e543e2b0864b19b9536e10e878726992c263208cdc8f0f08748cb8cdd160e1e1c3208d228f0f087458387fb0d3e34ec58491972326467c66e87350eae) (q (ReplayFast.packedGroup 6 0x1a4417581fb0e421a2438c868b0d1e1e548858281020e0b2412b8da9030a2a64ad58d350d5e32bc51c80629b5307ec17587e914e932be78486931d79318675f859d1c7926a64d483ed05d61a2434587e918c234fa4d4c4f5135132260c287210e3217fc4d5d3850f2926a60c2869105d61c8438c868f0d1a1e544088281020e5214a4191cb147a00c21f6c2eb1e1e1a440fd87210f621c643ca810722160a04ac783ed276e2044969838524f2394c75789a90fd23c542d7859d195e32243c38da893530a0417581852af6383c0dc89ab1352067a1f6c69107da360e51e959887db0bac38c86910e421e5414081fb22163c3c3d8868b0d1a1fa478a836507da155c0be817709a2394c2d78e7527ee3c4c2ce85b91b05566617587190e421e540fd910b020e472c0cf558fa3d60f9a93cd0d724f219fc3f4558d9a765664691556b850223b2a10c38527b54fae2ce8e528d230bac38c8d3b0d22566c691469183f61a4469f86790fd1368ea008eae94eb1a4469f49f79956368c6a042eb85d656724ebd5a31dc90bae9f582ea8f771eec63e42ebab1a1bd417587e70d1607ec347828504ae1ec4344868d0ac2155c2b484a92b1e50844eb91171cb227dc53a8aa5048a31f2552c68b1a6929d6a108c1293ef3b5c7698e3f0b3a33f24ebc1fb0d16013c4fb8aa513ae4fdc1228a751dae39742dc8ed4a8430bac39082850e5647f4a108a3913a95086ac682eb0e42158414285690e561a2c0fd868f04ae0c5c18c855707c64fc4a10956b08d21cac3d991e5082d55ae38c91930885508638c94d0866f1c84395833701f60c62175c2eb1a454fae344868b28410bae175868b03f61a3c14282570e421cac34493eb062e508627b9420a7d75634ad086f50fce0a1439587210d1607ec347825705d61e4c18c80fb2b7a4fdc23491fd222e435c9f587192b6e1014408924707c656d4ab555bd82ee52140a555b7ab1a568437a82850e561c84175879323fa1a2c0fd868f04ae0c6407d91170f621ecc4a581270cd6036c51c9146ab431a2c0fd868922164892175cd232b1a1f9c34581fb0d1e0a1412b86892b6e304c78095a109ee0bac91287931d2e19dc77255bb995656e62238c7cab6f56343f395b71e0a19dc7808e9eab6f07ec23655b58f6205f42d655a783f631f2ad0ced70cee3a52ac6c68b0d120a140fd86ff01060fb2abdc0ff2a63520c86d51cf89f2181a876d1cf156f06e40d38e368c0f0a0caa344b58d121a3cac142ab9d2e0aac74d41fb83f60ee638c919283f70ee48768ab70fce28e451e860707be556c6a081fb0ad2159425a50ed87722adc6f1c2852add2ade87683b91bc61a246968be3156e3754ad04ab7947a0ee455b8606a1db0ee43038a3d156e0ee45838a391bc643b49e94ab787b60f5c1ec8ab6a69335049a48caaa77b28f439587b316c2105ca98513780fe157c05e4eeb8d121a2c14284f30dfd2ade51c89d506c91bc66fc8e97055a3a4a1dccba507724cec3d983bb160e1bc49de838f1dd62adc89b8d991bc6181cabd843f195611acac68189061e2d8422dce551c32074c73b43b9960e1bc43d993bd071e3bac55b8d990e561c645d283b91d263a5c22d8e7716c20b846fc82ad17c50ee658383b908b7061c0c591811a2d0ee658381ef1a461bc43d993bd071e50dc0aa85f103d607b42c98a391b3204548a38367146e28ec7758ab7226e378c1ca87210e561c64345868f2b4e0b845f1843f2b62101404c83b908b60c6cad9c27904a956c673d8e7f055a37d2ad3c1550b6a1a345b08e7f1d023a3c136884909b603dc74653bd94721bc47758ab7226e36646f1872b0e32311421e844305c22e94abd9409278a569ca02811d2779569e0d58b06aaf71ecc345868f07764cec202845d04aa09e47578e75039a3a4289bc7b30d120e2c69695b11a812ade37895a5156e44da98bce931d320da474d51378f660e2ca048d6718892adead286f11bc6181c55b91370862502498b8c44a39f473c71c53178f262d7a904c4f92a8d44de3038ab70de2569a55bc43f2b4a3bac3788d991bc6181c3d9957b08860e3c55b840507722c6613a8946956f0454535872b0f661a243468419156e482498b9137010a0a0c2a78eaf1c1e12a49e08f0f0a2e2c6255bcecd0f263abc7488e332782073c55b557ba5da569408e8d990f66110ca9d9147032e42ca775ceeb2b4a55de0ba9370a8671f8ca19527780fe01f4aa34eeb9b32181c3d981051dd650541de4eeb8e321c843ca84f70d121a2c775827903061fb437f4eeb8e421a2438c868b0f2a13dc0828279248e1bfa75ccedb1d6a0ab470148dd84d209b4759445b85523bcc7738ec11d5e3c1c0b690fd055a55ec4638e0f11ba3b34abb845a9d5312142d74e499d723bac1b68e488de3181c39087190de24cdc9f887948de300fc6cc86070f661a243478ea9071a1bc4ad2827b022a08e48a38335128e0ee423591652167350458386371a2d1bc63788607216609fcab74ea98c0e1c8434487190d1e0b2475495430f293aa616486f10c0e1c8438c8795046655ba378c7ed0192181c01f8d990de247844b346f18c0e378c37886751a452aae13680f306611bc63ed803f1b321e141ca86890d1e3abc74c93f10f261bdcaa183671d2e0aa41368aab0de20ba44a3933a9bc71b1c75487eb1bc52aae74c8e97079e) (ReplayFast.packedGroup 6 0xe04880031d461b360bd9370800734b46d5824d0d9a098c02486890d1e0f4c46388cb1126091c001820d22e23aec07790bf1c1136ae0ae816d02e23a8c785867b224d34b60488395073a4a5c73646cd81220f0c12086890d16093436c8e6d26760e746968f0f0fd6324c3668c949a5b135c4f9c6890d160e6236cc03d009e05cc54c88e71e1d02461e186890d1622b436c839d1cda024426b8a991e1e0e663c9917c81230f0c45686d907323c0c4f98ea30122392c75d836d02d250bc131804922e2232c64cc24d07a9024607580ef1c5a3824182809101ce037254cc4d7153213742e58f0893e70f0c45686d9073a55dc73648ad8f660b241c693368db3392c0b482631d7608341b682471126231c1e6424d849a1f6c30384f90fc63c2a369c68b00e2014c6cc89f30c0e3c243578f0e849b1f84787414982920f0c120814526760e741318049079a0f4c1268ebb286208341b482471dee224c44d88ad0da603ac07780f31c5a3824770809101751b4e3ed86890d16211426b87cf1e1e1b4c36c8c908f9f1a2434586f90c0e1e141978ee082930e7446387cf1126259c006814914fb074c0e68e2d1cbe3a2a126c39d04c60124344868f079a0f4c1b39337047a4fc477082a91e1e03cc19488b1112e259c12680030da6211a4d5d0b71e11259e131839d048d1eee390872b154a5604aca461181d603cc711433784f255ba18fd5790fd50c5e36586c91a6d0bf63c48d3685d73c1c0e681cf1c2907ee30881fb05fa0cdc222831f18260bac30895a70e421cac3d98317174a1124655841114fa34b218fd5a7063e0cda175d5a7066e0bac18fc45317490bae6098611066e11140fd87210e561a2c17590d5062e0c7c25a42eb8c220cdc22281fb0e421cac17587bb1cde0c5a3ddc611063f0cd469642eb8c2207ec17582fd954a2f8c71442eb85d61ecc1c7838b0c220cdc22287210e560c5c18f804d1d960bf2308d5a7066e111417581fb0e421cac3d986890d1e4edc3088cab088e1eeca9d8a3d14ea304c3f58aa52a860c5c18f838f193203e426947bb8d1e4edc344823d0f760cda308c68f276e1a2419b84450c2208f43ddd5a705d607ec53a89ab0fd61b1c75a8ec107322a9475844d38fd61fb40bf955a85fb0bf421f433783f631f40fd8a750f76304c4b383b909a628f4696833503f62f8c19b82eb0fd61fb416487b3248e05fc1c784429a5b0bac9578cc58d121a2cabe87ea97c71a2c347827504ad27966d58e9892cf33144b381fb20f211a4774496783f6331483c8ee90f660bac69689e50e561c848fe83b909a610146228ba508622c1c5f18e8712ce38a4390872b0f661a243478aa52a86564c9dd8319071e07fc766929720ea56c24b3c1fb14ea0bac71487ed0dee259a83cc3b90d8e38a24f2d53b13c941d637881cd034e37ca783ce5703b2386a737caa51c530bac39087190fd61e549574d2d83f61cac3908cc51a5a0c645528e6e9a5b0d9c1dc84d3198a110c6968e291d0f0ee46a08e49960e190c6914e2986ce07ec7148d3a9a5b0d9c1dc84d31a5a110c3c2818705d61ec439587192b0a4fc4170948f174a2c1c0c590bd1a2d34b61b3872b0e4233148fe83b909a60bac0fd86890d161a3c72494091d0e0c6412b8aa500fa020412e90ff1d02386473f8e91078e011422181ff2b1234d469682a91cee1b3451b93fa9d0f3b2c743830f1d9d3b2e01e868f0d1a026408b80309c930d9c66283b909a607ec390872b0d16392486a93f1062e10f42028ecb1d2139261b383b909a60bac72494051deb101421e4ee98e421cac18b8aa51e0d3b2e36390749c531c8438c87950ac24fc455294d09b9b15c48834cc58f76304a64cd59326c131569db8438954b1a2c347827904ad134e38c87bb154a41e477a881109a526ae622959f1a59134e1758ee913561c84394872b0f661c64269841718aa47348c290b298ab07ec1758c450f663ba4345838b071a435464c44d385d607ec3d98c551cd2134c94b838c89a7134c6224c5589a60bac77481fb0f661a24345868f073a3b2c12b90d504f20e2c77f87eb18a9134e1758ee903f61a2c3478367078a134c765825704b60c3c86990d5010209e47148edd1ace3bfc9158e69198a43fc7414cc5811e0764ac490b489a70bac77483c906ce07ec344868f073a39a42698153010205cc11d943489a70d9c1758ee90d121a2c347868d022a0474a1a8e8327e208ec77f80850d5e3be426884d30b96196c3f78bcd1b9a064c66249ab809e01444d55079a0f24ef49db8c4517c610a458353bd988a35042168b06a0f31eec17581fb0e561ecc34487190d161a3c1c5838d182629d483a9543276e35049de82e3210e55f283ac1fb1cdf29d417587ea9cbb397473a86af1cdd3b3e73e8e55073a3a026d5d3bf1d29326694b89aa8f771a2c34781fb05d2096c3dd846d1d9d32265b0806b0a8526ae734839d1d950fb664c8daa86cb19dc78542eb85d607ec344868d07da0d9483a907925624abc2b08c891356020c2545079ab1641e42d353a9810602141f2510dab0e34ea1b2c36520eb0fb488683ed03f60bac041808509e241d26c1cd831d4d49e6294908e93571c8438c87e9135536a626e84db1e29360e74a86af1d5d0d9617583652b1a360c3f44a9989c2138c78549a982fa5572348c68b0d1e4ea21f6c9a907da)))) (q (q (ReplayFast.packedGroup 6 0x2d8474543cd8006392c3458b4f132a2cf45b084bb1d162c7c2a0815505d62ac2194c675038620345aa4301821a0ee417341498f6216ac1e541118222043419481491e1e37441dc830082931c8440e87db0f621a2434581491e161f8c7769479050a13b478493211cda1754a2341498d161a240018e4b0e5205fc27c86130c0e551ca3c86610b923b8403e827925023bb4a298e6d1da63a8c99e816302920bb47164329905a04341dc862b16090446344868b03f604443ed83290df23c3c41383658d121a2c6e74329821a0ee4173854f0cd10c06344868b0c5618dc6eb86cb1ba50b9e89291c0845b1a243458b1084573a8c113c17b040d0446088810d0f621c648c983cb0b5608842f986630a9e4494113862b0c6a3582113cb550c4e153c58b42219a3e18a43158b66822307eca9c81fb02222bec4148b008223044478783b9021a1a24345862b0c6e375c6e986c91bb10636896949082230434344868b27aa564c9dd81111e1613e436d86fd22fa3bb418f825d04fe3b847698ebb041a063471682ed044239b4a3882011d1606ac751422182c60e744b383d31132232a0c6c0031c963b2c745818d031608247368163073a314a104c11528c10446344868b0bae565c3f6410d8772044453b8b450006392c39487b10e3212fc6e08d850c9616ac6aa817f021a149a088c7290e320ee408880a50a4e04b40facb4b0c7e2c32096c6410c863562086cb611d1604040d5810c822338243d883b911d216ac0018e4b02fe040433a810d84123a8a07ec04d1d9503de345868d2a9902ae0bd80fd0411000e001810f037a3a8a048c68f0d1a00eca9f402184ea0c044a340039a5a3bb40b48129006a1ecc345800700063a2c086802106ce0e3c09688ad10c621a44358ee110b622cc46680911c5a0114076917109ae483c1ea83950fb64354769920b05da39b43e78a991e1d024607d80031d1604346968eed00420d9c09487b3071e001c345920f072a4354769839d1cda30bca0a8ea28043000c745810d1a5a3bb40038169006a1a34010812d10d22194459888301223a8c0558ee101e6483c0fa8395039a073c7368e2d0a8203dc88a80fb01be3c24174802500960cbc0a9912322e21e149dd8da8815734b40018e8b021a3bb40b48021025a21ac4668007193102466968eed02d2041405580911da62f8ca0a95a48157044475d80031d1604346968eed02d20084096886910aa3b841108e09055a02aa110cee102223aec08280031d1604346968eed02d20084096886b119a21a44318007025200d439087b10d121a2c1158ab912fe2b54569800f1d9a436c11382211c5a02242f488330b6203b45688501159e45c430c859b096611d4272422b82223aec0018e8b021a34b47768169004204b443588cd10d2223c003868b055208b412f8ed315aa089c787833705ce2a92113cd2d1dda05a436583d48223000c745810d1a5a3bb40b48021025a21ac466800727e23c3c3f083d48157023407880aa8043000c7458d2d1dda001c0b48129006a1ec43d987ab0d121a2c347868d06da0dac75d8ef7007e22b411d93f1004208f489482d51dc2021478782a91da6382407880492872214c423948715323c24a0192108007000c751810f8cfa080a001c00301d61b62001cd2d1dda001c0b486890d1e000c1b3836d06d63aec77b803f0476008411e912905aa01f41548ed31c12043c05580890116451c716811d246239b41748148821f214c42b88b50221001e344868b04ba09c41368f0f1dc21e4c27b86fc800734b47768169021e07d46d58f0303fa1a2c347822710a622c4003822b11723b4c00182e919e638b40e98e6d28e20d92115cd2d02521ecc1c78ebb1dda05a4770822b06524ddc7044329806a0ab40558b13137a002c9a7884284571ec49db85b1159e18ec56d40079a5a04a4344868f115a3b84003823d22520aa486c8ed306520ba417692311c59001e6968129115a3bb40b480350f661a24347838d04560f3490788cb0212001c004810b22e224b47368a991c123c3c05582a92a8508ae202803f0e421cac345839521aa3b4c1ce8e6d009e510c18c8464844f34b477681691192219c1e683d5025a04cc1ca85e102163c2ca2e8e6c821f34b47768169025200d46f686810d121a2c4418885110e219446488b3021e3aec4568ee104da04441b3812d07aa001c3ed87e1108e3c3c26b9112822334b47768129115a3b841368169006a1a24345868f0d1a4fc411e912904763c3c1548ed3010a521c1948f0905da134429e8e2c821f22144648883111621940b4803504d20db44e8812d07aa0f34003800d0222043c3e687bd108e089c11588e30e8624bc2484dab83ae1b62696c8931d4606f4617c1290f6216c457a859b1e1619d433c8afa935709bca434893820a43c236cce5f1c5904c609880d8849b0a143f3956e82eb135c3d987ab0d163c2c26d93f71355040e0248265108502460818091073a50547364091849a040c12080910da607fc75d83c30f66060c0bd81750fde392c1c7933b06da30ba369c6890d1613dc1cc40918206098c1e1824100921a24347803f04f642fc4568e0902f600cc04886d3112644bc26b86d9010e4cec4f5489381d238b402688e68da70f0c78787eb0d5e1b4c78484e9010d024608183c30d1602443f58cc51452556a048c68b1a61) (ReplayFast.packedGroup 6 0x5bc339826b01de19fe2dc88488c9b012c0248ed48c3305bc2f7c16d1de1130e01b80331bf9128e12e89471d490d966c786cb1b190cb6a6e8c46861f1ecc345868f04aa095c18783ba85fb3c54a248f1284331a2c6278219062e1b5c62b40b1968619243178b3a800f044c3a240018002000c3d886890d1a128c70d804d09de052407d85a7095237e42c9851506ca3abc00380b105520bf475585ad0ce203f4a158e771d3206d404684c31ab50bf60588eaf00821c8439587192b5a4f2474c87eb115a1f8474b879505f902c675787210d121c643478239096a09f474b87951d321fac3c48246800f0d9475784ef01f605243d98e930bde56b471c800701621bc4a8b8e990fd64f141c787e115b102c6ad68e390d121a3425485150b4e164c6fc8041065a21a442a888f016602c4078800b1d2e44c4a8b8e98865b38e4026872b0e321a2c19689d11cae3a642e58179279244046c18abc8bdf0d9475786890d1a13bc25485a7029237e43d88eab0b5a1fa433887df01fa347c73b8561036a2d62261c88d12250d960a48df900661a2434684ef095214542d3859301f601343d8868b13e63a5c078836509863aac2d6867101fa39dc0da943910a6216446f864d1d3615048478ea70096175c749826707323a642f5c285222d175e1c493f08987052427789f306ca37e474b80f10d121a3425485150b4e164cad6824d1c723a6400381690166214c433813306ce4fc49e243658d121a3c15495430de1091e3f08d36846b14f484742198d163164627414b86ca347a000c00300020864251868b0a52423c3d886890d1a3a9c27781490b4e12a46fc85930a2a00cc074820510a6219c48a82352b5a3aac26d814b1cae17542dc8ea102ca2cfc12e85eb0daa1f6caa38eae8297225c6fc80e900660114062814b252e3abc1ca89f30f763a5c74a82ed04c2091c1cc820d1d3250ac74942358b261ca43d88e390b5a0cb433c8e570b9251c43118664843300040018219046a1404753423580061a24345868d09de04142d384a90a0208d42a6856109862c8c59092b1062e3c4a280c68b079b14e484742198002000c1e6821889cb057ca7b4235846a0802261c6890d16158433f84ad8df248943f6439989b6364210cc6890d161a3427781490b4e12a46fc85150066022c07480ad10a6213c42d80d305d20864aca8e9505da0e6474b421990ce23842c980451d5e13740a58eab2b5a38e41968e5704323a640b48271108d086610c83af875e1a4210cceaf09ba12c46c18e9509860bc42da894b1d3d052e26e8897008a1ec42eb8e210b5a3a64a158e9304d63a8472b8115252e052c1ca83af1d3e086474a410d8f621a2434684ad021a12a226bc80d1d350006001800109460524259ce77036a37e2251c3cd000512460368200846b01043d886890d1a020c040806d00f6060c2d3823509510f36344868d09de0414254847503060f3223ac67d040d0f3602087b10106020403685a7046b1d043d884a30b5a05eca42813a8417082c6a286371a85082e31a864b1ae505d60bd90dc82931a2434684ef2b5d04c6027811d0121001e344868d09de12a429180068003000400187b10d121a3427785a7095216b429180c900d1043627885ac80d338e4003c1c71bf100060018117000e56b4344868b0d1a13bc25485230002423c28a8593008a1ec40988227021a3aac6fc8ea70b6a1754019808b01d2072c26d94091d360e24a3a8e931d3209a40b8884700d2214c48d91b90bd63a5c3f293b51d5d04c602286890d1619bc2b0867d1d5637e4753803301d2072c26d8e9b28ea3a643f681710fc61be42f78eaf122e09c48b8410d8b260114344868f044e3aac6fc8ea7011603a40e584db1d3651d474c8171021a02040b981390476395c74987ed0b72082caa38917046a3aba086c22728ea3a640b884db0066164c87f92e30712395c74985b904d2082c423891710a617ac8dc87db0fca3a5c5958eae80031a2434684ef0952148cad680410a5215342a8854f0a72043462e8eab1bf23a9c019808b01d2072c74d94751d3200040b993bb1cae3abc3f785b90fca2172000d4751d3205c426d80450d161a3c87f92e30712395c74985b904d2211c000885f072a0e740698e9505d2096a086c529022e01143d883010baa198432d914702e60804a0481fb033a054c04494831d5637e475383d704ba00cc07481cb09b63a6474d8171080a211c74f885f1401001e2d380830279000e00186790219000e3d885ab0006392c3948719000e045c311919329fd001e3d885ab0006392ca1b81751cda3c2c086866f0e524d4c09e8ea3010629f49fb80f71e1216e40038e8b0c46044c0d58b3b0e8a18b43178b0b232e2d0a003cf0b0f6216ac0018e4b286e39b409e808327ee03dc78485b902fa3bb400393531d4629f40ba8165008e043433780fd029238b4594899101d604c2180c7b1009e014c2ea422b97d620f45f34221809a4a72086c2031d4619d41018ea30006392c08687b10e52188c07e8e2d022e088455881d31cda50dca3085aa844304340018e4b0e521ec4311822b0293000c72581c303823bdc704947516c23bb402780511b3239b4769839d13d504460bf84f50c25043638c91930602000c72582271d46044408687290e3205242938221079619d49f285f31e120f3431b81ab150e)) (q (ReplayFast.packedGroup 6 0x1eea005c0670f62000c27785a70b5a1a2434684a910b2000402087b30d161a3c06b81f701160544433885f01de002c19088b904ea445c043817307750c8642b8ee682a31a2434581070aca158c773867316a1002e001804109de169c344868d0952035c3a0808b0002019c0b788590d16219c42f803302a208d4280800b064220ea0a8c00110b21a24346800309de12a403380d70082022c433885f0066169c3a0816f0db2193430c884710a6002a045c0d70f62000c27785a70b5a013c00f806d1b321e4ca15808a8017035c1ca800100ce05bc344868d000613bc254851510b20104345886710be002c056911901124fdc0a891468e831ec42d686890d1e09747529423285608ecad2804f020e1d02005c033015a08140058e331c3e485471743998f621a2434783988c33035c1ca800100ce05bc344868d000613bc25485150f62169c2d6885900821a3c02680fb10ce217c0778839073309747528741047507de06b83950002019c0b786890d1a000c27784a90a2a1ec42d385ad10b2010434580f3073207dc02680fb046a1b6430c864d1072217c433d1e30fdd20e607e8033108e20e442980ad0112002c046934b1cf9186606b868b000607dc11a86d90f6213bc2d385ad01fa0e6400080f300ce05bc344868d0952145442c80410c32217c431804b133226744d286cb1e25218e0198689150a211c15482ad10a64234a538e7a83ef1ec400184ef0b4e16b406b8399000203cc033816f0d121a34254851510b201040fb85010c32217c19083cc90bf383c42bc67316b215845a946198fde0f7c42e45e58d121a2c2a7854d16a11406344868d09de12a4345804b008a26644ce8e2f1c661b24847854f13410f360198689108e2a1442982a9055a08148468e1c873309bc133826d1d8250ac779432180061a2c1e686d883ef0004079832101ae019c0b786890d1a000c27784a90a2a2164a119429022a00cc0fb8ed91c3e138ca3741f780022164344868d000613bc254806701ae045401994290642508c079816f0a2a07dc71984e30ce61fca0fbc0330d1608141768853109e211c42d86d924f2432a08ac72b0e420c8418c86890d16383c6f78dff0ce60bb45618ac515821b242b08ac681af000403387b1000613bc2d385ad0d121a3425488590e421cac34589f30e8a040c08a831901ae37fc6f78e0105da19cc4bd8ac10bca1584a3140d7a852000c27789f300021a2434684a90a2a1a2c01980d71d86388c3398205016a214c2f28edb04c60e641e68ee2822b040c27789f30f62169c2d686890d1a12a4020872b0f661c6402680fb01fa17941de94090e8209fc88a82e107164bb48c9843e820701440fb40d7800205bc344868d000613bc254851501ae387c339894e81af1cac390800309de27cc18c826101ae0bb455f40d7872a1a24346800309de12a400087b30ce602d42f28e27077a50241b3916e816b4f542b0899480cf1a24346800309de12a428a87b10b4e16b442c80010e421cac70680ef10c6214c42b884f119222d442d810313e63b940338e3101ae02d402891fd12f60bb476b40d781de2a9476b82ed2a3a074c06b4067800613bc08187b10b4e16b4344868d0952145442c8e0d000203bc4318857116a214c464804d01f603f474780b5022a019c0ae8619050a45d2033c0010cea019a08ac1cd01af4a5c73940b5800613bc4f98ee503ee3b5c130800110b2383407787b10b4e16b402087b30d121a3c1ca85e50c320ef406b9409022a05ccaa185d7016907de55283370bca1fb2081c7b1000613bc2d385ad0d121a34254851510b2383400080ef10c6431c28080331e2a07dc36c93251dae217c0814863815a08140468e3101fa3a3a42fce0d0e561c6434591af0c320e14a1582e51dfa3afc1588abc83ef216470685010db23c54788804b000203bc01986890d1a000c27784a90a2a1ec42d385ad008201444318e3101f603f40108e8f1dca023413780ad03ee214ca04885f0e81218e07780330d161a3c1028853109e216c42f825504ae0ba4a8e81d703a63c141db8e7290bf097413b8619290d1406280800290bb1c84395868b0d1e09dc12a825722020eac083924a90b305240014855965e365c5ad4833835606f471b47cf837a39423dec6890d161b5c3688a8c8f771a2c7478e7b1caa00dc1358047109216d42dc91191d191b560d581c31d05179627986890d1648942f28eea81af1a243458ebf055a035c7788aab07a61e143ed86f881af1a2434592250f0a0cc2067c00102de000c27989f30e8a1a2c11a8e0b0096136c3f9408b800203ac345800309de4fdc88c86d90daa4fe42d385930292130c0458e0f1c1a37cc7058dfd0ce616e413588488117000c0a484c3000203ac344868d09de12a428a80410e421a2c347808b040a214c427884710b6097475284a300a2095c1748031010e033c08380d703a623741d58e66800f37bc7068df31c1603f433985b91bea073400347938d16000c27793f722321b649fc86890d1a12a428a87b10b4e16b42c9814900020104347942b09861a0402680fb01fa00c488b808904ba0a040fb874581e603bc70041f78daa07dc42190c7015a1b6e3398e0c8db336a478884e31e251b560b781611ce507de8b88843110e431c0fb80ad1be607346fa468189864fe47198e311c3a37bc70a8e2f09c6) (q (ReplayFast.packedGroup 6 0x1842000c0cf0002002c0b380350012000c00395ad021a1454ac5859302921d149e880ad016603444418885011a38044d58e0a81a3000400180072b5a05249e880090e8a002c0b381fc816702b400180072b5a0434ac5868b211e44642a7854d0be6052a056c0010006001cad6814927a200243a2800b02ce02cc05694930002000c00395ad27a200243a2800b02ce043428a958b0b26219404681331c060d9c1b693f11bf902b60008003000e56b40a493d100121d140058167021a1454ac58593015902ce0008003000e56b40a493d100121d140058167021a1454ac58593049a02b67079493011b431c43291570159010e9f28f128017001c9f28003000e56b472780010012000c00395ad1c8203cc08685150d121a3c0a493d11be2002c729824d1c8605b406781fd1106431c05982a9055a550c71e400b8006001cad681491be200cc00093d10096002472080f3021a145427880410e421cac345826f09ba002c721818510ba010c71f80fb0ac61abc18c8e11040a0bb4429884f183a211c42d81f12a39002e0048003000e56b4720826f029237c4019800127a203cc086851502da521c42982050016384472f8e368087002400180072b5a39040a48df100024f4427880410e561c643458185220238fc35780431c2201346c593c904fa38f41568abc8087000c00395ad09e2061402091011c7e1abc6f8800127a20024720810d0a2a1c84395868b018a0814176831910a6274c44b8087226a09f41068e3c8013000c00395ad09e2010408389f30012394c0468e4f008609c41328e43293238fa046c8590006001cad680091be20434046851500021a2c847823501a614a470881d301a1010e00080090006001cad680431c8605b442c8df101de00cc27889f31ca6033c046804b09ba1fca021c00110b2000c00395ad001237c4077803309e204344f98e53020e023428a80412a2e067c708804f0086014c1028e351c9e214c0b0853a8013033c001800709e256b4086885913e6562c00087b30d16002407780eb1c1e37bc11a80212a2e382c6ff88ad071e380c3578dfd06da31342b085ff0431002604680090002059c067885081a7033c001800709e256b408689f32b161a2c84791190b96153c2a685f3029639d2004c0cf0006001cad6810d10b2023434580d70012034c70585e5211d034e06b80090002000c00395ad021a023428a958b0b26034c102800700061a2c08182351cbe3a32081d3e51c5d035e001800709e256b4086885913e6023428a958b0b26000470780d3040a3a4472f8e328013012c0008167006a000c00395ad021a2164083808d0a2a562c2c984f10082137406b84e5108646dc4328009026602b41b38df3266e013c6fe819f13a2380a06bc003000e216408384f1008209c4135826501ae380ca4c8dfe81af000c00384f12b5a04344f9808d0a2a0004102932d055212d475280211c39034e07792a125e2002a067c675000102d626e9170811b000c00395ad00024f440469515016a070c72240b5837a0002046c003000e56b4419800080cf1a243479423217e3a92005c1a7294d001e0008859000e002c0e086da8017001c00081c1000e1ec400184ef0b4e16b42c986890d1a12a442c800100821a2c3478e0d02de06ac0e18df51c0a03f408b94751bde380c02280eb00ce27cc08185d7001638046ff84c311ba01bc04082ed006243fc0448367011a1f6c8d583d509b6231c705885b211e14a4069408d8d121a2c37c85610ba1019e7018e0d0d121a2c70787ef09c61f941388d1f2356158454f83171521002e3f69546800f1ec400184ef0b4e16b4344868d095221640008067000e040c045800b0ce602d40469547222e1fb2046c00309de00043398dff009227cc70082610e8a05bc13f84c3019e1fcc6f784db05da035c705400b8002216400184ef000e27cc3a281030016019c344868b0066023425640d78d121a3427784a90e421cac345908f046a153418c8ac0811b1b1c000816f000613bc2d385930d121a3425487190d1615842a79193211e193433b8adf169a2c7c5aa8b4f0fae1d9c39f87c10d2a24bc47a86b312c61ac412184db1091022e2b29592800f002c03386890d1a000c27784a910b20004345868f000e01f408380fb02a2095c0468114800f002c000806702de1a24346800309de12a428a87b10b4e16b442c868b0d1e022c3a2800704ae1a4412e87ef10be0c8406b93f722321b649fc886301fa0f3206bc00309de002c003868b0d1e095c04087b10b4e48ac2d640078116019c3d8800309de169c2d685930d121a34254885900021a2c0468e0f1c02045442f84e3009a031411a87ef000e445c1f09408811b508c00088590e8a002c033816f0d121a3400184ef095214543d885a70b5a164c020868b0d1e00cc94b93f722321b643268843150a431c15480ad040a022404680d7228e04dc08b823d2b61035e344868f00de013411c86808117002c03388590d121a2c5f180d7009e014c180899f1336264c72e82fd0b721b3c0458e0a81af002c5f180670f62000c27785a70b5a1a2434684a910b2000402083990116217ca7587ee8117002c5f1800100ce05bc344868d000613bc25485150f62169c2d6859310b21a2c01980ef252e4fdc88c86d90c9a210c54290c7055202b410284b5011a1a0407e8e910ce6) (ReplayFast.packedGroup 6 0x39dc08980130f621ecc09380e7004a436c40280551d2e03b470d80a71d26007c04780ad1d2a0834000800b1d4e11cc15480bd0a2a018402f8e9913ca259c9a5889b1112239443b825f092a00141b38593069a3aaa047c003000212146d1808e815b13dc13c9117061d029e16a84d6811f00043d887290c461214344808f0c92190c31b8d871b7e19e42d5408f900a000424287b10d1221545a385ab0c5219e45a640558f621ca401286231cee0004242872b0f661a2434790bf0da602ec6d18e9b082e06dc42a813715d1004e0018e7700121a24347800d1c3603b40478e97217e1b4c7498055011a004a02ac68f0d1242fc00084850da6368c73b800d05d600ec390868d00a22f8c58c803125da2e2c5598427031e3a6c5dc82cf0bd2003a009c00100063a9c2398eaf00aa017c01c8e951b060834009883511f222548da80cb04910176004800300021214344868b0d1e0174048800d00a2014c70d80ed1d2e42fc3698da31b062a3202ec00300121a2434781171cbe386c0768e97217e000471c859f090a1ec42d886892a2a1b4c74d8da303922cba010c00901ce00842a193b70006000424287b10f661a2402e81171c7216c42cf80a71b362cdc0e48e9b05aa368c126838f278a312a02ec0030d160244006807100a2014c5518e1b1b0603b44f98e96804300240018001090a1a2438c868f00ba003470d80ed1d2e42fc3698da32326008202ec00901ce1ca43d8802521b64edc311805d29fd029e0008eab0166165c07b8d810b723a9a02ec7b10e52002401287b3024e188c00180e721b64edc00f8e770002121434485930b5604dc06a80a700ba0b54a1591291d360ef44f281b715c501760738009017a145486d800300c2017c00084851d2601741678e9701da386c0058ea708e612544728da3049a09e44f28e95041a4d2a053c68916b6370c31586791ba5017627a80e721b600ec001872b0e0e3a6c369819f067206dc757931715ad008673b82eb0d122f0a006c03b0d1e1a341104009815a03c406780d3016603dc0048ee31cc603c477285b900063a5c0738c5d01e203a471180e7000212143d885af1c82275c59481ad014e39fc6a8852923c9002606980b301ee033c05680e90006039c00084850d121a2c3698009001a0e545f190d71cae386c7558eaf1d2a360c753839f0b723a7c6d88305280248c4a1590ed167d003600480cf015a03a400180e7001a008486b8e1a801b002436980d3016603dc067800300ba018402f80e70002035c86b8eab1d2a360c75384730b72130411188f7001a47fa06bc009019e000c07390d71cad002636980d3016603dc067800301ce56945f180d700121fbc08a8e98801356945f186d30fde02cc07b810d27ea1a243458c93192a322c00482fc822b1a2c7558eaf1b061f9464a410d8d4222b206bd5a517c6279406b912681671ec405985d481af56945f186d3010605ec9fb88ad01ee043408a8001090a1ec43d986891ce639d471a8e5b1cce035c62441158f62000424285af0fde045409981491db20e7477941498d1235ec06b8147175504ce000868918c21674a938e53283e1a4c6d941159de20e7476b410d8f62000424285af0fde1a24345813318c20454992810d1e2904ce3d9838f0d121a2c6428c87185a00245af411580021674a93941f191504363498c9081a7039c067876501a5035e00084850d2656ac9e6839d1cb5034e27a80ad01e203a400180e700021214344868b1c363a5c026800b0da6008474a8d8301a6067c01f8da31515034e7578e570d163a64ad287eb073a1f8464a40cf8cf21ec406785d50caa001a067c0ad000603dc06980d7019e040e33e8e5681af19f475540d380021214068c7290e32149a067c66f01e203a4001805d00c20004344868b0cfa386c74b8ea70da6008423985b91b0613046a98db111de124c48885e6816713a49fb40ad8006043c6fc400380c2039c00080ef01d6000c0568def0da600847078dff0016382c23986af016637cc72f8df50226073406784c125224ffa067c00b1c16000424287290b7238342a0867909ea514a059c0ef015a000c3698e0f01d637bc0108dff0016382c35780cf009a510c05940cf80021a24345803f01a22a2a059c0ad01de000c0758def004237fc3698e0f0016382c357872b0f661a2c6fa80cf1c0a105c65183f3016503463498dfc819f02b4077800301d637bc0108dff0da6383c0058e0b0d5e0004344868b059237f43498d248167381c1829114815b1a3c0018689217e03ac000868b0da64fb47198e1d0d2602340568e31016622e471580cf02620ebc70c87ef1c4e07443f28bc0819f38ac7188e2f0f621a2470a85d50b7207545d940b381d64fb40568e31011a38bc00080030da638cc3478689217e3874349868b1c3e1abc05987e91bb502ce36987df1c6502b607593ed011a38bc00080030da638cc3478689217e3874349803b01ce1a2c27a80b31c2a02b470f86af151a067cad28e27073a3242059c4f5000203ac9f6808d1c5e11cc00186d31c661a3c34490bf1c3a1a4c01d806101ce013c0bc819f010e389c13a8e1f0d5e02cc47584990b26440a059c20d00c2017c44d88911256092ca2a83c90dbd02b60288be3033e5692046c539000d002e29e8006801300042428caf0d5e56aa003c68b0d1a1ab2001c74527da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6406a80171d9200f40208a39139a27a41a8844700e60f0c8c580ca80e7006406a8a390082099403a807300ee01e40818a0d105e18bc8ea404180323b2400a80d5002e28e4515803f88ca297a01ec01513f100ee00a89f90032010401d926b144500ee01f804100761aac511403b937e00ec5118a2f0e8e0c8201dc265084a00647648015007e010451186a90e8e1b9c12a8a2a802b035451c8019002e00f401f90c3086229ac0398015015a27344c18219142e197c0708a09135a00ec06681f68433099431b8982807700640398075007a00fc86181ff015a005c2188a6b007607c2056c0ad08be006401e803f218610c400b89cd137e0c8c52f8a2a815b02b400c803d007e430c00b8431139a26fc191830e815b006400b803d007e430c2188a6b00ea01cc00a80dd03fe02b432c89cd130626b450480cd1f4207de01e803b1e3a06e47bb41f19e9a071c7ef40ad803201cc03a803d007e430c0ff8017086229ac4e6898313d226b450e845303de4194202822280373cdc0e98f188033006c5198305140a07c44df8017139a276421581f1015a1b1c0fb801700e601dc07a83430432006c00c803f061e0c8c51186c9044a289c83e877928a2207421d845f04a502b618289d901ea006c5198a0503e226fc21580ad049507c600b807300ee03d41a1801b03e210f4a2743219456006c4158a32860b01cc03c80f5060a14542b7430f81ea28aa182c0d5147203d451582650cb220bc50e42f3905e4a9a176c1d703be405215bc45f148d099600d8a32841b498c1128dcc81eb006c8e540bba38a1ba48648a5e803701cc03c820d003645e440887550ae9006e05d801b086627e205dc01b0866106c10c801701761b1c07a89cd13d224cc46b893f23a2032e0658a2681eb006c94d807700f23b2434f8702819711948ca40bb8036005c21b8a6b043203d4515801b01963b2410c8437017610cc20d8255802e27344df832304a9032e10c801b002e10dc53580f50195097e0dc81a51e8102ee00b801900ee4654a288253075602ea065c0cb1455006e00d8c5484ab005c4e68a2713f227a4121c28f05e5032e1068a2f1062287200dc07700ea032c1f78219002e006400d92d906b6117c3bc9388803710d4065929b003628bc5118a27130627644f489bf0f7e1b2c1a483c91175006e03b8017003201d410c820d00e600f400d804100f21de491d933f0b6628744c1863d1419032e20d8219253601dc62a92e504861de496c91eb01961b1c125c017139a288c4ec89bf0e6e28aa121cc5504324a6c03b80790486117c8f5869f0df9090e00c8077002e095410c929b0ffa01e452f881d0dfa1c843f491eb28fe08d61ad83c0844700f401d91c684431f141b8421981aa28e2106c69f01aa28e403c8073232e19642b74205874e1edc0a4c37723d503d63a487730f2903560a48a3301aa1a7c51540d5802e27340a48a33104a081407a8d47145e26fc8cb80d51d9228144fc89e918c6260c1a882b6840b1e1400b807300ee0d0a07ac82501ea4edc4148825139627244689197138a25e432389c281eb1e140398079064603d4089d1970ae903d694d80f51526278c1128113232e2942089c03f00763d7405489a281eb4a6c01d804111a2465c0898205044a277c4be80f513b9081601e803b13c2265c5318a4b025602a47944113807a00ec01f80411eba41fc7f78113015208144cb411382262902102c4930152263a0fec4030e6507de01f80410d4d07c600b8073007600fc03b875905320d0c170414b8ee21afa0a4d1ad2ac5044e4c4812b13b9032e37491ea802f005c0a580cb0c8e260a00bc0171466472cab140cb8196052446880170226295451941138226465c5028a170c6a260a0abc2412389054e02384e482a31ba43f4414ba32e28120a4c017145e207c519869f145e28ac41280168227160401e80410b61035e06b8526819f08947af4017819e28e44d6803d002e00540208113033604562c085b0822701d403981150cde0804089803d0076005c93e84631306054c4f481ef242618a40a38a170cba2842099cfeb1eb206b482441158226201403a8073007a005c00a8041143a07fc4c181151cb2456451789f9033206242138133087e3c344158a2a826700f401d91d2822b260c08985810c6e285a089c03d0082044c50e8a33232616c440988d112a645643ab87b5268610e2089c983007a01042d885810c56285a086d05706de419a081c03d008254ec3da85b081ef410c97e901a819f28e403c807500ee01cc50680cf0c62260a067ca1700ea194c03c895322b219743068075002e055c4fc89e9142226b40678a1c81eb124c0548f6481af140c2b940d588664722069cf2d1fc6069c7eb40cf828e00f402085d91ce23f3c81b85a1123d032e03a807300ee01e450640bb86a654ea056c7512939029e2738976811f304c030c45117f1017e3fe8803087901762d287b680ab53745964009843a2b8a002c0050012000c1018e568013000c0818005800a19f4004402191d2004e1e584c68017310c40f8c408013080c002c00300ba39dc0898021100a0024030805f01ce00043d887b30026007c0128127017a436c28a80551d2e03b470d800b1d4e11cc0538e93011e13dc0568e95041a17ac4f2800526960ba447280f5092a153431d94dc800b000c004802100ba) (ReplayFast.packedGroup 6 0x5ae0b3816a91a73dcc7e881d31f89133e4178a34855b01147c6414d855a234a076c0ed01e23c6a085c10b029911fe38d84cf08fe16c230cc0470c3105ae0b5815f204126f60b0816f1f9d26de0e981d71f9902d602580b4935b2f641918c08935707547be49a5905e2f624d1c1010ae926864348c12933b05e4309499790061ff44118829104e330c1cb8cbe932b39dc74c8e39071a3a6c1b581af159926461bf805c83673d640d99048931f1ccc310944a9313173c2d7498382da55fa4bfc27504a521263e8884892a3034c0df895092fb3e9482081d9203125ee98c8acc83bb06bc0d98f2481a7469c06941dba01a410c0e98f9883a325ec0ee81d103b63e024bdc0f7039e07347c4497995ca2ab40c98af892ef2dec61e81ef15990326064896d820a43c43f6496787ca117c21c494f8d3e2c024a3c49d006114c612284bb0a612506580893d95f620bc5824931960620c457d49278d164dea125c435102906060c081050495230e34487530e6514c6066876f22fe3bec46187130a6117b60b285b90bd920ee026883a923f1ed42d549179eaa0ab482e49158132027c18d44ed80a613b42f5486d90da0552489c10109de52aa436c86d252d11f62dc810b08f924460c1860c921f3e4c81e81d3200d23e694c90af103123de3e890ba91eb3f6482181b91e8d1ae635c894884af085c12b470b8c0a180c87f870a91d3203c38e94a291cf17fc9c141ad835a069c7f248e391c22ac4a778b8891c32384573818b196d23860c481931689237e302943e84f3014413c8086883b07bca5d420d8696107410645538ab2154c04342b18562234e3498bda888f234c65e8c8f088e307a469c8d317fa115463248d3889e112c5fa48d198022dc422b8bf0918f113cadc48bb8e8648720f0c14703c1211e3638846916f0214040860c8dc71a4c27086e2861b0c349018732916b550c1c548b389763ef2262c4c5211a3ab2456c50f0a2200c244dc357047122662c390e4912f0f6c3f548378a1e20da44ac7b70b5612140004891a136020413e82a70719223e03d83e48d6b1da435a488d84a609dc13c87ea9117297c8ca922d0fd5222604192749107423444190d4910f09fc142838e910b51ac55048838dca43022f8c5f30be2347a43bc28104fa0b72253c523094d04bea39812e90db50dc182940884930b9c6aa85150492192c421486b90d621dc3298c0710da465c601487790623022436c635157d21ae4128c1290d3318c5f9844b17f1219e66b83231805219634487b690c73a7c2028e76898f248c493918d098d21861a9838a90bf05fc2d494a890bb113c97f427b84f60e2a3e3c7c712dd216e139890e90b351cc05f485789ee15d242ac7f91261214e06080c3004a4b221e5c231079616aa428c0930331213e277856e909b1444a514849828e4574866413f823204fa423c3c30fe1210e173812d1b81005600a885c89a70054269483b802a362a41cc0152ab520de00a948c80c700540314835802a5522419c01527cd1a8e00a86a28997005426547e5802a53c23e0c01526a91efe00a945a8f7700549994793802a234a3b3c01526391d8e00a93128e8b00544ea4741802a21b20cfc015033d1cfe00a88e68e7b00549e94715802a4f02386c015271d1c2600a936a8e0f005492d46eb802a496236fc01526d91b6e00a938a8db3005491e46cf802a483235fc01512d91ace00a92108903005424046b1802a478a353c01521491a9600a90e08d0f00548534681802a45321a0c015068119fe00a91468cef00548804031802a00c2043c015010d19364018801033918660b2867e8c2318cc57c45e78c9618d468a45e58e8e08e22f1c06d03fd17463b985e28a27028428945cb8f622f7400045af8f621eb4a7145a78ece2132187c30f2161168e1aa90268b4354ac6d2453b8e9a5342151c09f054503d63d680f480c31164030412d8c5604b2295c76b2a7914363b389408743111c1d04501904e2ad225bc41d096d139e2d18a5a81970d5406540778a1a01da272c07f2ae913262c484c886df15fc1b744e382fa511226bc7f90e29131e3fd873c8987220487d44b78f8a22da25ac039243512b6628800089330e24a8d43f385963522111c223085e10b45e743ef88c61e0495b43cd884e24121e5c015094a16141a0914d016e149a1d7c57d0b7e4ab4481890c8753465c31a8cd6832b00540ca9180873f447402e439d8afe17cc2d64399947a28844118829146a1a7c51643718b3e042c0af886086df014c02785f30ba90c864d88629136d0a8e00a82a30e110c3e00a877721aa1ba443786a3211904860bb812107525462182c3532565099606687630a5d095637591b28137480c07180df0ae615b404d87770e19092e00a94a484930b9c5aa8b45294612da02ec17f00ba0a9a024c049106e092201dc03b16ce372c31a8d68807700ec32586331691088e3438acc844321e42d94219801e02f4169947283ef1f2c3b084bb0da21ac449e852a82072abc5d48649177903d60bf85a5054d03862c290e881ab0d241e48220819710c41c540ad8eb20a6c05b82e080f305dca8c40778542036c0514073802a01ca03ac015020e01ce473819f0fd501063a386ef0d4900f61dd88b9077900ee58a86371aad0066296919b2815005e38b872705c9005600a8a2f01ea0c8200ac03b002a)) (q (ReplayFast.packedGroup 6 0x1dfc3ff80650a4a2cac2e594730e664b7416390da80cb1544281877f232e1ffc032835906ae0d541a989d500ee133c34040658c0a180c8cb878500ca049a25ec04f250a021c44b827f1d59049e2848785024e1fac1f089b6824f09e444381270d8a442439941dd83ea453c33285410a7207745904127a7aa049a079c1bd0356070479140ed81e603b20eec6050aa20804301877f232e1ffc3c28b2d25ae10f425e80d327b214942e585b128e607742c18ada897b180c8cb84bd099e1ac225ed19725ae10f430282010c061ffc3f58279155a12f446f83b3132a4fc444d44bda32e4b5c21e89530c0a180c1de835f06ba133c34084bd12f601d44df8b10965b15445968b2b8aa2140c3bf87ff0a4a172ca3990db220a2caa596c77f0c0a1e148cb8503250a2cb48a7820101a62be457d8b2f8c522c12032c71f0e56019406b4b2d887a110c3ac9105097a049c03793d523d52cae4a289d49647071c0e48f44964307d48a794ca963f07d458cd19713850ffe38b83fe962f32a44178ca0934b26945f04b13927a26fc55a4b119f62412c0ec9024961b1fac1d391ea95ab189c5f641f58cf207d456a499193222c0a0fac78503ea2ba2569c7b30b960e2c09d41f583ea197c56941f58bfe07d4409884286f30de443246a9a3f20dec02e407381fe01ca1bcd3ad0d520de413e924c83eb1e140fa8ae896170bac7484aed835607047a54ae989ea19e44448612932320ac58244e58c5e2e620fac4e502fe1ffc3c286790ad614d40fa91930e3226420fac7850ad6197c0fa4ae7870a1faa272c67909c907467d481d1039e07347c540f9809a03e256fc2cf27c113962728ad58f0a4314487c4f50ae905263db81490fd51ace48786b3039e07347c146b39f42076480a40f981f201ca272c4e50a822b4a272c7850ffe17fc3018ad30cbe532c56a87b30f6215d44d184e500d61fac4a586b295ab17fc569865f03ba2b540078adf15c72be457d862715e12b7e1018adf173218d45c94adf91a6071c0de81b11e7d2b6e2678ad78d621f043f5827907792b569db8ad30cbe17fc421c12d10852b4e2ff8ad18f0a15aa563c58112ae1004232937d08792b16a3b843e83eb04b40fa437d83aa075c7c342e7837a070c0d58fd684930df492641f585ce07d41244ac3827647e401290db01a12b063618a22957b18ec57a4ab98cbe067255bc63b0c4a345255acab50386072c7a64ab5a0c607047b04ab1956a2ac479481bf1fe12ad68318f4d038a3f7a559cc31186e30ac2bd8c40956306e40dd8f6092831e144ef89408a1314240514a8783862a1a549c1b703963cfa0f8c1f1038206f4794425f9526097c0d38f28928f1b148f3821721cd226e6b3897687270e4c1c646818d02251c1a0439391360e4a557c405087d210e17381f516890c8e55d8323157d04b609688430c9618dc6aa4aab8ffe4d6a552caa51741049e3d987b1024d2a964158ba295432a8466894e719952a865508d210c8a33c2550c6390c7e33ea54fc07100da183254cc38d07261ecc0fc4a4182fe21ca156c0470559254616891c283bb05e452040d392a2034c0ee94b11fa12a4e12f8fd295232e1c0f78ca0810b02148994a8b8e2e1c9c39094c505c10b5e8768a8b1bf102b63db82d7015a1d02545cab71be206946fa4a87838206ac7a24a8580ba0dfc5114a7d96ce2bb42108ad894ef50ec535ce9b036e39da519c50326351c2620f842d19510b8e42894a284231dec2b9856b1b6a01ac3ac82dd14660b8c293821100ca127411d83590e11298e04980e094b707bc63a42e58e321cac1724991932247e252ac6890b5211c43554a5185820b4c3994a4b8e321cac171447182fe0464238805c948f291c0e081c31ed9291e7ad81cb20e129063ff943e947328e40e181bd1ffd28e683881c91fd928ce38e928a945f1c5ca6449df945e277c0e481cb1e4928be0e181bd03823cb24efcf51038e3f8a0b4c9df02d128ae3ff85c329ad289e27584d485af0b0c16b4a2382fe47e250ec1bd03823cd250bc09d01c928460e38f5a941b11447264a098f020c6216cc45f25ed07e616c81f886d31c74a32434180620d04241410d821a3f747f083691fc528166f08de71bb90db6a61848906d90ab602582ac82d305a47e381631fc100de2d283a6806b00d401b80331e4d280620687b693f32dcc1918b6c81af13d406b49f380020b747008edd1dce0ac4759467f89d646420edcfc71fca077c7ba40f783b603da093c1270cfd07467cd81d3201d03de07b81d11f22077c80249df82ce277a4f4c4010f6d2796133826d20ad0db634787b686d700dc34984e127b909d60288275010d0436086836b06da41624f0cfb703aa3e12469c9e111a5278e3f689c282d305a40b3815f202d27864f081cf039a3dc24f0cfc703b23dd20edc1d103b6075c0ea8f7e81d703ac7d080e91e99277e0b681611f9126de267808693572e1c2258ba481df26dc4d58f7081d703bc0758f1c93bb28d44108a3c93b3275433249c3938620ac9f449d799d234cc2868d1493a31e144e844f389e611dc05386e709a126fe3c289be899f133c51040d781ae15d24eac77f25a9274e5ef8323181d216642c947300d61d024e8d2af2a56209469e49cd9f923f840e98f7893972e6c4178ba293931e144e2c18d2b19270e69088311a7926fe90b882f1359) (q (ReplayFast.packedGroup 6 0x31ca075cc55087901de0dc801a80e703b40754065a18a55c200bc78500ca01dc0bf8117002e21cc04980fd00e6044207ec0930bfe180c6da865f0335005e03b80170cf2044200bc07702fe005c33c80cb89ea183200bc7ff00ca01dc00b85a90b4a03441ff87b7103a103455c806500ee005c2d485ff0f0a1dec1ff881d03ba149c3a88759088a1ffc06885a50f6e10341a3831f02fe061c354911d289a1faca4a93590482272c49e89a5162e108c1fc40738ca6066a00bc78515d2019403b811702fe1ffc00b8873012604eca169173265e180c0398a850d5211c4065848d05c6068200bc07700ca05fc00b8872806f22d43f5401780ca01dc08b87ff0b4a005c07e87b7006e1dfc32f881d081a547a01bc06500ee005c04c8117240245640cc40178f0a005c3ff806500ee0c7c184875b0346206c08b80370d16130a18fd19310261c64542403780ee01940d180370612180c3c286fd04fe206c3f38017022e05fc3ff875b063e2b4c261431f80ca068c00b8aae861301940d180770b4a17fc3ff878510ca1034141c19d04f3197c2b542318846109c5f041a3806e005c30180770b4a16a42ff87ff0f0a465440e87170e421e048c987b7150a068c8be95910eca2c4a0d1c6f30d560e049264037802e180c03b85a50b5217fc032817f0ffe1e143f5947506f2204c01b81a3112e1aa434890730e5627cc50489be834701dc9ce8064806f0e1c9ca401780ee05fc0328785002e1f9c01b881b034608c438c872b2b26331418f89bb05c108c60328077002e1e1401b81a30c0616942ff87ff0f6e08c4542907305b908c61c0827f0911068e40d806500ee16942d485ff022e1ffc34486e7233e21943a99269081a220411881a30cbe1884513897a806f005c3f386030ffe465440e87170e4e2954445917d27dd005e2d285a90ffe4eb43f59475002e207401b942b05c900de43b85a502fe1edc01b837b07c9005e43b8721002e1edc1c3848884271d041c840778cf201dc58c80770f0a2ba203bc67900ed08469f882059ace2b3203bc0650ffe1e1427a80771b6a1dfc32f881d040a061430685cb0421081603280770f0a13d46da865f0efe20744d1852527b21ffc10287eb0d56084434585cb116e1bf2102c4f51b6a1dfc40e8101210a1fac13f82048423268c2928c0b081e512a102d26f0126436c8ef8db7155501de3c28077218a55c43bf865f121e13d44888065033a2074202845a80ef084403b84f500ca1ffc3c28213103609e4102861f0cbe16c42b585730ef6172c23f852100d64d643f28309131d08163c2806509ea0844109881b0506456410242838cca14e413c878500ca13d4108821310360a0c8cb88572b22081422f929f23cd0a0e332878500ca13d410882131036081403b878504f2019427a82110426206c3ff8405081e1e1429a85cb0e661d6c2a88765128109e6032878504f2187c32f93670ad509e63c2821100ca13d410986650a6a09e493790ce84f31e143ff881b040a1e143448405081e1ccc3a889b710ad084e8ca94cb103a197c2b5857307fe1294ac842118fd601dc03284f50f0a084413c8283232e0d0c32f85510eca06748ac87852ad6084a1a1c81b0cca15cc30f806b0b6214843f282048507206c3c2890f0ad601f4082865f040a1fac302840d08be438c94f8239219e250213cc21110361e140328405040908463c287eb00ee01943ff94cb103a187c32f87170e421edc8cc880f04222502109c93d137e2ac2108c40704f108160ce861f0cbe172c2d8856b0a4228aa03bc2050fce13d43c2821120e6041c1418077068508463c2806509ea08143f387ff0426187c32f85b10ad61dec2e584a5232e52f44458ac70421084e3c28065040a1994a65877f0a7214d410982dd04fe06748ac845f115642c49ac421380ca49bca6542058fd6181427a80650f0a081408393b305020d0ca4194850cbe45640d142058b961e1403284f50fd6084c3ff820505ba4b3c43b899508f6187c3c286651466243c4dbc105128126563f59481161908163c2806509ea1fac10987ff132a187c32f877b040926563c284f500ca1fac93782138ffe532c40e861f0cbe1c5c39387210f6e16c42b593b305c21294109497b899e0d022c8c61f0b210fe658b83f911aa23044bd882f18f64a3c683497b98ea4a3c68048df95f633443238cf0913751349bf4863905e31d2298c361006114262298530897b024c203819888b720544a0427986ee10ea102c2050fd5019633c806484bf072417381b1208107d667d862919dd019603281f50f0a4314ab8865f232e00820eec5072505035e12f91c680ef1ffc662834526ba52f43324065963e2c840fa914f0cca140c3bf91970ffe1e1403285a90b4a055429c8541044e154424180770a4a035c09b827914aa16a430286030d5207743f5806f00a24d6213cc12713950776605947324ae0a5c1a040d78ffe14940aa85a90c0a180c222914f232e04ec8fc8ac3003e00940398ad701ad049e175845a81af035c3f38127155a1acc3c48b0a824f1cf44e587890d65035e39587850fd60c7c9f8831905be276406b8aad15ba0bac76740d793960bac4318ecf14b501de2d486050c06035c068871f0ea247e4354811900ba14243f58357068209e4037935880cb181430181f5229e199429c85410aa2077425e85510a06) (ReplayFast.packedGroup 6 0x8c6212823117a210bc654442595ca2aec2128b0491a320e43f448b58dee0f843f845658aca157c04346e3810649ca135c26b0dc5227633a867120ed2236446889c915b045ca6b489d913a190c3208cda913b2bc431f8b04911b153c335488b9116190c31e8cfa91172af45824877900245a242ec9f5244517ee338867520dd12262448afa8a032f345c88b850af62ec2278cb7516de15ec5b844bf971e08745c1436b80020dac25a8ebc8913342c31b8d20883b34dc63b83c9187d0ed653a8c9f18e60874689400980122daa1d8c3b1105a209c5b543b196ce208c5b4433b8a0234da11ac35b046a0eea04dc0fb013508d60c283e7283a506433b823481f303e45d14339a0123e540e9903e85e705fc27885a90c29095e00084e109b23c4a07cc82d174101d663683c9186901061798d38802701041dc8012808303e451080f9008217ec2f980130bfa01d40a4ccf11a42191466840f9829219741cc80f8840f014434589af1452261c0f78d8281f317ec2fe80410292004c0ca83390cba07ec2f980f912f622d203ac07501f31c8438c87950116491a020c08f00823472009c0130d3e081a009c0f9002617f42fd82070676095c1d885870d86110a1d8c5fb0bfa004c07c8207087e0cee510831484af03e404794fd01f217cc67880f91a1603e4468420784ae03e607c869f01f2081c00985fd0bf605242c386c3067619741cc433b862a110a07cc207002617f42fd808f273221dc2c394d928b214e42008363224603e407b8b9e808321dc32e8040840f081c34f833a840f081c32e88768677081c2f9865d0041081e103869f0bf617f40098207111610fc18a882314690ce621f831586720cec04342078be6023c67b808f0c7a2c02020d12d2b19004e18a869f0082197410385f300250c561038257811e3472103c2070d3e095c2f9808f19ed095e020865d040e1a7c04786251a21081e2f9820703eb2adc0fa42078cba01062f9848919e221741da84bf04061d2432d9459232e17cc40084890b0e17f42fd83b10d8610d429c82070802010412b85f3062a33f21d8c85d097e0ed43a4865b28b212242fe85f308360ec412b8b97193a2bd466f841d18090ed624485f319e2122448785f319f90c568cb85fd062a467407b43158fee22345c98aad16e62db45ce8b7b0ed613ec44e4257a37a1ddc3ca87e70dee20ec8d1831524420ed412b448990ba1a7c45643b1a8b2465c234846b076253048f087770872526c244853a915b533c4a088ad12f7208c31c8cda915b250442e84bf115a153c4bd8823097e161c36188010be621c4101850710ba367c62191dd160a304409584591fca100488d497b9046106c6548ce923ba2c1421f94bb297e30424a0c63b1a8122b64118ba2897f217444584bf0d3e22b2487c5f3116b208c67d44bf90ba222c34f84be911b1d245ca89af111912fe45a84be91a318bc69048b58c4a559a445c5f3111522b62f9952491570f84043488d8eea156c41c87949117348c67e863d160d217642e8877232e196c2b548778be6023c4af8cf690bb023c965958c8d5742bc42e4041872e1d1c02093090d55092601394e4841b1d0c106404180821cb4124925090d320c458148659b2a348a3adc05f13d210f2047c785011e13d483991970eb50bee17d83070e651d6e3c2808f09ea1d6c9d9425784ae42a488f8438901f21a43dfd5bb13411eee4148c7c8be317c47d5901f03b2411a2f8c5f11f3a074c80845f1839e07347c64077834a01da2a8c5872179023e04789c30f0a15448cb85f10ad515463c295730cc215423bdc1bd01dd169e3fc85a68bdb136c2f6430f80a20c3a3b7c7d5268d12f609184bc8217057c085454b8fce152a0b3c1671379129e27784a68ea713d403a46a988ba1eea26bc76f09ad133640087be85db3ecc1768f8303aa3e82264c45908a22342056c5390339023e04780ad011e05262f98020811f023c8cb83b90ffa1f9c2fd87850aea01f42e087b702920ddc96680ea811f17cc04784c90f0a13343f595930eb655c2266c5f3011e13343ff8870899b17cc04789c909931ff41dc8870842f283463e4207a59a5462056c65d1391023e04785fb0f0a02b43ad8db4815b023c3c2875b0ad617cc2fe8207011e1d4c3c285fb0ae601ac05686a90b8214e2056c43f01d6085c40085870a0e152454580ac842f0674354408f8be617ec3c287fd233e0ee48cb91930fd652b44d185750ad61c5c38e871f2b22132403580fb0cb61334362911b011e085c200835b06362232047c0eb033a028c3a04061811e01842268caa8be319842f8475b8cc227222f8c5f3263e537c2f84753ab160342379cb03104a2c1a355c6f30fd51aa61f2893c8d231e1488688291359154698f8d1f29e6364a29cc8032551148679c81c71f8d11fe78d81c71ee911ee5978af885c7199c335850b2945068e0d182e30c9218dc6b5447193ca4154134906087f306f41fc42e7a56a11b212fc47104be0b9c0db8fd088e3097c1738fe288b7070c0d58e84884722b4a5143ff8e2a3aba1fcc1c11e610f9607983e51e7e071c7e843e5836a06c47924387960e20a457d437983622c8a00dc1c100350d0e6bc932a863f045c9824103820618c431b8bae861310fc21e82d5071d0b8e0d18d6f0c6235ca0d1cb1b164e18bc58e41a1943a28447f640fd8c6a)))) (q (q (ReplayFast.packedGroup 6 0x300451189d90f5a198452f85d50e9a0a5c160812e852f02e415794ed052e0a5435d84ed1226119448f83bc93b3153c332434d81f22e6a0d4cc1d13b205042c7810d141203ac967810d01d6080c4ec8c1d069a06a49a6865d0bb246a260ec0eb021a302e101825e93b304348c080eb021a27649a6880101d604344ec914f057630160208c018e9a1dcc08093fc857703ac086820314a9043615d810d08722ff640980408577043421c819d0c9a080c8bc854b022e43fc9f9939d128a4d3432f87730576535a2a5d37713bd04360ce86210c9a043408b93f3273a06fc4a280eb259e01040cc809f0c9a2ff4a45410d81d60434967804083f312d477c410d833a080c07589df012618843269179269a1c2432e865f021a182c2fd91a8821b4cf41019179269a1dcc3a685cb14a24ba40fc87950442152c60080f903de190c0868c429803080c5cd8c0919c630f4066810d037a3dea5ffcbf70fc6424a5fec09f27352fde3f087df21212fd67da906693d3465c4f44bf3831241045f8d00b03a63e5a5f6c7df0fc6425a56ac0e529b6038a1b5c63d06d5137e26c84df1e210fe67dd903103b2413a1bcc3791e5a06d47eb41c787f23fa40e38f56941304048c08ad493d3467c91f49a1941227a44d0906a97d707bc4be4b9596d6453c28f41bf822e21420d9c08f002d06a65ca81b3037e06a47a44be994be19a25dec7730eea19a25bfc19d1a3e1f8c278450189e21f8c3388d1e89e313c47a481c1209113c60d581b51eb111562e5802085a70b4c07f895927fa0774528444f89e2140422a844f16fd296e52d862b0c862ef25f3c6cf08312f8e21c80d297bb3044609882318112f462028438979f1fb4009881295af257c619433b86762b5a4e8cd3d18860f2463d41a5a55e54ac4e840419386010468e4133834a04ca0d8c1b11f211eb63d687b10afe517a12ac25304aa096a5e6d19716d5033e6688c3d17b2033c68c4bc98baa029c2d546bb8d7656ca28fc143028201ec28f4bc3838206f478b4bc19ec60704832421d985208745ff412f820204ba5c5cd1f171630f25dfd3c726752ee62bf85d4976f200c85593f103f1059e40194b682cb059c0b24ad38e522b4a20fc41f18792ece16382db0e652ec64e98d3695272fcc6958c0e950f4ea403e856e94ab2a1c5498a54958f410c0d88fe483731d5c3aa932e82d7070c0de8fca82cb05ac56381651f8d06960d28f33034e3f6a0d2c1b9034a3d22504c16f14112e568378b9520a12eae1379496883f107c6504ba9a8763a6a5cac1a71ed52e469ed8143069a4f3ca2f4b8b879231d24afccd9079231aa03ac07519cd223e4af8d7c80fb01f44474743830a183215cc2250e860ae2248c06b09212c463da857709761f54485913f16212e267ac81c71fd52e168cb8cdc92f74c644bd8c3096f355946884b758c8618ac68a4b738d6247848fa80868e131c24618842718852dc64128cd896df30dc67c83c918dd2dae06094db01852d7e5af81c103563d025afd03d036a3d325a8cb51038206ac7a14b5196a240fa5adcb5b037a06ac7ea4b5ba07e06c47f04b55aa0a06f40e08f2a96a306d47a7486790ce2fa25a7c3e5080a41125a5c82118192d2661d8c730792344a59bc7d1166d1ae6688882b1a250f2e25d86b8845317fc11484a507952cde3e98b3690d730344358c0e968f344c4128d16968b4f5c9624b439b7a32346c04b3f86a60e3a502ca051bbd2cf6324864b19952cee21287ec966f1f2464542f185e24ab2597c81f1a2508765fb821d184d2cb61708440965732ac593c81f194d2c8e40f8cd89643207c6734b1f903e303a26ac4e909a92c7695e839f25b92c6e4108d0293a3274469c4b1990423442589c41f0d552c46a3e913c8e231c4430d4b0da6f20f02585c6d7221d1c463fd871095df03ac4094ae98fbe1f8484a433d853e0cf256dc11720892b5e68f94df1a3919fe0bf867e862b0c5441c95089583200c56049ad9c763a6a355c44f0d561a6247ac9ad1a391b7e25286de835b23d40d68f53034a3cba55bc7b5156d2b563118ad390021c74392850727f901064e18040958f059c0b58fea957b18e43138cee95731ec47548000956f1c1c20c4ab18e1a188a2c8d50d0b59049609285909557292c02d82dc928b1ecc3d888948ae7020c03d857289e313c45bc478389de4eba1a2c9f50f060204083834513ea251444449a5934a4afa19dd31f06750bee17d846a9517073c0e68f8694b72efc31b8bb694ab3d440da90409493070c79d4a338ebe23da50ecffd0b2e166c7fd4a11a06e074c7e149e5820e2792504c165141128360fc883d820220f40074a0982e2405a4f4c16d02c240ba4f2c21914a220f692b82ae845720f456a822a93b32924a5149b78b02453c8f445e98bd2436a225c44b136d142e283850b0ad526f62c085ac937704049a249b798ee33045e4444b98ee112c22b8b8c934b07540eb8f8e9343058c81044cd8eee13321f6c3ed1bd50026577800916cd265638f8318931f481c0498d648bc3070483645d98bb233b42f08d0492f74c648958bce928320a461f4857ab22215a487c35307b6227c95d488d8c7a190466545df902622322ecc5df0bb233e2446c9c5111a348457d866b0c96153c668442d885a30f2455c29d22a110be95e8c3c884b0f8c455422384462c145f084291885) (ReplayFast.packedGroup 6 0x1a201ec03d02d2096c3d5841d128a04c4a1b82d6883b1ec43d987ab00d214eca1b9471112900f60b48b0d0d3e033c01e838502d21404034951505ad0b2639087191bc61e520fec07100de551a01ec1690f661a2c3478501007a0ee40b4868f03fa297c34588b9059214dc16795151d9a107229bc001090a1ca438c85270a762abc20285368a77000424287190e52149c8c0812c8a6f14ec232450182d207f452f87210f661c64067879509ee55bc037827f110e0ee40b4850116c246040dc450182d2000424287290e561c6429382e10f362abc20e436b835607046fa41fd942e05a20b6c16d1d32058c72b416d82c205b47334169840605a40fe87fd237d0b4630f92e68507062c0c48c9e83fb07f48cb8282854b0a842324283819e0a0c0b48607070a0dfc0078b5105a214020fec3cf02d2033c21f83550f5a0f3c0678169087e0d5414192eb03fa0a9402083698ee61d2c2a0925f0a6d0a960b481fd079e033c21f835505064bac1528ac50a82497a152c28302d207f406782a5079e01043b9843f06aa4bac20185370e3a0da42a0866486d3197c1b541fd854a21b41e7828302d210fc1b481dd03f90da6152828310da033c1c28169069a073c542850106d204b2152c0cf02d210fc1aa83cf054a1eb632e92b300410a961e7828302d210fc96b860703ba0a94a7187ac854b033c1aa92eb00821dcc3a58733054a288a3d6c43f03fb0d3402080f70ee61d2c0fe4607850605a4251c00f07c910de2e786c2886b1a7c2b543bb9a2e18d466e4283879e033c1dd8433232e1a7c14143bb87760f3c52f8040879f2ea49a643bb82d249bc557919723261d2413c833a86d7528c37182a686d326dc429433192b2238a196c7470e964f8a168d11b02210afe393872f0e3e22b210ac71f042a095214dc16d1225096e2e487ac83732dd42444169819e10dc0dc82c702d201043ff8ad5180106e610180cf086e01040678437086205a40dc82d1057e0a6c3ff877312a2096c067838516a20dfc3ff84310f6e2a1430e8a9116fd096e08b825a85370f94020877301f206720dcc203019e10dc19680410e9a05a43ff843103720e241b487730e660a6c9748b5f070a2d4413689c305520d9c4368a23069a01cc07b833108ca22c45428395119213c43f183ce865b033c21b843102d206e408b804104b71ffc3b9874d29ad06e61f280410ee61d345154169819e10dc9a640f9900243e2067c0cf03721ecc39580f90776105c9bb81b901f20eec06793b700821ecc3958417282210d4101813121120f9c0b488db287a1a2c347825b2852263c00280930e421ca438c8b6b266e359c99b82030a2a172c2a79137000e181c251873d06d60cb25b5cbb70f2910d69db934c87770eec1dc81b88777033c0dc80f9269a080c390881d22b21014a1e83bb28121076093834c877706e416bd18108a906e606782d7077603e40dc92e5181620545b543bb85ae033c07c8435179a2f0c16b80f9086a06e4067880325ae45645ca833f07ce080c5ad8b8b083a0eec9c04bc385ae2ea634f833a85af2ea416b81b901f2033c9a692f510362efe40182af053220f25d4c0f9019e200c0dc82d7269a080c12f8c0516d50b5e16b80cf088603e414c8803269a2b540204b958ee620f2276c6690aa219aa0dcc0cf09da06e407c8811086a465c9974ad58ee60aba276c041019e03e49a687730673200c9bb89bb05320aba16bc041019e110c07c880318024d32067c0f9019e0ce456a820317520b5ca04834d276e2e542764ba987ce267474c8e81034e380a5cac7210e324bb45ca8795020e509cad24b95ab2a2efa56ac3390406033c16b9409024e2b5407c4b0d8772010256ac7b30e56106450b846115a9285e1dc934c8d7727e45cf44eda5ae0cea19cc0cf067203e4020833b25ca456496b833f07ce080c5a884ed16bd14de3998537142d0ce61018339019e03e44aa83e70d7626745a846bb8d7603e419c9159161a2b562a08ad4961b080c0678a5501f20ce44aa83e70d7650240678203039e2e2c4018a85152319c42784a2381ca156c06e4a09a2f24d324e9c747268126765bd8ba107922e02489c16302e24082471c66722be19aa3d6c4f513391aee10180cf07c9148610183e486731a7c9a642eb8eea14d439941cf8672073c7d181d9202d073e0e781cd1f090716a128df91d36071471c40cf81f2200c10182eb019d13b647a841d077720c44e94167961a0eea067c16717fa059c8bc934d14be080c0b3934d0ee6277c87f8081273a045c07c880309861d1c3a6874b047e088c2fd80ce82cf03e40b384ed080a0cec28fd27f232513b60b3804088ff0284310819a82cf1a7c07c840508861d349a6877302ce18845f484430e9a03e4401934d0ee622040b386210336045c08e84050812080c29b829706990bae9e5894527e601a69e8806885771e343c884c2852f06a482281d703be14820d4cbc308fd03e6101810d035225ec21c8297175226b47418ecd28122e545b588e305d6205407c4297852e06a415d8439102a003a14bc04103520aec21c810d04060a5c28f825e852f0aec14b8bbd057606a49a687ff10790a5e0d4810d136d06a6086820301d606a414b93b70e123a0c74d88e3152207bc0c7429781d64b3c14b418f831e2e6214bc1a900420aec0d48c1d269a01043ff9409177a)) (q (ReplayFast.packedGroup 6 0x1f6c3d886890d1a4604385947106ce05b408543818cea3a9a084c68b0d1a001c0099521008a0ce4421833906ca03c40578007002613d40bf860d001a1f6c00087b10d121a348c0870b28e22c3c5a6836702da123c0854091800e1c648c984f506721a2c34680132a42003400084850b962a7c306815d07021454068845523022bec04881090cea38e4a338ea687030ce42e5871923262a821b2c00d285a2d848c08ae286830e3c596423d871208f219cc679000d004e2fb8012862b001c2ff800d035d0ac61588b0085e7261c3a942e5870e2c02169ca35140e18cc50d42b183660e1a155c38b21fd098613182611db509ae7498da305562f6a133c2e500021a2415842078ce63c520afcb2916660bf2003c007038a057a0a6c0010d12381475b814d1dfd071633a86711d5503c60018e9701e237e20d7c0010d12503a0bbc3b9004105c62cb859f1ca105be1dc89fc82d34fac78a415f801a2bea003c7ed02d2001a09bc0010d12291452e849314e1001e000848505e600343ed86890e321a2c3f491bb02be0b4c8c986d3050a48940bb83e30672155c35f8007044604dc77c8efd1c8a39a450e847c82d305f40afc00d0d121a2c3f491bb0d8e0a1491285570ac21d144cf8301132626344ae898a826f137c00040b593f6276c2108a34815f0d0446e82671d69012e0b785ef1d55011602580451c5d00de58088211609003600680af04050036345868d02e202d4006815f14ee29042f9952102fe02bc01b86d3035e1d4a01bc68b0d1a05c405a800d02be29dc52085f32a424f2c3d887b30f561a243478aab006e2ad438c881102fe13d43908689049a50ac00a8169148e1e5409b87891a4d06be1038a2082d3000424286890d163a6c6c18da3101a37720afc0b5001a02bc0988b610e32204451a8643144104c636a8a6a801b00340b48130826f000434981c11bf904c605a8171001a4f2c1c2816d0d161a3405780132a424fe40028001026213641c48367090a1ca438c85270fb61a2457386d310ae1e14085847111ba070470141319d4e0704705410b800200e442288cd07aa3b6c75c917a801b05c405a800d273a322421881be801b02d40b8817f09ea02bc009860d0e32464c0988137001a46040aa810a826302d4057871923264604a0486650a82042e0938a5a816b0d9405785cb0e322044010817127ca0e042fe8365038a06bc9bb8101268a024c27a80af0e421ecc32d8db5062a007c0cc80b507220e341f9824d29d902d63908365038a04040d7934526ee05c41c085fd09ea0c54028806f0f0a0c8409893f9021616d43ed87290d121c64347823b16d61b4c8f5873d00ce0e5405a410b838a06bc098810b1c72057c72b410b82c205aa05ac005000200e405a826b10ea396c0858e3c87030d940e281af26ee172c0b884f5015e2a7c45b87431b6e0dae36987ea86cb0ee405785cb004205c405784f50026172c3a187b300d22a7c0ca830886433a9c0de8e4e82e31fb4190817085633a4c74d8df905623aba0b8c7ed02e20d943d58945282d0d963f682cb02e202bc3d58365128a460401043658e324edc5e68385102105c63f681710643041405790d682e31a2c0348171026202cc4b089bb02024ddc1978ab90fd21fb48dd86d306421a243f4868b0fda48942a7828526ee4edc390836506d62072190c0af0e561c6416f93f1084a19c40008a61064229ba1b5c92d1dea0f8ca424365815e19aa0b8cab9015e4604447416f82e205bc74c434191ba3b6a19cc6bf08850cbe3e78eaa86431674a0f41af935a38ec73b81af1c7102be057867905e71c648c991810f561a2434589450fd21fb427b922505af158476240af815e19e4169c6890d161fa43f684f71376158491240af8cfa02bc165c36b096502be33e87ab00d202bc2ff8944815f2904a0b87ec812b00f4067805b015e0254165843712aa183a04ac0cf007a02bc02d809505971ffc436825e812b0b5c04a40b7823a214204ac64d10da277a02dc03d019e016c057877305e602541aa940d177e242204ac05b015e0bcc067803d22f21dcc3ff935f012a03fcaaa825f0e9651cc9d2833505960b0452882d321e6141405b825b0e82426a05bc305256611943a080f7064226ca04ac0af0ffe016c179803d22f21dcc080883d2aaa097c3a6851d012a096c3528020812b033c05787ff0ee6016c41e81012aaa148c93582af052a157c2a780b7007a1d3492a82f304be453c09b8665060a4904265809500de1bfca8442f3819e00f43b9833905af024c3b987ff033a06640df862106b228341c842bb9a3e53741b2425b803e01b409e4095819e00f492a81370cfe0bcc88d8381091a0b7c04a8340836f116c73c81b71d39016e01e805b14a902be01e8a0880b7016c01e8a5f05ad02260ce8d9d2241016e326825b022e0aec12d81170c9a1e1401e80cf156a0b5c40d869f09861d341a6841d0a0207bc29b819d0332119430f808901320ba43db805b00e60dec238832f046222bc7a89059218e19040574537819e00f416b869f04b6045c326881b09861d2c361861f02591406067869f0e961934a6e8cf1027204b430f86c30f6e5134196891f09ea551220ec45f26fa187c0ce42d790264d3212dc03d13bd082668f8a810d962a0a01ec203007905a6034820904b500f601e83b902d1096e3d58945286e) (q (ReplayFast.packedGroup 6 0x15602186c70002121402580d10202000c27a8045000e1ec439587b30f561a2438c85cb251a18540c2817900aa20441c6802106da46040ca9489021a024202ac003009601142e5804302ee001c2e5860b0002121436380d102021c848c085e90cb65454a769572808719d402580450006145427a8043008a0004242804b01a22d848c083b90911010e00380010b964a3430a80b302f21c547298e7506e2010a025c045021601542e58007000204dc0848df90a2e01a40254109808a042c02a85cb026e19d408440b1800e070c0e080b0821301140038001021207d428b81c3016300f47024069839600f474d4055800e1a2434582bb00aa190431c80b100d1042e022810b0b96049c7578715000204dc70785170cea2c3a09bcb61001e46049db8842824f001c001810b0b96011408881af1da20ee432d88428217000c02280070c16499c868865b02dd04260038d1f0d121a2c6ae86cb1abd02ce003920881631a243458b30811b001c01e86d480d3001c59a4055811a18f4025c22d000e2c52001c045000e1a2c3d589450d12000c0e282ba8007000c3d58945008a0ffc757820700a9000e3d58945008a001c00086890d161a3437c80690a2a157c2a786d31bc60cdc26881c5009605c468f94dd1b1e35b40588473096a12ec00186ed1d5502c678887e31ddd01a63d58945008a0ee40e28148808b01a433c800703fa014c027866f00021eac3448301128a01142b080b3026e0bf4058864509261a7c54b40b1803e007400386890ec629a43658a64808b1eac4a2800703fa014c028804f0002121439080b1040a0344033804501e21ef42cb93251109011612b8005000200e478a8e75008a3c4a081c0070d121a2c5298a4f0d962932059c053009e001c0fe87ab128a0c0409b82fd00a21a2c5298a4f011a177499240b18f5625141084069877219e4034408d800e1a243458d4a80d31eac4a2808d0ac201a43298ec480d31eac4a2808d00d250dc05985670aae158400386890d1619b48c09417029901a62ab85610ad201a43d589450c9e3b12034c66d23024d14034408d820602343d589450e521a2438c868d0216195c3298127286e0424058855d16c204c2093c10b0e42207432c86530cae001c34586890df2040c04687ab128a1cac093819d2112183c058800d01e20ffa085c7ab128a07ec0859437016608f4084c7ab128a3b1413094172301040e3d589450e42042432b86530cb220749378127284250dc16b808d0162098408182cb0ac646c2093c7ab128a0b5c04687ab128a001c39486890e321a2c34686f902be157499e810312964fd400681a31b122eb40788d7f0a1a3682081c7ab128a02c4093810282bf1eac4a28ec481631eac4a280070d121a2c37c8b5902be0bf405841098f56251400386890d160424a109437016608f413085570ace19b48c0814d90e6020437f814c84c31eac4a280070d121a2c37c814da7ea053211ec7290d121c64346855d0a9a2d848c0866c829b353c6b48b670c8e369a084c1fb021615a42b0814d15be01a60348108829b07ec08587ab128a001c39087190f2a0b24ab7827f1d8a46040ca9345029908460278053000e07f4180813705fa1a24108820484570c0400381fd00a6013c344868b1326269c4cd899f0d960bf2108c7bd095a2a52102c301000e07f4029804f0d121a2c5398a8f153a0c5c17e41f5800e2d4a0d7c00724ed067e08384f5033d05c61308ec304da3b1a0b4c72b0e320b7c00084850d1209aa0a6c72b0f661c641a0410b800e54ac34586890df22ae400085a1140a05a2078c0070d121a2c6a680f082132ae40d740f1800e1a243458d6281231ecc1c880072b4a359c5658acf159215ec56c4015903e2c0a003c0070cfa00542488006808b165c30c4015802a001c101867b000d00563f4800703021fb2006c1710001001e003836b0029001e00a8007001a06141794015808a001c00687b301220054078838d071605fc3f58001090a034408084f504fe261c04340f1808a00540488001090a034408080070e32003439587ab0fd64fc416f820502fe2b0a00ac091000212140688101000e13d4390872b0d121c6434581850fce00543ca80f107c210945168a25145220ec8fe86c92836273a078c007030a0244000848501a2040402287190e561eac6ea82df1586011400387e71baa1cac38c82df0e421e540488001090a034427a88110b960ce46da87430cb607d40784091808a001c390872b0d121c64408809102121e543f5942b05be0ce427a89a304ce27cc194814c8213024402287191022001c344868b0d1e1f9c18a88570dee210c8c081092a8636dca168a4a821346040bf87b3055503c63448c3d1a42346459c8bd88123011438c8811000e1c8427a80910f2a1fac2e583390ad61d0c32d8ec481230114003800d0f661f9c1c68210808b001c00084850f560114048817f01e2034408386d3059e2b9c56140f1808a0244003817f0e32464c36987530fd651d48c082d281171a2434782d5047901160038339001a1c8438c80450f2a0ac2022c007067200343f38091008a022c158898709a5011604885d7000e05fc3f3871923260ce4345868d00265484000872b0d12215c1b287850dee20ec170804502120e0426c80f1045619d437840f186720d9407880af000e004c27a817f0c1a) (ReplayFast.packedGroup 6 0x1d848fb455f852a0cd4843933d234115763c68a2e8aa7081c3f645478e122b3229dca27129a1fa2178c28f05e114e60c383fa8a6f1fb41ee83df0aa619b2286d197233e1ff40478c5b05e619e42864121a32e19e4920857f0ffa04821d9c2030129023e34f91930e9e1d5404783b30ffa143402a91f10675023e1d988130be6023c01e8d37258e2d921d9c8130982147c8cb919f076617cc0d9803d129d0ece93d850d07664a5a28bcb9f08923292286c57f179103e600980f88a13142457d4005800a054a284c03d102514162f980168a03197400b44b38ffe297c23283db06a6225c95e86f503e6063c1de84b30c1913ce01884a113a513ae0c7866489c31adc2a3894c89bf13ac3a144d986fe05ba269c55516e50b5e34f864f05ae17dc2b083972a4615fc090857f0bee02c48f744c98fae1322268c06d00d607fa265c9ab08ae112465544c98ed209148a043f7828e0fda261c5f7002d0c468f68310823f047c0ad44c18afe0b3a25ac5c1002d12ce0bf885b1d590bc63ea82f0895b1b9452b93a700b10b9e1738414813b497c04e80e485e312ec34287fb0afa13fc391893b11f623fc178870489370a3c3ea82452a9512566088b4b184a20846094491903e33e2084c8050211123658d8dba815b4b9c056444f90b60ef20bcc74d02f10236046844e88fb095c90191a287ef1f341fb447388b2300a22dc0550fd9027604e8170821b04345814455960e10de5808825160507567a381d51e6d10765cf882517410ffe5c78bcb175e15ec5c143f3828e31ea1f0c14718f10c4e19e81fc85fb0c4c17e40f98fda0ddc1574001800203e21eac001086d0ee600092ee825f0004097433180020cc21b4c00106d10afe00082be80b7000402d409580020252175c00105d50ede0008bb2873f00041cf43a780022b021c0c00116390d16000834486e300049b142fb80020bea1b6c00111550dae000915086cb00044f24341800220f219cc00110ed0cde000937a865f0004a6b432980021d6a190c001150902b600080ac862b000429c4311800250fa186c00127f90c160008a2a8603000442c42fd80020c3217cc00111310bce000886c85c30004448413f800204fa03cc00100f10b7e00083048433000410c42d38002367a15ec0010579026e000809a859f000487240f5800203d202ec00100b90b2e00094c08593000443842bb80025552158c0012ac10abe0009458855700048ad42a78002517a13ac00122cd09c600094d884d700044404267800243d2130c0012979097600090f284af0004974425580024582126c001228908f60008310845b000476f422b80021df2114c0010d85085600091f884230004a3f42098002170a103c001074d081600082a683fb00049cd41fb80024aca08fc001023d07e6000935e83eb00049be41f380024d920e2c001055d06be0008a9a834700044ab4119800204620cac0010b99063e000911a82f3000488241778002130a0b8c0010e6505be00087b682db114c63e416192a64b6496b845f06b61de494f896526f205820b4c4bb10810586ad987f082bf0d545f3415380024b32042d48f010905365d28149973e20845d14121800219548f8955f024213cc2ea40078ed212ec2848147048a1e9c003413783ae40b2098c9d71a0d049e00087ff14010446141818f170d0436572878715b900565828015160d042e3a68cc70ba24972084cba52a5a2e82081c353077903c65f68ae9213d03465fb8bff2139021604280f6816700043a6940d09864972058c00102fa48dc3db40afa2b22afa048c33f281a2172046c8170991022e1db94f508d502160ac940702b501a601b8b0680cf33f467d882119ed01560008120809725fc12a40458eb208a2021c2f9042900e628d8782801b00e4a1940078faa4cd2002c58f0d51000e22888f88003000c1018000800719f4000c00700021214344868b0d1e0114001806f00a2014c0fe80051b063abc5418a8d280208e49db8aa30c86267a002c003000e1a243458043000a266c4d386cb133d00160018051000e07f40008485008a003412d80430d161a24104804b01a2019c28a8593009e001402981c303e600f40fc404b80d6014c028801d00021a2c08180bd0c82145c6ff8e0b0d5e267a021c003001a096c2c9804f000a001c0fe805300a200042428e751e260584021851501a2019c25a40438006001c02281fd00d6007400080bd1c1e02c428b898a801b000c0368071008a001c2e5861504560034197867314c1000e000848500960344080800309ea145402280070d161a3402180691d5e1384042817f02222d8430a80870b6a164c02a813116b2153c3568ea708e6125447288ef0982360c139827502d101560018001090a012c27a80d1020202140bf808704ba001c02286150b26010c08880691d5e138428a80390d121a2c346808b011e500424d88eb12561b7402a8b591332153c3568ea71b0617242398677000a05b491a40858002010c0348eaf09c2000c02584f50a2a0114003868b0d1a172c71c86150b3e05740c2817901e23a640028e570a9e09c425a86ad0642054a034c0430002012c28a8003008a001c344868b0d1a473c37c80b3049a09fc057854f251a021435685931d4e1724002816d0969015602280070079010e0258001090a010c02280d100aa2d8433a808d03e9))))) (q (q (q (ReplayFast.packedGroup 6 0xac497d86b10a6e1a0435bcabf08362c0455d8acd15ee2c1c3af8459051220644b988a1056a542a340d38116be502476686b28a6f17a497682b125ca2de429b8b0105c61a0431a854d8a9a219a29bd2ed25ca17a488682b105c619e429b86b5904a2ec2358d1970d6117a622f85e902a51ac6556869f25ca4bb419f92fb0d76543c5af453782c214da2c2c58506c605ba357c5050fd91ab68cb8cca8d531e148cb86590cae130c353c161150e1fb2352ccef232e332c31a8af48d4716b427385b28d272c5c65245d78bde020c2eb468f8c6a327a2d7c155250a16bc2d6468d813e453a269c55b09a515fe332857f23e2081c232468b8f921f446824689858e0712343cba108a2329a340c50d0cd919fe8bb8ac68cef082442846558cf216b231ec3ab10c1018603089c1174918e61ad8153077a083c03745c787ae08cc430406382961ba40a887eb0b8e22dc86283e300c506060c095688c331dcc0bc46158eee0d54401874d02f20cd492a806f02dd181e96e82f326d117f68a7819721d600722f5c507084e15cc2f545f18afe47c4058839c824716441c28966803b007409145c1803a170229bc01d0a6d13ce00e84f2800b007400244d3803a134a085c01d0215067e00e819e82bf00740af45ef803a2cea0c0c01d0301011600e80448bd7007436f45e9803a2ada2f1c01d1561133600e84cc8baf00744684425803a10922b2c01d0ac9108e00e84228427007410945a3803a1a02268c01d0d450a8e00e82a2899f00742f544ab803a20e2240c01d106d11ee00e8834884f007441943ad803a1f921ccc01d0f810dbe00e879284b700743b3424b803a1d12100c01d0e8107fe00e873e827700743864133803a168a089c01d0e0d02d600e86ea810f007436d4077803a1b62038c01d0d9d01be00e848080db0074358406b803a1a9a02dc01d0d49014e00e8686806300740184051803a021a027c1b908f5008e01187730a9e15849698a5f0806097411486650afe0082026ca1120f5008e00e877306aa1d2c3ff802305f20b3c36c858b04d6066a011c3550ffe05bc00e85610db6276200ec01d135d007e0478666803b01ac00e805300e2044c00e8053099d00760998051003a477c30f86510cf2467c029806b004601c44f484ab0ade1d54037401d80a204cc05a84d1130e01b4035801f003a013402783ad0cf24bec972813b21b601da028c13303fe13444c3806d00d6014400f801d00460134027819901ee19e48cf805b0a9a02f49f18201027a04ec48f8469077a0e1452a4201930e007c00e83e504020662099c1ff00a618f203bc8d3026601dc2dc9212816b02d412581ff13b9092e029898714e62a9c327863714f508064c3804d009e040e1f289df080a0a5a05ac0b5232e13444c3806d00d6007c00e80bd07ca04f42868a12816b477c3278a1280df092ca99405b80a601ac03891970add014e03585e300de477c02d80530ac2261c33b864b04b602d2029c9870cee192c324801f003a016c327865100da01ac029802300e2052c2b080bd149e33345218a3f097617fc0e3924f02761e5c254405b80b60e6205ac05b147901be02d8677130e01bc05a864b14b102d602d806f02061584544406f820601bc05a89f10ac201bc05a8677130e192c4f640b58cee201430a8561130e19dc4d782010c96192432786510c2e0eb40298ccd147e12ec05a814b04b7207c52942018ac219dc03789af009a013c07b801d00d602f412d836f103e016c1008a5305ae17f4336436f8cee261c31b89c684b7016c30c846c840319dc02d8987009e02a42f88a1b028e062c79b410380b617bc33b40b594f2299c8a78a4e80df01bc02d86070ced01be037806d003e261c081813b06b6013c026805b0cee26bc46980b513ce04ac53681a306de199c53f85610c66296205ac677100a261c30a85610c96281a037c677100a02d4100868900dd080605a805b0cee2014026804f01ee11ac30c843e816b016c33b80b500de08044ff881f140508064c3804d009e109c5f9406f80b619dc036806b00de01c432a89b8816b040c4c3806d003e04ec12f405b8cee20144c3806d00d6013c33f89af0402016c12d85e90bae040c34689fb087a02d4a59425b930e19fc036806b0402297c3b9801f003a11fc0cc91df081a05e420281a321b6096c4ef45e98cfe26bc346806d00d60804aac868b0bd218e2346c98703de2882345c9af0cfe01b44c3806b040219dc402804f14be01342308619046210fc5f58a208bd317a45144689820610f20ffc6530cb2195caac81fe8cff194c32c86572ab219dc0ff89870c6e26c20ffc06b00da07fc00e801f03360eb45148a130976282a31cc051009a013c31c46778d3e28d2339c77302e1195640f89b48c7b27745164639a0263e7c0ec903a8c330a5419a877723f9185651a88231441133e2678a2c8baf117c2eb45f1900a181c50982d70be22882303ca3d103e28c2081c051009e040a2fec54f140d17c651a85ef904628f22f4c9eb048a273a2ebc35b2039023604687be82070f6c08143ad80a6013402785f080f30eb403c45318fae1ad2091c1230a6206622e6cb2319b912462488cfc8b971b94a2845c3905a31e22e0c74102dd0f2661c8c71079234122dac61115e116863848547160916763b9825c8af71db440c45478e12151c2108ae48ac7) (ReplayFast.packedGroup 6 0x13440984330d1e013409287fb051618d45cc8cff027a28cc68b413da33e3434341804d102610cc08880ad0cf2067409280a90ffa351c8c9871706823d2440b866f0ffa196433e84e707ca1cec17985b91e6d049602691971a8e2f4c31a8bd68193204c21980ad0a92465c8cf867927c6493a026d1930e922c0405691930e921cd4409841b0866465c6a3919f0ffa03245788abb15fa2b94026828b0cb22c1c3af813d15ba0494262413d8d0644e446b88550ca22be2064d1930e9210dc0568813232e2bc45838659009902b68c98749015a2bec0d3881323261d2405682e515f6465c8cf80c903662bc43f6856b070a197c3518abc8193253c056c13d23261d244098433233e02b428480c9024b1ff4234846b06a60f6c44b92bd073e48bc0f9888704a21bf2064d1930e9202b42848717102610cc8cb8d47233e1ff4064808f1a3a005c3f68377070a05bc3518125070d02b6409803d027a464c3a488130866465c6a3919f0ffa02b4234833b06a60f6c95e839f1d5a0c4444f40ad8406464c3a491971a8e204c8cf82790fda0e142b5800f0d46198432f80ad07c909e68c98717027a1d2440991971a8e1ff419083bb04f249ba1ddc203070f0d041f2433b81f20cec41483ba867718ac688413da3261d2438b8d47233e1ff409e84c5103a0cea09ed1930e2e207409e41a790d22c0209ed1930e920b948c987490676204c09e8433034e112c26587ba834f204c0d38d47232e4cbc10183870ffa41141bf805c827b204c21991971a8e04f21c3d1930e920cec4098433232e351c1c3813d95f6080c0d38865265e04f21c3d1930e921c7c38b88130866465c6a38203034e397c8c3831b101e22720d3d1930e2e20748c98749034e464c3a491971a8e461a0d3c33b1a8e467c3fe84c50406464c3a488130866465c0d3838708962274009888909ea0b8c3064387902610cc8cb8387088e149c0d3c865034d111e1c391970a4e464c3ab9197265e0e1c40984330e2e111c48a82030332219456d4447a65e0e1c223869104062f02293c8291611140e3fe87ff1389131695e839f098906be0718775035d13ee02e92c0894f0d441478769048a474489d88c51286076484544a58b1a120a027c66f009d126e3bc89468933114c24d4493965e3452244cb4f13bd0cbe326832e838b04444bc40ff81fe07120d6c10703590e9e4028546873f05fc1cf40f581ea0e9a209c8030b090ede1db8a9886031ebc180439387261bbc3f543d18c061814028413d8066411209cc393027a00acac1813886cb1f8c48c42fd85fa4452134c4190e3e464c209421980261fb20e6c67d07c907161a08219058207120d6c78d057614741b24163804a0c2a09cc3590715009e3a884a52742469428185270a9e040486d84f72a62009c3808605268204e42d940e98c02129a06fc10100a1036633d891080af3fe40de81c920d900ce0d382030066015c7a981bf063e036492e937681b3024c9f9939d10f2493a02bcb9b034e4a5c019811715f6015c0e980d918ea051c68080e92606026430f865b04522f9406f40e981b23c8418f861f03860c547dd40d9822e06fc0cc80991e41015e57d864d1e7a06fc18f813b038640c425e816e8067069c94b8203035a011c01987db0c9a2e6c57d80a528ea070402b906902c60c8483b80e9039a03648d59171028e164c46593f306ce0f420e6c269039a416a074c0e91cbe3e9a052c0a5050e17820d6cafb0382406a0d3c203034e2e6c2448afb035a0bcc33f41ad95f62e6c821848901ee07e40e08f46834f2e6c57d8493040606b494b81a7036a3d4a0e6c26d04c6419424c905e834f07340d38f3c8927080c5cd848903f202ac33f8afa81574a5c05580f68913200c400848880ab01548f8448991c23a22216c42d1a41023e047865d100a1222047cafb1a421974047888e864f487c8fa4323866a1d343bb8a5f237a118c437833309ee48120fbc3231601048e0c38422815f02bc073878500d1039e07380af127a194c30840e7960a02be409804d809a2bcc0738af908361bcc58184fb1262195c8c9919f155a2bdc3ab8afd03ee15f455d86d715fe465422280af0866475c57240af88362b340758737015d039e02686f30a2a1e14329856a809b464c091838702461d3c3ab871f0e3a1c5c3c286b10cf2013427b87e8809b19e433e8afd15ea124c28a94b5001e1e1485195290ade039c07d862d15f2193c57b8af50cde2ab42dd81d110e601340b285db064e166c7f94327957626144c08323064e0c643f9908d122d1ac628a90a30bfe14543518121102619b492788e927c6544c87f41238e9e1d5c38b85150f0a207435886530986204c57c87e90fda18b427b82852146048c57a46b18a2a2b42340c305229d163e2c780308a9b113427f819322221e8c3cc879f0f4a3fda29bc335052a531a273cceb19c2194c67143a98d3e4bec2f485370406139c1d4841d883a2e921d4c53704064bb434f92e5075215345bc44e782a6467c473919709cd153697685e925ca44340f482b10d02340c5808c0d0fa2062c0f186350a9a3392340d2ed0bd24b9488692fb233e1ac435a43a98a6e080c2f4869f25da0ac497d8681075217a497d9197233e1ac435b8635168d1ade5b88cdc87530ea468846b1a32e054c27388e68d034b9435b45378bd21a7c97292ed067e)) (q (ReplayFast.packedGroup 6 0x174c1aa841722420bfc10790d52882185411c40b382660f8c938813506aa0e2c0bb84e302660f8c938813510061e2c05941778102200c271878f0f161bbc11c93a302ee4d5a099c18f116a063c1aa88030aca092c13e807100ee07ec157813302de1624140834d07224b740ca8e5f177a052c86a831908da19843f4851307710d364018204850307fc3f4427d84960d54401828100a2155413e428186aa200c2ad827d8cca067e043816e831f0d5440184f505020e341c88185033e09f4028824b0ab6063c3f3816f2ad2105c30f84ea831f13d41aa8281071a06141c8827d0496200c0c7861286470a8c1de427384ee09cc1c5428186aa200c02e427b850209ea151c3d707b20142106c2a3174603245cc86371559052615189ca8193052419181a3041a204c064840701d50836084820d173e194c4e54323821208340a486530a16528a106c109029216042008b87069a109c52f8b9d088a10cca51914f08f61444287848108ca2dec191820d16d910ce0848a5f0ee62004104843317261d2c0bb44338212553c5d186530c7e2e6a1a6c1090ca6553c1a644018212297c0a4858108020cbc3114401829218841fec0530802068a084c10907d30534151c3fd232e2e4a084c3e90212553c5d18ba510460a2c5cd4149829210cc1518b96886705241fe8b92883b200c3aa88152996100c0b84149a32e05245cd8b970c762e8a1f4c69f174505268cb8ba3172e05241f48ba48293465c2b0814887fb003455643e98ca613921e9c3d30fc61f7c7b443d39ece1f847b74345868a15ca1ddc59b19e10ed60668c0e87630ec40668c13103e30421d8cceb103e33a21cdcd3d0c9633621c3cceb164233a21bfc4931a2d0dd60068cd686e71c5c4ca4343868633921a7d2170c6e2de21a1cce9104233aa09cd0c102710cee3ff8672865f10340d1431d86922b3218bc5cd19b50c560268c328573132c5c0428b85720a2c2ff83970ac215a42b391fb084a1a8c0be82148573548c14542b38b6a2c12145c69f051633ec1458561167a2bd2151cba30c8a2e4a146c7f70fa61f1c866428b8ac21a7c9b742799f8240d2128cf211e7a074c7a9413b827608a211fc3792972097a094caf9047e094457d88010a9e465c094866b0be20ec2128c561047f465c57c812900d1087e0fd837f073904a68a781290e9655b43b9859d093a0a8c1824129843e08fc32e86530cbe04a44de831d2ae104a613c865d23e62d5c5668aad0cbe453c0c3858102524e74a0484b7249e48cc575871b02a6094213cc65d0ca6197c8a7878504f108fe10f8acd0ca6197432f914f030e20048cb85eb0346069c10483470686066404f859d047e09e600b89bd0ae643fa11fcb5715d60a2c1fe85711175087e3298afb229e200410f9197041208fc0f68b6284a32b845928b4116ae490c479814716ba0c5c81c423f8e961dcc011832e843f194c8cb893c83e710fc011844283db20bc58041e9905a2c0a013d253004d069e2fe81a2824b1f8c94440f390462bea070c6c525721b02053c6ad001b4edc28a800f0a2a00340f4881301c2013409280f3034e464c38b8749014e19e45cd8e5f09ea41cc57781f117a24a948a189f8834f204c0708647172d049602681250ffa0a9a092c00d03d2049440980e1009a467c8c98749034e075c0be8b512a464d4457687e11741075e02687fd0429069e28a87fd11120852092c515009a43fc041807b23261d242ba804d27e6464c3a490ff0a2a204c070919f2146194432c914b27c6239c20e40e18a2a003c092800d03d20384079848903ae397c0d440e18252106c00681ed03d607bc28a804d233e069c0f980e123261cd431a81c117ae28646868c3b142a08943e2823f126a24dc47e88a3117a0ae4159821f06e60dd4389828d04da0d3c2458518847f1a7c6888c3b16160fa4689848511cd07ce31a8d0a834f01343fe81a70d3e0a9c44490ff11d1069e026865101c21a7c4748163a14643fa070d40901c10496026843881c34fcc0a08163003706ac00d400d8d3e191c32085150c6a0494054810f001a33c4677804d0c9e003c32890a30286277c1f28bd11cbe4b8c14b8b96801b00342518813009a03ac9978bd1014e19e4284839d01c251a479c40e19736051414b809901c20c52053d19f008f164427785b2801b464c3a48813009a467ca048bcd1e72011c0d390f717a243fc9ce8f4f13423d4c04086fb1eb20e6c3f1823f08e200341e98f55119e029c48d85ed1ead069e409804d01d6464c38e94a307522f34a048f390a1a04f65cc8c73028e33fa092c1250c6a190428a804d027a43fc9ce93f300f6464c3a48bd717b21944427924e827b18d4323864117aa2f5c5ec85810ca9049631a864717aa23a45eb41118cfa033a056caef009b02b402691930e92465c66b86351a2203243238cf6815b465c0268111015a048431a864719dd0486a818cca815b013405688130866465c6a386530c9e04845e98c9b199a33745198b92824301340888d470242191c5ea4121902610cc056804d0c9e044432981210c8e33f2090c75f0c8e327467688f7172d044606487fd232e02b402688130866044416f812118b60dfc26083b50c6a1ada088c125232e204c21980ad009a106c088813d1726326c6678ccd034e337432c84fd199254dc3b084c6834f1d7c3e887a0827b) (q (ReplayFast.packedGroup 6 0x33846898cb50cc24b948ac80170622058419f9565027a4052085c005040608340858cb525ca456419f8c072aca033488a8fa0821714a43159197015d02663ed80d5013103c608590171f46077c8344099929e00143ed8367019d00168cb8099000a19e432b865901e21a7c09840f1809a0014329869f0d4e02b204cc69f008e03540028653009a1aa40564047a32e0dd2002d1970242465c8cf8679008e19e48c9875710261a7c8cb8139009a00148cf81d70cfa0204851817d26a223b42a094090eae185c0bb820d029e49bc04c93b101e221ac22c910c829f083457786170752073c22a863515ad04e68cf9197027219e435181d7028705f48fa4139a32e048609c812115e104e60908af50c5a0012090d197000a185c0068120800b00148cb8af9001a333a002c69f000a082a053c55308d100168cb93b7041e01340b18139029e00140a18651214500160b180a7025601344098439041a001476680c3265e030404b88d300f6193c2dd4005841a0034244847308ae0014635414fa32e060a09cd19f232e058c02693ab029e504c2578139030719440578b008273029c449847503061fb43818138841f465c0268acd001a0c52057c0af15e1058e02686790d3e465c474865102c626f2105cb07001a2e1204cd40917a243fc08b819b0df6026417641399fea04e406a824682e705cc83d859b1fcd01e603c831123b20dc20ffc4d30afd065610681ef1a15063e2488cfa82b3056468b88211a2905666e48b191b8d04d66558821195104c606a8b0081c305640ad8081005a00ac12980e081cf113425d80cd1f7d035609881351062142409880d5031e003432c80e6831f03540988785001a115206ac131009a04c406a919715e1035609880d5232e1ada06ac135026220c428480d5232e54ba06ac131233e04d410681310f0a20c4284818f032a062c27f919718662f4c66984290dae2c2c39b892f126e21ac48e88bd12a6195c9cb80d518e106563299197199d063e9db813082ef33640068b02826b04c4581800d232e3362098c785034a0104098882b026a196467341358f0a01040d28657041a04c43c281a5008207fc098882b1a0a05dc63c81470fb204d43c281a50afa13fc0c78d31232a11142308c0f019a06520c7c4ff0afa1ce43fa84bb079624342df4177826a04c441587850082069432c865708be4b5c1ad8aa519ce3414329919512ca05dc69882410edd04d6098873910561e1402081a5031e254c32c8c0f154a194c09a418f826220ac65387850082069463c818f1a0a2a940d781ff8ca61ae20d7c7d90fea201c09b418f8f0a010432b81a482631e140d281310cae0102098c7850082069432c87851a0e01040d281310ca605dc5528d3d0ff21f2c67484ff031e555ca9b89231242242ca698c1112a603ec63d916d0fba04da0c7c785008206943298177232a117c0c741318f0a01040d28653154a04c469e418f8f0a01040d2818f0cb233a20c7caa5031e304463d84531a0e15f407d80cd09fe0656a36818b1321063e3c29159034905de3c286b91a2905ce2cb859f1fd504e609c90a10b3e400a09cc59b027105b640f8c788273165c800413786a211242be870f2a6e15f4a7041359a26329c2a68ce6826334cc368813082674b8c040896882270d54179838e821727840e98136820b0cfc176834f03ed02f62e2833681670ddc0b7408788b205b203bcb8d019a32b201cc2890991008e9698023007202cc0c78355100601bc8b28087269a15a42b385610cfa0c5c02980bd002a18844ef815500ee174c15189270716216c1df840f03fa522c1dc864b1a7a2f8405483d280ef00e4011806f01664b4c9a6867d06aa45942b08569017a00544ef8155062e155c1068a75021601dc07d881f07c2341207dc3f31a0d01de02981870c962f846748d0718f602a43b58a490be901c6401920301f609d40d7406f8cce155c336402386aa008c0c7880302de021c03880b50226160c099833b065a01bc08286a10b6501be01c880306aa05bc03885830166008c04380b5022642243b9806f0aee01da099c5350a2501dea66932f22f2210c2ab851306760ee43a38487056600ec10585e7148e1f7c6668cd307d63352038c80306aa05bc043802322f23b1201cc35500720b3c2c584c100ee1dcc17c80b300e2422403794e906aa200c0cd892505c21794135406f86aa05e4037822f2056086a01cc135007204cc2e38271049606542ad8668826700e41aa8177082e448430a846c807300e42b48172807304d40598355032a04cc01c838b262a4e1414292e080730654099871d06aa05dc20b81351cbe448423685d1100600e49c990d5063214d41d6827b049619a201cd12108da17441aa80b30072220c18c81ff04f64e1409c419586aa04d440182df04e20b8412580510aaa19a2099c80302ee07f41aa8417224202cc2e8846d02e2397c1b9827302664c520bbc3550e4e1c7c09a8173049609ec9ef835504f61c9c38f838b04fe1e520b9c0b325a64d3209ac13506aa01c209ac07b01060d544019121082e04d40b9817708da0a8c138863d24e218e442d831f03fa522ca20908c82ef0d54041807b02e60c8c09a846d224105ce1aa8417224242640b99270826b0d5420b80810166200c2e9931502661ddc72f83190f2207f413585350c4219a48a5896a8267) (ReplayFast.packedGroup 6 0xdd600285a0801300140044373800a27421b5c00509290da600283fe80cf00140334015800a0052034c00500d100de002803684470014111421d800a08721b1c0050e110d3e0028bdc80830014020434d800a2d0a196c00507d90ca600284be837300140dc4327800a222a118c00504610c8e0028328861300141844315800a26fa17fc005162d0be6002893c85ef001456242ed800a210a172c00514f90b860028aae825b001409642df800a278a167c00513910b0e0028ef48077001401d400b800a002a0d2c00503490636002818c8573001460b42a7800a485a151c0051d890a0600291dc84ff001421f427d800a2f8213dc00519b509de0028c7a84eb00146344273800a3042138c0051ad109660028d7684a70014690424b800a2c12123c0051b5d09160028c5e848700146994239800a325a119c005195108be0028ce8843700145e34217800a341a107c0051b71082e0028d7483ff001461141dd800a35020ebc0051a7106f60028cbe836b00146e341b1800a34520c7c0051bc9060e002844282ef00142204159800a310a0a8c0051905053e0028cfa829b01f49d4856c80d701acaa085e30832143c288803186c600c209ac25f0cee277a05fc80106d6095c05f40cb800a04d4652405b87b6053c0a692c108620b0c065815112a6016a0a8c74d0661032e06583db23e9032e95e80cb029e0f6c0a692c1086208cc1a981a307a2156c03c8662829b053495e414fa57a0f6c1a9838f029b0e5c1cf414b800a34f2086c6490219046608c8e79036a37ea08cc1ab023104c680281b51e7104660e08df682173e440da8f1a815b02b40de81b081af00141d883b4818b001432b80d705ae193c1bf8635018903e62588bb881af001432b864f034a05642fb80f91006035a07cc005029a05640c581a5033a03e495e843d0e123a1406b40f9800a05340c581a508d2031c74480d78be218c403340c58ac20c5a061c00506fd02b67ba81ab1ee501365c481bd03823cca01fc00529fd00be002818e803f00144e2400d8be60b22002c04d000a054406780f9018600140a88203276e031400f80d308724564006401f8ffa0a9c08c802e801b007c07c80c3000a0544101869f276e003406b402f8ffa053a00fc0f9018600140a882030d3e4edc01f87fd0df600bc0859223015a199c00f8b910432034a056d3b70d3e0cfc8ac80ac82174edc002869f0df60cfc07c80c302a2080c3fe92ed042a2f8a07cc0c5007e067440984050a3d00360068bee8187001410180f9276e00fc061897b087206740e29040818700fc002810b0cce19943bf94cb02964edc22f807d0186077420e410b805e4edc5e688130262004c0bb9192818b1a7c00680c5187e20a40854177807e0014352820301f21d3c3aa90b902e5052e0178005179e00bc002869f007e199c0a587ec80f3254c03c416380264af20abc79d22a90546006804d1599053e19382148297005c0068c3e821700140068c3c807f465c01f810a814b029426c9044827b107c57d41398a2e31da07cc005001a25da063c4cb042e0ae2062c00d1889012e2a080f6805f0034002802e80874ce4097403f8cbe00340268005187a311434f8940805f033c5664021805e048401082e907e200fa017c3f11046008407c88c7024220bc337880514ea08349a486291a2e00bc02191c50dd21fac13b91ea80870a3c1068c7d2312235c45388c707e20ba42378d350ed209143eb908305ee0e9412c80c5028a4a04993402f851e0fc49a48c7d2312235c49f88a7188a28ec51b8a7505d210ec154874d027200bc69a8769048a0e8425382430a620bdc1e383c509ba031c8bd402f872e47140a586e90086012c35e87f10a6600bc0099494827329d41cb8c7d05d20f0c1d08d35238a052c3b88043293e1af4299825d0dc503e60108121104619bc09c83c3027a106c1bb8c7d14ea0e843148d351a2e052c0a880f90346137a09ec021118e0fc4174846f1046201409e41398042231c1f882e908de04844118805027204f6106866f13ee080cad4906c827329d420d88c7051e086463e820d1a1212640a387d91a6a055c1d24121905e208c04c8d3a817723640a3818903de4dd204cc82f173e20bc1f8802105d227546728c77127207b2010c021008f190c0f64021905a011c01086291a2500860908a5f0ffe011c33782e907e220140ff802080f3297c3ff81f506a60f6c95e805b017601e42d280988243011c41186291a2d0266227838e80b702ec2594047905a208c33788050c7e190c31d880d02421d3458387730cba026402d81dd0a22143c0238cca8133208c321880d160e083432f86750131048633a866f02422da432f820d19f2127c6738539229d0486583880105d20fc432f865d041a04846658ced19be1d2c1b480cd270e12cc26a8cf5087622ca090c20d0cbe160423d8099830e0fec57940478732068a006c69f0242011c00281210132465c09c800d19a104e68cb800d10523372098c7fd0be1048634f800505ca026605680990cbe465c085c0050869026634f94f9000a083404c87fd0216347c57d808f1a02342c97291590316005c18894cb02c22f6447a833f18ea10a40a3902524de401a085c0d50132042c0908367026219843158af28263001400b866502c21fb43bf807d275214d420e857482430014101820d0ffa)))) (q (q (ReplayFast.packedGroup 6 0x4ee010881d0efe08bc10b919514be090c25d806524fa09cc14783f1103a1d743ff820d089a001c06682770a5e02f448088ff120e0dd489f90ad107e258c34c82f50f120912032c13b041a008440e877f24fa465403283950572085a032c0050276094c0af813b004220743bf8a5f000a0ddc13b835b0346080c0a58065113904ee09d8a5f008d04ee52f800502be04ec17f8cba827704ec0028b9b004220743bf927d14be465461e8ce31812346c68080cd000e0adc1ad92d703464fcc0868afb19e2052c507415f80420014a65402182be008452f800506ed00860c6927d14be00146068d1d0042075a0c6c2b50cba20743bf927d000a06340a442f1905e09ca15ac005011d06364178273045e45240d8415f82be173c0a9815f0b92207439383290fd9057e32e818d056a001452f818d0026207439392d702be10643da87ed0baa01f603e90ee856b00143ff840703f654020c6c65d103a1dfc3939195000a4bd4208914b0f6a06342f99500831b1fa4a9a85d48297052c106818d04a6077452f81d7103a49f43bf8273045e114c22680cd04ee08cc1ad9307021a06cc10182810ce23eb20c6c18d056a083400f82e508a6113415b8047194234741ad82f9011e532c0d1864919e10b96606882f18110ade4318c76856b063493e801e831b052c52f8e488297205c106845108b2115c0a582b719420d3c0c68c7510060ad215bc817079d052e41188270296083422889971046115c22c881704660d3c0c68277056b1ddc23e85d3056a060a05ed369257a02f418842b5a4ba200c26884c48237046c0a0429d81a604ba09fc13f0fd90a3640f955084371a0c15a88a30f51086600b82ce841f175c3f584f50849082e595823280e7397c03942018c6a0c5a0ffc47d034907ce37285cb216201620f6c063096507a614e82a1073106f622f8004836b14d431084790a25064e4be8a8b17e1063e13f8229030501e64aa807882f70ecc0b4c28d15f504be0978af682cf0d4c0ba92c102ea0c2209bc32719e204dc324832704a504de09b824b15f650340f68af5160e07cc9e14145a57a18241c04037960e00540738036826f03cc125412f825e01a40738015025f04bc09b865315f504be57c812f15f604de12581671602039c0f4412f825e059c580824b155a2b943fd800508c6039c56e8b030fb204da097c24b155a2b9455f828f089a051457c812f15f61964579854d10160cb2097c12f15c9051655f824b15ca194c0a2416784962ab4572873902ce2bec0b48abf0cb22bcc2a6865315f105a60b38afb000a092c5568ae508c62b7432981af15f1059e3c281ed049505160108afa826f1ee409b4133a5ba0f6c396817b10be16a4165950081cf2b940738abf05162bec097c021049504a61cb805b257a0d4c1ed821909f5039e14583970eee039c3a6833504ae0a5412791bd025e421c07583830432016c18783330a8a53d2073c24b05162bec55d86290c7e0c9c0948af0815f1184002407786b20d5c10084770b45001693e91950cae196400282b714be194c03b821b0416083c0ff818f036a13fc06687d509761dbc0b483af048223fc0a283c122a60d6ca9b81bc80ef01dc05782b70ca64654922835b0266059a057d21900ef0b9415b8a5f0ca620743ae8005232a195c32c87ff25ae19f4403880d1012258407380af17f2328c5c68077195a32c407b84bb0faa05141d740af8fea064c5bb8bc5174e2ed4147868509fe02bc4258b7d16220cda0c9c0f7032605141788c21182a306425d84ff0faa15f42d3905307ea1c42178c54d19c9039e65c8dad1776306c6b880e71b890b9632c919c856f196432b9195000a297c172820c82c318dc63f40af88421f0c1a582f0808b041c4f740058cae005c06a86530f0a02bc0b0881d0e4e19648ce867d056e0ca4022800504190116057925d0cae005c06a865302c2465415b865900fa4ea402292b1007d01163c2856f01aa4894022803e856f194ca91803e815f035432b80170fda035432b80170cfa194c0ce8659233a1ffc15b92bd07be0f74075821506de097c05742b7a71a03dc10641338cae554c8ca8133056d0cb62be90de865348a4a88922685cb0b9468143198afa13fca6a861a8573090c13b82b9045d0b9663b8c0d1a5e001c67242b9800e09ca146c1e9049504360869201083109d62178d1e849f1ddc3a68295025e14da10ec8010eee095c14a833508fa143c2889203063211a4127839882f71bbc3f740d982aa0f9203fc21d00fe05ec06c867b0c25036606c85ff0405036610e807f01b1087633d8c5c830b334413d882319b9037e47882dd22d653b427b80de821b0a7c92f408d8ca215148f294a28013194c2c980090b26043419640098ca611bc328864f0012061408683688013193c3298651103e2cdc0468329043a0d3415c93010af217744b78849215a09d494c8008830b2cdc1b3808d030a043410e86ab16260b920c2cb370fee2fe46338cb317f64c041a481470af225c4424828d1cd64a5c1c8405189f20614028439b8bde442c3f642d388d20b4c23643999002163c2e043918b3616642ca8e4712b50e363b487d72645041630e8480800b00140824387800a0e1a0f9c00503e50d0e0028342862f001418b42b3800a0aca07dc00501f50e2e002839a86ff00142164377800a1a4a027c005009d) (q (ReplayFast.packedGroup 6 0x1e141a2424d86da007a122c4cd003d090e8d0801e84830ce400f422f8f0a54a2115c30f003d086e970801e83fb174400f41f7a26e007a0f3c2bb003d0796255801e83af21bc00f41b9a10e007a0dad509003d06c6213801e834f097400f41a584b6007a0c8c257003d063612a801e831708ac00f417b92aa007a0b6c1fd003d05ae3c289f482bf297c00f415b872e007a0acd1a3003d053e372801e82931e4400f41398f16007a092c777003d048e3ba801e82431dcc00f41138e9a007a07dc74b003d03e63a3801e81cb1e1437d40e1866a007a065c561003d02d62a7801e8123155c00f40878ad2007a035c567003d0026328807515262674329846d010e01ac004809101ca4804426409186ea03340758fba80132dbc0048ab280d7193c1e4899d1526194c53a80cb12ea21f403a846d010e03341b9806b030e079c0a3816c80ab1ee402a407d80820f244ce8091001601f453a890d22b219644818a930a5a01d2048c0d5003e0dcc319856112bd01f66208125185501563e18c40808f18cc1b9403f9a0a29d440f821680632c7c139402b86c200c2003c02b008e194c0038461007e2afa023c02b08c2001c1728272807f301c31b82728073223446f402b800a001c00f881d0f0200aa016c1df203100ae1788c088033117c008c35b04d1001e00880070ca619641178af30c6e3382003c12100420834008865905d2007c261919d0cae117c06686531036001c070802b0032051c01f87ed25620a140168af9036220347c38405135217e2016c121003e004426186530042117c32c82e9233a0834066881b0cae001c0708445005600640a3803f0fda0f0c7098e170fb20c642be83af030e062c25880910496126c9558f83100e02d412081f7210210c418e40078cae001c015c21715ee18dc67f40078032001c57f81131a1d006656e811318e5004600881210042117c1748803003e00ac00c802d002e20bc19f820d01f60a9c1888671205100b61068021088a007c3308047045e09f403e88a90a0a015407c4019805604840088019003e50340168039105e01f60d88625029d00e6010845f1006007c28291f100aa01f45dc402d80560484010801110361994155802d0362189c13d402d803e20bc008402b8242008400880191036117c222801f0cba197c2808027005a00ac10682e9003e0cfc4178277024608bc0ac8217057209f496f88a906921f6407088a5107e398473290290b7a16dc3d4402d85d2007c01583148023006409080211036117c22282e9003e2e6c008832511ea094c50f8c75281a1ce461e87c3069204e432e865f049a34046718cd1028e033400385631a361e244808907249224a4460887f1a321a5434b92db0c9607942478982802304840108b9b0032117c22282e9003e094c63a8739002230f4114940d131212d43f4833f17b21b1c14480391a361b9c68c8683004e342c26b8ce30cc2048c0a49006804f08a40298581026d004600881210042117c1298b9b05d20d9c016833f17b210ac013865d02b6048c0c19024804f094c5ec842b0512008422f8c7506921f0c3fa88031a16054c68086650fb215f4319862f0436334467880271a31054e2f89500805b0484010881b005a094a008c12104a6008440d8011005b2bec31b8d0b0cbe00ae126856a80230094015802d0242008440d845f05d2007c19f8bd9002230f41cc84132a010046144802b18ea094c010844505d20d2421580110366054c68d815f0d8e1b9c39b8d1882bf1fc49dc86c082a71324423838c8293062c57d4019803208a430f804f809e04e60dc8afa80330484010840d030e200c00f8149027219840fd865d0032023a09cc01f0042117c20282f904060524206840f002e183c091813903de026209cc25306fe406431b8d0b03464c440b54019803e20bc11781b10032053a091c01f01f60adc41781471a0103d607a87ec8243035400fc01f03ae18dc580411383160c62020c17b008104264018112820f146c0da40cb88b215ea028c28500a102ee28784a48117022c2344049820e0c4a00fc049003e0102024c04903ae007c35c4049803e194c0d2401f831a3444024801f07fa01aa00fcd11003e19442ff89bd017643fc8518d11034e012200fcd110092007c20981a30196103401040cb86c2108a05dcd110b0208a4024cca50242340c5cf81d70092344408483950242194c09c80bb1a39012600f8109072a112c68888010242057c0eb846900ce0fa406586510bfe493c08f83430e3612341a881d70fea1f640a39035206639ac25c85b709762034403895b0e4623544b888bf23124a1c499852b251e0e8c148829303222aa402440bb825e02ec1e6410982120486688865d03ae34ec411864f1a3904266888d03031a31dc09081091a76007c3288ce502460d6c0d141238b0220040eb8ca525a2068c19b834706be0d741d38123168904862c086531a3a254c60681d70242054c652418d82be33da024c2630091057e0af8b00827f4f6c09f415f8c92075a09dc67b12d9032699e8192813319c48104065a0b23ebc0e99022804349f452f806502760084417809918190086010800502be0324680415f903a1dfc0028ce2819304ec52f80050fb6465493e802100ca34743fd80170e720b9468d828f0976252427f8d0b0192113400382b704ea4b0c46b890304c9) (ReplayFast.packedGroup 6 0x1284241865d12c1039601480f90b021ffc09081b101a2005c24082ab03ea0a92068c58102de03e4114801908260d8420582750a2205c204cc67101323eb40ec904880a7088c0c940298052005c068858102be0c8c02940d18052005c197815e80ff02540b440298b021204a5180290b0203442d885810cba01fc2d540d18b0208a4072848101a2194c3ff865d025e0afc04a825d0fd50396014811481a300a43ff858102de0dec2d840298b02120401494a280ef1fb416940298b021ffc0b780770452226c3ff858102de01dc11486530cba034401484a9025e458c8ed809481a316043ff816f06b208a40cc407780ee1a3415a40a38b0204843ff828901f2053c0f9825504c605bc25080d125260c042e0848103d209ac11e80a281a3053c0eb82e4813714f4274809a80d3001c03440cfa57a005a05fc9a504f1023607781da80ab03dc14b94750fd900be25e864d02dd0066017801901a2044200cc0d100320f9c001802f041a0a6440180cf018a015407580e5011a03c42028bf5039607247a789cd01260c7c87f86530c4201ec23680d5017d02360fc8b5521fe4fcc08b807b011903ae10681cf03f22d42072c0e5041a43fc9f9811700f603ac046c08d260503ae078840503863ed2072c20d10062d545ad81f901e2273420281bb1f690156a04860f16b500be0b4801501a200641f38003159a200c0038121015e196432b80050ca6044c04e820d157e111456e824b15e62c0c57c8af706921f343fa8055019a15f41fb8e252545006600c8015005e04f400c807481af02dc1c3402f803200bc00a4031a946046c311402f805e19f4072402f8062117409e820d00320e1c06b80e501aa03448ce808701960c5c07580ad0c8e502401794a315a6006c08540eb82260a64202800113760a3a072c019079d00c601882e901ca0a641ad84190032083406a83cf027a0e1c08680d701d6077406a83cf0c96032c18b40eb830e1164062868b03c6070479080cb137500c600c880301d607fc018413d8032041e1e780d5012103ae00c8c130032200c0ff40e5802a00660688299000e048415c801908be06f4089800108fe045c08e82352a02041c2d940d18862035401140b78a52035a038c11300e102c624b81c303923f7a050c09305320b140df8017289a084a041c92d0586499408b8207167d0196106933d037e03da02cd2bd01a900de993802d86fa04f200bc10f016200dc075806506c600b400b80b7037e03445178058802f00dc05880eb00ca0d8c1068005002e02dc8369409022e40648c79390805b00dc05880eb00ca0d8c0ce820d0106001432f8017230602dc8368fa5281200b2041c16b0162067401b80eb00ca0d8c310861f01425134326820d032a460c05b940921ee43fc9ce82bf27e64c9c04180e5018e0efc18185ab1186099c25441958ca20b3a0b5c0b1006e03ac0328363014205ac87f80b68247070c0e481da814302c40ca8123024a4804050806501d600dc106836300c202dca049326832b02c40ce862101420194075864d006e0d8c05b82bf02da034205bc64d041a277c02b80b703f21dec09ed3912031034601b836300ca03ac058820d2812045c15f918f0636018499340a182be019605880650c9a19da032c03701d6277c07580b10492067432690ff022e0afc04180810332028402c819502da06bc129939f0ca208ba02cc0b1022e0664050803706c603aca04820d231e43fc04082bf273a43dc124864d046e019409e825d00b203442718c411a5208945ef413d81624fcc09e90fe835f0b3415e881b05f50656517819505b9069e0e08f3b03a63c7a0cac8c3047504f60a180d4816303ac05840e7838206ac0ea40b1821e0dd401b820d14aa097c0db940903f2064a03ec0d5019501d633480c50cd9005e01b820d03de0a04650807d002e048403a80370c96334407d86490d0233c200bc075006e01f404787ff002e03543248cf10b021fb405889bc80eb083401b8189027a01d40ce803701d6080c0ca904080fb01d468580371a46192c14688211002192467885f1030a02d433540758c6e00de01b807501ce04bc32b816880eb04bc023c2f90cae01a2021c25f07ca1a2416d80428017095c33440098cae000c1e18009002e1fb2004c28b0007083403e8a75008e2d241e7865100ea1dac1b980d50012049432783c900160054001864b164e0c5c14f81a680fb010402386531691011e02383730c6e0052023c0470cae0102023c07d07920dcc0238b8b105a170c65381af0419011e06a804701962b5a00fd4fb003d001e3c28006808b1e1402241f383e6007a0f6c1ed003d083e107801e80f301e400f42e5895a007a094c129003d037e06f801e80b3016400f42d78abe007a127c24f003d0b4e1d9801e85770b4c00f41338266007a15cc619003d087610e801e81cf039c00f405b80b6007a05fc0bf003d06060c0801e856f1e141a142b58b3a007a155c33b003d008e011801e85170a2c00f406f80de007a038c071003d0a9e3c28502835b06b400f42938726007a148d4c7003d018e031801e82f305e400f428f8aba007a144c5cb003d09ee16b801e84eb13cc00f42738f0a0daa132c47d003d0126024801e84c7430400f40678f0a019a034c78500d109761dc801e84b70cc400f4095812a007a12bc2eb003d0956a83801e84a7))) (q (ReplayFast.packedGroup 6 0xf4092800103720384976801706a60d9c14a82e9055208341ca8241000a090ca7a83ab2582059c0e786b304da0a0c19588b1119243f414d81eb1cf2017201ec00103724bb401e8005267900f607083ef00fd001606d830a80030004023801d000200f433e80048107035c9858f98800b0014000803d00b7016c032c20d003200241058189002e020c328821d08d6018433f904305e60194073408380ea020606180b50401016e00488010115001606a8001800200140408017257a086402d4081800a0004036807d0cd60b3c0c6407d800e05ea036d4a108be199a002c13b00da0d6c218807d000a09a203ec06d037a10c4401840508ba01f414583e503f202b41068273019a010c29f82b680fb0854190817d0fd901b600b86792579017e326819d0023187c19b4001818a058c00b807302c6005c14c82b104f65404089858700be004c03e801127e600040cb8081137602e409c81f700da1fc2040c2030296122203ec587002e101485e803880e7001c167406986424af202ad2bd054e0e7a026c2cb0bbd012640082ec808f03541694011866e004400b4045846200ee0c88466805b048c01640378c1e4be201ac24b006e03cc01d8035051500ee581881f006f00d458380030012013a01ac04700d204ba00ac01d006a0054034828a802b007406a8009002900d601d819c803b397c33c867d018a1934002801d24de1014329861f0c425134a668037008a015401a804901260132024c1f101aa052417d4035880a005c2d6926f0ca21934024804d013e00d202ac3710c1d01362028249289a005c1cc926e80930d9c3378383009201340e38b5509b6035413687e301960d946a7864704e1012616a9376806b020c15681650cde01340e380ed006a136c06a80cb04ba2cf40d087df04de2eac37084bb04b1011601b8005003a101400b8045037e0e2493786210c9a03540b680a2806f0014053801d8cf200dc3f48679006e0a2c27b8049000e007402a80750ab217ba02ac61f0451007633e8005006e027400e4049800a00dc326867901420672022c40f057d00de33e803713be01f44dd403781aa1934179820d1cbe19f40048087019602440578317070e192c01b81a71ea23e9405480b7037209f201bc1cb03863c6c05b81b90446008c11840058c9a083472f86790cfa012400282f300aa00dc06a81cb0386021c05782871e72077c78d4005800a277c4dd80930442148c02280ca80ab19e43f6864d022e012487b837b0112187c0b740498c9a083472f86790cfa0124179947501e202fc3f1807300aa0354065838a80ab015410640738c9a4ddc0df831f012621e400c925d249e04fa024c64d018a19e40248093044212f4168816e80930014326820d018a397c33c867d009a0a5c0d49045023a4b8caa9860f08fe02040ae8b55072a1f8c05d8073016201243438d3e80e701cc0f882ef10f502ee0628e5f041a19f414b95530cf21fb406a40b1803a193410680c51cbe19e40589515052e554c3f640b1800a277c0d6809310f20884022c06702e6070c50e401d8c9a19e400e80a713be03fc0d683070089029e3268679014d00763268679003a029e93784050143194c30f80a6803b277c4dd80cb003a28e43c480b0803b277c9bb80a113761474326852502e2031433c809304420b4443c84e1090600740b740af837e00642a1409d802e103c2029311028643fa045c09100e901fe09280e10116056203bc18313bd00ee327812e803f044c14a824f01c2099417e801f08d208ac00c402794ea31e440f82768013195c00181210ffe00240de867d004d00a61188378804f005c097819d0cf24af404380cb0052079c06c40098cae000c06580090b5e0a8a004c1210196002433e803b0516009c10680030ffe034433c80290565002633e828b0076009c00c820d0cae0014001926f0c1e008c111800880a303f40b0815080770a2c32b800302421ffc33e8017023e067409786790053021c06581e700760f9452a84f10fc60e1407540278cb202bc04380e2801300241f38bf48007194c10180270006187c32e805100521ffc00b812f012a1fb405994170269009e00186210c3e00a4090822902f24fcc1018183004e277c0af8063834a4cba013c0510006187c1148203024218840bc8223030617ec57d4003841a01dc01380630cba0144014817b22b202748d48003222a01fc98685d90191027603180510fd901de031805100ee1974097406380c605ec02880cf1e0201fa031c0630a0e0ad407d865f02421ffc05d80e5048a027205dd3310301018e32f8063004e0532031c0631bd2435c03f406380a2197432f815f08ca05343f481050ffe00a40d890b900c614ec05d81e904b9039601491a9041a014404c807f0ffe014422d40998cea0262068c3e70006073a064d02f1f72076482640518052048432e860b116e431407282b500a206d419e820f002d014607282b502be1ffc02884030816067a028c0290cba182c45b90c50eca03943ff821100a207940bf80d10cbe06c40af865d0ffe1184130824d2a8603bc0b7838f0c3e0322077c15f04c2118432f80fb0cba1ed407780c9031e0a4a077c12106090396014865d0cbe431486840c9841a0dd40bb80c9053903460f6801681470a44170402982be1ffc2c08029036204840688017090207d405180e50b82) (q (ReplayFast.packedGroup 6 0x400780150026517491487ec8027006c10680050032060c0098071017e023433883ba8033001c326820d13be015c0fc802c802b003c0058007001200143358667016a065c0c680c100ed003e004800b079e001c00293f321ee47c433586670bbe06340c1400b800e0014011840924ba0d540048001012a003c157825b01f64cbc00a800b029606143208032802b397c003400f80120014003864d0cd2062c096400d803e11b2005c20d0002040c1ea803680130074003c007001e0014005800900b5002e002828b000d002633e80078406001404a801902b6003c0038001002a0024a06880f08ce19fa004c005012a056c00a8019001e044c0048001002e0b9c12d800b08da004c2c3845b00190066002815b001e001c0928042802b003c00380050242010a007c00f000e148400780070399003e0028001001e002417b81fd04fe200c1a0400f8012003c94a8007005200240028019261e03eca5c809705560004012926d1d9a0834007929504620aec06383f8801f005c0048415002a003a00cc00704bd00564018005000207f41a0400f800e088c1bc400980121c9c3978341021e003a004c10f000e002416383e480130014398872702f2005c08780090e5e001c06982c1058a0edc1f180de8013011c33e80090e4e1cbc1a0800f800e0f92004c015001e1cc43978005000200640c8880f0012025200ac047000a0004004802124c2001400480150e621cbc003800108ce0114150823e80431cc439780050002006401d40158002100c233829504fd003e007800502be0f3a007c0070cfa19fa006c20d01ee012c335809b0ba9001e0068175000d00360038005001a0a2c062820d000a002400080cb010e01bc007808515a60064089824508dd00360108007001a000400a8005041a515c17180ab0cce187415d803880430054003895903f100560028095002a006e002815b0be10056a80855100710036003800500021ffc00a808f041a4a5c0fc8095001a026200ac0050006199405a82ec800f001400380b50036089c27687ff0029006e00280ca802b001427680950006054c3324007800a001c024812d0072000ca5182e30a22143c00a8a55012a087c0fd802b002d00561138007800a0a2c003867d0231001e33e801b018a000494b820d000a295400a80070cf213c40358087004203ac1c284cf043600c2010c0010042051c3f18c810c9608e2010c0c51a0a1f8c33c84f080370314002800900024a5c10686cd002a009c0a3803e802b04c40d581c11e6d001e0008051028e333431a864b048d0016002867d041a00140008015003a035400d80171006001c01083e503f200f407480410e4a14fc03a86231312234c0e8859f00cd01061f28043068100f608089bd0b5a16cc03a85830fd2148c29f869b0619008600a801b01aa1fb40009239050a1fa200dc0050002005400e80d50fda0e6c0808a55070a0f9200ac679000b03541678015000a1ffc00381b30042005c101881b0fda09fc1c28042802b0b3c00380150cba067200ac2cf002a0a041068007030e001420d8001046609dc10b844903c2241200ac82f059e193400280070366067400b864919e2160405982de800b01cc0028015002e0dec0278801034608b200ac2cf000a1ffc3f686af05910046333839d2a01001616780070ffe080c09a40018022005400d8005040600042a5401b802a00440028c0a802b0014000827f008209fc4018183002a200c00d8137034607ec2f4866680230004008818304fe200c03480010022060c1c2827f0712042416c804c8023004401e404d800a0f3a020c07d079d00f60028046802300141018011073e19340db40118036001400882f30ffe20041768075059e02d200dc35b06a6005a008c005002200f402080cf25e6006a020c0052a0100f600282030002083440081a3040a01ec01e92f325da459402680dd00a500f60028001002e243c02e813280230014000864d022e00f40d18011028100f608b864d033a4a7c6ce90890ba6006c0a0822d26524dcca3d83bd0d3a055a00dc2b10bbd005617080bc800b00540028001041a031433e8679007a4af497681830446445400d825e807b0004106827f0462295412f8ecd003705540c940058cfa0074000820d000a0f9412f8ecd04fe02b40de92ed020e035a002c01d018a00041068155000a09fc1188a551d9a064a002c01d25da445400281bd003a000406a807f136e032c4294005803a4bb40de820d018a055400d810b01aa035c32880808003000400e8004800300f400b835b00020ac40d1806c800300f4000832706fd0006193803d002e0a640009311040630f4678812b1fc61924140403d800a1934000803d00320154094403d807a0014000804d033900f60028001295e017c00b4005800201049798017000a0164030803d00110186020800125e6005c0028059008e015403c4041800a0004020829905cd010600b8001000a01642358607041a01040c4820a808300040028089002e0164235860700c2083406a80410ca2020c0324089802e0164235860700ff01d406a80910081016640187ff1002018423581c51d11001600092ed002e001403f82a7036e19ec02c407f80024bb400b800500bb035402ad2dd028a015201ec14501a9001697680170002001416b846300ea04144008190800b) (ReplayFast.packedGroup 3 0xd4002810f001a0004001800b000e4fcc004880302be111424480930412066a005c00b0012043c0068001000a200c003815f088a049c1048a630912487c07a400d821e00040048007000a008c202815e80130024003800500060672004c00904060002005c009008d0006000800b08d2002c003800d022e463c0df8001252e067400b864d041a187c06380a504a100360058007033a000430f800d018e015c0179044801b0004234800b800e193400280010016003400483cf000a001c00584050046003c87b80f4801f0014005800103fa001c2228009000a004403184888017002400583cf000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36837 : (runProg 6 (evenMask 217) (s36837,get4 s36837 0) p36837).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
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
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5968 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6035 := (m.poolC false [6, 10] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6057 := (m.poolC false [6, 27] [48] 0 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6187 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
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
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  intro h32 h46 h64 h78 h79 h96 h104 h110 h111 h122 h123
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u40 := (R u104 Z2030 104)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s36837 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u121 (R u117 Z3148 117) 121),Z7150,(R u1 Z5 1)⟩,⟨(R (R Z806 u78 78) u79 79),Z4416,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1474,Z5234,Z1474,Z1474⟩,⟨Z2281,Z5982,Z2281,Z2281⟩⟩,⟨⟨(R u68 Z171 68),Z3469,Z7568,(R u68 Z171 68)⟩,⟨(R u68 Z1013 68),Z4652,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u65 Z1703 65),Z5451,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2507,Z6250,Z2507,Z2507⟩⟩,⟨⟨(R u104 (R u68 Z373 68) 104),Z3683,(R u104 (R u68 Z373 68) 104),(R u104 (R u68 Z373 68) 104)⟩,⟨Z1161,(R (R (R Z4834 u32 32) u78 78) u96 96),Z1161,Z1161⟩,⟨(R u53 Z1888 53),(R (R Z5618 u32 32) u96 96),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2717,Z6564,Z2717,Z2717⟩⟩,⟨⟨(R u68 Z589 68),(R (R (R Z3997 u32 32) u78 78) u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1322,(R (R (R Z4953 u32 32) u79 79) u96 96),Z1322,Z1322⟩,⟨(R u121 Z2115 121),Z5759,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u117 Z2847 117),Z6902,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u64 Z3266 64),Z7197,(R u65 Z26 65)⟩,⟨Z871,(R (R Z4444 u32 32) u96 96),Z871,Z871⟩,⟨Z1507,Z5303,Z1507,Z1507⟩,⟨(R u111 Z2336 111),Z6052,(R u111 Z2336 111),(R u111 Z2336 111)⟩⟩,⟨⟨(R u65 Z219 65),Z3531,Z7810,(R u65 Z219 65)⟩,⟨(R u117 Z1065 117),Z4700,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1746,(R (R Z5514 u32 32) u96 96),Z1746,Z1746⟩,⟨Z2605,Z6316,Z2605,Z2605⟩⟩,⟨⟨(R u65 Z428 65),Z3737,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1182,(R Z4853 u78 78),Z1182,Z1182⟩,⟨(R u104 Z1962 104),(R (R Z5636 u32 32) u96 96),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u117 Z2742 117),Z6722,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4035 u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1363,(R (R (R Z4988 u32 32) u79 79) u96 96),Z1363,Z1363⟩,⟨Z2156,Z5780,Z2156,Z2156⟩,⟨(R u57 Z2922 57),Z6934,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3341,Z7297,(R u68 (R u65 Z65 65) 68)⟩,⟨Z917,Z4474,Z917,Z917⟩,⟨(R Z1551 u78 78),(R (R Z5349 u32 32) u96 96),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u46 Z2363 46),Z6122,(R u46 Z2363 46),(R u46 Z2363 46)⟩⟩,⟨⟨(R Z279 u78 78),Z3575,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1105,(R Z4777 u78 78),Z1105,Z1105⟩,⟨Z1789,Z5583,Z1789,Z1789⟩,⟨(R Z2661 u123 123),Z6394,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R Z491 u78 78),Z3791,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R Z1232 u96 96),(R Z4872 u78 78),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u111 (R u104 Z2012 104) 111),(R (R Z5652 u32 32) u96 96),(R u111 (R u104 Z2012 104) 111),(R u111 (R u104 Z2012 104) 111)⟩,⟨(R u53 Z2759 53),Z6767,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u46 Z667 46),(R (R Z4140 u32 32) u96 96),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R Z1393 u123 123),(R Z5044 u79 79),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R u111 Z2216 111),Z5821,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u57 Z2951 57),Z7004,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3388,Z7423,(R u4 Z154 4)⟩,⟨(R u4 Z976 4),Z4564,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1594,Z5416,Z1594,Z1594⟩,⟨(R u111 Z2444 111),Z6185,(R u111 Z2444 111),(R u111 Z2444 111)⟩⟩,⟨⟨Z330,Z3620,Z330,Z330⟩,⟨Z1125,(R Z4809 u78 78),Z1125,Z1125⟩,⟨(R u4 Z1834 4),(R (R Z5600 u32 32) u96 96),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2691,Z6462,Z2691,Z2691⟩⟩,⟨⟨(R u4 Z551 4),Z3841,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u121 Z1279 121),(R Z4898 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u104 Z2070 104),Z5691,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u53 Z2809 53),Z6819,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z728 u47 47),Z4290,(R Z728 u47 47),(R Z728 u47 47)⟩,⟨Z1435,(R (R Z5125 u32 32) u96 96),Z1435,Z1435⟩,⟨Z2254,Z5860,Z2254,Z2254⟩,⟨(R u64 Z3070 64),Z7071,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u64 (R u46 Z3172 46) 64),Z7177,(R u1 Z12 1)⟩,⟨(R (R Z810 u78 78) u96 96),(R (R Z4426 u32 32) u96 96),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1481,(R (R Z5240 u32 32) u96 96),Z1481,Z1481⟩,⟨Z2287,Z5998,Z2287,Z2287⟩⟩,⟨⟨Z175,Z3488,Z7644,Z175⟩,⟨(R u53 Z1027 53),Z4672,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1715,Z5472,Z1715,Z1715⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6260,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z387,Z3718,Z387,Z387⟩,⟨Z1166,(R Z4839 u78 78),Z1166,Z1166⟩,⟨(R u117 Z1907 117),(R (R Z5624 u32 32) u96 96),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2725 53),Z6602,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z602,(R Z4002 u78 78),Z602,Z602⟩,⟨Z1331,(R Z4972 u79 79),Z1331,Z1331⟩,⟨(R u121 Z2123 121),Z5765,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u64 Z2877 64),Z6908,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u64 Z3272 64),Z7233,(R u65 Z30 65)⟩,⟨Z887,(R (R Z4452 u32 32) u96 96),Z887,Z887⟩,⟨Z1517,Z5312,Z1517,Z1517⟩,⟨(R u46 Z2351 46),Z6062,(R u46 Z2351 46),(R u46 Z2351 46)⟩⟩,⟨⟨Z248,Z3542,Z248,Z248⟩,⟨Z1076,Z4717,Z1076,Z1076⟩,⟨Z1761,(R (R Z5519 u32 32) u96 96),Z1761,Z1761⟩,⟨(R Z2610 u122 122),Z6324,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨Z440,Z3749,Z440,Z440⟩,⟨(R Z1203 u32 32),(R Z4859 u78 78),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z1977,(R (R Z5640 u32 32) u96 96),Z1977,Z1977⟩,⟨(R u117 Z2747 117),Z6736,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z655,(R Z4046 u78 78),Z655,Z655⟩,⟨Z1370,(R Z5013 u79 79),Z1370,Z1370⟩,⟨Z2177,Z5787,Z2177,Z2177⟩,⟨(R u57 Z2929 57),Z6938,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3355,Z7302,(R u4 (R u1 Z91 1) 4)⟩,⟨Z940,Z4486,Z940,Z940⟩,⟨Z1565,Z5376,Z1565,Z1565⟩,⟨(R u46 Z2367 46),Z6134,(R u46 Z2367 46),(R u46 Z2367 46)⟩⟩,⟨⟨Z290,Z3583,Z290,Z290⟩,⟨Z1113,(R Z4784 u78 78),Z1113,Z1113⟩,⟨Z1802,(R (R Z5587 u32 32) u96 96),Z1802,Z1802⟩,⟨Z2667,Z6408,Z2667,Z2667⟩⟩,⟨⟨Z514,Z3803,Z514,Z514⟩,⟨(R u57 Z1239 57),(R Z4880 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u111 Z2021 111),Z5665,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u117 Z2781 117),Z6774,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u46 Z671 46),Z4162,(R u46 Z671 46),(R u46 Z671 46)⟩,⟨Z1398,(R Z5053 u79 79),Z1398,Z1398⟩,⟨(R u111 Z2222 111),Z5834,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u57 Z3000 57),Z7042,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3417,Z7435,(R u4 Z158 4)⟩,⟨(R u4 Z984 4),Z4580,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R (R Z1602 u79 79) u96 96),Z5429,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R u111 (R Z2451 u79 79) 111),Z6194,(R u111 (R Z2451 u79 79) 111),(R u111 (R Z2451 u79 79) 111)⟩⟩,⟨⟨(R u4 Z335 4),Z3637,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1129,(R Z4820 u78 78),Z1129,Z1129⟩,⟨(R u104 (R u68 Z1851 68) 104),(R (R Z5606 u32 32) u96 96),(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨Z2697,Z6494,Z2697,Z2697⟩⟩,⟨⟨(R u4 Z560 4),Z3868,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1299,(R Z4902 u78 78),Z1299,Z1299⟩,⟨(R u104 Z2076 104),Z5705,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u53 Z2819 53),Z6837,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z758,(R (R Z4318 u32 32) u96 96),Z758,Z758⟩,⟨(R Z1443 u96 96),Z5134,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2265,Z5869,Z2265,Z2265⟩,⟨(R (R (R Z3099 u122 122) u123 123) u128 128),Z7075,(R (R (R Z3099 u122 122) u123 123) u128 128),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3206 u122 122) u128 128),Z7181,(R u1 Z17 1)⟩,⟨(R u65 Z843 65),(R (R Z4434 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1495,(R (R Z5245 u32 32) u96 96),Z1495,Z1495⟩,⟨Z2292,Z6030,Z2292,Z2292⟩⟩,⟨⟨(R u65 Z202 65),Z3495,Z7692,(R u65 Z202 65)⟩,⟨(R u53 Z1041 53),Z4681,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1726,Z5494,Z1726,Z1726⟩,⟨Z2560,Z6286,Z2560,Z2560⟩⟩,⟨⟨(R u1 Z396 1),Z3725,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1174,(R Z4843 u78 78),Z1174,Z1174⟩,⟨(R u117 Z1917 117),(R (R Z5628 u32 32) u96 96),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2732 53),Z6634,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z611,(R Z4013 u78 78),Z611,Z611⟩,⟨(R Z1339 u122 122),(R Z4978 u79 79),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2131,Z5772,Z2131,Z2131⟩,⟨(R u104 Z2901 104),Z6917,(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u64 Z3281 64),Z7248,(R u65 Z34 65)⟩,⟨Z897,(R (R Z4460 u32 32) u96 96),Z897,Z897⟩,⟨Z1531,(R (R Z5327 u32 32) u96 96),Z1531,Z1531⟩,⟨(R u46 Z2355 46),Z6082,(R u46 Z2355 46),(R u46 Z2355 46)⟩⟩,⟨⟨Z253,Z3547,Z253,Z253⟩,⟨Z1093,(R (R Z4744 u78 78) u79 79),Z1093,Z1093⟩,⟨Z1765,Z5555,Z1765,Z1765⟩,⟨Z2634,Z6350,Z2634,Z2634⟩⟩,⟨⟨Z464,Z3778,Z464,Z464⟩,⟨(R Z1208 u32 32),(R Z4863 u78 78),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2003 u47 47),(R (R Z5644 u32 32) u96 96),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2751 117),Z6741,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u46 Z659 46),(R Z4092 u79 79),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1378,(R Z5020 u79 79),Z1378,Z1378⟩,⟨(R (R Z2187 u110 110) u122 122),Z5802,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u121 Z2942 121),Z6972,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3373,Z7357,(R u68 (R u65 Z117 65) 68)⟩,⟨Z961,Z4502,Z961,Z961⟩,⟨Z1569,Z5404,Z1569,Z1569⟩,⟨(R u111 Z2429 111),Z6150,(R u111 Z2429 111),(R u111 Z2429 111)⟩⟩,⟨⟨Z303,Z3589,Z303,Z303⟩,⟨Z1117,(R Z4791 u78 78),Z1117,Z1117⟩,⟨Z1814,(R (R Z5591 u32 32) u96 96),Z1814,Z1814⟩,⟨Z2671,Z6416,Z2671,Z2671⟩⟩,⟨⟨Z535,Z3809,Z535,Z535⟩,⟨(R u57 Z1248 57),(R Z4885 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u104 Z2060 104),Z5670,(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨(R u117 Z2785 117),Z6783,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z708,Z4228,Z708,Z708⟩,⟨Z1418,(R (R Z5102 u32 32) u96 96),Z1418,Z1418⟩,⟨Z2230,Z5839,Z2230,Z2230⟩,⟨(R u57 Z3011 57),Z7053,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3424,Z7451,(R u68 Z163 68)⟩,⟨(R u4 Z990 4),Z4600,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1659,(R (R Z5434 u32 32) u96 96),Z1659,Z1659⟩,⟨(R u64 (R u46 Z2466 46) 64),Z6213,(R u64 (R u46 Z2466 46) 64),(R u64 (R u46 Z2466 46) 64)⟩⟩,⟨⟨(R u4 Z346 4),Z3644,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1146,(R (R (R Z4826 u32 32) u78 78) u96 96),Z1146,Z1146⟩,⟨(R u68 Z1859 68),(R (R Z5610 u32 32) u96 96),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2706,Z6514,Z2706,Z2706⟩⟩,⟨⟨(R u4 Z566 4),Z3883,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1310,(R Z4923 u79 79),Z1310,Z1310⟩,⟨(R u104 Z2080 104),Z5728,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R u117 Z2833 117),Z6884,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z765,Z4344,Z765,Z765⟩,⟨Z1447,Z5208,Z1447,Z1447⟩,⟨Z2269,Z5958,Z2269,Z2269⟩,⟨(R (R Z3104 u122 122) u128 128),Z7108,(R (R Z3104 u122 122) u128 128),(R (R Z3104 u122 122) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3237 u47 47),Z7192,(R u65 Z22 65)⟩,⟨(R u65 Z854 65),(R (R Z4439 u32 32) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1499,Z5281,Z1499,Z1499⟩,⟨(R u46 Z2302 46),Z6038,(R u46 Z2302 46),(R u46 Z2302 46)⟩⟩,⟨⟨(R u65 Z212 65),Z3503,Z7707,(R u65 Z212 65)⟩,⟨(R u117 Z1058 117),Z4690,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1736,Z5508,Z1736,Z1736⟩,⟨Z2585,Z6306,Z2585,Z2585⟩⟩,⟨⟨(R u65 Z421 65),Z3730,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1178,(R Z4848 u78 78),Z1178,Z1178⟩,⟨(R Z1947 u40 40),(R (R Z5632 u32 32) u96 96),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u117 Z2738 117),Z6715,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4027 u78 78),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1346,(R (R (R Z4983 u32 32) u79 79) u96 96),Z1346,Z1346⟩,⟨(R u46 Z2148 46),Z5776,(R u46 Z2148 46),(R u46 Z2148 46)⟩,⟨(R u57 Z2916 57),Z6923,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3327,Z7276,(R u4 (R u1 Z39 1) 4)⟩,⟨Z913,(R (R Z4466 u32 32) u96 96),Z913,Z913⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R Z5343 u32 32) u96 96),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u46 Z2359 46),Z6110,(R u46 Z2359 46),(R u46 Z2359 46)⟩⟩,⟨⟨Z270,Z3564,Z270,Z270⟩,⟨Z1101,(R Z4752 u78 78),Z1101,Z1101⟩,⟨Z1776,Z5562,Z1776,Z1776⟩,⟨Z2646,Z6366,Z2646,Z2646⟩⟩,⟨⟨Z482,Z3784,Z482,Z482⟩,⟨Z1221,(R Z4867 u78 78),Z1221,Z1221⟩,⟨(R u111 (R u104 Z2008 104) 111),(R (R Z5648 u32 32) u96 96),(R u111 (R u104 Z2008 104) 111),(R u111 (R u104 Z2008 104) 111)⟩,⟨(R u53 Z2755 53),Z6749,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z663,(R Z4118 u79 79),Z663,Z663⟩,⟨(R Z1389 u123 123),(R Z5030 u79 79),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2198,Z5812,Z2198,Z2198⟩,⟨(R u57 Z2947 57),Z6987,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3380,Z7401,(R u4 Z150 4)⟩,⟨Z968,Z4512,Z968,Z968⟩,⟨Z1573,Z5409,Z1573,Z1573⟩,⟨(R u111 Z2435 111),Z6176,(R u111 Z2435 111),(R u111 Z2435 111)⟩⟩,⟨⟨Z317,Z3595,Z317,Z317⟩,⟨Z1121,(R Z4796 u78 78),Z1121,Z1121⟩,⟨(R u4 Z1822 4),(R (R Z5595 u32 32) u96 96),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2680,Z6442,Z2680,Z2680⟩⟩,⟨⟨(R Z544 u79 79),Z3835,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u121 Z1271 121),(R Z4891 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u104 Z2065 104),Z5685,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u117 Z2789 117),Z6788,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z716,(R (R Z4262 u32 32) u96 96),Z716,Z716⟩,⟨Z1423,(R (R Z5120 u32 32) u96 96),Z1423,Z1423⟩,⟨Z2243,Z5848,Z2243,Z2243⟩,⟨(R u57 Z3015 57),Z7059,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3430,Z7459,(R u68 Z167 68)⟩,⟨(R u68 Z1006 68),Z4632,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u65 Z1692 65),(R (R Z5440 u32 32) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u111 (R u104 Z2485 104) 111),Z6236,(R u111 (R u104 Z2485 104) 111),(R u111 (R u104 Z2485 104) 111)⟩⟩,⟨⟨(R u68 Z366 68),Z3651,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1156,(R (R (R Z4830 u32 32) u78 78) u96 96),Z1156,Z1156⟩,⟨(R u68 Z1864 68),(R (R Z5614 u32 32) u96 96),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2713,Z6542,Z2713,Z2713⟩⟩,⟨⟨(R u68 Z581 68),(R Z3978 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1316,(R Z4934 u79 79),Z1316,Z1316⟩,⟨(R u57 Z2086 57),Z5754,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2843 117),Z6890,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z781 u32 32),(R (R Z4370 u32 32) u96 96),(R Z781 u32 32),(R Z781 u32 32)⟩,⟨Z1470,(R (R Z5222 u32 32) u96 96),Z1470,Z1470⟩,⟨Z2275,Z5970,Z2275,Z2275⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7128,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u121 (R u117 Z3149 117) 121),Z7165,(R u1 Z6 1)⟩,⟨(R (R (R Z807 u78 78) u79 79) u96 96),Z4420,(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨Z1475,(R (R Z5235 u32 32) u96 96),Z1475,Z1475⟩,⟨Z2282,Z5986,Z2282,Z2282⟩⟩,⟨⟨(R u68 Z172 68),Z3470,Z7588,(R u68 Z172 68)⟩,⟨(R u68 Z1015 68),Z4656,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1706,Z5452,Z1706,Z1706⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6254,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u68 Z377 68),Z3684,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1162,(R (R (R Z4835 u32 32) u78 78) u96 96),Z1162,Z1162⟩,⟨(R u117 Z1900 117),(R (R Z5621 u32 32) u96 96),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2718,Z6570,Z2718,Z2718⟩⟩,⟨⟨(R u68 Z590 68),(R (R (R Z3998 u32 32) u78 78) u96 96),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1325,(R Z4964 u79 79),Z1325,Z1325⟩,⟨(R u121 Z2117 121),Z5760,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u117 Z2848 117),Z6905,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u64 Z3267 64),Z7205,(R u65 Z27 65)⟩,⟨Z879,(R (R Z4446 u32 32) u96 96),Z879,Z879⟩,⟨Z1508,Z5308,Z1508,Z1508⟩,⟨(R Z2346 u110 110),Z6054,(R Z2346 u110 110),(R Z2346 u110 110)⟩⟩,⟨⟨Z225,Z3534,Z225,Z225⟩,⟨(R u117 Z1067 117),Z4704,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1749,(R (R Z5516 u32 32) u96 96),Z1749,Z1749⟩,⟨(R Z2607 u122 122),Z6318,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R u65 Z430 65),Z3738,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1186,(R Z4854 u78 78),Z1186,Z1186⟩,⟨(R u104 Z1963 104),(R (R Z5637 u32 32) u96 96),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u117 Z2743 117),Z6732,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z651 u79 79),(R Z4038 u78 78),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1364,(R (R (R Z4989 u32 32) u79 79) u96 96),Z1364,Z1364⟩,⟨Z2164,Z5783,Z2164,Z2164⟩,⟨(R u57 Z2926 57),Z6935,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨Z88,Z3351,Z7298,Z88⟩,⟨Z926,Z4476,Z926,Z926⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z5350 u32 32) u96 96),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u46 Z2364 46),Z6126,(R u46 Z2364 46),(R u46 Z2364 46)⟩⟩,⟨⟨(R Z280 u78 78),Z3577,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1107,(R Z4778 u78 78),Z1107,Z1107⟩,⟨Z1790,Z5584,Z1790,Z1790⟩,⟨(R Z2663 u123 123),Z6402,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R Z492 u78 78),Z3792,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R Z1233 u96 96),(R Z4874 u78 78),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u104 Z2013 104),Z5655,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u53 Z2760 53),Z6768,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u46 Z668 46),Z4142,(R u46 Z668 46),(R u46 Z668 46)⟩,⟨Z1394,(R Z5045 u79 79),Z1394,Z1394⟩,⟨Z2217,Z5826,Z2217,Z2217⟩,⟨(R u57 Z2953 57),Z7011,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3412,Z7424,(R u4 Z155 4)⟩,⟨(R u4 Z978 4),Z4566,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1597,(R (R Z5418 u32 32) u96 96),Z1597,Z1597⟩,⟨(R u111 Z2448 111),Z6186,(R u111 Z2448 111),(R u111 Z2448 111)⟩⟩,⟨⟨(R Z332 u79 79),Z3621,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1126,(R Z4811 u78 78),Z1126,Z1126⟩,⟨(R u4 Z1838 4),(R (R Z5601 u32 32) u96 96),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2692,Z6466,Z2692,Z2692⟩⟩,⟨⟨(R u4 Z554 4),Z3854,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u121 Z1280 121),(R Z4899 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u104 Z2071 104),Z5698,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u53 Z2810 53),Z6820,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z729 u47 47),Z4302,(R Z729 u47 47),(R Z729 u47 47)⟩,⟨Z1436,(R (R Z5126 u32 32) u96 96),Z1436,Z1436⟩,⟨Z2256,Z5861,Z2256,Z2256⟩,⟨(R u64 Z3071 64),Z7072,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u64 Z3173 64),Z7178,(R u1 Z13 1)⟩,⟨Z811,(R (R Z4428 u32 32) u96 96),Z811,Z811⟩,⟨Z1484,(R (R Z5241 u32 32) u96 96),Z1484,Z1484⟩,⟨Z2289,Z6002,Z2289,Z2289⟩⟩,⟨⟨(R u1 Z176 1),Z3489,Z7645,(R u1 Z176 1)⟩,⟨(R u53 Z1032 53),Z4674,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1718,Z5478,Z1718,Z1718⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6262,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u1 Z389 1),Z3719,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1167,(R Z4840 u78 78),Z1167,Z1167⟩,⟨(R u117 Z1911 117),(R (R Z5625 u32 32) u96 96),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2728 53),Z6610,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z603,(R Z4004 u78 78),Z603,Z603⟩,⟨(R Z1336 u122 122),(R Z4973 u79 79),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u121 Z2125 121),Z5766,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u104 Z2891 104),Z6909,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u64 Z3275 64),Z7238,(R u65 Z31 65)⟩,⟨Z888,(R (R Z4454 u32 32) u96 96),Z888,Z888⟩,⟨Z1518,(R (R Z5314 u32 32) u96 96),Z1518,Z1518⟩,⟨(R u46 Z2352 46),Z6066,(R u46 Z2352 46),(R u46 Z2352 46)⟩⟩,⟨⟨Z249,Z3543,Z249,Z249⟩,⟨Z1087,Z4732,Z1087,Z1087⟩,⟨Z1762,(R (R Z5520 u32 32) u96 96),Z1762,Z1762⟩,⟨(R Z2611 u122 122),Z6330,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨Z459,Z3756,Z459,Z459⟩,⟨(R Z1204 u32 32),(R Z4860 u78 78),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨(R (R Z1998 u40 40) u47 47),(R (R Z5641 u32 32) u96 96),(R (R Z1998 u40 40) u47 47),(R (R Z1998 u40 40) u47 47)⟩,⟨(R u117 Z2748 117),Z6737,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u46 Z656 46),(R Z4048 u78 78),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1372,(R Z5015 u79 79),Z1372,Z1372⟩,⟨(R (R Z2183 u110 110) u122 122),Z5788,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R u121 Z2939 121),Z6939,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3357,Z7333,(R u4 (R u1 Z92 1) 4)⟩,⟨Z941,Z4490,Z941,Z941⟩,⟨Z1566,Z5380,Z1566,Z1566⟩,⟨(R u46 Z2368 46),Z6138,(R u46 Z2368 46),(R u46 Z2368 46)⟩⟩,⟨⟨Z291,Z3585,Z291,Z291⟩,⟨Z1114,(R Z4785 u78 78),Z1114,Z1114⟩,⟨Z1805,(R (R Z5588 u32 32) u96 96),Z1805,Z1805⟩,⟨Z2668,Z6410,Z2668,Z2668⟩⟩,⟨⟨Z515,Z3805,Z515,Z515⟩,⟨(R u57 Z1242 57),(R Z4881 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2022,Z5666,Z2022,Z2022⟩,⟨(R u117 Z2782 117),Z6777,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u46 Z672 46),Z4178,(R u46 Z672 46),(R u46 Z672 46)⟩,⟨Z1409,(R Z5054 u79 79),Z1409,Z1409⟩,⟨Z2224,Z5835,Z2224,Z2224⟩,⟨(R u57 Z3002 57),Z7043,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3418,Z7439,(R u68 Z160 68)⟩,⟨(R u4 Z986 4),Z4582,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R (R Z1603 u79 79) u96 96),(R (R Z5431 u32 32) u96 96),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u111 (R Z2452 u79 79) 111),Z6197,(R u111 (R Z2452 u79 79) 111),(R u111 (R Z2452 u79 79) 111)⟩⟩,⟨⟨(R u4 Z339 4),Z3639,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1134,(R Z4822 u78 78),Z1134,Z1134⟩,⟨(R u68 Z1853 68),(R (R Z5607 u32 32) u96 96),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2699,Z6498,Z2699,Z2699⟩⟩,⟨⟨(R u4 Z561 4),Z3875,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1300,(R Z4903 u78 78),Z1300,Z1300⟩,⟨(R u104 Z2077 104),Z5709,(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨(R u53 Z2820 53),Z6843,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z759,(R (R Z4320 u32 32) u96 96),Z759,Z759⟩,⟨Z1444,Z5136,Z1444,Z1444⟩,⟨Z2266,Z5872,Z2266,Z2266⟩,⟨(R (R (R Z3100 u122 122) u123 123) u128 128),Z7077,(R (R (R Z3100 u122 122) u123 123) u128 128),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z3207 u110 110) u122 122) u128 128),Z7189,(R u1 Z18 1)⟩,⟨(R u65 Z845 65),(R (R Z4436 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1496,(R (R Z5246 u32 32) u96 96),Z1496,Z1496⟩,⟨Z2293,Z6033,Z2293,Z2293⟩⟩,⟨⟨(R u65 Z206 65),Z3498,Z7695,(R u65 Z206 65)⟩,⟨(R u53 Z1043 53),Z4682,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1729,Z5496,Z1729,Z1729⟩,⟨Z2576,Z6294,Z2576,Z2576⟩⟩,⟨⟨(R u1 Z398 1),Z3726,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1175,(R Z4844 u78 78),Z1175,Z1175⟩,⟨Z1919,(R (R Z5629 u32 32) u96 96),Z1919,Z1919⟩,⟨(R u53 Z2735 53),Z6646,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z615,(R Z4016 u78 78),Z615,Z615⟩,⟨(R Z1340 u122 122),(R (R (R Z4979 u32 32) u79 79) u96 96),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2136,Z5773,Z2136,Z2136⟩,⟨(R u104 Z2904 104),Z6920,(R u104 Z2904 104),(R u104 Z2904 104)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3317,Z7258,(R u4 (R u1 Z36 1) 4)⟩,⟨Z901,(R (R Z4462 u32 32) u96 96),Z901,Z901⟩,⟨Z1533,(R (R Z5340 u32 32) u96 96),Z1533,Z1533⟩,⟨(R u46 Z2356 46),Z6094,(R u46 Z2356 46),(R u46 Z2356 46)⟩⟩,⟨⟨Z254,Z3548,Z254,Z254⟩,⟨Z1097,(R (R Z4745 u78 78) u79 79),Z1097,Z1097⟩,⟨Z1768,Z5556,Z1768,Z1768⟩,⟨Z2635,Z6354,Z2635,Z2635⟩⟩,⟨⟨Z466,Z3780,Z466,Z466⟩,⟨Z1211,(R Z4864 u78 78),Z1211,Z1211⟩,⟨(R u104 Z2004 104),(R (R Z5645 u32 32) u96 96),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u117 Z2752 117),Z6743,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z660,(R Z4096 u79 79),Z660,Z660⟩,⟨Z1379,(R Z5023 u79 79),Z1379,Z1379⟩,⟨(R (R Z2188 u110 110) u122 122),Z5804,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R u121 Z2943 121),Z6973,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3375,Z7363,(R u68 (R u65 Z118 65) 68)⟩,⟨Z964,Z4504,Z964,Z964⟩,⟨Z1570,Z5405,Z1570,Z1570⟩,⟨(R u111 Z2430 111),Z6162,(R u111 Z2430 111),(R u111 Z2430 111)⟩⟩,⟨⟨Z304,Z3591,Z304,Z304⟩,⟨Z1118,(R Z4793 u78 78),Z1118,Z1118⟩,⟨Z1815,(R (R Z5592 u32 32) u96 96),Z1815,Z1815⟩,⟨Z2674,Z6418,Z2674,Z2674⟩⟩,⟨⟨(R Z540 u79 79),Z3823,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u121 Z1265 121),(R Z4886 u78 78),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u104 Z2061 104),Z5675,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u117 Z2786 117),Z6784,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z710,Z4236,Z710,Z710⟩,⟨(R Z1419 u32 32),(R (R Z5115 u32 32) u96 96),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u111 Z2233 111),Z5841,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u57 Z3012 57),Z7056,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3425,Z7453,(R u68 Z164 68)⟩,⟨(R u68 Z999 68),Z4608,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u1 Z1663 1),(R (R Z5435 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u46 Z2467 46),Z6214,(R u46 Z2467 46),(R u46 Z2467 46)⟩⟩,⟨⟨(R u4 Z351 4),Z3645,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1151,(R (R (R Z4827 u32 32) u78 78) u96 96),Z1151,Z1151⟩,⟨(R u68 Z1860 68),(R (R Z5611 u32 32) u96 96),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2707,Z6526,Z2707,Z2707⟩⟩,⟨⟨(R u68 Z574 68),Z3884,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1313,(R (R (R Z4924 u32 32) u79 79) u96 96),Z1313,Z1313⟩,⟨(R u104 Z2081 104),Z5730,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u117 Z2834 117),Z6885,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z771,Z4352,Z771,Z771⟩,⟨Z1450,(R (R Z5209 u32 32) u96 96),Z1450,Z1450⟩,⟨Z2271,Z5962,Z2271,Z2271⟩,⟨Z3105,Z7110,Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u111 Z3257 111),Z7193,(R u65 Z23 65)⟩,⟨Z859,(R (R Z4440 u32 32) u96 96),Z859,Z859⟩,⟨Z1500,Z5288,Z1500,Z1500⟩,⟨(R Z2321 u47 47),Z6042,(R Z2321 u47 47),(R Z2321 u47 47)⟩⟩,⟨⟨(R u65 Z213 65),Z3505,Z7743,(R u65 Z213 65)⟩,⟨(R u117 Z1059 117),Z4692,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1738,(R (R Z5509 u32 32) u96 96),Z1738,Z1738⟩,⟨Z2598,Z6310,Z2598,Z2598⟩⟩,⟨⟨(R u65 Z422 65),Z3732,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1179,(R Z4849 u78 78),Z1179,Z1179⟩,⟨(R u104 Z1951 104),(R (R Z5633 u32 32) u96 96),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u117 Z2739 117),Z6716,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R Z4028 u78 78),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1347,(R (R (R Z4984 u32 32) u79 79) u96 96),Z1347,Z1347⟩,⟨(R u46 Z2149 46),Z5777,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u57 Z2917 57),Z6924,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3331,Z7294,(R u68 (R u65 Z62 65) 68)⟩,⟨Z914,(R (R Z4467 u32 32) u96 96),Z914,Z914⟩,⟨(R Z1548 u96 96),(R (R Z5344 u32 32) u96 96),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u46 Z2360 46),Z6112,(R u46 Z2360 46),(R u46 Z2360 46)⟩⟩,⟨⟨(R Z275 u78 78),Z3568,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1102,(R (R (R Z4755 u32 32) u78 78) u96 96),Z1102,Z1102⟩,⟨Z1782,Z5568,Z1782,Z1782⟩,⟨Z2649,Z6370,Z2649,Z2649⟩⟩,⟨⟨(R Z487 u78 78),Z3786,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1224,(R Z4868 u78 78),Z1224,Z1224⟩,⟨(R u104 Z2009 104),(R (R Z5649 u32 32) u96 96),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u53 Z2756 53),Z6754,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z664,(R Z4120 u79 79),Z664,Z664⟩,⟨(R Z1390 u123 123),(R Z5032 u79 79),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R Z2210 u47 47),Z5813,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z2948 57),Z6992,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3382,Z7402,(R u4 Z151 4)⟩,⟨Z969,Z4528,Z969,Z969⟩,⟨(R Z1578 u32 32),Z5411,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u111 Z2438 111),Z6178,(R u111 Z2438 111),(R u111 Z2438 111)⟩⟩,⟨⟨Z323,Z3596,Z323,Z323⟩,⟨Z1122,(R Z4797 u78 78),Z1122,Z1122⟩,⟨(R u4 Z1827 4),(R (R Z5596 u32 32) u96 96),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2683,Z6450,Z2683,Z2683⟩⟩,⟨⟨(R Z545 u79 79),Z3837,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u121 Z1274 121),(R Z4892 u78 78),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u104 Z2066 104),Z5686,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2805,Z6791,Z2805,Z2805⟩⟩,⟨⟨Z717,(R (R Z4264 u32 32) u96 96),Z717,Z717⟩,⟨Z1424,(R (R Z5121 u32 32) u96 96),Z1424,Z1424⟩,⟨Z2244,Z5854,Z2244,Z2244⟩,⟨Z3052,Z7063,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3462,Z7463,(R u68 Z168 68)⟩,⟨(R u68 Z1008 68),Z4636,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u65 Z1694 65),(R (R Z5441 u32 32) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u111 Z2487 111),Z6238,(R u111 Z2487 111),(R u111 Z2487 111)⟩⟩,⟨⟨(R u104 (R u68 Z367 68) 104),Z3652,(R u104 (R u68 Z367 68) 104),(R u104 (R u68 Z367 68) 104)⟩,⟨Z1157,(R (R (R Z4831 u32 32) u78 78) u96 96),Z1157,Z1157⟩,⟨(R u53 Z1874 53),(R (R Z5615 u32 32) u96 96),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2714,Z6544,Z2714,Z2714⟩⟩,⟨⟨(R u68 Z583 68),(R Z3984 u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1317,(R (R (R Z4939 u32 32) u79 79) u96 96),Z1317,Z1317⟩,⟨(R u57 Z2089 57),Z5755,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2844 117),Z6891,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z783 u32 32),(R (R Z4372 u32 32) u96 96),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1471,Z5224,Z1471,Z1471⟩,⟨Z2276,Z5972,Z2276,Z2276⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7129,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3158,Z7173,(R u1 Z7 1)⟩,⟨(R (R (R Z808 u78 78) u79 79) u96 96),(R (R Z4422 u32 32) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨Z1476,(R (R Z5237 u32 32) u96 96),Z1476,Z1476⟩,⟨Z2284,Z5990,Z2284,Z2284⟩⟩,⟨⟨(R u68 Z173 68),Z3471,Z7633,(R u68 Z173 68)⟩,⟨(R u68 Z1016 68),Z4666,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1712,Z5467,Z1712,Z1712⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6256,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u104 (R u68 Z378 68) 104),Z3686,(R u104 (R u68 Z378 68) 104),(R u104 (R u68 Z378 68) 104)⟩,⟨Z1163,(R (R (R Z4836 u32 32) u78 78) u96 96),Z1163,Z1163⟩,⟨(R u117 Z1903 117),(R (R Z5622 u32 32) u96 96),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2722 53),Z6582,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z592 68),(R (R (R Z3999 u32 32) u78 78) u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1326,(R Z4965 u79 79),Z1326,Z1326⟩,⟨(R u121 Z2119 121),Z5761,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2859,Z6906,Z2859,Z2859⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u64 Z3269 64),Z7228,(R u65 Z28 65)⟩,⟨Z882,(R (R Z4448 u32 32) u96 96),Z882,Z882⟩,⟨Z1509,Z5309,Z1509,Z1509⟩,⟨(R u46 Z2349 46),Z6057,(R u46 Z2349 46),(R u46 Z2349 46)⟩⟩,⟨⟨Z228,Z3539,Z228,Z228⟩,⟨(R u117 Z1069 117),Z4708,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1755,(R (R Z5517 u32 32) u96 96),Z1755,Z1755⟩,⟨(R Z2608 u122 122),Z6320,(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R u65 Z431 65),Z3739,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1192,(R Z4855 u78 78),Z1192,Z1192⟩,⟨(R u104 Z1966 104),(R (R Z5638 u32 32) u96 96),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u117 Z2744 117),Z6733,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z653,(R Z4039 u78 78),Z653,Z653⟩,⟨Z1367,(R (R (R Z4990 u32 32) u79 79) u96 96),Z1367,Z1367⟩,⟨Z2166,Z5784,Z2166,Z2166⟩,⟨(R u57 Z2927 57),Z6936,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3352,Z7299,(R u4 (R u1 Z89 1) 4)⟩,⟨Z935,Z4480,Z935,Z935⟩,⟨Z1553,(R (R Z5351 u32 32) u96 96),Z1553,Z1553⟩,⟨(R u46 Z2365 46),Z6130,(R u46 Z2365 46),(R u46 Z2365 46)⟩⟩,⟨⟨Z281,Z3579,Z281,Z281⟩,⟨Z1108,(R Z4779 u78 78),Z1108,Z1108⟩,⟨Z1791,Z5585,Z1791,Z1791⟩,⟨(R Z2665 u123 123),Z6404,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨Z493,Z3799,Z493,Z493⟩,⟨(R Z1234 u96 96),(R Z4876 u78 78),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u111 Z2018 111),Z5661,(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R u53 Z2763 53),Z6769,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z669,Z4150,Z669,Z669⟩,⟨Z1396,(R Z5047 u79 79),Z1396,Z1396⟩,⟨Z2219,Z5828,Z2219,Z2219⟩,⟨(R u57 Z2955 57),Z7037,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3413,Z7425,(R u4 Z156 4)⟩,⟨(R u4 Z980 4),Z4568,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R (R Z1600 u79 79) u96 96),Z5424,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R u111 (R Z2449 u79 79) 111),Z6187,(R u111 (R Z2449 u79 79) 111),(R u111 (R Z2449 u79 79) 111)⟩⟩,⟨⟨(R Z333 u79 79),Z3632,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1127,(R (R (R Z4813 u32 32) u78 78) u96 96),Z1127,Z1127⟩,⟨(R Z1839 u40 40),(R (R Z5604 u32 32) u96 96),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2693,Z6474,Z2693,Z2693⟩⟩,⟨⟨(R u4 Z555 4),Z3861,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1282,(R Z4900 u78 78),Z1282,Z1282⟩,⟨(R u104 Z2072 104),Z5699,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u53 Z2817 53),Z6821,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z730 u47 47),Z4310,(R Z730 u47 47),(R Z730 u47 47)⟩,⟨(R Z1441 u96 96),Z5130,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2258,Z5864,Z2258,Z2258⟩,⟨Z3072,Z7073,Z3072,Z3072⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u64 (R u46 Z3174 46) 64),Z7179,(R u1 Z15 1)⟩,⟨(R u1 Z814 1),(R (R Z4430 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1485,(R (R Z5243 u32 32) u96 96),Z1485,Z1485⟩,⟨Z2290,Z6010,Z2290,Z2290⟩⟩,⟨⟨(R u1 Z180 1),Z3491,Z7647,(R u1 Z180 1)⟩,⟨(R u53 Z1033 53),Z4676,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1723,Z5479,Z1723,Z1723⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6266,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u1 Z392 1),Z3721,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1169,(R Z4841 u78 78),Z1169,Z1169⟩,⟨(R u117 Z1913 117),(R (R Z5626 u32 32) u96 96),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2729 53),Z6612,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z606,(R Z4008 u78 78),Z606,Z606⟩,⟨(R Z1337 u122 122),(R Z4975 u79 79),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u121 Z2126 121),Z5768,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u104 Z2895 104),Z6910,(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u64 Z3276 64),Z7239,(R u65 Z32 65)⟩,⟨Z890,(R (R Z4456 u32 32) u96 96),Z890,Z890⟩,⟨Z1519,Z5317,Z1519,Z1519⟩,⟨(R u46 Z2353 46),Z6070,(R u46 Z2353 46),(R u46 Z2353 46)⟩⟩,⟨⟨Z250,Z3545,Z250,Z250⟩,⟨Z1088,(R (R (R (R Z4738 u32 32) u78 78) u79 79) u96 96),Z1088,Z1088⟩,⟨Z1763,Z5538,Z1763,Z1763⟩,⟨Z2613,Z6332,Z2613,Z2613⟩⟩,⟨⟨Z461,Z3763,Z461,Z461⟩,⟨Z1205,(R Z4861 u78 78),Z1205,Z1205⟩,⟨(R (R Z2001 u40 40) u47 47),(R (R Z5642 u32 32) u96 96),(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R u117 Z2749 117),Z6738,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z657,(R (R (R Z4070 u32 32) u79 79) u96 96),Z657,Z657⟩,⟨Z1373,(R Z5018 u79 79),Z1373,Z1373⟩,⟨(R (R Z2185 u110 110) u122 122),Z5792,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R u121 Z2940 121),Z6941,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3359,Z7348,(R u68 (R u65 Z115 65) 68)⟩,⟨Z942,Z4492,Z942,Z942⟩,⟨Z1567,Z5398,Z1567,Z1567⟩,⟨(R u46 Z2374 46),Z6140,(R u46 Z2374 46),(R u46 Z2374 46)⟩⟩,⟨⟨Z301,Z3586,Z301,Z301⟩,⟨Z1115,(R (R (R Z4786 u32 32) u78 78) u96 96),Z1115,Z1115⟩,⟨Z1808,(R (R Z5589 u32 32) u96 96),Z1808,Z1808⟩,⟨Z2669,Z6412,Z2669,Z2669⟩⟩,⟨⟨Z517,Z3806,Z517,Z517⟩,⟨(R u57 Z1244 57),(R Z4883 u78 78),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u104 Z2058 104),Z5667,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u117 Z2783 117),Z6781,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z706,(R (R Z4202 u32 32) u96 96),Z706,Z706⟩,⟨(R Z1415 u32 32),(R Z5055 u79 79),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u111 Z2226 111),Z5836,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u57 Z3003 57),Z7044,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3420,Z7444,(R u68 Z161 68)⟩,⟨(R u4 Z987 4),Z4588,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R (R Z1604 u79 79) u96 96),(R (R Z5432 u32 32) u96 96),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u111 (R Z2453 u79 79) 111),Z6202,(R u111 (R Z2453 u79 79) 111),(R u111 (R Z2453 u79 79) 111)⟩⟩,⟨⟨(R u4 Z340 4),Z3641,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1135,(R Z4823 u78 78),Z1135,Z1135⟩,⟨(R u68 Z1854 68),(R (R Z5608 u32 32) u96 96),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2701,Z6502,Z2701,Z2701⟩⟩,⟨⟨(R u4 Z563 4),Z3881,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1302,(R (R (R Z4908 u32 32) u79 79) u96 96),Z1302,Z1302⟩,⟨(R u104 Z2078 104),Z5710,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u53 Z2821 53),Z6846,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z760,Z4324,Z760,Z760⟩,⟨(R Z1445 u96 96),Z5170,(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨Z2267,Z5923,Z2267,Z2267⟩,⟨(R (R (R Z3101 u122 122) u123 123) u128 128),Z7080,(R (R (R Z3101 u122 122) u123 123) u128 128),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3208 u110 110) u128 128),Z7190,(R u65 Z20 65)⟩,⟨(R u65 Z849 65),(R (R Z4437 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1497,Z5264,Z1497,Z1497⟩,⟨Z2294,Z6034,Z2294,Z2294⟩⟩,⟨⟨(R u65 Z207 65),Z3500,Z7700,(R u65 Z207 65)⟩,⟨(R u117 Z1053 117),Z4684,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1734,Z5500,Z1734,Z1734⟩,⟨Z2581,Z6298,Z2581,Z2581⟩⟩,⟨⟨(R u65 Z415 65),Z3727,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1176,(R Z4846 u78 78),Z1176,Z1176⟩,⟨Z1924,(R (R Z5630 u32 32) u96 96),Z1924,Z1924⟩,⟨(R u53 Z2736 53),Z6682,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z644,(R Z4024 u78 78),Z644,Z644⟩,⟨Z1341,(R (R (R Z4980 u32 32) u79 79) u96 96),Z1341,Z1341⟩,⟨(R u46 Z2137 46),Z5774,(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨(R Z2907 u128 128),Z6921,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3319,Z7260,(R u4 (R u1 Z37 1) 4)⟩,⟨Z908,(R (R Z4464 u32 32) u96 96),Z908,Z908⟩,⟨Z1535,(R (R Z5341 u32 32) u96 96),Z1535,Z1535⟩,⟨(R u46 Z2357 46),Z6102,(R u46 Z2357 46),(R u46 Z2357 46)⟩⟩,⟨⟨Z257,Z3550,Z257,Z257⟩,⟨Z1098,(R (R Z4749 u78 78) u79 79),Z1098,Z1098⟩,⟨Z1770,Z5557,Z1770,Z1770⟩,⟨Z2639,Z6358,Z2639,Z2639⟩⟩,⟨⟨Z469,Z3782,Z469,Z469⟩,⟨Z1212,(R Z4865 u78 78),Z1212,Z1212⟩,⟨(R u111 (R u104 Z2005 104) 111),(R (R Z5646 u32 32) u96 96),(R u111 (R u104 Z2005 104) 111),(R u111 (R u104 Z2005 104) 111)⟩,⟨Z2753,Z6746,Z2753,Z2753⟩⟩,⟨⟨(R u46 Z661 46),(R Z4112 u79 79),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1381,(R Z5025 u79 79),Z1381,Z1381⟩,⟨Z2189,Z5808,Z2189,Z2189⟩,⟨(R u121 Z2944 121),Z6982,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3376,Z7399,(R u4 Z144 4)⟩,⟨Z966,Z4506,Z966,Z966⟩,⟨Z1571,Z5407,Z1571,Z1571⟩,⟨(R u111 Z2432 111),Z6170,(R u111 Z2432 111),(R u111 Z2432 111)⟩⟩,⟨⟨Z306,Z3593,Z306,Z306⟩,⟨Z1119,(R Z4794 u78 78),Z1119,Z1119⟩,⟨Z1816,(R (R Z5593 u32 32) u96 96),Z1816,Z1816⟩,⟨Z2675,Z6422,Z2675,Z2675⟩⟩,⟨⟨(R Z541 u79 79),Z3830,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u121 Z1268 121),(R Z4887 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u104 Z2062 104),Z5680,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u117 Z2787 117),Z6785,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z711,Z4248,Z711,Z711⟩,⟨(R Z1420 u32 32),(R (R Z5117 u32 32) u96 96),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R Z2239 u123 123),Z5843,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u57 Z3013 57),Z7057,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3427,Z7454,(R u68 Z165 68)⟩,⟨(R u68 Z1002 68),Z4620,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1680,(R (R Z5436 u32 32) u96 96),Z1680,Z1680⟩,⟨(R u64 (R u46 Z2470 46) 64),Z6226,(R u64 (R u46 Z2470 46) 64),(R u64 (R u46 Z2470 46) 64)⟩⟩,⟨⟨(R u68 Z361 68),Z3647,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1153,(R (R (R Z4828 u32 32) u78 78) u96 96),Z1153,Z1153⟩,⟨(R u104 (R u68 Z1862 68) 104),(R (R Z5612 u32 32) u96 96),(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨Z2709,Z6534,Z2709,Z2709⟩⟩,⟨⟨(R u68 Z577 68),Z3885,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1314,(R Z4927 u79 79),Z1314,Z1314⟩,⟨(R u104 Z2082 104),Z5748,(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨(R u117 Z2835 117),Z6886,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R Z779 u32 32),Z4364,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1458,Z5215,Z1458,Z1458⟩,⟨Z2272,Z5966,Z2272,Z2272⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7120,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z3259 u123 123) u128 128),Z7194,(R u65 Z24 65)⟩,⟨Z864,(R (R Z4442 u32 32) u96 96),Z864,Z864⟩,⟨Z1505,Z5293,Z1505,Z1505⟩,⟨(R u111 Z2332 111),Z6046,(R u111 Z2332 111),(R u111 Z2332 111)⟩⟩,⟨⟨(R u65 Z214 65),Z3527,Z7761,(R u65 Z214 65)⟩,⟨(R u117 Z1062 117),Z4696,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1743,(R (R Z5511 u32 32) u96 96),Z1743,Z1743⟩,⟨Z2599,Z6312,Z2599,Z2599⟩⟩,⟨⟨(R u65 Z424 65),Z3733,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1180,(R Z4851 u78 78),Z1180,Z1180⟩,⟨(R u104 Z1954 104),(R (R Z5634 u32 32) u96 96),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u117 Z2740 117),Z6719,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R Z4031 u78 78),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨Z1349,(R (R (R Z4985 u32 32) u79 79) u96 96),Z1349,Z1349⟩,⟨Z2151,Z5778,Z2151,Z2151⟩,⟨(R u57 Z2918 57),Z6925,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3337,Z7295,(R u68 (R u65 Z63 65) 68)⟩,⟨Z915,(R (R Z4468 u32 32) u96 96),Z915,Z915⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z5345 u32 32) u96 96),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u46 Z2361 46),Z6114,(R u46 Z2361 46),(R u46 Z2361 46)⟩⟩,⟨⟨(R Z276 u78 78),Z3570,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1103,(R Z4763 u78 78),Z1103,Z1103⟩,⟨Z1787,Z5571,Z1787,Z1787⟩,⟨Z2658,Z6374,Z2658,Z2658⟩⟩,⟨⟨(R Z488 u78 78),Z3787,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R Z1229 u96 96),(R Z4869 u78 78),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u104 Z2010 104),(R (R Z5650 u32 32) u96 96),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u53 Z2757 53),Z6755,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u46 Z665 46),Z4127,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R Z1391 u123 123),(R Z5034 u79 79),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R Z2212 u47 47),Z5814,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z2949 57),Z6994,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3384,Z7403,(R u4 Z152 4)⟩,⟨Z970,Z4556,Z970,Z970⟩,⟨Z1590,Z5412,Z1590,Z1590⟩,⟨(R u111 Z2439 111),Z6182,(R u111 Z2439 111),(R u111 Z2439 111)⟩⟩,⟨⟨(R Z328 u79 79),Z3606,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1123,(R (R (R Z4800 u32 32) u78 78) u96 96),Z1123,Z1123⟩,⟨(R u4 Z1828 4),(R (R Z5597 u32 32) u96 96),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2689,Z6454,Z2689,Z2689⟩⟩,⟨⟨Z546,Z3839,Z546,Z546⟩,⟨(R u121 Z1276 121),(R Z4894 u78 78),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u104 Z2067 104),Z5687,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨Z2806,Z6794,Z2806,Z2806⟩⟩,⟨⟨Z719,Z4266,Z719,Z719⟩,⟨Z1429,(R (R Z5123 u32 32) u96 96),Z1429,Z1429⟩,⟨Z2245,Z5855,Z2245,Z2245⟩,⟨(R u64 Z3064 64),Z7068,(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3465,Z7502,(R u68 Z169 68)⟩,⟨(R u68 Z1010 68),Z4642,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u65 Z1698 65),(R (R Z5442 u32 32) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u111 (R u104 Z2489 104) 111),Z6242,(R u111 (R u104 Z2489 104) 111),(R u111 (R u104 Z2489 104) 111)⟩⟩,⟨⟨(R u68 Z371 68),Z3677,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1158,(R (R (R Z4832 u32 32) u78 78) u96 96),Z1158,Z1158⟩,⟨(R u53 Z1879 53),(R (R Z5616 u32 32) u96 96),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2715,Z6550,Z2715,Z2715⟩⟩,⟨⟨(R u68 Z586 68),(R Z3986 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1319,(R Z4948 u79 79),Z1319,Z1319⟩,⟨(R u57 Z2095 57),Z5756,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2845 117),Z6892,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z784 u32 32),Z4396,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1472,Z5228,Z1472,Z1472⟩,⟨Z2278,Z5974,Z2278,Z2278⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7132,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u64 (R u46 Z3170 46) 64),Z7176,(R u1 Z9 1)⟩,⟨(R (R Z809 u79 79) u96 96),(R (R Z4424 u32 32) u96 96),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1479,(R (R Z5239 u32 32) u96 96),Z1479,Z1479⟩,⟨Z2285,Z5994,Z2285,Z2285⟩⟩,⟨⟨(R u68 Z174 68),Z3472,Z7643,(R u68 Z174 68)⟩,⟨Z1023,Z4668,Z1023,Z1023⟩,⟨Z1713,Z5468,Z1713,Z1713⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6258,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u104 (R u68 Z379 68) 104),Z3688,(R u104 (R u68 Z379 68) 104),(R u104 (R u68 Z379 68) 104)⟩,⟨Z1164,(R (R (R Z4837 u32 32) u78 78) u96 96),Z1164,Z1164⟩,⟨(R u117 Z1905 117),(R (R Z5623 u32 32) u96 96),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2723 53),Z6594,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z599,(R (R (R Z4000 u32 32) u78 78) u96 96),Z599,Z599⟩,⟨Z1328,(R (R (R Z4966 u32 32) u79 79) u96 96),Z1328,Z1328⟩,⟨(R u121 Z2121 121),Z5762,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u64 Z2868 64),Z6907,(R u64 Z2868 64),(R u64 Z2868 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u64 Z3270 64),Z7229,(R u65 Z29 65)⟩,⟨Z885,(R (R Z4450 u32 32) u96 96),Z885,Z885⟩,⟨Z1510,Z5310,Z1510,Z1510⟩,⟨(R u46 Z2350 46),Z6058,(R u46 Z2350 46),(R u46 Z2350 46)⟩⟩,⟨⟨Z243,Z3540,Z243,Z243⟩,⟨Z1070,Z4716,Z1070,Z1070⟩,⟨Z1760,(R (R Z5518 u32 32) u96 96),Z1760,Z1760⟩,⟨Z2609,Z6322,Z2609,Z2609⟩⟩,⟨⟨Z436,Z3741,Z436,Z436⟩,⟨Z1195,(R Z4857 u78 78),Z1195,Z1195⟩,⟨(R Z1975 u110 110),(R (R Z5639 u32 32) u96 96),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 Z2745 117),Z6734,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z654,(R Z4040 u78 78),Z654,Z654⟩,⟨Z1368,(R Z5008 u79 79),Z1368,Z1368⟩,⟨Z2171,Z5786,Z2171,Z2171⟩,⟨(R u57 Z2928 57),Z6937,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3353,Z7300,(R u4 (R u1 Z90 1) 4)⟩,⟨Z938,Z4482,Z938,Z938⟩,⟨Z1564,Z5375,Z1564,Z1564⟩,⟨(R u46 Z2366 46),Z6133,(R u46 Z2366 46),(R u46 Z2366 46)⟩⟩,⟨⟨Z289,Z3581,Z289,Z289⟩,⟨Z1110,(R Z4780 u78 78),Z1110,Z1110⟩,⟨Z1799,Z5586,Z1799,Z1799⟩,⟨Z2666,Z6406,Z2666,Z2666⟩⟩,⟨⟨Z512,Z3801,Z512,Z512⟩,⟨Z1235,(R Z4877 u78 78),Z1235,Z1235⟩,⟨(R u111 Z2020 111),Z5664,(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨(R u117 Z2780 117),Z6770,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u46 Z670 46),Z4160,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1397,(R Z5052 u79 79),Z1397,Z1397⟩,⟨(R u111 Z2220 111),Z5833,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u57 Z2956 57),Z7038,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3415,Z7434,(R u4 Z157 4)⟩,⟨(R u4 Z982 4),Z4572,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1601 u96 96),Z5428,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u111 (R Z2450 u79 79) 111),Z6190,(R u111 (R Z2450 u79 79) 111),(R u111 (R Z2450 u79 79) 111)⟩⟩,⟨⟨Z334,Z3633,Z334,Z334⟩,⟨Z1128,(R Z4819 u78 78),Z1128,Z1128⟩,⟨(R u68 Z1848 68),(R (R Z5605 u32 32) u96 96),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2694,Z6486,Z2694,Z2694⟩⟩,⟨⟨(R u4 Z557 4),Z3866,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1288,(R Z4901 u78 78),Z1288,Z1288⟩,⟨(R u104 Z2073 104),Z5702,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u53 Z2818 53),Z6834,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z731 u47 47),Z4312,(R Z731 u47 47),(R Z731 u47 47)⟩,⟨(R Z1442 u96 96),Z5131,(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨Z2264,Z5866,Z2264,Z2264⟩,⟨Z3098,Z7074,Z3098,Z3098⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z3205 u110 110) u122 122) u128 128),Z7180,(R u1 Z16 1)⟩,⟨(R u65 Z840 65),(R (R Z4432 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1487,(R (R Z5244 u32 32) u96 96),Z1487,Z1487⟩,⟨Z2291,Z6022,Z2291,Z2291⟩⟩,⟨⟨(R u1 Z186 1),Z3493,Z7650,(R u1 Z186 1)⟩,⟨(R u53 Z1038 53),Z4680,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1724,Z5493,Z1724,Z1724⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6274,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u1 Z395 1),Z3722,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1172,(R Z4842 u78 78),Z1172,Z1172⟩,⟨(R u117 Z1914 117),(R (R Z5627 u32 32) u96 96),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2731 53),Z6622,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z609,(R Z4010 u78 78),Z609,Z609⟩,⟨(R Z1338 u122 122),(R Z4977 u79 79),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u121 Z2128 121),Z5769,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u104 Z2897 104),Z6912,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u64 Z3278 64),Z7243,(R u65 Z33 65)⟩,⟨Z895,(R (R Z4458 u32 32) u96 96),Z895,Z895⟩,⟨Z1520,Z5324,Z1520,Z1520⟩,⟨(R u46 Z2354 46),Z6074,(R u46 Z2354 46),(R u46 Z2354 46)⟩⟩,⟨⟨Z251,Z3546,Z251,Z251⟩,⟨Z1090,(R (R Z4743 u78 78) u79 79),Z1090,Z1090⟩,⟨Z1764,Z5550,Z1764,Z1764⟩,⟨Z2623,Z6342,Z2623,Z2623⟩⟩,⟨⟨Z462,Z3775,Z462,Z462⟩,⟨(R Z1207 u32 32),(R Z4862 u78 78),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R (R Z2002 u40 40) u47 47),(R (R Z5643 u32 32) u96 96),(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨(R u117 Z2750 117),Z6739,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z658,(R (R (R Z4072 u32 32) u79 79) u96 96),Z658,Z658⟩,⟨Z1375,(R Z5019 u79 79),Z1375,Z1375⟩,⟨(R Z2186 u122 122),Z5794,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u121 Z2941 121),Z6949,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3372,Z7353,(R u68 (R u65 Z116 65) 68)⟩,⟨Z954,Z4496,Z954,Z954⟩,⟨Z1568,Z5403,Z1568,Z1568⟩,⟨(R u111 Z2428 111),Z6142,(R u111 Z2428 111),(R u111 Z2428 111)⟩⟩,⟨⟨Z302,Z3587,Z302,Z302⟩,⟨Z1116,(R Z4789 u78 78),Z1116,Z1116⟩,⟨Z1813,(R (R Z5590 u32 32) u96 96),Z1813,Z1813⟩,⟨Z2670,Z6414,Z2670,Z2670⟩⟩,⟨⟨Z523,Z3808,Z523,Z523⟩,⟨(R u57 Z1245 57),(R Z4884 u78 78),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u104 Z2059 104),Z5669,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u117 Z2784 117),Z6782,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z707,(R (R Z4204 u32 32) u96 96),Z707,Z707⟩,⟨(R Z1416 u32 32),(R (R Z5075 u32 32) u96 96),(R Z1416 u32 32),(R Z1416 u32 32)⟩,⟨(R u111 Z2228 111),Z5838,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u57 Z3010 57),Z7048,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3422,Z7448,(R u68 Z162 68)⟩,⟨(R u4 Z989 4),Z4596,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1605 u79 79),(R (R Z5433 u32 32) u96 96),(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨Z2454,Z6206,Z2454,Z2454⟩⟩,⟨⟨(R u4 Z345 4),Z3642,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1137,(R Z4824 u78 78),Z1137,Z1137⟩,⟨(R u104 (R u68 Z1857 68) 104),(R (R Z5609 u32 32) u96 96),(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨Z2703,Z6506,Z2703,Z2703⟩⟩,⟨⟨(R u4 Z564 4),Z3882,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1305,(R Z4922 u79 79),Z1305,Z1305⟩,⟨(R u104 Z2079 104),Z5715,(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨(R u53 Z2822 53),Z6876,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z762,Z4332,Z762,Z762⟩,⟨(R Z1446 u96 96),(R (R Z5195 u32 32) u96 96),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2268,Z5954,Z2268,Z2268⟩,⟨(R (R Z3102 u122 122) u123 123),Z7083,(R (R Z3102 u122 122) u123 123),(R (R Z3102 u122 122) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3211,Z7191,(R u65 Z21 65)⟩,⟨(R u65 Z851 65),(R (R Z4438 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1498,Z5266,Z1498,Z1498⟩,⟨Z2295,Z6035,Z2295,Z2295⟩⟩,⟨⟨(R u65 Z208 65),Z3501,Z7703,(R u65 Z208 65)⟩,⟨(R u117 Z1056 117),Z4688,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1735,Z5506,Z1735,Z1735⟩,⟨Z2582,Z6302,Z2582,Z2582⟩⟩,⟨⟨(R u65 Z418 65),Z3729,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1177,(R Z4847 u78 78),Z1177,Z1177⟩,⟨(R u46 Z1942 46),(R (R Z5631 u32 32) u96 96),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u117 Z2737 117),Z6713,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z645,(R Z4026 u78 78),Z645,Z645⟩,⟨Z1344,(R (R (R Z4981 u32 32) u79 79) u96 96),Z1344,Z1344⟩,⟨(R u46 Z2147 46),Z5775,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u57 Z2914 57),Z6922,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3325,Z7267,(R u4 (R u1 Z38 1) 4)⟩,⟨Z911,(R (R Z4465 u32 32) u96 96),Z911,Z911⟩,⟨Z1544,(R (R Z5342 u32 32) u96 96),Z1544,Z1544⟩,⟨(R u46 Z2358 46),Z6106,(R u46 Z2358 46),(R u46 Z2358 46)⟩⟩,⟨⟨Z264,Z3563,Z264,Z264⟩,⟨Z1100,(R (R Z4750 u78 78) u79 79),Z1100,Z1100⟩,⟨Z1771,Z5559,Z1771,Z1771⟩,⟨Z2645,Z6362,Z2645,Z2645⟩⟩,⟨⟨Z476,Z3783,Z476,Z476⟩,⟨Z1218,(R Z4866 u78 78),Z1218,Z1218⟩,⟨(R u104 Z2007 104),(R (R Z5647 u32 32) u96 96),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u53 Z2754 53),Z6748,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u46 Z662 46),(R Z4116 u79 79),(R u46 Z662 46),(R u46 Z662 46)⟩,⟨Z1384,(R Z5029 u79 79),Z1384,Z1384⟩,⟨Z2191,Z5811,Z2191,Z2191⟩,⟨(R (R (R u121 Z2945 121) u122 122) u123 123),Z6983,(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3378,Z7400,(R u4 Z147 4)⟩,⟨Z967,Z4510,Z967,Z967⟩,⟨Z1572,Z5408,Z1572,Z1572⟩,⟨(R u111 Z2433 111),Z6174,(R u111 Z2433 111),(R u111 Z2433 111)⟩⟩,⟨⟨Z310,Z3594,Z310,Z310⟩,⟨Z1120,(R Z4795 u78 78),Z1120,Z1120⟩,⟨Z1818,(R (R Z5594 u32 32) u96 96),Z1818,Z1818⟩,⟨Z2677,Z6430,Z2677,Z2677⟩⟩,⟨⟨Z543,Z3833,Z543,Z543⟩,⟨(R u121 Z1270 121),(R Z4890 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u104 Z2064 104),Z5684,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u117 Z2788 117),Z6786,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z713,Z4252,Z713,Z713⟩,⟨Z1422,(R (R Z5119 u32 32) u96 96),Z1422,Z1422⟩,⟨Z2242,Z5845,Z2242,Z2242⟩,⟨(R u57 Z3014 57),Z7058,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3428,Z7456,(R u68 Z166 68)⟩,⟨(R u68 Z1004 68),Z4624,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u65 Z1689 65),(R (R Z5439 u32 32) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u64 Z2473 64),Z6234,(R u64 Z2473 64),(R u64 Z2473 64)⟩⟩,⟨⟨(R u68 Z365 68),Z3649,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1155,(R (R (R Z4829 u32 32) u78 78) u96 96),Z1155,Z1155⟩,⟨(R u104 (R u68 Z1863 68) 104),(R (R Z5613 u32 32) u96 96),(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨Z2710,Z6538,Z2710,Z2710⟩⟩,⟨⟨(R u68 Z580 68),Z3886,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1315,(R Z4933 u79 79),Z1315,Z1315⟩,⟨Z2083,Z5750,Z2083,Z2083⟩,⟨(R u117 Z2836 117),Z6889,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z780,Z4368,Z780,Z780⟩,⟨Z1469,Z5220,Z1469,Z1469⟩,⟨Z2274,Z5968,Z2274,Z2274⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7123,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u64 Z3265 64),Z7195,(R u65 Z25 65)⟩,⟨Z869,(R (R Z4443 u32 32) u96 96),Z869,Z869⟩,⟨Z1506,Z5297,Z1506,Z1506⟩,⟨(R u111 Z2334 111),Z6050,(R u111 Z2334 111),(R u111 Z2334 111)⟩⟩,⟨⟨(R u65 Z218 65),Z3530,Z7789,(R u65 Z218 65)⟩,⟨(R u117 Z1064 117),Z4697,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1744,(R (R Z5513 u32 32) u96 96),Z1744,Z1744⟩,⟨Z2602,Z6314,Z2602,Z2602⟩⟩,⟨⟨(R u65 Z427 65),Z3735,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1181,(R Z4852 u78 78),Z1181,Z1181⟩,⟨Z1957,(R (R Z5635 u32 32) u96 96),Z1957,Z1957⟩,⟨(R u117 Z2741 117),Z6721,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R Z4032 u78 78),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1358,(R (R (R Z4987 u32 32) u79 79) u96 96),Z1358,Z1358⟩,⟨(R u46 Z2154 46),Z5779,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u57 Z2920 57),Z6933,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3339,Z7296,(R u68 (R u65 Z64 65) 68)⟩,⟨Z916,Z4472,Z916,Z916⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z5348 u32 32) u96 96),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u46 Z2362 46),Z6118,(R u46 Z2362 46),(R u46 Z2362 46)⟩⟩,⟨⟨Z277,Z3574,Z277,Z277⟩,⟨Z1104,(R (R (R Z4771 u32 32) u78 78) u96 96),Z1104,Z1104⟩,⟨Z1788,Z5582,Z1788,Z1788⟩,⟨(R Z2660 u123 123),Z6382,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨Z490,Z3789,Z490,Z490⟩,⟨(R Z1230 u96 96),(R Z4871 u78 78),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u111 (R u104 Z2011 104) 111),(R (R Z5651 u32 32) u96 96),(R u111 (R u104 Z2011 104) 111),(R u111 (R u104 Z2011 104) 111)⟩,⟨(R u53 Z2758 53),Z6764,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z666,(R (R Z4138 u32 32) u96 96),Z666,Z666⟩,⟨(R Z1392 u123 123),(R Z5040 u79 79),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R Z2215 u47 47),Z5817,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z2950 57),Z7002,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3385,Z7414,(R u4 Z153 4)⟩,⟨(R u4 Z973 4),Z4558,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1592,Z5413,Z1592,Z1592⟩,⟨(R u111 Z2441 111),Z6184,(R u111 Z2441 111),(R u111 Z2441 111)⟩⟩,⟨⟨(R Z329 u79 79),Z3613,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1124,(R Z4806 u78 78),Z1124,Z1124⟩,⟨(R u4 Z1833 4),(R (R Z5598 u32 32) u96 96),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2690,Z6456,Z2690,Z2690⟩⟩,⟨⟨(R u4 Z548 4),Z3840,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u121 Z1277 121),(R Z4895 u78 78),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u104 Z2068 104),Z5688,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u53 Z2808 53),Z6796,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z722,Z4274,Z722,Z722⟩,⟨Z1430,(R (R Z5124 u32 32) u96 96),Z1430,Z1430⟩,⟨Z2248,Z5858,Z2248,Z2248⟩,⟨(R u64 Z3069 64),Z7070,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3467,Z7504,(R u68 Z170 68)⟩,⟨(R u68 Z1012 68),Z4648,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u65 Z1700 65),Z5446,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u104 Z2498 104),Z6246,(R u104 Z2498 104),(R u104 Z2498 104)⟩⟩,⟨⟨(R u68 Z372 68),Z3682,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1160,(R (R (R Z4833 u32 32) u78 78) u96 96),Z1160,Z1160⟩,⟨(R u53 Z1885 53),(R (R Z5617 u32 32) u96 96),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2716,Z6562,Z2716,Z2716⟩⟩,⟨⟨(R u68 Z587 68),(R Z3987 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1320,(R Z4952 u79 79),Z1320,Z1320⟩,⟨(R u121 Z2112 121),Z5758,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u117 Z2846 117),Z6901,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),Z4412,(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1473,Z5233,Z1473,Z1473⟩,⟨Z2280,Z5978,Z2280,Z2280⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7135,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36837 ok36837)
