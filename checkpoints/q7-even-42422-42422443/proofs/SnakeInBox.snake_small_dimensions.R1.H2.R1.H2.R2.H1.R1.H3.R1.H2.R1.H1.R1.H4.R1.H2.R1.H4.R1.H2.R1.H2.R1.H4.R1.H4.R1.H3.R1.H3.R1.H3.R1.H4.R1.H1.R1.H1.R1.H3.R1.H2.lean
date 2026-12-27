import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s24980 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3539279) (lf 155653) (lf 155653)) (node (lf 1400875) (lf 981902374833176662) (lf 1400875) (lf 1400875)) (node (lf 6107537483) (lf 720660612841209878) (lf 6107537483) (lf 6107537483)) (lf 1099008067021611172)) (node (node (lf 112711552835723) (lf 113258624057422) (lf 112711552835723) (lf 112711552835723)) (node (lf 62125695688749) (lf 6936642381429482881036) (lf 62125695688749) (lf 62125695688749)) (node (lf 8781650092566125265038) (lf 999887088542007328) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 7449731119)) (node (node (lf 5838921751) (lf 139646433427484) (lf 5838921751) (lf 5838921751)) (node (lf 93696104730988573316399126) (lf 7969930265536739541004) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 122610110881991) (lf 8560280130087163756576) (lf 122610110881991) (lf 122610110881991)) (lf 1024123)) (node (node (lf 2214830105) (lf 1144013269855338548) (lf 2214830105) (lf 2214830105)) (node (lf 69823216672815) (lf 8117504219226196017166) (lf 69823216672815) (lf 69823216672815)) (node (lf 52232909938767) (lf 8117540271112959230008) (lf 52232909938767) (lf 52232909938767)) (lf 3490077))) (node (node (node (lf 1597603) (lf 3391835) (lf 1597603) (lf 1597603)) (node (lf 12550758539) (lf 1144034160576266330) (lf 12550758539) (lf 12550758539)) (node (lf 1679437) (lf 8191093041535610290198) (lf 1679437) (lf 1679437)) (lf 66528037642341)) (node (node (lf 113811198697611) (lf 8926494840) (lf 113811198697611) (lf 113811198697611)) (node (lf 3557187603) (lf 792718206208180236) (lf 3557187603) (lf 3557187603)) (node (lf 1008921229322158224) (lf 990893083426783288) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 958515)) (node (node (lf 5972893717) (lf 963864885774172204) (lf 5972893717) (lf 5972893717)) (node (lf 66524279136309) (lf 8117234003248553295886) (lf 66524279136309) (lf 66524279136309)) (node (lf 12691900407449987498056) (lf 8560289139485441769508) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 1148555360443678942)) (node (node (lf 55528894308389) (lf 100063880609846) (lf 55528894308389) (lf 55528894308389)) (node (lf 14161600707) (lf 990876590349713428) (lf 14161600707) (lf 14161600707)) (node (lf 122610245099727) (lf 8191291220809935880252) (lf 122610245099727) (lf 122610245099727)) (lf 3457325))) (node (node (node (lf 1368199) (lf 3457393) (lf 1368199) (lf 1368199)) (node (lf 130304007577765) (lf 139646433460344) (lf 130304007577765) (lf 130304007577765)) (node (lf 8117504253868195217548) (lf 8191183113528157863958) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 109412288176133264657432618)) (node (node (lf 9731956877) (lf 819750793317302300) (lf 9731956877) (lf 9731956877)) (node (lf 29140480991253) (lf 8560009903114404757516) (lf 29140480991253) (lf 29140480991253)) (node (lf 14832836819) (lf 127553684439102) (lf 14832836819) (lf 14832836819)) (lf 2056371)) (node (node (lf 102264984453258) (lf 819750797746552878) (lf 102264984453258) (lf 102264984453258)) (node (lf 11585104751532957909034) (lf 936833394418515982) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 12765696389844770185290) (lf 8117396151526836600880) (lf 12765696389844770185290) (lf 12765696389844770185290)) (lf 1729450434685173856)) (node (node (lf 88858040197222780681601030) (lf 1144016568390221882) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12027628456416746422278) (lf 8117306064141126238228) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 53332287299617) (lf 8117504250012521594950) (lf 53332287299617) (lf 53332287299617)) (lf 3424567))) (node (node (node (lf 9597722763) (lf 3539325) (lf 9597722763) (lf 9597722763)) (node (lf 34637770711055) (lf 5460875833932270125068) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912858300615) (lf 8117459187627968741398) (lf 114912858300615) (lf 114912858300615)) (lf 8389501029)) (node (node (lf 10403111059) (lf 112158508154908) (lf 10403111059) (lf 10403111059)) (node (lf 9002857885867424759972) (lf 7969822179145682452492) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 990910679371776148) (lf 6936768493214165762080) (lf 990910679371776148) (lf 990910679371776148)) (lf 8121147447)) (node (node (lf 10478164998020239958028) (lf 1144009971320455214) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 68723570810925) (lf 6936768483318561112078) (lf 68723570810925) (lf 68723570810925)) (node (lf 68725718605853) (lf 8117540266714912718896) (lf 68725718605853) (lf 68725718605853)) (lf 3195149)) (node (node (lf 3288670245) (lf 1144026463994871884) (lf 3288670245) (lf 3288670245)) (node (lf 5973286981) (lf 8117414150532183326740) (lf 5973286981) (lf 5973286981)) (lf 1013431976714698912) (lf 3178821)))) (node (node (node (node (lf 548899) (lf 3342673) (lf 548899) (lf 548899)) (node (lf 3020251147) (lf 117655798153302) (lf 3020251147) (lf 3020251147)) (node (lf 6107521091) (lf 936833394955386902) (lf 6107521091) (lf 6107521091)) (lf 16040927399)) (node (node (lf 7527046280383705464964) (lf 8926462064) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11216124826914660876304) (lf 7969660049559096819724) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 62127843434569) (lf 990882088310505508) (lf 62127843434569) (lf 62127843434569)) (lf 17114718415)) (node (node (lf 819738705199775878) (lf 810742498443296812) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 135802102669479) (lf 8191327223218675843084) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441649815) (lf 8117360116132747804708) (lf 119311441649815) (lf 119311441649815)) (lf 2089211)) (node (node (lf 15100813465) (lf 918834387863830582) (lf 15100813465) (lf 15100813465)) (node (lf 12685090977) (lf 6936651393026784149524) (lf 12685090977) (lf 12685090977)) (node (lf 6376087631) (lf 8560280143281303289912) (lf 6376087631) (lf 6376087631)) (lf 3473695))) (node (node (node (lf 303109) (lf 3539291) (lf 303109) (lf 303109)) (node (lf 26941055082509) (lf 123153624793184) (lf 26941055082509) (lf 26941055082509)) (node (lf 51132458639373) (lf 8191102048734865047574) (lf 51132458639373) (lf 51132458639373)) (lf 15638241481)) (node (node (lf 927837190414786694) (lf 139646903238776) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 3959840803) (lf 936833394284298252) (lf 3959840803) (lf 3959840803)) (node (lf 5839151123) (lf 882808891392950332) (lf 5839151123) (lf 5839151123)) (lf 974899)) (node (node (lf 10268893333) (lf 1026915281094344748) (lf 10268893333) (lf 10268893333)) (node (lf 12416639157) (lf 6051207674188580175886) (lf 12416639157) (lf 12416639157)) (node (lf 103972048137830297584074776) (lf 7674674288259443916838) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 1148555360443678942)) (node (node (lf 99517413499043) (lf 927843785336537146) (lf 99517413499043) (lf 99517413499043)) (node (lf 11953940559313576148996) (lf 6936696429023057936404) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9371954918371161194702) (lf 8560262131081817030716) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3506479))) (node (node (node (lf 598041) (lf 3391859) (lf 598041) (lf 598041)) (node (lf 130303739076749) (lf 882787996981035030) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898083468) (lf 7674692293861860409366) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1941675)) (node (node (lf 10805715085) (lf 837768490630152220) (lf 10805715085) (lf 10805715085)) (node (lf 33538661720085) (lf 8191093036038052151308) (lf 33538661720085) (lf 33538661720085)) (node (lf 14832787605) (lf 990900780008177734) (lf 14832787605) (lf 14832787605)) (lf 8389599349)) (node (node (lf 981886983751221386) (lf 837765196256067630) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1126003273486450842) (lf 1044919785475604494) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 122610379350171) (lf 7305757426680649449520) (lf 122610379350171) (lf 122610379350171)) (lf 3293443)) (node (node (lf 96218610196643) (lf 9371873843126332932172) (lf 96218610196643) (lf 96218610196643)) (node (lf 13893181639) (lf 7969786154746709934100) (lf 13893181639) (lf 13893181639)) (node (lf 123710025212113) (lf 8191345275000580702288) (lf 123710025212113) (lf 123710025212113)) (lf 3227961))) (node (node (node (lf 10403045515) (lf 3473791) (lf 10403045515) (lf 10403045515)) (node (lf 91277957943849737030778894) (lf 6051171644292049518604) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 114912858267791) (lf 8560226081394077073430) (lf 114912858267791) (lf 114912858267791)) (lf 8389500973)) (node (node (lf 14161240211) (lf 117655261069340) (lf 14161240211) (lf 14161240211)) (node (lf 9002857885867424645268) (lf 846753699920838668) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1098999269854576788) (lf 8117396142730743578656) (lf 1098999269854576788) (lf 1098999269854576788)) (lf 2089207)) (node (node (lf 6375612439) (lf 837768495059386420) (lf 6375612439) (lf 6375612439)) (node (lf 12685107381) (lf 8191183109130111352846) (lf 12685107381) (lf 12685107381)) (node (lf 15101305051) (lf 846777889176649784) (lf 15101305051) (lf 15101305051)) (lf 3162383)) (node (node (lf 7046832169) (lf 9371909873022863589454) (lf 7046832169) (lf 7046832169)) (node (lf 13490512069) (lf 972858889278570516) (lf 13490512069) (lf 13490512069)) (lf 811075) (lf 3162439)))) (node (node (node (node (lf 1138823) (lf 3490135) (lf 1138823) (lf 1138823)) (node (lf 11745468587) (lf 1144031961552978006) (lf 11745468587) (lf 11745468587)) (node (lf 14698520779) (lf 6493974572352735019030) (lf 14698520779) (lf 14698520779)) (lf 16040648871)) (node (node (lf 3154255887) (lf 8926494832) (lf 3154255887) (lf 3154255887)) (node (lf 11879702697) (lf 5903633720499123699724) (lf 11879702697) (lf 11879702697)) (node (lf 101553901350691461164236816) (lf 846773497304154160) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 7584194609)) (node (node (lf 963870385950048390) (lf 819749698503360556) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 828762948696850582) (lf 5534689832924518449166) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 135804653068439) (lf 8117396144929766834212) (lf 135804653068439) (lf 135804653068439)) (lf 8389566525)) (node (node (lf 11208532131) (lf 963870383869182006) (lf 11208532131) (lf 11208532131)) (node (lf 12617973920) (lf 8117243013746342936596) (lf 12617973920) (lf 12617973920)) (node (lf 8523604055) (lf 936852081955291196) (lf 8523604055) (lf 8523604055)) (lf 3244321))) (node (node (node (lf 1351813) (lf 3375461) (lf 1351813) (lf 1351813)) (node (lf 90673421238059478307651620) (lf 125352647983204) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912724082829) (lf 7674638250666331865110) (lf 114912724082829) (lf 114912724082829)) (lf 893003)) (node (node (lf 2214731791) (lf 139646903238780) (lf 2214731791) (lf 2214731791)) (node (lf 12148170915) (lf 1044919785341386764) (lf 12148170915) (lf 12148170915)) (node (lf 1794259) (lf 990895282450038844) (lf 1794259) (lf 1794259)) (lf 111830139851395718072385586)) (node (node (lf 10805780629) (lf 1144008871808729132) (lf 10805780629) (lf 10805780629)) (node (lf 12416622761) (lf 8117243010447808053262) (lf 12416622761) (lf 12416622761)) (node (lf 14564384921) (lf 8117414160427787976742) (lf 14564384921) (lf 14564384921)) (lf 8523817073)) (node (node (lf 125906229502117) (lf 981886981670387770) (lf 125906229502117) (lf 125906229502117)) (node (lf 13758963909) (lf 7969714097152671875092) (lf 13758963909) (lf 13758963909)) (node (lf 1144037465621446862) (lf 990899676335603774) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 3244337))) (node (node (node (lf 1384593) (lf 3449251) (lf 1384593) (lf 1384593)) (node (lf 8707709976289488486540) (lf 138001058578488) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 52232238784527) (lf 936831191234363414) (lf 52232238784527) (lf 52232238784527)) (lf 2056395)) (node (node (lf 14027071633) (lf 837769590141796380) (lf 14027071633) (lf 14027071633)) (node (lf 93091568025198314593222676) (lf 7674638245168773726220) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14832836757) (lf 1044949473094860880) (lf 14832836757) (lf 14832836757)) (lf 8389566517)) (node (node (lf 33537319477261) (lf 927837189072076846) (lf 33537319477261) (lf 33537319477261)) (node (lf 1548349) (lf 720654009865863182) (lf 1548349) (lf 1548349)) (node (lf 9224371956933029675162) (lf 8191201142220318539824) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3547567)) (node (node (lf 12282290339) (lf 9371909871923351961676) (lf 12282290339) (lf 12282290339)) (node (lf 14430101703) (lf 7674674278363839266836) (lf 14430101703) (lf 14430101703)) (node (lf 123710025113761) (lf 8560289170271767347292) (lf 123710025113761) (lf 123710025113761)) (lf 3391803))) (node (node (node (lf 13624369291) (lf 3309953) (lf 13624369291) (lf 13624369291)) (node (lf 131403384938639) (lf 7674485122781442850828) (lf 131403384938639) (lf 131403384938639)) (node (lf 122609439694991) (lf 8560280124589605617686) (lf 122609439694991) (lf 122609439694991)) (lf 15906480301)) (node (node (lf 83417800140907063963435012) (lf 119854821228572) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 34638441930775) (lf 8560136003903971360780) (lf 34638441930775) (lf 34638441930775)) (node (lf 48934106488855) (lf 8560136014899087638560) (lf 48934106488855) (lf 48934106488855)) (lf 2023607)) (node (node (lf 4228046863) (lf 927840487606960180) (lf 4228046863) (lf 4228046863)) (node (lf 103916332548268) (lf 8117414147233648443406) (lf 103916332548268) (lf 103916332548268)) (node (lf 123160135155916) (lf 8560136028093227171896) (lf 123160135155916) (lf 123160135155916)) (lf 3277077)) (node (node (lf 12416524455) (lf 1008919573745631310) (lf 12416524455) (lf 12416524455)) (node (lf 14027399365) (lf 8117459186528457113620) (lf 14027399365) (lf 14027399365)) (lf 107598678076773038304280612) (lf 3342663)))) (node (node (node (node (lf 1335435) (lf 3277145) (lf 1335435) (lf 1335435)) (node (lf 11745452195) (lf 119855089844314) (lf 11745452195) (lf 11745452195)) (node (lf 13893197963) (lf 7969714098252183502870) (lf 13893197963) (lf 13893197963)) (lf 130857454583974)) (node (node (lf 5301985295) (lf 139646903238768) (lf 5301985295) (lf 5301985295)) (node (lf 797232803100295312) (lf 7305586270103599759372) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 123709085573265) (lf 999895884635029552) (lf 123709085573265) (lf 123709085573265)) (lf 7583965233)) (node (node (lf 3825410071) (lf 9371783753541599313964) (lf 3825410071) (lf 3825410071)) (node (lf 1107986675685179542) (lf 6936642382528994508814) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 9076770979996205891734) (lf 936838887815757860) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2089087)) (node (node (lf 801734203301724323) (lf 1026920778920919094) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 4765294659) (lf 846761402273595412) (lf 4765294659) (lf 4765294659)) (node (lf 140202833862875) (lf 1044938474622795836) (lf 140202833862875) (lf 140202833862875)) (lf 3162407))) (node (node (node (lf 319495) (lf 3359083) (lf 319495) (lf 319495)) (node (lf 97318390292645) (lf 1144039658134405220) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510062301325) (lf 6936804516513626652694) (lf 121510062301325) (lf 121510062301325)) (lf 909355)) (node (node (lf 3288473613) (lf 837764092583575580) (lf 3288473613) (lf 3288473613)) (node (lf 12282388627) (lf 7305631306099873546252) (lf 12282388627) (lf 12282388627)) (node (lf 14430134467) (lf 114359544709182) (lf 14430134467) (lf 14430134467)) (lf 2056439)) (node (node (lf 14563942553) (lf 6862999539014284247086) (lf 14563942553) (lf 14563942553)) (node (lf 94905178124558541550665770) (lf 792718206342397966) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1008925627905540248) (lf 8560262118987189125158) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 8389599329)) (node (node (lf 8412526040113556504708) (lf 102262903799866) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412634141899923931268) (lf 738671706910261268) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6510338137) (lf 999920069864292414) (lf 6510338137) (lf 6510338137)) (lf 3424565))) (node (node (node (lf 1646761) (lf 3391869) (lf 1646761) (lf 1646761)) (node (lf 34637904994343) (lf 138003474497628) (lf 34637904994343) (lf 34637904994343)) (node (lf 100949364644900102929465414) (lf 8117450180428713984022) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 7584194661)) (node (node (lf 10134659219) (lf 102262903357468) (lf 10134659219) (lf 10134659219)) (node (lf 101716973625493) (lf 6936804511016068513804) (lf 101716973625493) (lf 101716973625493)) (node (lf 16443482309) (lf 1044956070164627548) (lf 16443482309) (lf 16443482309)) (lf 2007221)) (node (node (lf 51129237020685) (lf 95665834033198) (lf 51129237020685) (lf 51129237020685)) (node (lf 33539064438813) (lf 738668408375377934) (lf 33539064438813) (lf 33539064438813)) (node (lf 1810525) (lf 990888681219276848) (lf 1810525) (lf 1810525)) (lf 3227913)) (node (node (lf 2751782949) (lf 112158508449868) (lf 2751782949) (lf 2751782949)) (node (lf 5436416071) (lf 8560117993903508357140) (lf 5436416071) (lf 5436416071)) (lf 123709622460577) (lf 3522875))) (node (node (node (lf 42334217805837) (lf 94565516541959) (lf 42334217805837) (lf 42334217805837)) (node (lf 1071953480082866318) (lf 693635715870916620) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 8781650092566125297862) (lf 87971265495072) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 7584211023)) (node (node (lf 12147957909) (lf 8053981212) (lf 12147957909) (lf 12147957909)) (node (lf 93696104730989123407855654) (lf 1044912086343729164) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511432038939215151126) (lf 1044923081460006944) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 8121032793)) (node (node (lf 1288081174635479062) (lf 98964368916532) (lf 1288081174635479062) (lf 1288081174635479062)) (node (lf 4228341807) (lf 990869989521604622) (lf 4228341807) (lf 4228341807)) (node (lf 53332690001999) (lf 999900278654746680) (lf 53332690001999) (lf 53332690001999)) (lf 3211543)) (node (node (lf 15637749925) (lf 113258020143182) (lf 15637749925) (lf 15637749925)) (node (lf 15638077641) (lf 8191327227616722354196) (lf 15638077641) (lf 15638077641)) (lf 134705812644037) (lf 3408207))))) (node (node (node (node (node (lf 548869) (lf 3211601) (lf 548869) (lf 548869)) (node (lf 3154485291) (lf 9371927891819419615318) (lf 3154485291) (lf 3154485291)) (node (lf 5302214723) (lf 792718206879268886) (lf 5302214723) (lf 5302214723)) (lf 1099005867796758692)) (node (node (lf 112711552868493) (lf 113258758275150) (lf 112711552868493) (lf 112711552868493)) (node (lf 11215841098488869093392) (lf 666609714825691148) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8781650092016033906830) (lf 1044923084815794208) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 2089199)) (node (node (lf 84023517546404981246148614) (lf 139646433460252) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101717107957927) (lf 8191291194421656813580) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804653084887) (lf 6936723459416915230756) (lf 135804653084887) (lf 135804653084887)) (lf 1040507)) (node (node (lf 2214830097) (lf 837769594302578742) (lf 2214830097) (lf 2214830097)) (node (lf 8523341879) (lf 8117540248023215046670) (lf 8523341879) (lf 8523341879)) (node (lf 69825364451415) (lf 8191327247407931654200) (lf 69825364451415) (lf 69825364451415)) (lf 3522845))) (node (node (node (lf 7158066364012550996100) (lf 3440987) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6862972516324592599178) (lf 123153356292192) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 51132727140421) (lf 6936723451720333836310) (lf 51132727140421) (lf 51132727140421)) (lf 62129454227529)) (node (node (lf 783705509597364358) (lf 8322482183) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 3959873587) (lf 828747003227209740) (lf 3959873587) (lf 3959873587)) (node (lf 1008921229187940496) (lf 999900282681540664) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 1007735)) (node (node (lf 3825475609) (lf 9371909854331165917228) (lf 3825475609) (lf 3825475609)) (node (lf 11511025036863824265240) (lf 8191020979543525720078) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 12691792317210438467608) (lf 6936768496512700645414) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 140204511772910)) (node (node (lf 55528894341157) (lf 1144014369366933558) (lf 55528894341157) (lf 55528894341157)) (node (lf 945866985711370435) (lf 999883789604470804) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 140202699612375) (lf 8560226102284798001212) (lf 140202699612375) (lf 140202699612375)) (lf 3522861))) (node (node (node (lf 1630343) (lf 3482023) (lf 1630343) (lf 1630343)) (node (lf 103915728511117) (lf 675616916563476492) (lf 103915728511117) (lf 103915728511117)) (node (lf 8707800064226900869260) (lf 8560117995003019984918) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1958125)) (node (node (lf 10805715087) (lf 95665028186140) (lf 10805715087) (lf 10805715087)) (node (lf 33538930286629) (lf 6936714439023520940044) (lf 33538930286629) (lf 33538930286629)) (node (lf 14564352197) (lf 936856484968005700) (lf 14564352197) (lf 14564352197)) (lf 1728691)) (node (node (lf 119857170497674) (lf 819750798014988334) (lf 119857170497674) (lf 119857170497674)) (node (lf 103916399648923) (lf 972862191437545486) (lf 103916399648923) (lf 103916399648923)) (node (lf 12765696388745191374922) (lf 8191183127821809025072) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 3162371)) (node (node (lf 10846892702916925472774) (lf 7896134317226884448332) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 12027664485213765386246) (lf 747678906165018644) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 6510288929) (lf 8117540278809540624454) (lf 6510288929) (lf 6510288929)) (lf 3506487))) (node (node (node (lf 10403029131) (lf 3383707) (lf 10403029131) (lf 10403029131)) (node (lf 61026049777679) (lf 5534662810227242549260) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912858300559) (lf 8191246163922941165590) (lf 114912858300559) (lf 114912858300559)) (lf 7315693645)) (node (node (lf 12013723795) (lf 113257214492700) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424759956) (lf 8117396131735627300876) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098999269854691476) (lf 792721499508572192) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 8523800663)) (node (node (lf 10478164998020038557708) (lf 9371765743541136310324) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 68723570810909) (lf 792711603903922190) (lf 68723570810909) (lf 68723570810909)) (node (lf 68725987057693) (lf 8191345257408394657840) (lf 68725987057693) (lf 68725987057693)) (lf 3244301)) (node (node (lf 3825541157) (lf 8043744299713359953998) (lf 3825541157) (lf 3825541157)) (node (lf 5973352521) (lf 8191201126827155750932) (lf 5973352521) (lf 5973352521)) (lf 1013431976446263456) (lf 3195205)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359063) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3959808043) (lf 117656066588758) (lf 3959808043) (lf 3959808043)) (node (lf 6107521035) (lf 972862191974416406) (lf 6107521035) (lf 6107521035)) (lf 16577798343)) (node (node (lf 918828891447050372) (lf 8053981191) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 97318524526761) (lf 8117234002149041668108) (lf 97318524526761) (lf 97318524526761)) (node (lf 101553310987325458780586000) (lf 91269800378406) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 17114718383)) (node (node (lf 963853893275631750) (lf 810742499248603180) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 135802102669463) (lf 8191345237617185357836) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804250415255) (lf 8191147092427720228900) (lf 135804250415255) (lf 135804250415255)) (lf 2056411)) (node (node (lf 15100813457) (lf 9371864823832450269238) (lf 15100813457) (lf 15100813457)) (node (lf 12685025441) (lf 675621312126959636) (lf 12685025441) (lf 12685025441)) (node (lf 8523604059) (lf 8560289150480558047288) (lf 8523604059) (lf 8523604059)) (lf 3490079))) (node (node (node (lf 565253) (lf 3342685) (lf 565253) (lf 565253)) (node (lf 33538393350157) (lf 1144037459111116896) (lf 33538393350157) (lf 33538393350157)) (node (lf 100344827939109294114947140) (lf 6789194535126662774806) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 128108407095464)) (node (node (lf 927837190347636870) (lf 139646433427463) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 3959840787) (lf 972862191303327756) (lf 3959840787) (lf 3959840787)) (node (lf 6107586627) (lf 891816090647707708) (lf 6107586627) (lf 6107586627)) (lf 811091)) (node (node (lf 10805780631) (lf 1026915281362780204) (lf 10805780631) (lf 10805780631)) (node (lf 101717107974313) (lf 6493929531958414721038) (lf 101717107974313) (lf 101717107974313)) (node (lf 12691900407449987383320) (lf 8117396146029278461990) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 8523849849)) (node (node (lf 125905692565667) (lf 927843786141843514) (lf 125905692565667) (lf 125905692565667)) (node (lf 11953940561512800755716) (lf 720657308400746516) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1008928926708973774) (lf 8191345264005464424508) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3522863))) (node (node (node (lf 598057) (lf 3424627) (lf 598057) (lf 598057)) (node (lf 6936768500368374268044) (lf 1130524462816133142) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1695823) (lf 7969840199041750106134) (lf 1695823) (lf 1695823)) (lf 2056431)) (node (node (lf 11879456909) (lf 98963563118620) (lf 11879456909) (lf 11879456909)) (node (lf 93091568025198314593337380) (lf 6936723446222775697420) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14161584277) (lf 972891879056801872) (lf 14161584277) (lf 14161584277)) (lf 8121131109)) (node (node (lf 18143888187405) (lf 837765196524503086) (lf 18143888187405) (lf 18143888187405)) (node (lf 1126003273486385306) (lf 6051252710184853962766) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 122610245066907) (lf 7674692308155511570480) (lf 122610245066907) (lf 122610245066907)) (lf 3326211)) (node (node (lf 100617059377319) (lf 963882477960216652) (lf 100617059377319) (lf 100617059377319)) (node (lf 14430052551) (lf 8191147083631627206676) (lf 14430052551) (lf 14430052551)) (node (lf 123710025212065) (lf 8560280156475442823248) (lf 123710025212065) (lf 123710025212065)) (lf 3277113))) (node (node (node (lf 11476787339) (lf 3506559) (lf 11476787339) (lf 11476787339)) (node (lf 97318524510351) (lf 6493893502061884063756) (lf 97318524510351) (lf 97318524510351)) (node (lf 122609573945487) (lf 8117540252421261557782) (lf 122609573945487) (lf 122609573945487)) (lf 7315497005)) (node (node (lf 7748434236364146507923) (lf 117655797940252) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499191) (lf 7969840193544191967244) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 846764695037116448) (lf 1761367) (lf 1761367)) (lf 17114783959)) (node (node (lf 4228128783) (lf 9371783757939645825076) (lf 4228128783) (lf 4228128783)) (node (lf 12685107373) (lf 846754799432466446) (lf 12685107373) (lf 12685107373)) (node (lf 123709890977997) (lf 7674692312553558081592) (lf 123709890977997) (lf 123709890977997)) (lf 3244303)) (node (node (lf 7046897705) (lf 981897975981359182) (lf 7046897705) (lf 7046897705)) (node (lf 14027399367) (lf 990873288056487956) (lf 14027399367) (lf 14027399367)) (lf 1876069) (lf 3211591)))) (node (node (node (node (lf 1204359) (lf 3178841) (lf 1204359) (lf 1204359)) (node (lf 11611234467) (lf 1144031961553010774) (lf 11611234467) (lf 11611234467)) (node (lf 13758980235) (lf 6789122477532624715798) (lf 13758980235) (lf 13758980235)) (lf 16577519783)) (node (node (lf 5301739535) (lf 8322416647) (lf 5301739535) (lf 5301739535)) (node (lf 11879702673) (lf 6493929530858903093260) (lf 11879702673) (lf 11879702673)) (node (lf 123709085573325) (lf 96767358517296) (lf 123709085573325) (lf 123709085573325)) (lf 7584161873)) (node (node (lf 1253401) (lf 837764096207568940) (lf 1253401) (lf 1253401)) (node (lf 1107986675685277862) (lf 693635716005134350) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 9076798002144061571270) (lf 846766894060372004) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 8389501021)) (node (node (lf 11476967587) (lf 963870384137617462) (lf 11476967587) (lf 11476967587)) (node (lf 12617908384) (lf 8191029990041315360788) (lf 12617908384) (lf 12617908384)) (node (lf 8523604047) (lf 972880879511126076) (lf 8523604047) (lf 8523604047)) (lf 3195173))) (node (node (node (lf 1613957) (lf 3424613) (lf 1613957) (lf 1613957)) (node (lf 90673421238059478307651596) (lf 1144039658134306916) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 121510062301381) (lf 8117360108436166410262) (lf 121510062301381) (lf 121510062301381)) (lf 892971)) (node (node (lf 3288473615) (lf 139646433460231) (lf 3288473615) (lf 3288473615)) (node (lf 12148170899) (lf 6789122472035066576908) (lf 12148170899) (lf 12148170899)) (node (lf 1728707) (lf 999902481704796220) (lf 1728707) (lf 1728707)) (lf 2023669)) (node (node (lf 12416393365) (lf 94566322470956) (lf 12416393365) (lf 12416393365)) (node (lf 12416622745) (lf 8191029986742780477454) (lf 12416622745) (lf 12416622745)) (node (lf 123709622509721) (lf 936839987327385638) (lf 123709622509721) (lf 123709622509721)) (lf 8523817057)) (node (node (lf 6641602578041397330052) (lf 1008908578629353530) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 125907840344261) (lf 8117288049742616723476) (lf 125907840344261) (lf 125907840344261)) (node (lf 1144036915530088654) (lf 990906273405468734) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3260721))) (node (node (node (lf 1646737) (lf 3187075) (lf 1646737) (lf 1646737)) (node (lf 8707709974640019669132) (lf 16845586494) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 43435743043599) (lf 990874387568115734) (lf 43435743043599) (lf 43435743043599)) (lf 2056363)) (node (node (lf 14027202705) (lf 1144014369366392860) (lf 14027202705) (lf 14027202705)) (node (lf 101716973740197) (lf 7969786150348663422988) (lf 101716973740197) (lf 101716973740197)) (node (lf 16443449541) (lf 990910675612827736) (lf 16443449541) (lf 16443449541)) (lf 7852564533)) (node (node (lf 51129505521677) (lf 9371873826633658515502) (lf 51129505521677) (lf 51129505521677)) (node (lf 33539064504365) (lf 7674566188674247294990) (lf 33539064504365) (lf 33539064504365)) (node (lf 9224371956933029609626) (lf 8560136023695180660784) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3383707)) (node (node (lf 12282355879) (lf 981896877006602316) (lf 12282355879) (lf 12282355879)) (node (lf 7896134315035445444742) (lf 7969822183543728963604) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 123709890961617) (lf 3440955))) (node (node (node (lf 7453250302387237781643) (lf 7516422151) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 792729753094504590) (lf 7969633027961332547596) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 122609439662223) (lf 8560289131788860375062) (lf 122609439662223) (lf 122609439662223)) (lf 130307430383788)) (node (node (lf 10182728842672787832836) (lf 119855089664028) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 65425170178103) (lf 936825693676224524) (lf 65425170178103) (lf 65425170178103)) (node (lf 47834326425623) (lf 936836688792502304) (lf 47834326425623) (lf 47834326425623)) (lf 16577650871)) (node (node (lf 6375530511) (lf 981883683135504436) (lf 6375530511) (lf 6375530511)) (node (lf 34638576148527) (lf 8191201123528620867598) (lf 34638576148527) (lf 34638576148527)) (node (lf 1826911) (lf 936849882932035640) (lf 1826911) (lf 1826911)) (lf 3293461)) (node (node (lf 15637749927) (lf 113257751642190) (lf 15637749927) (lf 15637749927)) (node (lf 14564270277) (lf 7969930269934786052116) (lf 14564270277) (lf 14564270277)) (lf 107598678076771388835266596) (lf 3375437)))) (node (node (node (node (lf 1597579) (lf 3293529) (lf 1597579) (lf 1597579)) (node (lf 12550791339) (lf 1144034160576168026) (lf 12550791339) (lf 12550791339)) (node (lf 14698504387) (lf 8117288050842128351254) (lf 14698504387) (lf 14698504387)) (lf 135255501095078)) (node (node (lf 81605370723237347941498886) (lf 139646433361927) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 3691421747) (lf 8117243009348296425484) (lf 3691421747) (lf 3691421747)) (node (lf 123709085556937) (lf 1044931880908816432) (lf 123709085556937) (lf 123709085556937)) (lf 111225344864161882050265136)) (node (node (lf 5972893719) (lf 918828889500385324) (lf 5972893719) (lf 5972893719)) (node (lf 1107986125593821334) (lf 666610814337318926) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9076798002144061472918) (lf 990882084149510180) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 8523800687)) (node (node (lf 1351717) (lf 100063612108854) (lf 1351717) (lf 1351717)) (node (lf 13356277955) (lf 84672327958548) (lf 13356277955) (lf 13356277955)) (node (lf 123710025162959) (lf 7969885255928744820796) (lf 123710025162959) (lf 123710025162959)) (lf 3309863))) (node (node (node (lf 581639) (lf 3457387) (lf 581639) (lf 581639)) (node (lf 103915460059301) (lf 8322482288) (lf 103915460059301) (lf 103915460059301)) (node (lf 130306155323533) (lf 828744798969462806) (lf 130306155323533) (lf 130306155323533)) (lf 811083)) (node (node (lf 5435957261) (lf 94565516541980) (lf 5435957261) (lf 5435957261)) (node (lf 12550824099) (lf 7969714092754625363980) (lf 12550824099) (lf 12550824099)) (node (lf 14430134419) (lf 118757591285822) (lf 14430134419) (lf 14430134419)) (lf 2023635)) (node (node (lf 14564139161) (lf 810743597954924590) (lf 14564139161) (lf 14564139161)) (node (lf 11585104751533025091634) (lf 828747003361427470) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1794139) (lf 6936804530807277813808) (lf 1794139) (lf 1794139)) (lf 8389533793)) (node (node (lf 8412526040113757855876) (lf 1144016568390123578) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1630279) (lf 7231862348601457147924) (lf 1630279) (lf 1630279)) (node (lf 53332555800657) (lf 1044956066809086014) (lf 53332555800657) (lf 53332555800657)) (lf 3473717))) (node (node (node (lf 7379454317793767374980) (lf 3416479) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 26941189316623) (lf 138003608715358) (lf 26941189316623) (lf 26941189316623)) (node (lf 100949364644900102929465358) (lf 8191237156723686408214) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 8389533805)) (node (node (lf 10403094675) (lf 1144016568389681180) (lf 10403094675) (lf 10403094675)) (node (lf 134702591025317) (lf 828739301411323916) (lf 134702591025317) (lf 134702591025317)) (node (lf 14832672917) (lf 1044957169676255326) (lf 14832672917) (lf 14832672917)) (lf 2023543)) (node (node (lf 51131384569877) (lf 1144009971320356910) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570860077) (lf 8191093037137563779086) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332555816989) (lf 999895880608235568) (lf 53332555816989) (lf 53332555816989)) (lf 3260681)) (node (node (lf 3288670247) (lf 1144026463994773580) (lf 3288670247) (lf 3288670247)) (node (lf 5973286983) (lf 846758097967349780) (lf 5973286983) (lf 5973286983)) (lf 1013431976714764496) (lf 3309885))) (node (node (node (lf 80999653353768227677749252) (lf 95665028186119) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1071953480082833550) (lf 5903624713299868942348) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 8191291231262545068174) (lf 936836693758705696) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 7584210991)) (node (node (lf 810731505810817156) (lf 8322416668) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 93696104730989123407855638) (lf 8191237151226128269324) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215052822) (lf 8117459193125526880288) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 8121032761)) (node (node (lf 1288081174635479054) (lf 1144013269855240244) (lf 1288081174635479054) (lf 1288081174635479054)) (node (lf 69823216705583) (lf 999877188910563342) (lf 69823216705583) (lf 69823216705583)) (node (lf 6510338135) (lf 1044936275599540280) (lf 6510338135) (lf 6510338135)) (lf 3277079)) (node (node (lf 12416589993) (lf 1144027563506466894) (lf 12416589993) (lf 12416589993)) (node (lf 15638143177) (lf 8191345242015231868948) (lf 15638143177) (lf 15638143177)) (lf 134705812644005) (lf 3440975))))) (node (node (node (node (node (lf 548875) (lf 3244369) (lf 548875) (lf 548875)) (node (lf 3020251171) (lf 1008923971792142422) (lf 3020251171) (lf 3020251171)) (node (lf 6107553867) (lf 846761402407813142) (lf 6107553867) (lf 6107553867)) (lf 1099008066820014244)) (node (node (lf 774698310208405636) (lf 125351842578439) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11216124826914795126800) (lf 7231790286609372577804) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1712209) (lf 846766900234387492) (lf 1712209) (lf 1712209)) (lf 1958095)) (node (node (lf 118209782161559) (lf 783720900679024684) (lf 118209782161559) (lf 118209782161559)) (node (lf 101717107957911) (lf 8560226075896518934540) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610110881943) (lf 6936768495413189017636) (lf 122610110881943) (lf 122610110881943)) (lf 1007707)) (node (node (lf 6509830173) (lf 837769594571014198) (lf 6509830173) (lf 6509830173)) (node (lf 8523341871) (lf 8191345238716696985614) (lf 8523341871) (lf 8523341871)) (node (lf 6376087639) (lf 8560262128882793775160) (lf 6376087639) (lf 6376087639)) (lf 3408159))) (node (node (node (lf 106501) (lf 3473755) (lf 106501) (lf 106501)) (node (lf 1417261) (lf 123153624727648) (lf 1417261) (lf 1417261)) (node (lf 44535388872717) (lf 7674593214670058078230) (lf 44535388872717) (lf 44535388872717)) (lf 62129454227497)) (node (node (lf 927820697673220230) (lf 9060712568) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 3691405347) (lf 846761401736724492) (lf 3691405347) (lf 3691405347)) (node (lf 6107619411) (lf 1044936278955327544) (lf 6107619411) (lf 6107619411)) (lf 974947)) (node (node (lf 5972959257) (lf 981879285088993324) (lf 5972959257) (lf 5972959257)) (node (lf 11511308765289750265880) (lf 693636815516778510) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 12691900407449987498008) (lf 8191147093527231856678) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 140204511772894)) (node (node (lf 88253503491431971867082756) (lf 1144014369366966326) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1613893) (lf 1044919785878257684) (lf 1613893) (lf 1613893)) (node (lf 140202699612367) (lf 8117540273311982485564) (lf 140202699612367) (lf 140202699612367)) (lf 3408175))) (node (node (node (lf 335889) (lf 3506545) (lf 335889) (lf 335889)) (node (lf 103915460010125) (lf 137999045214222) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854109071898132620) (lf 846759197478977558) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2056429)) (node (node (lf 11879456911) (lf 95665565057052) (lf 11879456911) (lf 11879456911)) (node (lf 33538930286613) (lf 738667308863750156) (lf 33538930286613) (lf 33538930286613)) (node (lf 14564352149) (lf 990899680496549956) (lf 14564352149) (lf 14564352149)) (lf 1126035163149123762)) (node (node (lf 119859250946194) (lf 9371765740242601426990) (lf 119859250946194) (lf 119859250946194)) (node (lf 103916399583387) (lf 990876589947060238) (lf 103916399583387) (lf 103916399583387)) (node (lf 12765696389844703002698) (lf 846773491130138672) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3195139)) (node (node (lf 10846928731713944436742) (lf 927853680941187148) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 12027664488512367419398) (lf 6936768486617095995412) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 6510223393) (lf 8191345269503022563398) (lf 6510223393) (lf 6510223393)) (lf 3178809))) (node (node (node (lf 11476770955) (lf 3408255) (lf 11476770955) (lf 11476770955)) (node (lf 91277957943850287122169894) (lf 693632417335984140) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 122609573945543) (lf 8117504223624242528278) (lf 122609573945543) (lf 122609573945543)) (lf 7315693613)) (node (node (lf 14161207443) (lf 113257751363612) (lf 14161207443) (lf 14161207443)) (node (lf 9002839869819446395028) (lf 8191183108030599725068) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1098997070428668052) (lf 828750296527601696) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 8523800631)) (node (node (lf 2214780943) (lf 7600896326860307644468) (lf 2214780943) (lf 2214780943)) (node (lf 68723570745373) (lf 8191147080333092323342) (lf 68723570745373) (lf 68723570745373)) (node (lf 68725718491165) (lf 8560280138883256778800) (lf 68725718491165) (lf 68725718491165)) (lf 3260685)) (node (node (lf 7046766629) (lf 963883577471844430) (lf 7046766629) (lf 7046766629)) (node (lf 7047094345) (lf 8560136008302017871892) (lf 7047094345) (lf 7047094345)) (lf 1013430876934635680) (lf 3260741)))) (node (node (node (node (lf 1204357) (lf 3408215) (lf 1204357) (lf 1204357)) (node (lf 3959775267) (lf 1144031961552912470) (lf 3959775267) (lf 3959775267)) (node (lf 13893214411) (lf 990876590483931158) (lf 13893214411) (lf 13893214411)) (lf 16577798311)) (node (node (lf 918828891648401540) (lf 9060679792) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11879702701) (lf 8191020978444014092300) (lf 11879702701) (lf 11879702701)) (node (lf 101553901283135817486237712) (lf 990883187822133286) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 16040714415)) (node (node (lf 7896026202252887867526) (lf 9371756731943835041836) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 100617327796375) (lf 8560280119092047478796) (lf 100617327796375) (lf 100617327796375)) (node (lf 122609976631447) (lf 828752495550857252) (lf 122609976631447) (lf 122609976631447)) (lf 2056379)) (node (node (lf 123156108083344) (lf 927841587118587958) (lf 123156108083344) (lf 123156108083344)) (node (lf 12416589985) (lf 7674521155976508391444) (lf 12416589985) (lf 12416589985)) (node (lf 69825364418639) (lf 882808885621538876) (lf 69825364418639) (lf 69825364418639)) (lf 3522847))) (node (node (node (lf 1155205) (lf 3318163) (lf 1155205) (lf 1155205)) (node (lf 33538124849165) (lf 1144037459111149664) (lf 33538124849165) (lf 33538124849165)) (node (lf 100344827939109294114947084) (lf 6936768487716607623190) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 909421)) (node (node (lf 1187857) (lf 139647037456504) (lf 1187857) (lf 1187857)) (node (lf 12282405043) (lf 990876589812842508) (lf 12282405043) (lf 12282405043)) (node (lf 6107586579) (lf 936852086921494588) (lf 6107586579) (lf 6107586579)) (lf 811059)) (node (node (lf 12416393367) (lf 94566053969964) (lf 12416393367) (lf 12416393367)) (node (lf 12416639145) (lf 6789077437138304417806) (lf 12416639145) (lf 12416639145)) (node (lf 15101272279) (lf 8560118003799113007142) (lf 15101272279) (lf 15101272279)) (lf 8523849841)) (node (node (lf 125906229436579) (lf 963872582355566650) (lf 125906229436579) (lf 125906229436579)) (node (lf 13758931139) (lf 7305631310497920057364) (lf 13758931139) (lf 13758931139)) (node (lf 1144037465621479638) (lf 8560280145480326545468) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3178801))) (node (node (node (lf 79791760605869320014184452) (lf 3506547) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 8707709976289488486564) (lf 1130525562327777302) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 52232238784583) (lf 8117414151631694954518) (lf 52232238784583) (lf 52232238784583)) (lf 1958091)) (node (node (lf 14026940557) (lf 98964368424988) (lf 14026940557) (lf 14026940557)) (node (lf 93091568025198314593337364) (lf 6789194529629104635916) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14832836805) (lf 990906277566316624) (lf 14832836805) (lf 14832836805)) (lf 8121131061)) (node (node (lf 33537319477269) (lf 9371783754641110941742) (lf 33537319477269) (lf 33537319477269)) (node (lf 9224218816401005428890) (lf 6493974567954688507918) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 122610245001371) (lf 7969840213335401267248) (lf 122610245001371) (lf 122610245001371)) (lf 3416479)) (node (node (lf 100617059360931) (lf 963882478497087564) (lf 100617059360931) (lf 100617059360931)) (node (lf 118211393151171) (lf 8560081965106489327636) (lf 118211393151171) (lf 118211393151171)) (node (lf 123710025179345) (lf 8560289163674697580624) (lf 123710025179345) (lf 123710025179345)) (lf 3309881))) (node (node (node (lf 13624270987) (lf 3539327) (lf 13624270987) (lf 13624270987)) (node (lf 97318524477583) (lf 6936615359831718608908) (lf 97318524477583) (lf 97318524477583)) (node (lf 131405666967695) (lf 8560262110191096102934) (lf 131405666967695) (lf 131405666967695)) (lf 15906676941)) (node (node (lf 1220629) (lf 117656066375708) (lf 1220629) (lf 1220629)) (node (lf 34638441930803) (lf 8117414146134136815628) (lf 34638441930803) (lf 34638441930803)) (node (lf 52232775721031) (lf 8117414157129253093408) (lf 52232775721031) (lf 52232775721031)) (lf 17114783927)) (node (node (lf 6375612431) (lf 9371864822732938641460) (lf 6375612431) (lf 6375612431)) (node (lf 103916399665325) (lf 7674692289463813898254) (lf 103916399665325) (lf 103916399665325)) (node (lf 14832853197) (lf 7969840217733447778360) (lf 14832853197) (lf 14832853197)) (lf 3178773)) (node (node (lf 11342766245) (lf 981897976786665550) (lf 11342766245) (lf 11342766245)) (node (lf 14564270279) (lf 999880487445446676) (lf 14564270279) (lf 14564270279)) (lf 57731139018789) (lf 3227975)))) (node (node (node (node (lf 1597575) (lf 3211609) (lf 1597575) (lf 1597575)) (node (lf 12550774955) (lf 1008926170815397978) (lf 12550774955) (lf 12550774955)) (node (lf 13893198019) (lf 6936696430122569564182) (lf 13893198019) (lf 13893198019)) (lf 135255904026822)) (node (node (lf 3154239499) (lf 9060712560) (lf 3154239499) (lf 3154239499)) (node (lf 11879686313) (lf 6936651388628737638412) (lf 11879686313) (lf 11879686313)) (node (lf 114912858316945) (lf 936845489851727920) (lf 114912858316945) (lf 114912858316945)) (lf 7584161841)) (node (node (lf 1677910037) (lf 837764096744439852) (lf 1677910037) (lf 1677910037)) (node (lf 1107986675685277846) (lf 5903624714399380570126) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 8191327264458147414166) (lf 7674692301558441803812) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 8389369917)) (node (node (lf 12013838499) (lf 981884782647132214) (lf 12013838499) (lf 12013838499)) (node (lf 12349472928) (lf 720660612706992148) (lf 12349472928) (lf 12349472928)) (node (lf 123710025195735) (lf 990895278289043516) (lf 123710025195735) (lf 123710025195735)) (lf 3227941))) (node (node (node (lf 122887) (lf 3457381) (lf 122887) (lf 122887)) (node (lf 90673421238057828838834188) (lf 125352648048740) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130306155323589) (lf 8191147084731138834454) (lf 130306155323589) (lf 130306155323589)) (lf 909411)) (node (node (lf 5435957263) (lf 139647037456508) (lf 5435957263) (lf 5435957263)) (node (lf 12550856883) (lf 6936696424625011425292) (lf 12550856883) (lf 12550856883)) (node (lf 1728659) (lf 1044938477978583100) (lf 1728659) (lf 1728659)) (lf 2007251)) (node (node (lf 14563877013) (lf 1144008871808794668) (lf 14563877013) (lf 14563877013)) (node (lf 833265998702641304) (lf 8559964868217642598414) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 15101272265) (lf 990883183661137958) (lf 15101272265) (lf 15101272265)) (lf 8523751521)) (node (node (lf 8412490009117514285188) (lf 1026922977944174650) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15369576645) (lf 8191075026037589147668) (lf 15369576645) (lf 15369576645)) (node (lf 1843297) (lf 990910671452045374) (lf 1843297) (lf 1843297)) (lf 3309873))) (node (node (node (lf 1384601) (lf 3219847) (lf 1384601) (lf 1384601)) (node (lf 8707709976289488437388) (lf 138002669191248) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 52232104501263) (lf 999881586957074454) (lf 52232104501263) (lf 52232104501263)) (lf 1663147)) (node (node (lf 1204243) (lf 102262098051100) (lf 1204243) (lf 1204243)) (node (lf 99517816152213) (lf 8191147079233580695564) (lf 99517816152213) (lf 99517816152213)) (node (lf 14564237461) (lf 999917874867585112) (lf 14564237461) (lf 14564237461)) (lf 2007269)) (node (node (lf 51131384602653) (lf 981880384600621102) (lf 51131384602653) (lf 51131384602653)) (node (lf 33539064504349) (lf 8117288046444081840142) (lf 33539064504349) (lf 33539064504349)) (node (lf 9224362949183415074970) (lf 891809487940730928) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3178761)) (node (node (lf 6715398561535624495238) (lf 9371927886321861476428) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1646665) (lf 8117396136133673811988) (lf 1646665) (lf 1646665)) (lf 123709890961569) (lf 3473723))) (node (node (node (lf 1155085) (lf 918828887084204039) (lf 1155085) (lf 1155085)) (node (lf 1071953480082866342) (lf 8117206980551277395980) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 131405532684431) (lf 828750302701617184) (lf 131405532684431) (lf 131405532684431)) (lf 1957999)) (node (node (lf 10182836929063844724740) (lf 123152819290140) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 31339772698647) (lf 990868890009976844) (lf 31339772698647) (lf 31339772698647)) (node (lf 52232641372183) (lf 990879885126254624) (lf 52232641372183) (lf 52232641372183)) (lf 8121147481)) (node (node (lf 6375858199) (lf 9371927873127721943092) (lf 6375858199) (lf 6375858199)) (node (lf 4228341815) (lf 8560136005003482988558) (lf 4228341815) (lf 4228341815)) (node (lf 53332690034775) (lf 972878680487870520) (lf 53332690034775) (lf 53332690034775)) (lf 3326229)) (node (node (lf 11879653541) (lf 113258020077646) (lf 11879653541) (lf 11879653541)) (node (lf 15638012101) (lf 8560226080294565445652) (lf 15638012101) (lf 15638012101)) (lf 130307766132933) (lf 3457357)))) (node (node (node (node (lf 1335443) (lf 3342681) (lf 1335443) (lf 1335443)) (node (lf 11745452171) (lf 119855089909850) (lf 11745452171) (lf 11745452171)) (node (lf 14698504331) (lf 6936714444521079078934) (lf 14698504331) (lf 14698504331)) (lf 135255903748262)) (node (node (lf 96216999387275) (lf 139647037456496) (lf 96216999387275) (lf 96216999387275)) (node (lf 3959857203) (lf 8191029985643268849676) (lf 3959857203) (lf 3959857203)) (node (lf 123709085556881) (lf 846777895350665272) (lf 123709085556881) (lf 123709085556881)) (lf 958563)) (node (node (lf 2214797333) (lf 918828890305691692) (lf 2214797333) (lf 2214797333)) (node (lf 1515577) (lf 7674512145478718750734) (lf 1515577) (lf 1515577)) (node (lf 9076798001593970114710) (lf 999889283538468900) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8523604031)) (node (node (lf 55528894275619) (lf 100063880544310) (lf 55528894275619) (lf 55528894275619)) (node (lf 13624713411) (lf 936833394821169172) (lf 13624713411) (lf 13624713411)) (node (lf 140202833862871) (lf 8117459208518689669180) (lf 140202833862871) (lf 140202833862871)) (lf 3375405))) (node (node (node (lf 1171591) (lf 3539307) (lf 1171591) (lf 1171591)) (node (lf 95119232770189) (lf 139646433427568) (lf 95119232770189) (lf 95119232770189)) (node (lf 121509793800333) (lf 7674674279463350894614) (lf 121509793800333) (lf 121509793800333)) (lf 811051)) (node (node (lf 5436088337) (lf 94566321848348) (lf 5436088337) (lf 5436088337)) (node (lf 12550824083) (lf 8117288045344570212364) (lf 12550824083) (lf 12550824083)) (node (lf 14698569923) (lf 120956614574142) (lf 14698569923) (lf 14698569923)) (lf 2023603)) (node (node (lf 120409073868947) (lf 810743598760230958) (lf 120409073868947) (lf 120409073868947)) (node (lf 11585104751533025091626) (lf 846761401870942222) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 104576584825608357357961290) (lf 828759092620623920) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 8121098337)) (node (node (lf 1368103) (lf 102262903865402) (lf 1368103) (lf 1368103)) (node (lf 47834058006599) (lf 7674584206371291693076) (lf 47834058006599) (lf 47834058006599)) (node (lf 6510321697) (lf 8191291225207982391364) (lf 6510321697) (lf 6510321697)) (lf 3359031))) (node (node (node (lf 1138699) (lf 3473789) (lf 1138699) (lf 1138699)) (node (lf 34637904994319) (lf 1130506872374657072) (lf 34637904994319) (lf 34637904994319)) (node (lf 100949364644900102929432590) (lf 8560172038198548529174) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 7584194637)) (node (node (lf 12013707411) (lf 112157702848540) (lf 12013707411) (lf 12013707411)) (node (lf 103915996881045) (lf 7231952416195958210572) (lf 103915996881045) (lf 103915996881045)) (node (lf 16443285653) (lf 738678303980027936) (lf 16443285653) (lf 16443285653)) (lf 8523817079)) (node (node (lf 51131384569869) (lf 95665834098734) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570860061) (lf 6936723447322287325198) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725718605901) (lf 8117504237917893689392) (lf 68725718605901) (lf 68725718605901)) (lf 3293449)) (node (node (lf 3825541159) (lf 112158508515404) (lf 3825541159) (lf 3825541159)) (node (lf 7047028807) (lf 7674692292762348781588) (lf 7047028807) (lf 7047028807)) (lf 8302034753247350751392) (lf 3350935))) (node (node (node (lf 81000833945388945089052676) (lf 102262098051079) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1071952929991475342) (lf 6051198665889813790732) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8781587041621250719886) (lf 972865490777735200) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 8523735119)) (node (node (lf 1237015) (lf 139646433361948) (lf 1237015) (lf 1237015)) (node (lf 93696104703966975552176150) (lf 7969885229540465754124) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 103367511432038389123694614) (lf 8117540257918819696672) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 8120901689)) (node (node (lf 1288081174635397134) (lf 98964368982068) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 8523341883) (lf 8117450176030667472910) (lf 8523341883) (lf 8523341883)) (node (lf 6510338127) (lf 7674728341350577111096) (lf 6510338127) (lf 6510338127)) (lf 3293463)) (node (node (lf 15637815465) (lf 1144027563506499662) (lf 15637815465) (lf 15637815465)) (node (lf 1663051) (lf 8560280123490093989908) (lf 1663051) (lf 1663051)) (lf 128108474179749) (lf 3457359))))) (node (node (node (node (node (lf 548883) (lf 3293521) (lf 548883) (lf 548883)) (node (lf 3959791659) (lf 1026938371106963542) (lf 3959791659) (lf 3959791659)) (node (lf 5302214667) (lf 84672462176278) (lf 5302214667) (lf 5302214667)) (lf 16040927431)) (node (node (lf 918813498284261508) (lf 8053981189) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11216124826914795094032) (lf 7305577262904345001996) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 62127843434573) (lf 90170288750628) (lf 62127843434573) (lf 62127843434573)) (lf 1958063)) (node (node (lf 118209782145171) (lf 6862999537914772619308) (lf 118209782145171) (lf 118209782145171)) (node (lf 101717107859607) (lf 8117540246923703418892) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804250415303) (lf 7674638258362913259556) (lf 135804250415303) (lf 135804250415303)) (lf 1007675)) (node (node (lf 10625756950164750401552) (lf 9371783759039157452854) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 12685090993) (lf 5903633724897170210836) (lf 12685090993) (lf 12685090993)) (node (lf 69825364451407) (lf 8191345261806441168952) (lf 69825364451407) (lf 69825364451407)) (lf 3440927))) (node (node (node (lf 172037) (lf 3490139) (lf 172037) (lf 172037)) (node (lf 33538393350181) (lf 1144037459111051360) (lf 33538393350181) (lf 33538393350181)) (node (lf 51132727140365) (lf 8117315072439892623382) (lf 51132727140365) (lf 51132727140365)) (lf 66527500738633)) (node (node (lf 7600842263877932630150) (lf 139646433427461) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 3691405331) (lf 84671791087628) (lf 3691405331) (lf 3691405331)) (node (lf 5839151171) (lf 103364428283964) (lf 5839151171) (lf 5839151171)) (lf 974931)) (node (node (lf 5973155865) (lf 1026915280557473836) (lf 5973155865) (lf 5973155865)) (node (lf 11511308765289616048152) (lf 5903633721598635327502) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 12691900403601495359512) (lf 6936804525309719674918) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 140204511707358)) (node (node (lf 88255274414894044227608580) (lf 918836586887086138) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 11953832472922519257092) (lf 6789122476433113088020) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 140202699579599) (lf 8191327249606954909756) (lf 140202699579599) (lf 140202699579599)) (lf 3457327))) (node (node (node (lf 335897) (lf 3359091) (lf 335897) (lf 335897)) (node (lf 130304812884133) (lf 990869989991612430) (lf 130304812884133) (lf 130304812884133)) (node (lf 8707854107422429315212) (lf 7305757412386998288406) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1941707)) (node (node (lf 14026940559) (lf 95665833492508) (lf 14026940559) (lf 14026940559)) (node (lf 31339638464533) (lf 8117306059743079727116) (lf 31339638464533) (lf 31339638464533)) (node (lf 14832787653) (lf 999906879751307332) (lf 14832787653) (lf 14832787653)) (lf 2007157)) (node (node (lf 119859250946186) (lf 837765195719196718) (lf 119859250946186) (lf 119859250946186)) (node (lf 1126003273486450858) (lf 999883789201817614) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 122610379350227) (lf 7231970450385677025328) (lf 122610379350227) (lf 122610379350227)) (lf 3227907)) (node (node (lf 10846928735012546469894) (lf 927853681746493516) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 118211393167559) (lf 7674638249566820237332) (lf 118211393167559) (lf 118211393167559)) (node (lf 123710025212121) (lf 8117540284307098763344) (lf 123710025212121) (lf 123710025212121)) (lf 3211577))) (node (node (node (lf 13624254603) (lf 3441023) (lf 13624254603) (lf 13624254603)) (node (lf 91277957943850287122169870) (lf 5903597691702104670220) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 131405666967751) (lf 8191291199919214952470) (lf 131405666967751) (lf 131405666967751)) (lf 8389501005)) (node (node (lf 12013756563) (lf 113258019799068) (lf 12013756563) (lf 12013756563)) (node (lf 9002857884217955877012) (lf 8560117989505461846028) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098999269451923604) (lf 7969822190140798730272) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 7986667575)) (node (node (lf 4228128791) (lf 837768494254080052) (lf 4228128791) (lf 4228128791)) (node (lf 11658617006051033448476) (lf 828740400922951694) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 12839492374438441861196) (lf 8560289146082511536176) (lf 12839492374438441861196) (lf 12839492374438441861196)) (lf 3293453)) (node (node (lf 3825606697) (lf 963883578277150798) (lf 3825606697) (lf 3825606697)) (node (lf 7047159881) (lf 936830091722735636) (lf 7047159881) (lf 7047159881)) (lf 827491) (lf 3342661)))) (node (node (node (node (lf 1597573) (lf 3424599) (lf 1597573) (lf 1597573)) (node (lf 3959775243) (lf 117656066654294) (lf 3959775243) (lf 3959775243)) (node (lf 13758980291) (lf 999883789738688534) (lf 13758980291) (lf 13758980291)) (lf 15637995687)) (node (node (lf 1171471) (lf 8322416645) (lf 1171471) (lf 1171471)) (node (lf 97318524526737) (lf 8559955859918876213260) (lf 97318524526737) (lf 97318524526737)) (node (lf 101553901350691461298454544) (lf 1044926383350677542) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 62129856716849)) (node (node (lf 963870386017198214) (lf 6863008545114027376684) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 135801968320663) (lf 8560289126291302236172) (lf 135801968320663) (lf 135801968320663)) (node (lf 122609976533143) (lf 7674674287159932289060) (lf 122609976533143) (lf 122609976533143)) (lf 8389566557)) (node (node (lf 2617548835) (lf 9371873831031705026614) (lf 2617548835) (lf 2617548835)) (node (lf 12617973936) (lf 7969669061156398088212) (lf 12617973936) (lf 12617973936)) (node (lf 6376054863) (lf 891816085010497596) (lf 6376054863) (lf 6376054863)) (lf 3211553))) (node (node (node (lf 1220741) (lf 3514795) (lf 1220741) (lf 1220741)) (node (lf 90671650296583557193433100) (lf 125352379547748) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 100344827939107644646129676) (lf 792716001950433302) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 893027)) (node (node (lf 1140973581) (lf 139646433460229) (lf 1140973581) (lf 1140973581)) (node (lf 12550840499) (lf 999883789067599884) (lf 12550840499) (lf 12550840499)) (node (lf 1761491) (lf 972880883940524092) (lf 1761491) (lf 1761491)) (lf 679987)) (node (node (lf 14563877015) (lf 94566322405420) (lf 14563877015) (lf 14563877015)) (node (lf 12416639129) (lf 6936651389728249266190) (lf 12416639129) (lf 12416639129)) (node (lf 14564384969) (lf 846767993571999782) (lf 14564384969) (lf 14564384969)) (lf 8523849825)) (node (node (lf 99517413531813) (lf 963872583160873018) (lf 99517413531813) (lf 99517413531813)) (node (lf 125907840311491) (lf 7674566191972782178324) (lf 125907840311491) (lf 125907840311491)) (node (lf 1144037465621479630) (lf 8560289152679581302844) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3211569))) (node (node (node (lf 1253521) (lf 3252619) (lf 1253521) (lf 1253521)) (node (lf 8707655931444491223180) (lf 137999447965728) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535523106831) (lf 8191201127926667378710) (lf 44535523106831) (lf 44535523106831)) (lf 1958059)) (node (node (lf 11879587985) (lf 1144013269854748700) (lf 11879587985) (lf 11879587985)) (node (lf 93091568025196665124454420) (lf 6936768482219049484300) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 16443482329) (lf 999913476821074000) (lf 16443482329) (lf 16443482329)) (lf 8389566565)) (node (node (lf 51129505521685) (lf 927837188266770478) (lf 51129505521685) (lf 51129505521685)) (node (lf 1126002723126591642) (lf 6936696425724523053070) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 9224371956933029675210) (lf 8117414165925346115632) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3514795)) (node (node (lf 11745419427) (lf 963882478765523020) (lf 11745419427) (lf 11745419427)) (node (lf 14430036163) (lf 828743699457835028) (lf 14430036163) (lf 14430036163)) (node (lf 123710025179297) (lf 8560289168072744091736) (lf 123710025179297) (lf 123710025179297)) (lf 3359035))) (node (node (node (lf 11476885643) (lf 3244417) (lf 11476885643) (lf 11476885643)) (node (lf 96218744414351) (lf 639588117061419020) (lf 96218744414351) (lf 96218744414351)) (node (lf 113813078204559) (lf 8191345243114743496726) (lf 113813078204559) (lf 113813078204559)) (lf 15906676909)) (node (node (lf 29139004465171) (lf 119854284357660) (lf 29139004465171) (lf 29139004465171)) (node (lf 34638441930791) (lf 8191201122429109239820) (lf 34638441930791) (lf 34638441930791)) (node (lf 52232775720983) (lf 8191201133424225517600) (lf 52232775720983) (lf 52232775720983)) (lf 2023639)) (node (node (lf 6375858209) (lf 927840486801653812) (lf 6375858209) (lf 6375858209)) (node (lf 12685058221) (lf 7969840194643703595022) (lf 12685058221) (lf 12685058221)) (node (lf 15101305037) (lf 8117414170323392626744) (lf 15101305037) (lf 15101305037)) (lf 3195157)) (node (node (lf 11879653543) (lf 9371927887421373104206) (lf 11879653543) (lf 11879653543)) (node (lf 15638012103) (lf 1044916484390240276) (lf 15638012103) (lf 15638012103)) (lf 107598678076773038304280644) (lf 3260743)))) (node (node (node (node (lf 1204363) (lf 3227993) (lf 1204363) (lf 1204363)) (node (lf 11611234443) (lf 119854821408858) (lf 11611234443) (lf 11611234443)) (node (lf 14698537163) (lf 7674566193072293806102) (lf 14698537163) (lf 14698537163)) (lf 135255904026790)) (node (node (lf 5301723147) (lf 139646433361925) (lf 5301723147) (lf 5301723147)) (node (lf 11879686289) (lf 675616914080448524) (lf 11879686289) (lf 11879686289)) (node (lf 123709085573321) (lf 990888685380272176) (lf 123709085573321) (lf 123709085573321)) (lf 62129454063665)) (node (node (lf 2214797335) (lf 837764097012875308) (lf 2214797335) (lf 2214797335)) (node (lf 9076626847213796245654) (lf 6124985643284297842702) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798002144061571222) (lf 8560136017098110894116) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 114852565098911132447113276)) (node (node (lf 11476983971) (lf 1008906380411404342) (lf 11476983971) (lf 11476983971)) (node (lf 103366442483872) (lf 828747003764080660) (lf 103366442483872) (lf 103366442483872)) (node (lf 123710025195727) (lf 999902477678002236) (lf 123710025195727) (lf 123710025195727)) (lf 3260709))) (node (node (node (lf 188423) (lf 3539301) (lf 188423) (lf 188423)) (node (lf 90673421238059478307602444) (lf 1144039658134372452) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 114912724033677) (lf 8560081966206000955414) (lf 114912724033677) (lf 114912724033677)) (lf 909387)) (node (node (lf 2214731789) (lf 810742494416699420) (lf 2214731789) (lf 2214731789)) (node (lf 12282388643) (lf 720652910354235404) (lf 12282388643) (lf 12282388643)) (node (lf 14698602707) (lf 107762474844222) (lf 14698602707) (lf 14698602707)) (lf 2007219)) (node (node (lf 12416458905) (lf 1144008871808827436) (lf 12416458905) (lf 12416458905)) (node (lf 1531963) (lf 720660612304338958) (lf 1531963) (lf 1531963)) (node (lf 15101272217) (lf 999890383050096678) (lf 15101272217) (lf 15101272217)) (lf 8389599345)) (node (node (lf 8412526037914533249156) (lf 102262635364410) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15369609413) (lf 8560009907512451268628) (lf 15369609413) (lf 15369609413)) (node (lf 53332690018385) (lf 1044953867785797694) (lf 53332690018385) (lf 53332690018385)) (lf 3375413))) (node (node (node (lf 1646745) (lf 3375485) (lf 1646745) (lf 1646745)) (node (lf 1433647) (lf 138003206062168) (lf 1433647) (lf 1433647)) (node (lf 61028197523471) (lf 1044917583901868054) (lf 61028197523471) (lf 61028197523471)) (lf 1126030764565676202)) (node (node (lf 1543675923) (lf 102262634922012) (lf 1543675923) (lf 1543675923)) (node (lf 103916265447573) (lf 8560081960708442816524) (lf 103916265447573) (lf 103916265447573)) (node (lf 16443449493) (lf 999920073890840668) (lf 16443449493) (lf 16443449493)) (lf 16443547829)) (node (node (lf 33537050976269) (lf 95665565597742) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570860085) (lf 6936714440123032567822) (lf 68723570860085) (lf 68723570860085)) (node (lf 9224371956382669815962) (lf 936845484885524528) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3211529)) (node (node (lf 1384489) (lf 112158240014412) (lf 1384489) (lf 1384489)) (node (lf 4899528773) (lf 8191183112428646236180) (lf 4899528773) (lf 4899528773)) (lf 123709890896033) (lf 3506491))) (node (node (node (lf 24740957921293) (lf 1026915279751708679) (lf 24740957921293) (lf 24740957921293)) (node (lf 8781442908838841073806) (lf 5534689831825006821388) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 131406606491791) (lf 846764701211131936) (lf 131406606491791) (lf 131406606491791)) (lf 8523751535)) (node (node (lf 12147925139) (lf 123153624596508) (lf 12147925139) (lf 12147925139)) (node (lf 34638307581975) (lf 999876089398935564) (lf 34638307581975) (lf 34638307581975)) (node (lf 103367511432038939215151174) (lf 999887084515213344) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 8121131097)) (node (node (lf 6375858191) (lf 98964100481076) (lf 6375858191) (lf 6375858191)) (node (lf 69823216705591) (lf 936826793187852302) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332690034767) (lf 990893079265787960) (lf 53332690034767) (lf 53332690034767)) (lf 3162391)) (node (node (lf 12416524453) (lf 1144027563506401358) (lf 12416524453) (lf 12416524453)) (node (lf 14564335817) (lf 8117540251321749930004) (lf 14564335817) (lf 14564335817)) (lf 130307766132901) (lf 3490125)))) (node (node (node (node (lf 1597587) (lf 3359067) (lf 1597587) (lf 1597587)) (node (lf 12550758563) (lf 1144034160576233562) (lf 12550758563) (lf 12550758563)) (node (lf 8043708269824413548682) (lf 8117306065240637866006) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1908841)) (node (node (lf 113811198713999) (lf 8322482181) (lf 113811198713999) (lf 113811198713999)) (node (lf 3557187619) (lf 720660612170121228) (lf 3557187619) (lf 3557187619)) (node (lf 941365585509941392) (lf 101165405028408) (lf 941365585509941392) (lf 941365585509941392)) (lf 958547)) (node (node (lf 3825410069) (lf 927836088755142700) (lf 3825410069) (lf 3825410069)) (node (lf 31339772813353) (lf 7969660050658608447502) (lf 31339772813353) (lf 31339772813353)) (node (lf 1777753) (lf 8117540260117842952228) (lf 1777753) (lf 1777753)) (lf 115457101795695841518534718)) (node (node (lf 29140078370853) (lf 1144014369366868022) (lf 29140078370853) (lf 29140078370853)) (node (lf 13624729795) (lf 972862191840198676) (lf 13624729795) (lf 13624729795)) (node (lf 140202833862863) (lf 8191246184813662093372) (lf 140202833862863) (lf 140202833862863)) (lf 3440941))) (node (node (node (lf 1237127) (lf 3285391) (lf 1237127) (lf 1237127)) (node (lf 97318390243469) (lf 139646433460336) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898132676) (lf 8117396137233185439766) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 614443)) (node (node (lf 5436219409) (lf 1144008871808172060) (lf 5436219409) (lf 5436219409)) (node (lf 1482805) (lf 8191075021639542636556) (lf 1482805) (lf 1482805)) (node (lf 14698569875) (lf 122056126218302) (lf 14698569875) (lf 14698569875)) (lf 2056403)) (node (node (lf 120409073868939) (lf 6863008546213539004462) (lf 120409073868939) (lf 120409073868939)) (node (lf 11585104750433446281258) (lf 84671925305358) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 12765696389844770185298) (lf 7674674293757002055728) (lf 12765696389844770185298) (lf 12765696389844770185298)) (lf 1729451534465302624)) (node (node (lf 30239724216359) (lf 1144016568390189114) (lf 30239724216359) (lf 30239724216359)) (node (lf 98530627489893313900199942) (lf 7969732111551181389844) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6510288977) (lf 8191345268403510935620) (lf 6510288977) (lf 6510288977)) (lf 3408183))) (node (node (node (lf 1006739467) (lf 3506557) (lf 1006739467) (lf 1006739467)) (node (lf 25841409253391) (lf 138001326260284) (lf 25841409253391) (lf 25841409253391)) (node (lf 100949364644899552838074382) (lf 7674737329858134196246) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 7584194605)) (node (node (lf 14161191059) (lf 112158239719452) (lf 14161191059) (lf 14161191059)) (node (lf 6936804533563976614036) (lf 7674674273965792755724) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1098999269854691524) (lf 8117306070738196004896) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 8121147479)) (node (node (lf 10478164998020239958036) (lf 1144009971320422446) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 33538661785629) (lf 8191102044336818536462) (lf 33538661785629) (lf 33538661785629)) (node (lf 51133398229021) (lf 8191291214212866113584) (lf 51133398229021) (lf 51133398229021)) (lf 3326217)) (node (node (lf 7046766631) (lf 1144026463994839116) (lf 7046766631) (lf 7046766631)) (node (lf 5436416069) (lf 7969840197942238478356) (lf 5436416069) (lf 5436416069)) (lf 1013431976714764448) (lf 3547567))) (node (node (node (lf 81000834017446539126980612) (lf 112157702848519) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1450033) (lf 6789068428839538032652) (lf 1450033) (lf 1450033)) (node (lf 8781650092566125297806) (lf 990879889287249952) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 8523735087)) (node (node (lf 5838659603) (lf 8322482204) (lf 5838659603) (lf 5838659603)) (node (lf 93696104730989123407757334) (lf 8117459182130410602508) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 122610110882003) (lf 8191345248612301635616) (lf 122610110882003) (lf 122610110882003)) (lf 66527500640313)) (node (node (lf 1318945) (lf 1144013269855305780) (lf 1318945) (lf 1318945)) (node (lf 4228309039) (lf 8117459183229922230286) (lf 4228309039) (lf 4228309039)) (node (lf 8523620447) (lf 8117504242315940200504) (lf 8523620447) (lf 8523620447)) (lf 3326231)) (node (node (lf 15637881001) (lf 981902374027870294) (lf 15637881001) (lf 15637881001)) (node (lf 5302231115) (lf 8560289130689348747284) (lf 5302231115) (lf 5302231115)) (lf 1099008067021611204) (lf 3490127))))))
set_option maxRecDepth 524288 in
private def p24980 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x43601f810c822300fc088410f807e043a054c03d0151028e01e80a2814b00f40524089805a0222046c02d0119042601f8108836700c40d941bb806206ea0dbc031036d06e601881b8877300cc1dc43478e1a0d1a1a4c70d06910d36386834c9e0700f47814eff8e023bfa73ec70b1cf933463e683248e871d0c0054c9b87b23b9264accd119361a4c64a4cd18d2a1a646684f0b814601ac784c06d0cad3c1e2a481449e0b088410f86c5097312e425d80229bbb348c69d82f518591ffe381867d08b61c7c6ee87fe9e07031c2318f0180da0292118c665034608c277fc7050e06288277ec0430a293bee25784e497d72bd45f5814b19e93be60a58aac9def12c43624bfb97f6053c0a98a8c97f72fec0a58b0a9deb2adc5d5815919e93bce01f804106351f3e08f8e548ea71d4c3e747bb8f761e8642187a09bc7082c6f14cf9894a160c29f47fd90861ff25f7cbef15f2052c67c4ef198ee3bbe0a58aa49ddb06f413a4eeb859620d641a88430f753ba641988510f3d382e70586b09dcf210c41a4759909e1d640264ee5891e3b36766804c9dc70eec23e477790a61dda76ac1371da9212642d88490d613b8640a876f90aa1dba76fc90d06ae246276ec287064a1f243d847c190a21f0276dc6d31097214442586b0902f213c40b476990a61da276cc817109e1e424f3ced913ce280276cc5830b1a27b2401c8030ec321543b04ed782723b56067805a9da704e41cb4ed19bce1efa767c52b0eb701343ad88189d9b1d6442788048f2b213c3ca4827818e016a0a3c6e30b06129429f8827105e1f5c435833d0c721c7a0a2c147002e05124f3c58713cd3b2e103835b06793b2608c812709f13b1e19e8ebf0a8913a618d831301c204b408544e189c21ad42744ec58e161a2420b87290d76153a761c2bd0576103a70bc7091c2d3b0638282a3068214fc75fc7d90fbe20a275ec7090dd21a0c3914eb18dce3ac274fce9f0e453aee080882309fa203e428880e9d7320bc3ff4e138e0e157c7094eb78fbe1f6275ace0510ad3ace06280a49d6304041804eaf8d6e0aec26f83ad00453ab60a78b9a9cef1c3473b4eab856a39a2754c40d087d3a9e1fa805a9cfb1044258856d0aa9376e3868dd9069a376c15d82bd1cf93a963ad804c9bb31c3432a821f044237623e4c84f0f913a8e40d87cd905a1f32750c4a509f13a6e2968e9a8ea71d4c3ce4e9f8d7a0d1a41dc83b0c81104e38686c305760af4209855690b312f4011434f8e1a1544361834e8e9b1d3442c434b8e1a086c1a54e9d876e10fa744ce89101d3a6e25785169d331adc36184e2903f218c40f4e9780a6015c0c64e9587a2140a749c09916f5394e0268e53064d3a4607081109d1f1c3415a83469d1b1c3415a83489d1712cc25a80228a371c341a745158a361aec28a4e8990a2219a20ac419082a008a743c68507a21bbc30e4e71881a39c2390c6eb0e4120e63a988390c813a1638b864110ae218c41c4e838e1a0d2a3a7c74f104d3a0629b805a9cff216c4104e7d883a104a73dc071027a104e20d8022881f104c20780229c0338044104e79803e050a73bc2b5069d1fd642187f49ceb197c24383ff00f210b2739c7f3085d39c63388e389cdf19b432b4e6d843609e272dc66f1c7138ee1b58e3a8f570c54361851c8ea31d443d542658e3e396c1324e6b8c822094421883a9cd3193c32583469ccf082c15183409ccb04bc0844e638a7a10b43f9c81f10c61fca6b3c6990d26359a72fc97f1cbe25da730c81f10c6215a72fc72d12f91e9e42187a69cbb1c0c105837b04d21c7c72dc7a7108621a272cc0c3018a0e5272bc0410d0e075272ac325009a394e3e5875b907e1d6a174c03103da06440db42df85be1adc1744e51896e1542727c0df01ba1b12726c2af068d392e08486f30215392615683149bab00bc15682b901f5140e3788dd488cf0fac233849e89ff13fc28186c49c8f00bc099805a9c8b184432b4e438dae0b8a720c191036938fe36c82e29c7b010c1cf840d07a538ee0f781ed049938e638682150cad38de342840d0cad38a61088e289c6b01040f8805a9c67036c07d4e3183ce0c8a717c0db026603ea716c2110ce2104432b4e2b8d322b7a714c68704ed389e02183ef00b5389638486e90d89388e06d82d901f5388604280870ce20932042c02d01091e4e42a87929c3f0e341c48d448fd3214c3f44e1d8936016a70dc34102fa1f463e8885b0f09386638087cf0fae1d4c3a78857104e14fc2a0869f0c621c5a70bc68b0e4538561bc809902f5384e19f86af0a85384638186e507061c7a707c3f900b53836706871710ae1d4c3e78847067218f43584e0d8c5e18cc35883391c17212c42887d29c1312c42b48df18e16165c6f84e078e060df46fb8de90e3d381643187ce9c071c2c258854e9c031d344324dd79bae155a6c6cd8d15d210946c84dff8e1a08541b5834a9bcb19ac6f24de18bce1b4c3328de09bfb0abc1734dfb8de61b126fcc70b082215526fbc70306fa0d64103833c9beb04040bc4df38e1612dc2d08df1882e153a6f7c70b096e168420b85569bdb06c46f5c3b70c0937a64328de790b61f426f2c0790469378e14e83389bc3068c2f947278e121c9a6efc705067937763a7886a9bb71554361834c9bb315546ebc4bd097e008a6eac68703a618726e9c6ed0e51) (q (ReplayFast.packedGroup 6 0x9fc7ea4fdb8dca1b8451e462f91fa25ec14d86d106c618bc4254fd98cfa38427ebc6670e2d3f561bf8fae9fa724147d7891e8c5f18bc38b4fd1825204227e7cebd1f8f3f1c7e6cfc9147d3f2e414874f1d6e21ac1a086391c213f265128733147518060d886009f8f3af47df46358dca208c3a7884b10d618d4708491b8cd2246a7e2c3610e2d3f0e1b1897a8e731cbc39c8a3c9f830dd44dd4fbf9f7e1ce43958a269f7f28f4511c72f1445388e3408e229f7b08847414fbb8a8214fc20084a513953ee6202840113893ede1ba8fb585460d747cd4ded8daa37b27d9c37505460d7419d4fb184363d6a7c9c101094a05e47c9853e9f5f026434082669f4f0a8c7d34fad82223a4407183488ebb1d7442b4fab85463ac2358c6b109f13ea60808ea09f4f218c29f863d1e893e9632a82509f4704043738ea09f43101404c868108b53e7e1ba8f9d85460cea7cdce1906753e661ae8ca69f2f04bc0874f9586fe0dd44a34f938f1a20a27c8c96712f20d544dc496786c60d744b34f8f80a201540c64f8b8d661adc734872291eb3e2c47a48518d16086c4284f8d9f1a0d8c1af892e9f1b25e41b289089f1723ec39c88f89f1304dc0c6805106693e1e27184e11f0b1b541dc4f83895e138a7c0c3ad09bd3dfe15782e2848f091c32b4f7d825604227bdc1b10cde18127bcc2071eef0a7419f4e1b896239f42b6813f1c353dd610a83469ee70abc3624f7180d602aa7b7c2151eb53db610a8e4c9ed7087c7b4c2211d153d9e03280849ecb06a41264eef88223bba7b1c3bb0a253d862af85409ebf124c2b585e09ebb0f4423c4f5b86d239327acc6e90e493a2674484f88fbf1f7c40245cd882219b41db8f2d0b9a10fa7abc4b109bd399e75e8e669eab1a1c30a4f1387360f4a408c56d09623cb478983b707f614e409a84e68d6320443584f53895e137a04ec21d013a09e275fcebf1e1d3d460f981d49e9f03847254f4d8ad2176a7a5c3630e2d3d261d387e700993d1e67c847c9e8b1d3c3584f4380d2028a742c3ff1d093d06070812d02113cfe40788229e7b1ed43ab4f3b826603ea79cc21b068d3cde79785409e6b0df43ec8f0e9e6701a40554f138cda3c4a6e7c7570f6a0a1a6c5c6fd0df2362a6c1cdcf1b053cc6249856f0bc93cbe73087169e5b12c42b683b709bd3cae08187770e953ca62b783b7095e14b436a84de9d3b124c206866d0ade3a72793c66d1d393c960348eb29e4701a40524f218926103423c4f1f8e2e398441f429385260a4402d4f1d8ada380a78dc68b0e4d3c6634587289e2f0a741a04f158cda1b54789c3b70bfd3be61058ef89e171a243934ef986ba1c5c75a833c9cd7199c38084011cd614f2779c6890e41373e37d8dce8a7b12942ae84010a793bbe2b5854e9dab1a242cf87289d9715a42a74e858e02082c1ae8e849cab079c72a4ec783ea06ea760c4050a790a5e14b829500b53abe07081089d3f165425b854e9ccf267c4cd872b1339398e33087169cbb082c1a04e3b818a02a2711c203106511ee326847a9c43048c72a4e1b857a3aba64dc03b1935384e3838ec684cb1c0c1324e0d8e0a398a6f1c7071c35375e3808e0c99f300f478548718802384a431c3751d8113a677984e8828f1c1c0a348558e16375a429c02d1c4121463848e9e909f19fc72e484d829e3be2423c14d1ddd210e3838de2908307ec76a483f8e0633e241ec7071d9520ee10a8e3a905f0dcc733480b8266388a19ec707067917be2f385ee81e3009c07841a5805206921d3c02b074d0ea601583a880ff009403f407b804a01ea03ec02500f9040e01b810281eb009c07a409b806a026a0e1c0390385071601c81c4838300e40e043ab80560eaa0d3c029034d071e01c81c681e7009c07943c180760f021e1c03b07850efe01d83be878b00ec1e2475d90c61d723f7c86310151ef643187bc8fcb20fc3f24797907e1e5a3b2c83f0ec91ece41f87b28fdb20fc3f74747909e1d1a3efc84f0fd91e8e3ef87a28f1b1f7c3c647838fbe1e0a408c82f10211fde41787f68f1720bc3c54781905e1e02419c843107520b642188408f7321443dc482b90a220ca3eec7dd10551f9e3ee87e6903b1f7440e48098fba20223f8c7dd0fe11f6e41687da8f6b20b43da479b905a1e6a3f1c82d10e11d1642a87448f3321543f1474390a61d0a3afc8530f311ac642686b08ebb211c3584641907a1902026c75f00991d5e3ae804c8eab1d5c026474b8eaa0132005c74b00151d263a4800a8e8f1d1c00547458e8a002a3ecc7d90fbe3c46436871e9e1f162c1be833b0d5e1c0c19e863f0d5218e438f885b90ca208642d88210a890ce6383833886831c1c1a0433b8e0e0cea19fc707067d1c5e38087168e3f1c0c38f45418e0a15022a2c7050a8914f6382853c8a7f1c1429f45438e0a150a2f8c5e70be117ce2f385f29e0300f47804e65807e3992759c03d1d653b162d28ec48e431c243904e4b807e392a786c1ed1cad3a4601f8e909ca31c2c7284e4d8e1a3932720c1ed1c8138be0178e2e9c6700bc71941d5808207521e9c04307a51c9638487248e471c2439147298e121ca26e9c7091ba506d601881b48aa71c2c2a945518e1615422abc70b0aad153e385854e8aab1c2c2aa408b805a022a043c02d010d03ee01780fa814f00f405340ab807a02aa085c03f0215) (ReplayFast.packedGroup 6 0x1b12816c469014d40ae15c82b3066940a60ca81b6a04f0b5407d50258bf606da185c5fd0c550c1618583050d890c3618686c4a04711a4063849ea043018c04345f98bf218aa80fc06f0285407602f809aa037018406080a49d4f10547fc403380663a9a003cea5009a1dec3f88103000e0efa80cc6d91d1613925ddc027005600a45dd50178972145a80ac6bd20271b0c28b50118416099a807c18f0349403611f81b4a0170de41058e150fa20cf2804c3bb09f9401e38682b51bf5401610a8e829f9f014c0c6400b801615a47e75003843639da800c0c901193ffe095810e9ffb030c0544ffb8d0a074430e4ff98d0a195a7fac063028518b603481428017002c3168a189fe70e147f7c67f0e3d3f8615a83149faf086c28d4fd39d4a20642934fcd83a60c6a401c0bb0922200c03f4fc781c2042a7ddc29b05f53ee61018fae9f4f1bb43914eed8c9e146a6efc20b1bbd379615a86c493671b6436242658cfe09924b3c6850dde0f4430a48bb87f618aa2d7c1a30da617c212fc29b1095002e75e800b04bd123e31f834084bf156412f8a3f091e3e9c505859b1fdd123e7e6825f9f7e097c2cd85590ade3eea12fc5590ade3ee42a0400b9d7a16bc0058fc70b9614ec12f88291d6e123c4dc8a3f11f63c3c1a88fe11f21123e3a7885f10523adc2ac856f1fa6123c787872b06ba23e2247c8fd147a276c1ae8fd684130ca4102c2ad1c7d067e354871e81df1cbc4d9400b8a76097c15a8ff708961d3c435885f10521e0c411880f104a1e843fa85591f8e16d42e5859b0c5e22ec51f8893111e24bc50589790dc612942b788fb13b23e34200866b00f210b4217816102c602f41ef848f030203bc40288090eb2067c6f28639040a082438f800b02ce0e6427e48bb8c5e0ad47fb85590ade22ec48d87170da23fe2317c3290c5d22ee15a8ff706a20e441948f8d11763f1446545af8e9e21ac29d825f1d7a16bc2d985cb1dda259c4dc8a3f13ea0df47f949678e9e217c4148eb70ab215bc4b38fd31e1e28f44ed8fd78d923f5a4b3c35112ce3f8619483909fa726ec39589b692cf259c7f088d49ddb14ec12f82b51fee1bcc4148783104a1ff42ac84af0ade3ee47768a3f13ea23ec7fa892f13b219f41c2807912b23ec47c6816102d6117c7dac3bb0a053bb615a8ff70e1a1d3c42f88250f4e156448d8fb51dda1c5c100821b06a21b141c986d904fe3f4c7e28ff89fa724c47e9838512093fe64bd872b12ed3fde1b58f749feb1d3c4358a3f13ea3fce33e871f0dba28ea7f8c6ed1c2d3fbe2a0840513e93fb61bc8e5c9fc30d741ab88ca9fb718cc38b4fd5842209e27e5c2110cad3f260d182ca9f6b0ad436386d10d9225dc194836905c613243624eed856a0d1c1a88f5b06d6246c38b86d10d9225da48dc66712353a4e0d882e692df0abc7828e4c8ceb0d0c362426385460dd47e5425f84be19d4733826312de26e233ace6704be098c7498a3f07061b9450c855911f63ed451d856f13b210042a088230e9e1f044358e110cea19fc4ac821b1f6225e41908d791f920a6c17c83871dd93f267d8821b06963ce46cb82bd1f1a050c146806904f13ed612f8fc89d273c6c392872712b21af4327868906fe146c734cf331d2627d23a8c7510c8125be1ba896e84bf097c316cebd0c59097e733825f1cd215641c1872b11f23ed44db4e6b8f6a201a734ce6704be1564511856f1fc21cac4eb8667080215043a7886b10be39ac7084a238e56288a431c7250e4e1af4734425f8ab2399c431825f13760dd41518f9b06ba23f212fc863147a1b24733870d0ab23f542b788fd13b610042a088290e9e1e3442f8fdb1f620abc4ad837f1fd62834080817902fe097a7f5c6d9095e1bbc3624fe5892610347aec6851eb93f564318739144d3f1636886691f8925be0a28cbe90c7098c7ac463582962aba131c5591cce3af477f896f04c6286451f8a0b094a3e9c3a7886b1c2218e433f886312b226e47d88979053618d43668a3a9f4f156441f42639d7a098c316cfe51435098e75e896f1dfe3f3c2e58e6704c615641c1862d0e563e9c4db8a0906ba051a7d3c6e5070623a446a84a5028e1c447d3462d8ab23f843958a09107e1d3c42f886b1c2218b4735c67f1e96255c7d889768c5f0da41c84263941a1294373855911fa14fc41188290e9e3adc42f862f1faa097e08086e70ab2129429f8823101e3a843a7885f10521e343e08369147a1b242b789db0cce1c5c37e836512623f9c4ad837f02fa0bec17f825f0d5a098c735496f9d7a25bc7f4ca1b1fca28627f3c28d07253d2e3688f4a9fcb1cac50b496f9f9e166c75e85591cce25bc51f89f51fb210147eec8651cfe15024b7cfcf0b363af4733896f0ab23f744fb88e313520d747efce191e1d3f76202854110521d3c75b886b1fb223f47eacfb3137525be7e7859b1d7a172c2ac8e671faa1a7c7ee84051fbe25bc7f1c74f0a813f7e2ac84051fbe15027f0c72b11f13f7e7338fcf1d7a166c2ac85cb1faa1a7c3a7885f10d63f6447e856f13b6199c38b83651ede24c24b7c55910be21ac7ed8e111fb218b44718f4b12dd3f6e2ac88fd12f60d8c2b787170cce276a7eaceff1cce14fc411874f10be21ac7ed8fdd1fb23f543174fdd93ee1cac4f94fd586d2399c29f874f10d620943d38fd91f6239341c9895b0402))) (q (ReplayFast.packedGroup 6 0x35452e82bf05661b6407b82d31fd638945e2861301ea35243b687710eea1f9440e81331a9a04ec877853900a60fcc1fb8d471a960e641d38421220a444a099d10b185a012c02384f12222148c22585b50afa16c46a840458026003400e80171d1606840eb8a5d02662f140228d490c1e348c0ec8d050b56182c16945ab940e06dc8129060826703dc09940458342442c61681d70b560afc5038d4d09e2075c0d0910b185a012c0238045140e353419a81370b8633822d5c0ed0342442c616804b008e075c06a801714ba03d43b68775103a40ac6a684f12222148c225857d0b6a35442d58335009e04dc0528ce1213b443c5b045ab8026003400e80171d160acc36c80eb09c61b142a486ef0b5540ae52e813b224e281c8158fea826704cc19a4ed9a13a148a503c13b0669170e2e18ed90efd1fb68648b608eff061c26ec14b21fa2b3a0d0d1231a0a076469181e51aa6183c6a491231a0a0764691830903ca354c15c82eb221630b4025804701aa005c009800d003a29740d0912709d612e408186c50ef6134c3f691291a8d06866a491231a0a0764691830905720bac8858c2d0096011c06a80170026003400e8a5d1a9a13c408187790ef61dfc3b787ed103a3a2c29186c50a321b548958d4709ba13645e28d4f01ea03cc0d08563140d44ae025912987320f0a891c6f12245449e09d83fb224b43bc29c51238572075c00e8a5d096a0b4c36291218daa06da88fc6f90a4d17fe0d985ff036d447621e8086a237032404351198192021288bc0a516c1445621084252227021c56751118fd213c41e2510f82ca4436616910b81c23242884c3d9077d441e0ff805aa20b109c2128d4f099a351a881d059021544061f683d2a1ff059c6a250fd94ba059487dd05716c143e610a8e8ea1ef01840608086a1eb10dc04350efa1de0e4a879c169185a436464850ef871e14d4296853721de30b40c5810b021e0cb416d50f189621542877c5cf1aa205d470f50ed80c6214a81cc03b20710b6e006801300b50b4e16d82d30d890e761ce83b8a1d70fdc232850107a543a601d83991e91439e16981b6a1cb1a1430b414981d212c40a450e385ae38ba870c06500ce195a751c52b064f3a8c19350df8bfa0ee284dc1ed2135430601390c0a1bb009c09083e32181436e02f842500fd43660978fc6a1af0304042446d895e1472016c02d0192016a231c46308da195a779c3a70fd71e643f545a78b4e3bca237c46f08ea195a11bc3d500a61f842408421010d08be1178633046d0c2e1fa830a9db33b6429150d58b960632869c7570f9a0c8a868c50d01ca042a867c0e11cc943360f182f10645432e23983d2a19311cc79140038fda3a9400183be84d701ac13580a6a18f0fa42398f129c1f034c70750c580560f847524847908e29e2861c24d04a6032c04350c19d4a1dc407950bf8182018405147df87321f7a85ec439010d42ee03080a6a17320cc3ea833ea16f0cec0af87810fad1f7e27687dea16b04a406c80fa9937113464d50b3802e021a858c7e50ef542be00b80faa15b18fc2a150ab87e20ee2854c8651bce0cea853c7450f5d3cf679e8282a14b0ba413a50a390523adc19d46018dae18023adc75b0a451f7e1f185b7089a0efc3ef848aa143190c3248278a13f1fb440c45ff8cde17fa84ec7e51031392e20b847e861b392c1868108a13706440d950998196021284bc2611a453d4615a86f106292b2e56582f71529386e15d821f068d340e30e8f510c2915b630281f90bfd003e73e856d001d30766898d0305ee3072007c00f055e1b0c35b8e1b075a139c84ac1351c654176365905ca127030c7a148598caa087c42c854e88271b0c20950918caa087c1108854a11f12942a2508d820231ba841c1f70375230e84188c2a117139421e84e2936712bc4d950898256042a2a3c6c30a8e152c6ec851aa10f0f444b390810a3a187473281f3003a0752842c12d021d420e46387371189104e2ab841d08253b8e77184fca1030f443778512a0ff19bc1284de58e1a37926f5c6d51bd541f636b81b120f70dbc1704e518b2a394283cc101188941de2ca8eeea0eb02e4141807b20e71d843d748399062381419f479d90721e72838c59f1eb141be2cc8728a0db0fd41dc4845855a1b123fbc7f7108941ae1038338a0d31bc43625067832207527b4c6c3209a3da41a64ea989263aa26f6c6711bd937d61c18df4a0cb1af417050638b2a144a830c5fd09c9417e0d8866f0499417631085eea0b70edc27346018cde18024b7c70d12dd3fe606885d9031938f61e98e3d1ff1416607280e30d89415e03080c1010a021c80d80a3081a1a347e542198432073c82ac68704e9414e00e8019018604ac05181cd021141460a08fb10145413e06b80f48893190c3268442888311243238440a09b0aec10f834c860f04b40f883070669412e01280bb0e9541261fa84630cae17d421a83b8a08b02dc012803701ae1d543b79044a08f0fe42515045829603ca821c66d206512061cc83a688f711ec2404c63807600dc6315041819a128278ec4111e3940fe35986bb09c540f6321864d08893f2e3388fcaa07704e429c503987ba1d6281bc6ed0e4940d6378868703a6185a21dc6470caa093218cc4310876195a188c3190d7a0c42819c1ff117540c609080d709e2040a817c4c309a6) (q (ReplayFast.packedGroup 6 0x30b408a81c700b6449405690c107ae0f7c6a48d4b0a020b8a0e3c115008a04e40e38ce11a920f5c8224091978a297404881150242047c6168d4d1a7617ec82c4091959e01dc5e280d5002600340798091015a02dc05d80af19c2352c5b083f905a6016c6a681a1825604dc0ef81a11a91077e616876d0eee009c00b801f14ba40c42198ddd07320294051860904de41246a341a1802e11a4052409180ee03545e281e5008a005c009800d003a2974860809107b63524745860b0341061e0b98b6081232f140448d0500ee2b3c0ef81e501aa011486083d501e61dbc3c78d4d0122351c88284cd1a96353c1698ce10b7a061a048c3d514ba0f5c1ef8d491a96182c169905919c2024461641df83ca035402290c107aa03cc3b987cd0ee21d94009800d14ba01f4002805f19222d8407080e901ce30b436281df1a9a182c6a483d91a96031c02d813b1a760b1c11bd0cd1a89077e06a80f3004e10cc3058d48834b0fec0ef4077978a442c616807709b903d605680bd204210e46a54077978a08dc8858c2d022a0224013804514ba324407480e70bfa2b3c0ac8d4f00ee0b6c05680d11a9603d46a685d50a72133c88284cd0d8a351c28383df21d2352207ac0d11a9602b408a8037004e01141f185bf0eb613ac2778d510b96152475e85ac80ef2f140448237221630b42fe8acf02b2353c08a80371a0a009c02280d5009e04e409b8d4d1a760b1c07a87710f2e01dc0d2900f0012348c219860f1a9110ce1ed85c280ef011403b8ea5218a0f8c6a38d4b04ab10cc2eb84a28497092c32482548bfb0454682804501aa005c009801d005a03240428139026e214c1128d4d1a76084416380f50eda1dc43bb8797201e348c0ea82eb0c1e40c46a44237a21a0fec6a683f51a8e0fbc6a4839907f2352c1ea8053002e13c411b87e92212112c22791168113022488645fb8a16449a2dcd0fb159d079601d80391a92183c6914089803e29740f28d4907de17f46a3808907c20f7c6a68d4b21d60b8e6a882d302d23382169c13901a20b6a044ca5d03ca35242fe8d4707de2f1408a8037004e0114009801d0112182c171804f015a1d643b182d30122338401680d101862b3c6a58b6121b608940d981b50566390a169c0170026003400e8a5d1e56449c17584b905a60cd2171c00d1c4e071e09c8ce101230fbc00f81691aa21404865909c811329740f28d490bfa351c1f78bc5003a353404885eb011206cc0e38d3b05c617dc2f583ef022a00dc013804501aa005c00f8a5d0b720eac3f087990fce1ddc40a87550eea413c2fd823d010e38f427581030642149a2fdcacf04a202ec05782111a9640b45b045b987de00dc02280170842021c56784251a96127c23284691aa22d842dc84ef015e1d6a171c115006e009c02280d5002602b402690c10fce17ec1d541c7803a06cc2f583ef022a00dc013804501aa004c0e3804d21821f9c1d5842105c617ee2fd84dd89ba33822fdc04f005a034456784251a950b8e08a8045002e00347138087026e2b3c8228ce0838f0fbc0068a5d015a389c09b8ce1016e02f40588acf1a962d8411e84690c0e0c6424f4089812217ec2f58bc514ba07946a485fd1a8e045401b8027008a005c00682bf056606c482782e30ee21f9475283ab015a10847138089026e2b3c05b8ce0812307946a48bc5022a00dc07e8027008a035400e81b7057e0acc827876d0ee21ddc3af8ea5015a4064171860f0d6a348c6ee80eb0206071c27780910fda354280cc00d015a389c00e81b707de007c52e813719c202f4058860b1a962d84169846909760f4a3bcc0170026003400e90188bfb005c009800d003a17f474581b705661b6430586c483cb2f1408a8037004e011406a80170026003400e801f0ef207946a685b11a8e0fd42fe90df1d1606dc15f86d901ea138c845877108662b3c7528ed38176352a2d8c4f1022a00dc0138045002e00741cc85c3209e0afc0db85eb07521f843cc87e90b621d522e1c4f1006e011400b876d0ee21fa475285b1877e02b42258093222d07963bc81e5178a00741fd85b11a8e40ac76985c3036d40ae009800d015a016c09d8d3b05e23512769c5eb0732045401b8027008a01343f383a88ef30f6c1eb8d4d0b62351a0f2cbc5022a00dc013804503ca35341fd85b11a8e0e6476984f51aa240ac02687e70ef217ac1d44779803a1de40db502b802e004c00680ad00b604e467080bd0162352c5b0846b01493b4e79583fb006e011406a8013001a040c3bd8ea5015a3b4c02d4f2b87f600dc02280d502760b6c89380ad09d63caa3bccbc503ca35342e1c2b314ba1b641718feb224d16c600e8a5d0bfa06dc159902f1c7e1bc481541e5822a035400e90310ef21dbc0f28d470bfa06dc15f80f483cb40c43bc876f022a079482785eb057e06da11bc115006e011400b83f907ea352c6a3904b046e2b3a022c0450b57036c64841e5873240c485883a883bf04e40164045808a077c1598e3e83bf00740228d3b03d6354c0f18d0503ae40940228d3b03d6354c009800d003a005c74581dd1a46297430681a18d8a039c6484133803a0754025c2b920d101160228d5303ca341400e81d7009606cc0db866f0342077c69181d50422094478a8017066a013c043404b803a01146a981df1a4607946828013001a005c745804b008e) (ReplayFast.packedGroup 6 0x1bc430e45258d0e1862290c1f50365012629080490a491706066808c8b6f1b5430143bf80c2406c34680a2800f13b42db8007213e148a003c4ed089a0efa001c6ff0649000601d84f1000e000c000877b020509ae06280a704d63c22138c21d04e23c222dfc0c708d63c8a2dec64708fd16ee06580f28b7303147a145b18c9e195424145ad819a10e481045ab827206322a4c6430c9e0932185c1f90615149e0fe8e0e8a0f01c403786568a03033487a44dd8562008a269c1fd0c5513360b68b2e81a7034c24f44a38cce10042ae842a89030a8c1808ed10671119676c83a688671c347b94431818a33e21f6c3ff08550f76156907a878b3d2c14d875c87570eac4f4858914050eae2c7858513dd09ee27084df0db238ca139c27b0c9e09ca133c67b04cd0b8e35286a30c810b6e4d1850312bd0b4e4c6859f132d0956108828d2142094211bc731144907966fa878d03bf21b4708407780ee10fa0e3c2b51fed071615a8f38834b06940bd41c181863c8a0d2c78b10d506861948e48830f006c00f84bd0282155209dc355067503d606480f380c6021205bcaf702b22fb203ec21700e501de33880850881011675288190a510026886800900aa016405b84eb008a046c03b4045816e13ac004805900aa011403bd1251a99011605b84eb006e002402c8045003e13c42778d491aa20f4c03b90cb089611945b08d4b07c6324406d8bc5004e1d643b1880501b62f14004805500a2443c03e8ce081ab02bc56740bd8cda37aa05bc38f21fe338470f800903e2348c0fb8d05031e011417b80b70efa1e6c0e240b781aa040c08a85ab178902b611e865680fb43546a780ad159e109c0ac805f00f902b602890211f1e10842da848a8113063c0e0401387320f5c1d3400d87da016a004c5ab221600246a9800d1a9a0f9c0448bc5008a035400f8c2d006e004c86080ad09d613bc2788d511a9201de03b83eb1a9602ec05a8acf16c211cc80d40ad87ce1be40798ee10a4d004e61680370012354c0068d4d07ce02245e28027008a02dc6a484f101ea338405e8d47002602b406180d10e962d846a587e9089e0f1205ec00d1a9a13c40048d5307ce02245e283990b6234142f683a90f32205488f4013978a005c0098d4b07e243d4567815904aa353a009c0091aa600346a68089178a005c05e805702762b3c88e80131a9d04ee0048d53001a353409b8d3b0dfe00dc1f38089178a009c02280bb1fa502f61f38045017903d66a98d4d07ce03d205bcc2d002e02dc02983eb07d2352c6a39115027600346a68bc5006e00246a983e70112009c022801d1d4a1d543b88799209e0eac15f85eb0bda06dc68240bd806e009c05e818719c102f605e81c6830f00dc013813b0eb616d40c6413b94ba02ec0c340b7985a00dc0048d53001a35341f38089178a02dc27580f519c2069409d40f5804e011400b814b029e06846488acf1a9e352c07a81c78b821d6a0d2c0b709d630b40098d4f192230b40738f071e7235140b8909316c1004e01b80091aa600346a683e701122f14013804501aa005c009801d14ba05645679057005a03245b08137010a021c69d86ff0a4e204c40c87771d4a040c05a82eb03be352c72b81d508623f2a05bcc2d003e02dc6a890cb16c205c46a2413b9aa202de0ba8d4480ef0f4c23290cb1a9602d45b0400d801a338403b8d4907da007c09d83d3016e427209dc5090a0230b40b48d50816f33842398d5102d230b428490f280ef003467080890012354c5e2804501aa005c01d83dd00ee352c1fb81a1027630b409780b705b504ee0068ce100ee04ec6a541a18296053c5678d4f019a42f209dc01702d2443c6a88b6101e311ac06380a480ef44345e28089001a33840048d53017a009c02290390f22003467080bd01122f142e2877e801b02240048d53178a009c0228013001a007409c80771a960f948858c2d006e03c46a4813b1aa2173c0d0802d00b62b3c05680c320961d5c5b087690f9a113c80e825702e2387c69d86fb064a0bac0ea8ddc834304e47e7413b81e235248858c2d006e00246a980771a960f9409c8089178a009c0228a5d09ea113409d83f31a8e0e641df87e90e96412c0c3c0b50b7104ee009800d00b6030c0c340f1a21630b409c8013001a0fb402d80c316c203c40b98d5081e30fb409c85010b9e14e205bc0ad218102462ea818c81132f1408a910c80ef0fdc1694009978a004c0488009023a048467081a51a9900260488077011234145e28013001a00246a683fb034a338405b805b0182427205bc0d5025e04ec6168d3b058e03c43b987cd046d002604881e500ee2f1402280d5001a03cc3b687710ebe1f940d081c7084202dc6a383e1218a12041d38d490012389c3078d230386071412b81df19c202c405e8b611a9611a485d41df825604dc6ee41c7978a01dc0f280912166068602280d5015a033486e8d4a816f03540798775103a07940228013087a10dc6a78d4b21ba0f8c05a85bb015a02f45b0852300663384275812b185a13bc2788d51218e3522048cbc500ee07945678091038e3534090843301aa03cc3b8804505c6077c16d8d4d024202dc05d80af19c2352c0d08b608867011406a83d507f23b4c86042e381aa0484079877103ca011405681dfa18a17e46a341c783ca011406a8013001a0fec2698d472216)))) (q (q (ReplayFast.packedGroup 6 0x3e441ac867d125e4434434886710ca21ac77387f50f82203c6f3878b21862f14505876f12b20794080828d02fe441417d50c38e621cac47d82a30dc20ddc704911506b224bc4fa867d066e3e442b4910f13b20ffc86185730b2a282c0f28101068205540a882fb0c6610b40be86fd089e13ea861c6d90962224444a854f21e2191c32a841d21860d040cd81a9036218cc6ee8a3101b61b2c2f983a509cd443638f910d0ae6446a331c6cb0cc617c2895c58b04c61502894c52d0b36176a893cde70edd4496108824ca21f1ccc88751238d1a3f5288bc5911401443e38c82370e561cc41bb86e1222e3824888910f223a282c88fc4af0a5a166c840511d9d6e21b43eb874f094a160c38f86370a89443e1a8910ea23714b425786d90bbe138c0c480f7021204a288bc3510dc20a8c88ac72b0e6242a44fa5113895e14b40944fcd8abe3f3228ec3d10a3944463988a18a21f0ddc7ce45878cfa161c38f510d8e62282c4fa858d8cfa163438f51098cfe442249ec3551279442e028804f0669442633e8950a20b0c741cb4fe58b363f927dcc2811f7141fe10a907e82531bbc28b410d82520432856c0990b262dea7ddc35f04060a04119472186423eea018c0310e4140ae151870521d240ac8564eb59d6a1c5a7b9cf730c3928b60278298846f43d411b8a2ca1ff04dc0c650fd81322daa879c28d21e5180e1ac8602a1df00740a04def896e16848778deea1f7416408845bfa03616fc22250f58e6e3efa879c21120bd42b685683409e7f04042c28ea11e7e14fa877c6ef07a24204867851c9c1718fc31d8e0b068143ae3268726a1d30dd4151901c99db0d64103865f19d93ba632c82810b5e08c67748230a13b1bcc84e50e780c6446a86fc1a30b5e20d416750dd82a608d2854c67d06fa164c854871e8a0f141c0a050db855a0ca418950d78e0e3fb480e87d3204a1512866c4850bf9412e202904aa193193c1284ddd9b1637742a750c7853a082c19f50c584220a3479a50c18cb220ca85ec0c3014942ee06790b983de0a626efc3791bbd40e615b9038806319340184deb81163a8c0338554806312dc2d18556805f00c401782e69a0704a46f54ce387a21bbc3428d02985f338c617816516c542ce02f80af00fd42c635a851ca13f1bac84ec5a30e491c862d18720a1170d1432b507d96f2314c0b28cf4a0f71034221507782ae2a7a835c7a3105141a63418614839b3c340e68e7a81d7041c25d80ea93d31bcc4f45067a1c2022a022c3e7008933b6676833ea0cb18f43568338a0c319b4221505d8436146c74182bb057a3c4c326841d08363c340208022a09f1a3423f504d87c20112742c6670d023a12825c6811065412602080430c391e6e200842c8e931e6c3a44553882e165c2a943ed890e0fb2822c4b70d890ebe01083af1da540e615c8022a063074c1894e43a06a390c2814add95be108c56e502f80ae0154315502d903e150a815c7d30a86409631d884a9b070ac46c1501d8e0e208c414884b1d6e18f41a04d838426360a80cc01b003e0502807c4931d27103422246d78dae3a4a676c6ad1065097e370825e846701e4335823297c32f84576814b19d940365a78c1502e633ba7fdc15702b233b27fccb55183605cc67f44cd9ff213346274ff982d205945b94fe7842a0abc1b6834c9fb310142a24fd3829a05445474fcf8cb218842f84fcd8802150a7e5cbc502853e86861806304a53dee065808c9deb190c326843e9cf30fd43154809803639e2245c04d1012122a5f5cbeb1dea053c0a98a829ee7010c1e780229ecb03340794f5f84ea09cc3468f229e8f193c32a8f469e6f04bc0854f3583a64152796c6f11f993cae038806308890d3e1a786550aa53c4e36183430aa93c3613a8eb304f93c1600d80a49dc30aec567851a9db3197c1194413a122104c28d4ed38c0a15b40d944bd856a400c25b813f097a13a40e680229da3100432088331d6e20944384ea380c6022a721c1ff07de18aa720c6b320c938f61098f649c3b074c682831b0626007c707c12d0215383610d8e4c9beb3ccc055806b069937ae06c810a9bbb1074011419983a206626c5c4bd0836153a6c1c1a90331353624e8e1c8ea310143a88fae9a932b3c8264d478e0e42e269dc20304613416281903519c30fbc1e941a58cfe164c04c81a50e3d2f1625b9076959f006400e8142958710042ae8f368f3b0a04101879d0465297603c835f158504ee14e813a94470a741a9906a94071b4c3ea87d31dce1ee42f886fb059527be0938ea280030f6c000446587c2119242cc22110b127a63868f04932f10047064003824e000a0f2c59103c926362c88df48b9b15bc2e648118daa204248dc58b1e6920be6c58d828c070a8c30143dd86520f7240ec0b521b5061e20d8186903304c47fc400b8ae6002a131c58b04c5202e2cb8f5e8fdb0dac7f347398e761ce23f3c72d14451f960fc90248ef303dc3bc479783ee439a3c8c1d9201d1e3e32c905c8eff1bc47fd477d815e40723bbc1f520191dd632d891a8ee7164c7ec47718daa3cb23b7c707105d1db6017880a877f03041df476580c2435a3aec1ed20cd1d6606090ba8eab1b5c7bd46a387d23c4a304c1911e19181e0188e408c07081c1bb833889bb0acc26e45fd8b123e822fdc5870a8117e6700871e8b8b0ab4194907c8b87) (q (ReplayFast.packedGroup 6 0x1b942c5808f054e15144118829101e1e347d484fd131a049405883db000a0f043f488130a5500161ed800501361dac40b852a854f0a944ab868d02021f9c3a68a17094a2234372858b07fa18dc2008e1113ae219c249880f1dc50a9608087e70e9a285c252844b111a1b941c1858b1116221c33f8ff310ce2194435880f1cfe1e2c7d484fd07b60a940df81e50a8a05f4058812508121fc402642a5911a1f9c3a68a171116221c1c181010dca162c7f988670f820c0415382a5094a203c17f8ec909fa3ea41ed886b0f16219473f867f03ca15140be80b10c7e102420582650e86079c3a54a2f8b3a3d62446cebd1479222633483650e2d1d362b48a3b22f228f46d585730b2a2824371859713e619f43a689b722b621946f388f906fa381c1ae813b125a0cec8bd906512ee1abc350913712ad1d362589179147a36ac2cb89f30b2a23e45178fdb10ca1d346fc813f21ba275c10a888d11120dac85450dd941227cc7ed88650e9a15943448977038e3ec44cd8e9112ae02ac8974df99fce37e44bb868913ad28be47c888d111224b41b290dd0d9e1b4451789770b9a275c2b2917d06d2376a8bec92d11f2275c03c8ea306d22bb286ed179147a36ac2cb888921ba0e141c189571336417415a8dab22f228f41c1899b070a255c2ca911383a61bc427450dda2f228f449686691b56165c4f98595141223e41b2858d10ca1d3438b856513ae204473e8a2f027e43744bb8fb106d2255c05590fca1bb45e451e8dab0b2a28242cb89f30b1a219c3e088690f423b9c49688f90dc6068c2f983a5229e190c32490dd12ae3c340de81d313360a6c75850dd840643740d250a99cfa04f409f83471c36003c011508d81322cba7edc773038e266a6d5d0f1147645e451e917f11f23c744eb85651fb63a7c20e917d211a0dac7b78dab06c625da846c14101c2444a7edd179147a28ec8bf88f91e3a275c2b28a090dc63b2c704841d13e619f48be908d136e0df41ae915b215221943508fdaa11b04f40e3908ca2fb275c47c917d12594236504899b022242328bfc5910b2628246f989f2a2fb01e40458b0aa2f7082c19e835d147545e68bc864d0b321c9a8bcc5991d953eae1ba8faaa2ef442c1ca511d82962ba27dec0a31e863ef22c1c583094a4474247834110ca45d631c871ea2e7215c40f8fcc9fb312947ec504f881a413a2abc4b10aad45c637185910e3d45be0e885c2a2db288c6f4858ca2d70d547bb51698b121502860c5e72181375e355869d0d4a1ab46eb513f841644fa8b3c35b0cd2081c3eb885f0ac21c5c350833ea2cb03440c651638c3a185c1cf8ce0a2c31b643ae81d503e20b828afc1f90369412e2c386a52095087e15d821f0a3528ae0678298945315cc78547e79d7a1f9a2fdc4050bf51a262b286671e95169634485a50e4d1f9e51587e7145141163859044a2bb09d41498105065e0c423ecc6af0d4e0dec3ec8e5ca2b70df42c9871ea26b181c30e91350c2d456630f9068a2af1abc29f5151a2a215128aacfed0d5e15128a9c4051c2a1e1473f8de70a8a1abc72e515190521e340be514f8ad610448a68447093a03ca8a6c4110ad610fa8a5c655087d2e0e5aa85cf170545264ce820d1371451e7088ff3128545161e68478a0c71ad43599062a28719c421f51418d0e256289fc379067944f67488101165d353e6a78b7104b634c289dc94106ee252289cc0cb20410ce61dc83d11eba1dfc0838414833f1c0c33e83ff10661f54434819f067144de7d889b70e060dbc146837d0e3e219c42582a313360ca41c746b18e0e0a8c08086e70d613a162b28e849fb7379c3a68fdb067944d61f781f90c55421e3429086a0631adc3599030a2670da41a44df98ad637e2898c731146117e62c185f9107d44be080809916613c7e2b08f1ea25b1b541db84410ada3532883c3f9220d44ae2af866b00f2265a765c4b11d950f1e1e3847aa24b090c2dd511b8ad243c42ee90f3826238ca559cab302b22e9a7fdcf1d102213fc3b84eb586be3ad2003c3db000d3b0625285811d81128e3fa84a29dc3052c7fd43af8cda0eba00ac21f1dc1000e0f58002801f005400748119022173636a85cc8f2f0dbc879458d8dc616320ccc2b7033116be33285ae832b06543cb43c58da20f1288ac28d22493bae028862a9d6b19942d781a31dd533fe75a8f9e97f72fec67f8bb502b22afa887d06f0d76153a886c6e91c2d4416326854e9d733ae43eb50698dd241a2861c8231052212c75b863d067d3bbe2cc8eeea0e70d4c49b502b80ae013c24f451d86ea40aa1dcc6ef0a390e6e1cd83b8891f379c73f848e923b197448e505fa0e60a0a716c70b0d0e38b23f8c7f107813a0636a84e709c60ed4740420f8db2137c27183b1041d1dbe0a68b908c67138c27385350771123e24785448b9b173478e46038c9a111a256c707040e197c41943f387e6139a106c7330e32083411b420f81f2016a106c72b0e62443c1bb86e105460cdc47d888f1126430c50c910513b244347ce860306821dbc7c8892f040218cc31c863f041e08344ac828d0ce2417c1268a3103361b2c2c582630e3e151443484ad09563b9c3a185f10be61f8431383a6a21b1cac39886e11d6e44744368a0b0b0e3f944fa51058802157c89550c38e621cac47d910f06ee1b84151833705d615a4704911513ea) (ReplayFast.packedGroup 6 0x16bc1a9823084d71bcc36c82ad2089093e39b88a88183010401e86550c9a09f2053c039006a318c6148b33014e03041278a9d08de09c433686070c1e3084639839b186a08a443c887704d617b4633843518b50e6e06290b884e300d45998c6304e2319c0638ef684e309c4639826b073509c6138846f049e2a7406080a7006a2ccc01c8c2903e617d42fb8c5b1842109443a8229186a031414c439b88de093c54e887910fe01e4439427188de093c54e80391852318c303860f184231cc135888510fe17b4138839b18b511be1278a9d014e00e46148c630ce2183c639846f07d609c4633826b10fd11be053866f0ce200d45998c630736316c237902318cd11be63180391852029c3078c730ce2093c54e826b084a21fa127c0c1014e00d459980391852318c3ac846918ce11bc33882490cde30843078c7304d6093c442446f806a1d94599427187d60fa4633842518b5030601c8c2903a60302137c0db00d20502127c5ed18b606861f4839a8183318c01c8c290c1e31cc01a8b331eb231541368c350d2a0682053c035166600e46148c63014e031c63380c118aa183c63990351eb209ac0d0ce670706226a060c0351666029c0638c6701822a740628c3500a200e46148c63034207543ae81970c1e30841278c73045209ac43c41a1807230a4631826f0c260682137c035166600e46148c63149a11bc722806d0155068601a8b33014e031461a8c55018e319c0608a9d007230a4631864f0caa374c3078c7304d621ec44d837b034221f471c8879213608a461040a7806a2ccc01c8c2918c6293413780a708ea33e2135c26b0d2e30d2053c0a700d601b4722426f806a2ccc01c8c2918c62934137827108de0292135c039185200d4599826d149a318c78f861104d611a43498c669e3f00e46148035166609b40f780c50532318c338869318ce3bde1f58469093d0f9634b83e51b9d395e72b8fd503a93bbe0f7831089af131426b86c49dd30b1c5f248d791b2235439b88d69dc71ad435985690b324414837409182720242232c4f108c93b7e37282a30b053b760ff80329d931b4c86f4ea989e21d6a723c1ff1c8d37ee34980049bf31be40024dc583b608ac12d9074942f174450b4dab8242122a51dc5d9147528f60958fc6947703442d54a298b96173c2714a278192063250bc13122c92826098818c887310e42e049f3818606324ebc0c921fd0a1e05f8699050d1e461168790938b221c8988a34936f268c39b899e9353196c3308a32933726344c0896b06ba233a4c6c98d06c60d544e0498d92060d5c46d495792ae2704839898092ef25dc4ad497592ea24c24bbc73712bd25d649a8737126d247e519891f12f524664b78937117e0d7448c496f92de27041b288da92df0d6c1ac890292af3b7c1b0835b12d5253e4c088cf0ac225d2496c40522d1247e0d1893092031a141e885c291f3080c774402f8db200bc4b7488d92021cdc481488b93021cdc4bf48878e561cb40024739911608de39c90f5110e08da39cc7390fcd222e39987e70e6a0012399c733046d221e39e8a3e8e731ce45204883895e1b54803482787ee209a2dec6430b791d3681c8dfa8c7305140a084b1003237722bdcdc9170a113c6e244618d061ba482440ef8c7203bc230874d0af61644505457b8af61d3651f874d0afe28923a6c70b0ae621641cececb0caa191c29685690e9612dc1ce44618c7203bc3a68460910316442c989e488c311842bdc57b141911867df8899113a15cc385846110b30abc7f5446189621d2c2b48ecb0a5a04f442c8647073b118427184e10daa0e722bdc57b0b1e289c70489f68fe301e44ed474b8ad243c2077c639137626e43a580ee8e9b1cac002474b8c7226ec7048593135111862968bc50e1642d4719911b0a2a013c230439d8a5a39445e284b7073a015c1f48e3320c6138a38dc6711d511c4e38586d91ded18e631c909f0ae61c4c2be858f0e362812397c64d1d951c6e8758eca8e271c4c514857b13c91c4e38985731e1627c2389c5731452220c44089e511c6104c78d90370e4a218c4a78e671d221aec1b5837f02023bbc751891f152e01e44e246398c72427c4d646398ae6163c78589a888cf10242a241a5870a0692230c3eb08ce127c23086568c6f03647e8400d80860032180c383070a250217fc2af22650b8e0f38edc854f040415183751bc5001675e8a3d000a1cbc51d41df825a3f1a002c8f90fce1d3450b8005136e22342c58a3b06ba15847ef40058fce1d34002899b03be25dc152c36904123a3474780db203d077e002899b0fce1d3450b888d0b1623e451d85610da2077c1b189b7038e24b43348fc51e3e2b0c42b8a0913ae207c296856f0bf627cc2cd84930bb5077e14e888d06fa1f9c3a68a170b160d5c7cd8f0f0faa1f5c75b87130e9e077c31c863f12361a9c2a241df90da22341be800513361f9c3a68a1703be255c15385830b0e0a9450442a7800a266c44687e70e9a285c38d86e305c6282420282a59d2a27ca0efc88d06fa1f9c3a68a170b161c147f9904b0dc6077c4f9400594761f9c446800513e61dcc4328e7f0e9a285c2fd87e70e9a285c2b088f8800b00140efca09223e1f9a058c4011ec1001608087e70e9a285c252888d0706162c002817d22a21e3431b81de800b0a9408087e70e9a285c252844b111a))) (q (ReplayFast.packedGroup 6 0x1664887403d807a093a11ec23d0327064c0d950638d6e1b0c26f4ba7824204940938ba6a0bb005c051504b80d201bc13c4f058186432c2398f048b431684681443d887a40822d0c5a10c6d411e07a80db026238cc7b78fa2a08b416484450399cce0c840024a2d80aa28b2815c7a71f71088e00e80170445408e09d8de922e1405e37185911c0d2e6e5cd8c7902962a9a7fdcc7f02ca2d124b1c29d0546258a65bccb7197210945534fe387c614aa564ca8d15ca0b1c5644ced955e335c0ac8ba28d1f00fc02083108467209441487f50f423adc21682330d1e33b27efc04103e6016a675c29307290cee1aa8fe306752ed6252912a9757055c0a88bb4845b2fb46cb8af702ae08b255bc499092e016a116cbed1b2e34741168fde950702643ff492992522adc6758157175524a6494814d15050d061518207068133be5778be3029633ba41ac899106a37827efc2c9116d357e029805905311dae3b58b57045229b2562c6951abd261e1ac8fde929b0de41c28986927f25341c1893e90ff052c43f8ac49fdf339466e82c717553fae6078165168d3f7e103866b11213a864c3829b12d5344e1c289389257344c6b482c717b524a688e8bda8563147c75041b5856206d2493c92b12521cdc4934fdb81b6050a541cbab02a22a0a7e8c6210da53f2e343821b03a6400c4398f0d00d209f27e4c1f903fe0b923acc29d0eb10fce1f984e28fcf14b43f343c983f607dc12540a98256016c1e480a89d4b3e8417082b103a937be01280b91d4916860e190b4895b1a6405f8490867b12dc2d083391bdd073610384ad0faa0cf2060c21b200603040e64fc58b1614fa7d0c2ad05c10f960f483e49d6b1af43858eb492030dec7f746a9871e12e60fa82e0845b2bdc1168d1c867721ac3eb833b0d5e10d419e86a922e90db609390d284630a0411841d18de21a14824890107a2259c0e881f306721afc25c84191eba120c1fc80c719f2411c336862a8673259c48081f303a20f44378868520920ce428983b9020e04bc20a824f090506c61b681b09bdb03ec00e81b287473a2c1d141b1836237b410a866f1f423f9a7d4c0cd093d3e8e03181409f370fc424f45dda0561772744c59102023a247b940cb81960a627bfc04f13a53dce2c88e109ed70d7489f47bb859e1eec11a4827823604845c8424f849e209a006c24f00191d36127874c8827093c2094639849e18e27b4c24f22b90ce612783389ec3093c896420f849e083a740c24f1d013d1e1278f729e7f093c81c4ddd849e37724f4c24f13d13cd6127905c897b093c25e4d4d849e353226ec24f09b93c7e12790908a4f093c2934547849e151a77bc24f1ed53ba61278f689d4f093c7534ed7849e405a25cc24f09710a4e1278292852f093c14b4ec3849e3b5a420c24f10813aa61278ec29bb3093c6ec4ddb849e376a20ac24f082939ee1278e7a881f093c2074e8b849e3a2a42ac24f10a938d61278e349c4f093c7134023849e008a02dc24f00b5398e386870b028929a608d8ea8924b19fc2fc48058aca157c492476b8456089c534476384a2085c10a8140870344ec1c0837b1305107e038841e891b1b3c731409b8d761afc35a90fa80ff017c05787630ed6201403f809b050212323cec67b0f39316e06d8c5a805f0abc01745838dc6160a1cec59507393b6e1bc91528bf31b8c2fc4eb58daa3fea369c6d31d69374e3738dd29d9319947644db18ca636c2561c487158508c610382308e671c643994ed18c9a458a3ecc67f0fb1391633e915a88cf16147d14073883201ca1cdc26d07350ae6255846681d70ae40754e1d8db23dfa219c6d908650f7636c83dc85c31b6417040a7806e029a3f2c6d90fc9383e14881cb04e51d4638287509bfb0de486b4ced8e0e33b23cec65f0f390f1638083c49ba7129479f4db18c923d1a69dc6f11c3931ce377908698cf0e14856425f8d9a097a000c11b00010fb632e83ec98c7093c1fd81fd1dad316e0988e331f620502467c36506c2233a20bc24f076e12d4745840f0102111a072c31b0626039470741cd849e04fc32684170399315639887e6982f05ac0b88c1691531924786447789263c8423d83bf207911c623b84710cad0b9636c82e4825b04b486883050212043c288905888bf0f641f18afc886338ec23b843083870ab40e1445d813219ec22f845d0c7e1a647d74749849e441a0e1c6f3136500e601c8749038515762ae88ff143a157c4ee455d915215942ae88f09333196432d89989853047c16383228113078412c808898430e641eb83a890b31c3442c4ac387fe19e422c4609851a3f5413986090a91297614d832111310e9e1f083a6949b02cc05c8a7485cf1b6415982e693a7018c7e5902080e708740508072916336cc57a84251b6122a646f856113a5094e321864f04a51cee39d87370fcd093e75e824e888719542214885850234ea127c885049d22860b58171182122663698fc890f721ec6b882c917b122463828ed0910b221c44888870e62228243fc2c715b521f636c8dfc90f70b0c774487985361d62160c2c1109521de10d8f3490eb12c42b4855485970c8414d82ca90e7400c15a8e952225093e12788988eb3179c76d461383462972308c667158517b636184e688eb1acc35d84e688df1b0c2724435a14614fa138c12317a5093e12788b08463) (q (ReplayFast.packedGroup 6 0x156c50c46358c6a32024a3c37d128d2c5e58b8bc304b62c6a31ac6351745394e06384a09c7305c46064dcd9b9a31fa6fecdfd02ce05945bc4dfd98a605ac5984dcd981a059c65e41cb83960c426ddcde91201288e00c90ee928f0e144a3466b8cfa19ac1038a23033e3adc3528f1098ab26ec1bc895a970b3fe46dd8c6f02ca2e1246dcc55167105a646d8feb02d242e25fac40d1e01291652d816d14892e365c68bf496572cac5274dcb81c23fd2639cf3f0629039636180e4899b13348064271867231ca08ec11d04e10dde1bb8ede92c7258c7504dc986ea0d02614c1e3185137061968eee9b7f162476d473b8e763efa5d7c36f175d045e08e81168ea31a043a843e5817e0f92617c6ef1e8d2cae52d816f14a5228661788a11656059c5a64dbd870a0df449f4dbb82d205b45984d7d8cea05126b3c64b0c292fc601d803516fd120e325865109052f9635990b08ceb1c3433a4b0b952205645c34b0394ce056458a4aff85e20bbc6134afb8e962b7670481c0958b359c5628dcc950f345c588815915a11a5e36a905a87032bec6e48b0b084a36fa1b9c3810d2e26fc1b989a28d2f0e044af460795fe2a1a292cf550a4a181c72044298d2e3332213cadd084e10a46be4afb97ca2bec2118b0297cb109c2148dbc851f190c324827485170a3c145805a953f37fc7b3851a8d2f325c34b8cd88b7716ec53d4a87950e054c5f8484d97ca213454f8159172935ae20c807c8f9f009c3e74d3f9baa0c520dac1b50375065e00c819710a534066ff8f671d05281e0fb8a068c73036c7fa4011802218e2628cd3f1b812ede2b481448c0b06ac3024a8f951e34046288bb69acb15942af89949aa71c9439386bd1dd934fe22a8b80986319c471c814497eb2fd46184be197c22faa679c6930d32354a5d4c66f17513026604839094d702ec05f80b514d50aee15d8022981344941ca4af395e633ca426c84d17ca054c53c415b82b2056c5524b49969230246604ab1974a055c5584c8f8ce20942604c261191d180e3218602968330245a0817119712386470848711cd34a62528dfc98d32c3463f4b8d8d322e32582cc711a5636ea568cad10d2a2c125fac69518d12f1e34a8bc696232c4434a8bf491ef1cec47f873d11ed345e6948d168487090c7bd4d298d321a4c6b24d179aba1a546e54d15894a10d25f2cbe518fd22d645a8929029a059c0b58b2e9a0f306c0b88b5497cf10347934af395e6052c5f34bfd884e2a52221c2792142110a578c0bd15e23c9a586cb0d1a2e32c2590c15d153d2c360aa8d14951f2a3c5fe814b1619211e0a2884695e3426c768424795e2091a554cba502962ac2468cc7b173a052c55444dd9a0e2c820dac1b51c7d0e8e20788d1074506d60da82de821b137471f40d981b20432693cffb18192f964268ba0908f211c778907717292bc67e98af102962f9268bc153154934560a88aac99e32a6c0a58b9097c322d40b58d0695ff052c0a78afe9767048c7294ba9803206da560c6d509aa181409a8e4f204e135a008c011028101de03b8086956b2ad4560814d02aa2ff2560cdad029e2f9255accf1176e056c6804a8b8c8e3e92540c643219129ee5408ab5158229ec0ae8bb295032a040a8814d02aa2a2a540cbe1029e054c5404ac182b63b8455e4ab5956a3b845d4424799e22edc0ab8ac0847708ec1234d0f8ce21112547c14f02a62a3a683c14b029e29d2628c159158130e61038d46849330e46b482f71a4d02b612480ac87470e8c0114bdda24217fa5decbbd18a22f741638d14977b314416282c3177921ee43d8d16978f2f1c69f82c71a0d247632d865f123931466878bd1059235aa542c02700560094542430386061b1253ec41508f100a60138029004a29f2612cc251ae6314417a8d32984b34a461e82ef184934a617882f71a5134ae17882f71a552df65be90ac8bdb1adc2f650cb8c92452a85cc16d164942b663c8b3702e23002854c16702d232fa851c04103de016a5b3cb6702ce2cb27a4c0351661324e252851c98ab324c0b88c0284e32e9c1384c379c2e1c94391864308612f36020805a96fb2df40b58167164925161ba8944975f06bc19882de971b1a4c61b4ad783ea07ec16f4ad195ae1a4c5684b5396a6305c6794b11979a1a4c5e348b59e92315458848ad87f614e2452c8ad114a1cc445a48ad910e1cdc4564b1d975e2e340b28b1c8beb17d43394115823a04525c7c21d1e1209da534c04307d2016a1d0c6a307a60e842734125806e29a208ac121022a306208bc117024a2e3a7a4c16502d62e2a62bc16502d6315a62ac16716352c5e12c825d162d2c1634c8b04846f08dc39a8c5497eb1a645fa4d4180563d22688c38d05c21ddc11f801922311aa619886a885ab1b6416a86c49a1334246a081e11a2134260f181e71a11343616282c91a191cd62da8735046d075613681ef03a927a615a89e89d131b8c744509f82021c82423cef102a2211a848c6ef0a31421e2818d050d4600847694ef19de22e625becc0718f2059459f48db966e30040b98c8091a7109c2128b7c91a30eb401148c1855a2344460837d06ea234a460c2ad11a2230435e8e1691830de41ba88c091a30ab415786bd11a20dfc1c188c31c2e236a83ac6d90de22112839c13701a21d22837c4a50b0a14fa832c2110cde195a127c6550c9e) (ReplayFast.packedGroup 6 0x346e1948fa0982f1444286843296fb1c2439c4b539c4a1ce2096c395025a2df2316cf951ccd036628880d88247048c3164b1d9d16138a585d001011a3dec8bb4b03a2163962579ca8104962a2c72d81b68c5b04640938c188b7316e431682bd1e7129c65798b1d182e2d4c0a58a7094c313745f5816b02e22c2c30244dd89ba29845814ce7994e339c63b4d138d2a37e2686cd0b0dfa35c2685c6fb0df235b267cc05700b20cd2674c1651679339e0b38c04957325ac55c890c975b1be437e8d7a861b04cc1864bab8dfa049c1714b9982b62e6255cc37b1b3a0d8c68946079756181c5d68159157132967c383f587ea1382641c0db1f45236e46d8699168131a637c86fd194931463598fbe973b3a2c5ce4c238ce2125474984db20f52f7e75e87389753092c59c80a3175233e20c9c1931cde06ea429c21110a52f3e5408a8b08f92a8e5518c9c977315846584b5d99e6368c34a8d4a8ccb2d74332446d895e11b400685169763276444389da900f2fb40a58cf68c5707fc315805706690a1634c8285100d29fe03c8a7e974f1be46854b7f842a3d9a124cb7f0492311417a8d2e973b0edc36a84e4972f38e407d455b8ab628942b08a1495532aa464145318a62145a57acd1b1ab208a457a4b89895e33a228cc5190342137a551caa302ae2e5a5bfc24905e20bbc6114adb979e056456d4aff9a562bfc61f43d787320f5c77983c294c3054c0a78a60929725846cd894a94f3057453c4b5d84b22d724c6c127023e2f7a4b8c03512e1045e386908a822b045c08a497184ba373a20fc41f131a25c2021c51500863b5a590c6b30d6a145a586cca1154605645cb4a7798d22c345908c7692170f8c1ec8dc28edf053c0a98a76889b113462846ff8dfe05540a78b888dff1dbc626444d889a11445bf44a1818e128208ac1151e8e046c5c340458dfe0112467cb9d1959047608e8ba717610d8648588cf06c111265dc8c148887112422144a188d212825d8cce7023e048c5d84d0b83d20112487c35506be243a5dccb8902962a52161cd0d17720b0c5e74b5d84ba2d720cbc191032d33f60fc81b2973b31ec0a68b9c93e327c465a42619a6236541308b7099d342d4268851698970f8c3ad4971883e25c25e5c4b109c52aee6d384f1189d199684b8b60846b068c3328234924301e44904987957605645d8496997ee33f40a58b068b7738bc2dd44a187d612821b0c35d06c124f60ab8da6927316d439c49179a86342c1638bca921b24f41b1835d1271242e467890b12d1233e1af835506c6245a27ac987119e0d8c48644ed89da13d46254bd7876a139205bc0b71b712b965eb8ae502b2361a56acad517952ace5598bd519d2052c5714ab39566053c0a98a7ea0ef44ac4ec49918dc62642832d1730d1129f655b8a7c8d5b0ad4356505b93b21cc44ee502da0422832711c6691c4535d65108ae98e622872565cacb15d126463728990930f26041af89368da31a1c13c469d92fe1b4452042338cbe081c6ba855f080201e411945438802261c1ac869d0a852fbe579869317dd409e4b089590e622572485c35506b2242a7dfc6bb09c936ee8888a1c9b3f1cdc4d149918dba26423a2c7450f8d1ab62818fbf1e59150e35586a50d5a36ec2a14d9b928608344ae4ba586ba15945d24c479b3e366c2778c46a0431cdc508500d8e62283a804ce751269210e1aa88429ff727d439889f8882f19c420b4ff99116196c7a54ff593ee3fae39b89fa92cb286c39b8a1e883f0d8c1ae8964873f0e7c20f4fa58cda3e927e9c5e9094e212a1e2c6d106c61c5c1e288570c7640b27e0c6d10c213e062598f809f4b0edc7d24fbf81fa40227d2c6d51da53a1631085ae8b070a742c14de9853a1b346ddc707218535d62528fcc9a4b1be437d8d7499f71bc40e990da99df1c2c25890749757181c67d4ba59bae3a124f8cba5029a320a421c37b1b76210a480c9011bd239722c0c58113e12a366778bab157e053454645579e3a408404380670aad1556361855498e709741308d2495ab2b540ac8d62839307241394c0198f205d4600468f8d1e31ca6e2c05f1b893d1e08b81151761155677b851a8a8f151c2aa4f1183ee0c42780c1f7036538e602b804f0941302e65e8e3916892d0e1a58fbc9673419410890a4850b1ed41424aa1968632ec0b88c0a94cb299405980af1541299659c80b914c93bae7758c809de313841f88f869ddf0fd47ef494d86fe2532776ccbf02d62d1a775d0a9181e05bc6034d1d81b60042683cd1d1b4918166fe8d0720f91706337860483530ca40d48fa0863303342e08f6706313b8635c86c106293b4635d84de9cbb0dec72e48d9896239f46f548bd91b223341a988bc9d433a8476849ab9206233c45f498d86aa26aa4b5c98d12d60d744c048d59f22232c47d835711a93b7e06690209db7014c7754ed19f82399a750c3831ccd31560e98310928f251c62a48458db221124a2c1f500b524fe4a2893e930b06f47d5490786fa0e0c4c248c9865e0cb402d436186ca241a1adc35b06c223224b7c96f126d269e4d389dd041a26226cec37d070a252a13bc64904ed24f6463893d12951d6638387589a3b36742788c4c899b340c2664bc38426008a42dc40510b6161a2b1cbed1af20b1c68e447f8eca022c2e0806708fd0e8e04083a289bb13745aa455b8ac6))))) (q (q (q (ReplayFast.packedGroup 6 0xcec2528dd30dee4072096c12d120e09f433b8a191372282c7c8814684fb264c50089b1092225ca096c9a51382258c510896b14260dd468a400b8016178a08aca711089002e08a800b09b2136c2b483a50ab21c346ff812d123a0d0c5cd83830e620e1443c4115801615a42ac81150b3618f46ba4115801615a41d28559022a071c48e8343123a1cc46a58a0f143a24cc13e906e868727845108937067609f62008806822b136c2b48e910b72136c74881150ad2002c26c84c70ab2222c1b4836b1afa0d0c1a28ea30db624742b98eff074a16d413e886f134a2784510898114261cfc49b833b0d9a0a6c252810100f2208c521884a84fb16cc34285730e1a2fbc18585f50c1a11c4450827d204e21fc3988d6d143921fe4d289e113021cfc49b83211fde21fc53f45b986a20e4c89c85b9125222d45338171170d21be1c189951312244420087eb100f01e4739473f934a27845108a130e7e24dc2528dd310de201c895488b872644e42dc8449125222d40b88a668bf7286c2c28a0c848f178c123825f0ad2136c44385731116001450d89db13761b242fd488b9e0e1564121830b111615cc39b8cf7137e0cec1ae874f1af6459c1ee8934911715cc43ecd8719ed091e123825e885f0da470e42478ad2178c0058cf70016136c2ac872d067620943a787f510be091c1adc73713bd091e32d8f4b074a1004215842f00ea222c1b4887d06161a4c123435782d630ea027cea3009d02361ad88b906ae22da045c9ed138e25442008fdd1fe5013e87b808b011a05a400b804f021523161be8385129104b687b8f7b025921e64ae9003134121165098585144120b62c889e2899b13345464817937a0d644994807902e3f8a3f5c541107e10044e7475b975a34946db47559a1634346d446ad9e7603741a446639d7a28fa30ccebd111917ee1ae861084bf097c29ec00b0bc5148e00286c91762221c308835d1375097e2b4855904be148c479888d0bc6167c2ce88e711c223b476088250dd21ff470b85fd118d148e2b485230e6e23c2291c88d0bc615cc2cf859d0e6e237c47288eb090e14f441287fd0bfa443446243a9a0de24b42a0840113850cee2b9906f125a150420089c90b362742131c1bd0c31097e422856904be287475e87311441097e2f185730ad216d42ac825f09d616742cd863d028a070c39888af13c222cc4fe865d090e19e44968ccb198631ec41286f907c206040c18ee70ffa20b434d85230eb62b0c40a81e107321e6433183a8838726f452089dd13f217ec1be8401090e098c19d8a551342070c4be463d8c7a1cc44f089fd090e147649688250fea1ff473a85fd0a3a24da31eca4113ba27e42fd8487104a1fd43fe8e750bfa24cc28ec7ed204d097e2f185690ab23af42b985b30896058c12f83c187821cc41be89bc8783284c4f089c104660de41ba8937204e0b0686289a484bf097c33b87310bf2283a12fca1313c229044e084a520de1b7c1198825105224dc7738eb70276222c3aa8a390d961884331851d03360f744d2416399ce058c33b8731141e1294371906f0bf2208c4038383101e1ab44d0416394262784520888b094a41bc36f86cd104a208c41487a10f06058c0e3825f1bfd058e382893709ea01e489581630d323b64117863d0581097e509906f10461b3436f84a50e0a26944bf8e910202374c14d825f10f20f6c7e98a4918421fac1e04d6d8e622494507497f942626942528ebb20dd2116422897e99ef1cdc3968a1e92ff15a44bf4b0396063c8a4bfc7370e5a3af450f48458e5a178c2b985690ab225fc257859d0b3626bc0a287371b0e26fc6b686f306ba29544228d7a935f1cdc6b689fb125a20943fa87fd19ee17f43f6895e92ff178c2b489af1d7a15cc2ac897f0e6e361c4ef8a11137e0d741198d7b126a0dbc104497f8e6e277c50884a520ca339c4bf41bf837e3b3a4d7c5e30ad23af44d74ce78ef20da469582fe935f340c2b989af028a1cdc4ef8a11137e0d741198d7b126a0dbc6734d878e6e268c7db89be935f15cc4d781c70c5e13d46bdc73711163f044ef49af9b3e16cc2b985590e6e277c508906f08021294373810110464194407897f09fa1de41b48fb1077635244af841506fe1a1423e808f22a1264e4838d7b080217e42a0899304c626ba6bdc9cf13120e0c2fc4a718b16445a450c34714e20e1c34c88a09ae3040454b4aa980d241424f8c95f06f226fa468c7191b79233e3268fd488a336442288b6a8487325446789f104862aa2467c693192a233c12188d09adb277c24389fa98033bac60090a9180d356639689069a2326fc7cf89a299ef277c80489fa911b223447fc00511fa1cac47d488d91fe2232533ca67169d2e1e5c3815715212f9e0b78c00966f2f9c611816f02ee2cda611ceed19012f9e5f38c7902da2cfa5f3ceed19ed0db60ee836c900f221c1c290268a8f201c57b423386b208ca1a7c547069d01060618040897f15bc25f44bd8d7612f25f0c0831845039635d80e483530dbc0d44af197ce2bc2389c2af0e2522d60bf88b491ef05fc5f040a987163442020c041015104961ed8124897f19b47b044bd897e12f2248c37d2045108e1ef8ecd0846124247ac8f711e9352e443905a9a8715a469548ff910e1cc447f4d3183f20b8258ac6f11c91299e58a815714cd34ae0a2901f1c99) (q (ReplayFast.packedGroup 6 0x2a2c59c477587f23f7a3b8c4af1de10eae0a29019075644023aec18d0ad6050c0a280e71ee91d260ff8e268a63041437985308e7f062c0c4805a8e43162c0bc46f592a60dfc4c7400b80161792236cc4917fa3132084c10908d91b6e0808342811b0d84046469b8dce324a339c5851a5119ae82c8e648c7b3ebc20288210f4918d62c4840522a9183604585de8a4707bc29145fb8e02388a260c5cb098117d636c89e90be900fe01f8efc8beb0da474745e3981213722e4c20b06f238543e88f168b871a1c0e986170b8631540ff83ef108204dc71380c304e5171e4e789cb0e6e27321eec35d1c32081c8b3833f0e9e455a071c11101c60f722dccf711e1202aa2d6c77115821a5a187c5990e963b8c2b48d1d1795036618780d889931b0c2648e3e8a83096c697453d86522c520e1c1c3102d148e3ae8ea48a3b409c276c88712ed13661ae8bb8899f085c5e1408d811a22f20b6cb95174605b458944cd80a23d0a263c5890b1627ea260c5c701150c2e0b18887061610ca1d5c6851c950c160798a9e8217022c2e384390a6e15a426784c10a6a042c0a286f11bc9042e59b83ab0216005c26380c5072a2cac18244c7919233ac05144398116171c2ac85691eb2221c28f843919ee1cdc5088dd3134510e621c8e6689470cd488581f11ebd12663e08342886710cc2fd4439941a374c50d44338b1616444ff442b929a24fa20ac6b706250eae7758be7180108ce1d582330b160eaa1eec637210a38fa1e0c415228a008a1d4c3530cd50e7e24383ed0fee1a6a133c0990f4e1ff42fe869904cd0d6e3428f5d21020f448b784bb08290d0e37087208617161481042c193c20d6c4ed40d3988e13b455d408b8016022c2e48f5881170b04069808b0ad236ea160c0d3011615a45104147a032051a13ec3851505091e78f8e768467164c4164163910e2592069c88701a5045e0638f2281a7022c2b48964811722342b780d3011614ec119800b0b9215640a2811702c612bc29d8145048e1bcc74d851307d6127c7d480c70b16131c2d08634848f269c2c584010a823fec3a7867d10d6384412f8e6682c714ec0a28117090a14ec4f387eb104a1ff46a58ffb080219f422d808f1845045e88f8499092e045c464858b04fa0014096ccd50dfa328a08bc53b0b1609f409683dd0009034e119808b1382278429d800b0b9212142ac814501a627f42c4892d19aa20943fe8a410dee1bd408b8a13095e28fc56186ef1ec5045e49688250ffa17f44b08589094a44ac87482c1126d034e119853b0116051400585c90ab2126488f8a41147e27044f084010a7621142a083dd10520f044c08eb70275022e119800b0b92058c123853b090a15642c5830b095e022c15281c711061bcc21c86731712144c31a8a8d0a8e0e7c31e8117070a4502045c559090a0c2c257808b0dde144c1e5849f01a645da045c58b0e1a14ec7d882af13661b6c045430b8b160c2c0e383430e62282c49784a520ed0c2e2c583a90e9e21ac41187c10a7626441858fb10115091e88f84850ab2162c3f588230e9e1f0443582470616071c1a186dd0e623fcc4398958868727745078bb512650c2e4c8825f133a25e450580050706427a12fc6770e6238444d042478b920da4123834282c708cc4f0800b090a156451f81630a3a27f20b1c23300161564242844b223e278451f865d080214ec08a8541104a1fd421583a502c508ce2b788870a7608cc257825f0866051400585c90ab20c2c379851307d6127c0638b3688e30d7467f43dd99aa1be437e8cdb19460ccc3a4430b87ba128c2c48fea8467002c2e4853b04be051421983ab0ab20ea43a7885f08e20c2c194823288e3097c2ac84708867097c00585c90ab2221c24c8497086612bc84044c7948a293a251c9bb000a276c733835d0d92199c67f44338a76051423888c908660c2c42b881f20de40b2219c4330467335465185230dfa26fc50889df06ba08cc659836f126911c61ee84338b0a40b21eec53b10fa148a12fc00b04be221c2ac83dd0ab20c2c42b881f125a10ca1eec4851f620f744d789da87bb0f742c48433935e27da1eec4010a8220943fe89af13ee17f44ad425f8016097c25785c921010d0e24c849708660d0c1988333156d0d0e1b4842f072e390407c894484bf002c29d85c9090a156412f82a5038e0d0c42e88570fea207c3ba906f110e248c4e880790f350d0e443830a84bf221c242825f20590cee42e83a50945097e837874f10be0c2c12f89b686173fe44ed868912f5097e1b48fb104be040483788290f1a161425289db000a256c33389970d920dfc308815102f1097e080906f10521e342c284a50cb61cdc4ef895f0802265c1bf915100ea05e404781510999091e2648ee90b5a2a32005c56f0015041e0838042848728e40cd8fce80173af44468ebd0015070e1ae83651229051e00d802108362152045d1090116451c700892c8017097c12385e3001615cc2b4814509b60e942ac81470b36090c29e873103862872121c9e1147e28844fe833b0fe60fb20a3c573028a15640a382430a7a2ba413ec6770fd61d3c4358731141e0f048b84243874a156451f89c113c228845098a410486197419d86df094a0c2c1a183dd12d637a44c041478ae615640a3853d0e6219dc4c98a1c828f26944e08a211426290437082a306ea) (ReplayFast.packedGroup 6 0x75464680c30262282452c85a1181a00dc556802507160e340578cb11686040c188811903ba09b400b90bd01460a4c14683d5092e243c86980bb199909b60ee838b196216d409880fb057e0c8c3e387930f2232240fa873f07aa14d466986fd13dd0756061813114b21684193826d0146006400b81d50a7a03ea193c0c3141229642d08c0d155a0c9c66985cf19ae05d465e4327804a29642d08c0d018604c45048c9701720c9c66685b5006e046c1f183f51fbe3bbc1f78cc5199210941cc846487eb333464b8cd9085207a41f28ee504ae112c7fe43278b6a00dc2e885d90eea335c6698cd9023613bc5d3400180023322177c03b14b216846e642e38dfa0c9c02441ed9a6a040e57f8c5305ea35da06bc3fb1fbd02be1c68ca08113030c09882ff01f6005c15e8fd7014500ee06b8ba1155a055c6588045109a030c1c58389192e2c3465e8089007633641fd83f4807721340618aad1742011406b815719620e2c64b8389161a32f404483d500b2040c606811f0172009434a86fb05c6395412b8259007632340208cc88113047c0f380b900b607b46448c2904521f143e5875f0f6602241448c8d0d2a02ba0f6c1ed03f2323466c82590d2a1bec1714103997a00dc081817519d9040e5d0884d155a055c6588389161a047c1c58c970172040c022802508d6173c666891119a5040e06b89f31099035e5d08aad02ae32c4022884d022604ac09b8c0d161a00dc06b82ef02061dec250838b11a2325a250c509109a04e466983e307b633342508cc88a13062442642ef909a04e4669812b181a015c27584ef09e2335c7828cc8815f3f7c66c4045808a2d1405782ee808b03b403a8157196221340618389008a2c3465e818d05e204ac606404581da01d4175884d0a12334c48a815719620e2c1c48c97161a32f405c86fd05e20e0c0228c0d1ffe28bc45545098b6a03b403a81571962213401385d90b9e3334676838b071202ec64b8b0d197a1a6408f81e702ea30347ff850919363322177c0ed00ea21345a28bdf05de334c2e78ced02ee32f2177c0ed00ea2f7c5a28035109a2454022c1210b6a03b403a815719622134013838b0712062c0c48c97161a32f40f386fd008a0bbc8268cd9191a3bbc662491589d60bac0808fff181924460f387570dfa3342483c5d119ad11ae23585d11d2e394a31cc0c90aae18e2479c5d722c923c620790608bef09042fb915e892b0fe424a805a91db07d42bd42bb895e0aea019c1fd006523ae5f68b8b02e62c6a473cd97188a05cc5b548e5997e238659f8173180d237e63a816b167523460f38dee919332c455681571741145e2d084d70a2d231e33b867913f90a2e14582110ce2323c1268083035e016a241cecb09061d2a3a1c5690b2a39446c582708817175c04544098812102c3a148bd8b0a423a45cd0fb1f2e18dc81f483f9e9e0c4a088cb09127a2fe2087c1a11cf23d5204dc559107e02c42e3401f9a063e5c088810f0136138c270801f00ae3e1245bc101064230f245ad0b51d35229665e8ead18f1195e6c28d3905ea31b220cc2170832195a450c6b70d660c523eec1ed1e210cae19581af1f41179608585e48e9b0ca486d83110de6340a1e8c3690bea0ca41048d031ea100fe22580990b6637d4599403d87a2166c01e803f0a29087610e874c807b166c01e404d8fba013201ec3d100790ee67d8828d0c12415c3cd40718e16362c8788e0309621b1403880e6801f39f409f800f01cf0ee4073460d87721832005c3b900151cfe1dc873e8b870ee42e145f5877217d2260c3b9098110e61dc8438899f0ee426743c187720f0244ec3b919d5051e1dc8146848f0ee4123410b8772042a045c3b9011522561dc907291170ee45ce487f87722c722aac3b90aa90d3e1dc834e87470ee41d1487d87722322145c3b9051504361dc810c90f30ee455b487387723b7220bc3b9082d21be1dc8c6290ab0ee4723474d87721d32209c3b9082521161dc8f68897f0ee425f420f8772083a420c3b91d0120b61dc8f3e90430ee46ee44bd877212f240bc3b91a9900b61dc802c8a4f0ee4293402f877200ba403c3b91ded1dfe1dc8ee880670ee401945df87723a9a149c3b905250a5e1dc82968af70ee4761453387723aa2285c3b91bb112ee1dc8dda89070ee473d440f8772103a230c3b91d15008e1dc802280b7016c1dcc461077111366078b4702e232fa1dcc8a5113a221c452889486b740ac43443398e2a2cba15dd03f1f06138428986d5034109c62ed85df21e61dc2073c0e7057605020f9c44d0af507462c9812f910e3fea082c5930b12288204fcffb13f900f64b383fb1d0e07cc3778685209212bc1dc812f00b600f423d809f04e100f625783b9025e259c74381f3020a00f445d84830daa142a082c9671d0e07cc377868520921dfc19c81d1097614cc53e403f92ce3a1c0f9803f020a2adc1ad47118cfe45c234dc67907fe121c22d40ab889602ac6334435894a0a8c1ba869b0e2210d23fbcebd1cbd19ae3c5817c8b7312bc094410980a6015c02c8108885723442154519a1c201ca0b6c5b9171e02920b4c4af0a3105460b485a102d905366408cb3029a05445d18aaf0b42415c0b4450b8cd6142c7cb45438abe150a0e8ce9503a11fae31d908e8fa303847be47a58d663b423abc3e3024e1d5a3cdc24b1502))) (q (ReplayFast.packedGroup 6 0x70c2b4814509820e2c75e805d000e033c844905d0111039625780e48473139477d80e48267037c02e838d03ea1bc439f8535026607ac18986c317ae40a2099c2e903220ed43148bdc81bf01740038189071a42d407d8dc111423b8418880df02650816161892a83d71acc20a4115822a14720e1c00703120e2c1c690f9056a0d2451590bb107e37020dac8c513e1056e5cc8cb0822b251c1bc838513e21cdc4e0410391aa25ac44387310fee0d544de40bb815e13042eb903700fb022403e83c7194e32fc0e8896a815f23240ad8a7917310226446807d194e32fc46a896b110e1644806407d957232cc0bb8b3c80db239c475815715ee29bc0b98a9680cf0c2c08a405d80ce017430c4067871a0e2c03380890db206240678d1b0e9a07d45e685350de214f42d08d030d7e3d4c1e584c10a2501761c6838b00ce022407b807d0ad234ac17f85d7015e18dc0038523057e033c02e86bd1c821aa439f829907aa08fc75e842b19722a9c6038c8b1976327c01280bb006e0bd41b6405d871a0e2c033808901ee01f42b48d2b05fe13242eb84c10c6e001c0c485b5019e1c94054842b044a0a5c14a88e507aa42fc7fe80a300da32e402e8a5305aa094c23c8e2719822a9c65b8693100501f6057838d0716019c0448637000e148c07b86d91eae3d4c83184df0f4a34ac17086a90d7e1dfc39f8d5f1b06090411f823908c201f421581031ffa118c21885da820723946b585b280fb30dc391864d00f903662158ca6815f0e341c58067011218dc07b8189019e14d4048857b0b9e0a5c47686a91c820abc39280110153040c1f240898db238fc36185ed0baa1392033c38b057e001c0c485b5019e0e340198067052e3dbc1ea85350112081471f82df0d7a0acc74c823f1efa13042b48725028a223455183e508562ac465d86fb03d627ba044c0cf031200cc1c68067052e14d41f883e907623dbc3008295074a001c26d84cb0bb602a4044861881531b643a68b15061a03646b340898bb60e34003838b04fe148c31b81b5015202bc0448249134241a444389a2811300140448c2520d21a4c1b98b0502ba2be2057c5b5015e399c4cc87310e6e26944c489430b320b4c8ac867b1aca0e7a0dac6bd0c3502be61280af0d2618b469240af8cae2eb437e8d2d05ee310a044c9a106ba260a033c0cf031200cc1c582bf000e16d41c6806709b61354148873f2146075c354874d0d821af415786370c32022412487551282260c1bc8d931ad236641f389ee81130e3404481c304da30dc3928599028a02bc0da4291800e357a0dacc0b154231a42ae406787160e3416f8ad7036a0ed439f40079d7a22340c482930a6a0e2c0038e0d07aa0a3414885b5019e0e3403384c10bae15bc2b49001028a040c1ac82ef028a24c44ed807915490d660a28aa5195e32b464e81270d261bf42958cb5102a00cc7138799195232ac212801285df329c38e8cb280cf0e2c0038e0d051a019c081c1c304da0222033c189052614d41c580071c1a1b6415f83d50b6a033c1c680671ade369465886fd13de05140f58f57006636b2033c38b03120a4c29a8007051a0a44067838d00ce0bbc3aa835909360ec408143598db215747ab8a690a490bbe01990630f4a1a1c89a82e080cf14d436c83b500ce1de47ab8f5320c6137c69590890aba0b8435f84b307ca1d540d685b30bee008c346851880cf126c33683b3087e1104033911884db1cc439b896e800f0e2c1ac800721e642d413684c107c909b61468189000e03ec00b911901be0e2c879834b216a0d64067829104da389c293803310de0e3426f87a50882228436a8e170d0e18741cd8aa1194e302c1778ea10dfa1cc439b842713c1001e1ac80cf052206241368527006621bc1c5838d09c2062471384c107c632cc64e8cad195e32a4655898d0732001a1f2ccb3194e05d460243e3976e3ce41ecc6b708dd0d66146838b06b109b6146838b04da0d660468851064f2234191cf8d09ea1cc439687f706be24ca136c189052614d41364287800a07543fb426d87160a3414881890526033c1c68755000a1fdc14390f303aa205c19341d5a1e609b470d81d4850f0e341c58755000a062414980cf050e0c8c1938cad0d2632d2193c4971f36175c2704323800a42d407d8017196a1a4c65684970ba2175c75990f10aba302a177d0b501da1fdc0028e171a7e329c5a08d590d2628dc49a89631d910a1e14681890526126c2b783b108821384857911884db43cc51181d58a422ef4349887a815f06241b0856f1e2a02bc14983b10a6a126c081c44120c602a2057c08906c20d4478a81c3015e188406790bb05321aa435e8ebd21ca38ec5a4851c815f249c1ac836513690226044835d06b224ba044c91306ca26e2035c56f076e3c9c336856d102d00ee73582868003000452c9056800300ec17781d5015e030c0988a09197a0224000801700d603ec3a6810320aa3ff2081d07100e610aa000c0af192e00ec17781d5191a32f412c8a590b42303417b808903b62ab405c80c30262282485e844b20e20004666810301f61d3408dc6991d41040e52c85a1181a040c08d8cd30b9e05d466b410381ba00dc0128a5902060f941f183d919b2334c664860b09ad000622585d908d200046694103817216d401b80251e7a01e42458175120e3332057c03b05de) (q (ReplayFast.packedGroup 6 0x3dbc80c8037002e03a4173810d035e04dc36c83f30059011e5988c3318a609746268a9b1502055c7ea88c2806f31347d1814115362a040ab904b1185009687980db03e600dc626800718662cc40128113187d00966298b3104ba411c54d8037189a08ac05c81e7050600946328a1702ee31ba01bc037208e2a6a01bd0f305ba307c16b8c3f000e30cc114836904de00dc598825d18a500de0038c3303ce43cc15f8131166202cc14187ad0ed21df40128c65142e20648b28c6f18d616d42c7804705c500963d787610f6a00945988037103a1d5c62c84d518d5044e87982bf000e30cc059876d183e314c82381e1044e097454d810902ee0a0c2108c6f0f621eb43d78a170f2a1da43b08c65034e1df440e844f0bd6068462c4047800e30cc05c851f0226011c09388271c6630fc06d90e3057e1b6416c8c4d183e314c11581f316620974084828302ee10843d887ad1a5631bc3ca87691eae285c0d3877d18ca17ac22781a1834231820f9c0c31551042605c825d20be42ca038cbdf02123824270852d0b9e362c880847500e23b8c78e90f121ce28f4765841d0c9a195457d81730bb2001c1c482790d1e0b041c081d1026615940f986f5116104ce0e8809f0b1e284a084c17305ca138429a85d90a5a173c09c800708ea17b408480c9005a0e240eb872505de2a7c1b882451776019c52d8ca319322e8c6638ccf197e415c08f83df0d3204cc5a342ef828a0dac07a410982e60b9427085d90a5a173c00384750bda1c941778a3d08820e24033831507022b542e38d4b13aa2ec44f0896d13be1a4436f898b094a0422177c06719d905ce27085cf08ea1c9417284e10bb214b42e7800705de3c7476590f11c122bec8738a8b147a0c8c18581d1062e11b40b98b6d11a629b218bc5c70b1e2722185c38115aa368434c8bb085df13842f684750a5a0b9417785cf028a176418590cb068d0c363958fc28617439c03383810583352c160430380da037471a866485df17642e782ef0e1a0d34324864f2196085439490670646056a177c5cf1eb2019c0818cb285cb138429a852d0b9e11d42f686d909ce01c435f82ef0e4a051409c86d9220617642e780070316016c7e48331192a0b9421987dd05eb3a8465f42ef89c214d409c818b00b60cc421741079b2a31340b88b70806f00dc7a4401d802e0074379810685c3070c2a742df8de61eaa16ac2151fee3d6c6ff8e331d310b4e08585e085973c541db866d1e4e111c1fc90408587124c894429589621c2c75a866d0b59093684d8294842f1b647c086710db238f41268217099e03dc43f424d8ce238f41268251035e02040418461041d0a6646588cd0e6e1fda14bceef10e60c5a14ac61d19c2185a148c82b0f7216bc37d8898850f1dbc678426d840e07bc3a9823484c317445ef4253992e1a6466642498cee1b8c48d40d5849202cc06a424996c202e453642419a6e356c12d8b7a847f0dc406e423989ea26aa102ce630a0d022602c808883fb1b3416541f58ac20f720f7c3531ef107b637885c283ab12bc29841c38ba6102a06ec0dd071d067e5458ba8826702cc4b841098ac20f1206fc30906050376003839081b3082c1bd819e819f12bc29783cb212101763e880de80833af449c4007800e2f7a019caff03d9001e02e803321e60e2c0c480fb01ba0d2400380411d7a10ac65381031119022636a83b50bfe16da03eccb516922432019cebd00fa1cfc06783f1071a00cc04485350716010402e8007111a10ac08187551b2237ec6cc40cf811201f439f853509c215a40a284c118a21c941c5805d000e0362019c08900fa1cfc29a838b00ba001c0c480cf006613842608569028a314439280d9847e2232044c07d0e7e14d40038189019e022401983d91fee28aa044c04100fa001c1c580cf1f7a1cfc29a805d03120e3406c8f751bfe1adc35e86c3057a3a643e884e5011213042eb856914d20ed421e810908f640a44468233105e1474002806d06fe070c4d140d9800e28ac03ec38b008201740038189071a0a540fa81fd01b201f409986c3100e0d1a06cd0f301f603741a4808d1d7a0362099c38d03fa07bc0fa82950716010402e8007019e01f470d8fbd011204cc04885d90b9e14b42418fff064e092428e8e6707ca09840e181d5129d04ce1c5838d000e0174020829503ea07bc0fe807d011204cc74c83490fa222341918755049214743fb89a3070a0812099c38d0716001c02e8041052a07d40fe807d0982175c099888d09ea3e340e1c51d0e620e1410287f682671d5414383e501bf0d2415e8f7c8113218c7c58a2880fb023475e842b0111010602e800707160e340e18ebd01be1864099807d00820a540fe8361022a02261028d691b321bec3fb407d8d6a1afc36186bb095e411418a40418e7e14d4099861901be0e2c0e1805d0312033c1c6804100fa13041f984e1207e22840198a69076228f484482390c2a005c043825280fb18641c58ebd03860174003838d047e051451e85690de22284038404181121cfc29a861901be0e2c75e81c300ba001c1c686f30482139427088a10982175c2b48513028a010403e42418e7e14d430c838b1d7a070c02e800707621d0c0a2823f822a040c653423986c240040ad40898e7e14d406f8189019e0e3418881eb047229a407283f30982022437985128113) (ReplayFast.packedGroup 6 0x24406983e3052e2d74030871d141902260048335206e01dc01d8389000e386c0e28e8f1e0216c4191809f0a3a02646338b610ed625d2043c009066a40dc39c407780ee062c5ef407d9c362bca03bc009007600cc8798389000e063402d800d14d2389c1ea83eb00ee43540b940778b6a43cc1c4807702263e340b788d480ef2a141c480d516ba018403b817716ea2dbc6898b6080ef2a141c48b6b1c3e36446cc8d8d1b262f6c228803503d236aa030c0d5022235446cb8be31b5e2dcc0f4812112e100ee01983892126030c0cb818d038a05142b48148806701f406489d7001200ec44a88730e92021c82b806121ee406c5fa8033098201da043c07d019200ec4398009112a00b41c489d7000e022404380fb0a9240042b78ef4810f001c0518273011201f4064803b0e9222541c48d01010e023446a8ab9121a152421d847d083e02a46ab8d55089e2d8a054c69916ee096c69940878712021a051c08900fa032401d8873071234040038ebd02060e240648d0113ae0c1c0518f3b194e005c08a88532231022603e803b001200b4044862905d1028e1f284c102e5022603e80c90712340400382731d7a040c043c51d022a2dac2a08e1e807701f4004802d0712275c00380a300763af411e808701520ba40c88088815309cc1df8274810f03241c48d0102da02ea01dc38900fa275c00480a301923404003816d16ba3af4054800700fa00241c489d70146021c0648d0102da108401683d50b6a095c6568c851922078401d84ac810f01f406489d707120024051802d1a02001c80090f7010e15240328279015e03ee7d38cf881772d7405440af992a3e44054c947194d028e01680c911e6205c1f88087002e03ec0b9407d801202a419a400987120cb40ad8009028223cc03e83c9011a01ec057407d865a056c02881f7028209840048389000e340404685490e4e040a004c38902b601440048d010236329c75e811480130e240ad832d03fe07c4028800701763cec03d80170012046c0cf80a30d2a01f20adc32d03fe3e3c0fb805100b20e2400387d121e6056c0d08b5d147609840d38197212606bc0a2830f085601b20d3c0f521ce10ec2a48f1d186106861c4832d02b6398c3e881f11f1e07dc02880071cce06840d380f521ce43b482b80630eba10ec2a48c31042a084412781150a3a15045b541a7800e0e240f8832d0fa2056c73381a103ee307487981ff00a201640cb83c91596424c0d38229060624120d3d09321e61f4486a826116ba069a0d7c863060614720d3ce67159630740d08229120a2c5c0ac8d4e8343351461682f71a45056e87981ff1f1e07dc0288389000e056c1e4808d1f1a0c8c43190d504c22a1a0adc00701ea439c87680630eba10ec2a48c31042a093c081414183fe01441c480070282340408d815b02db325446a415b992a067a0a0c33503fe442c1c48007079205040b68f3b00f6002408d815b033f18b4653415b99e61a546d14141811a3e3402e8b4311b502ee003816c81533af41c4814101523a34196873903161cfc0cf815b04aa02ea0cfc38902823a3485a8ca703da04520a0c3891d1a001c0a08a811f4e040a0a0c3891d1a0232054c0c3031a050405483891d1a040a0a0cff10dda3b547fe40a987120cb4061805b1d1a001c0548a81032a067c08a8a5e81530e24061818d000e056c79d90b5034214d400b80090c8e02a485e846b10ea1304239859b195a000434c8c05195e32ac278814082b70e240c6800702b63244653816d11e602442e588730e9232b46578cb3017e1a6438e8931154a32a465580790fbd06861c48f3b216a005c05490bd0982165c0d3416d82b632440488caf1a2632d208dc389000e01440fb8f8f03e20cb4139828f222a023408d87091e361a2c2cf816c82371d9400381a1217a005c07d811b02b506863b281a10aa6069e000900f05822a9403c88048343001c08dc8f30235065e00381970436128a0cbc1971f1105260a281c100d205246f84197828a001c19a81f115ba09ca08dcc91194e046c656419584220944322879a82df085474180b90192085487680dd038e04dc0fb8f6f0669055e0e380b90192085406e90051ede281c876414191d227fc2b08a0a82272b440ab8b10813f027c086c8871fe9031607784328173085483f824b01ba06541a3407b9c5e1ab202fc2c704522422023c223040900de01b89eb0aea279201bc5790aee27fa019c6510c9621e423c402580f6386c6298a4b0066415c54d84bb189a30cc01b822b004a2e440ab805f008e230414c8f010592307a023c3471e723dc44618ec5070a22fa012c4bb004a0e4a019c033000e181201bcf6f1c361e6c2668af28067313461984bb027e0cdc59886050066011c01b407b8976001c60d8c530c0a05bc0628f2318de3b142cb873880bf30fc6268b911c3a0b1414c4047897631341158a9b01ea1d9430240378166009488c8b911536055c02f8dc500f6309c3b387db06ce0afc164909b183d00ce626822518662cc405980251722314c12e80470192439c01b8671017230fc08f82c503ce0a6414187b10f9238c41758033032e395c41d8609121902e66268c531662097411280b3026e275c05c81ff065a07dc6388609183e1a54164893a817316d4210802d102e0f546328285095900de0128b91008e2cc46198c5304ba)))) (q (q (ReplayFast.packedGroup 6 0x1cdc0098981111a0394067852d05d603a4306859b0016022c06e910b19f2127c7948a390c56188465a8e2f156903a607287311d7a2234009873713020c8402589c10a7604dc03b80dd00ee001c398873706d624dc00a8d3d193e1d6c34c90f301ea33f46b98adb03862bd2072c7311d7a2234009873713020c8414d804b138214ec1758137002a0394003807701ba0dac49b8fd114723e941608b0b0abe01e45718acd038638aa072c7370e623af44c0801305360c84446837f12c2012c4e087ed126e3f4451c82390a76005417581371f4a0b0458581290abe01e44fe80e50c1a147c2968dd314250396260859b15da2ab455e8ae3003e438c0b38286819f14ec0338a1301530a6c36687050dc2040425283430f7e39fc3f58848809714ec00987310e6e3af445781370e7a0cdc1ba80a90a5a012c4c08321019e183400585730b36121404f88c7080a0c841ba82a3066e1b84446899b028a04ec3ea87d30ffa1ee43e0845b08b207f41a182f9012605940ec812518f9033e75e888d028a01dc64f404b8e62004c1758ebd0db21cdc05484af026e14b402583750a761bbc88f809f118e101408280e50f2e0dbc074863701f23a6c06784c1051605a2074c7970db22ebc27284e30ade043a072c337126e246410381cd0d56384a054c37505461c1429d86e100ce284c25280e9091e1bdc406846680971cc400982eb1d7a0cdc1ba82a30a7604dc39b894b02223fb44fe87d3223e203c509816d08cd004e3988ebd0e6e012c51089a5026e05d44e080a9065233ec446851d022a04444fe803d00ce284c009882510523b9c75b8ddf1fda0d4448c86a11f4217141214013894a1b7c4e088b3115e3f3415c88bd20de27842ac8e9d14721b2c33982ab055210243f080131bbe0d4448c820906561c6c07c8be10762016a009c6df0faa1f4c773880f0f1e0e9c00984f681531cc475e8737009628840ba89c11dfe26944c086cd053a056c8628687206a140c0e9893712ae0fbc072820701520cfc51c87d30fae1b543a78197142621141e786530439065e36f84a5204a22f20adc7310e6e3af44e0804b1442269409b851d022a04444fe803d14261b7c0ad41758e623af439b804b1442269437883d1038e3f2c4c089370a3a05d451c86d5110637940338555159e22347d282c1016241ac7dd404b9d7a1cdc39889a50de204dc70484b119de027428e804b1bca1b5451c81758c42065a025cebd0e6e1cc44d28199026e38242b4809d00de14746778981013e12c438589c1022a082c0ba8a390b9a1b54160804b104215cc78b8eb90d3505d610587311d7a1cdc4c0829d026e3824463809f0ad205d474f8a1302663c5c36f8de30faa1f4c3ac87a70ffa13cc22e41758e0e3af4398873707fa43043ea817483331cc475e81371c12027428e873719de260436684b10e161bc415b86c50daa28e432c8621032e270408a820b046224dc1098199033617c44188e051e2d065e4c081c7126e08e447c409d99de12c438590c50d0e40d428181d307de0654721832f0e921b54149809d00960a3c10c8c2f210d06568628fcb19de08fa0c8c485092644ac160418d9e522782050c6f30d1a166c249904f1e42325405083cd0c1e1d24416831282ef09ac1ce4175911a0cdc4c081031eed05ce37e8a5082db04041ba82a30dc21c1c37e86f705f603a43df912712a9056e366829d0ce505061a1866b0f8504de75e8236825316242af80b10fe639d208dc8bd1c0245c2089c5850dce1c0421a870f01d1044608887d5104a18d2088c20b04cd041e8a48a3e81f703ec2968595096e04a207dc5690b2a2f146f98e510fa2433c2ee8eae81a30fe4068805a81d30a8c1ba84a51c1622f425290e8810f021c12040e795ce36240ac8bd881c7237c64f40df96ce05941ab40bb8c6e02ea06ace910b4203847578f7f17d5034e0008b548187158463f40bb8576007a059cd030412038a057c9350e5a24ca054c29d1d0a081c1a98838801b011c16f81cb0019028e051825d122d028e5b48b23058e2d6a046c2cb092a3c9a02cc5611259014602c80511f92016c42a8d3081130ccc198805a810f31cc5af825916c901f60fd84b880ef04dc00440638166079c031406f92c202644fe406d9afe05645e8406384ba3cf2030c8e102ea05dc59240478de6404c18a403b824e047c5fb40338c8609da016cb610d322db2004c389006600ec07a90e7001200b451380c900c61d7402383b10ce245348a190cb028a14cc1a34047806600ec51390e70012205a01dc077001200ec01990f30712001c19a804704c22f7c26085cf03161cfc030806d038a3aac7478fa7064614746d8809f01322c64536815916e101b65ef84c1028a288c80c854b0b3215342cb85951e02077c046809f020e01b48508445058215946528841150e28c44bc8613125d01b628e811521f901865408195179e01f407d851d022a027c08190fc808f002419a803b006643cc1c48007206e011c125819502de288c0db866f0ec6038408a806c808f00ec0048077010e01bc39f83d5066a40dc01990f30712001c044814514463c040468029008e0182037c87908f50186046809f00c22dac11684551b1d018608a872f04f1011e1c48145206e40640c58e63000e1924327865500de011c10280e704e6038407482e10612037c5f2806d0a9e) (q (ReplayFast.packedGroup 6 0x2d2c0dc8ec7039206ea063c013111a08dc01c84c1007e012c05989bf0b66030c04f8a410fee0d8c4af809906fe268c0e380af0502034c7998b4f169a44945168e3309b9030e009809f1482030c4af8099018e034e06f80d2818f3ccc5a840c380261fdc52087ed19ea02bc2b282c1102228dc0d18cdd21063b1c1ca40b38026012c3fb803f1422223411b8039098215cc52083370186165c04f85c9016613b409d87d70f1605e4080809d813a268a061ca1f028a030a059c013046e00e41ba89a3066e045401f84c1089616cc0c38d048097004c01f888d046e00e426085731482012c67b8597013e031c4df818706ba02cc1b780af01c6402c27680e901cb2844520883d0fae1e2c072817881c7004c520888d046e00e4260803f009633dc2cb809f018e26fc059836f015e061c5088105107a1f543d38fb909da038c072c10101c9038e0098a41111a08dc01c84c1007e012c67b8597013e031c0c389bf01660dbc05780e3020a20f43ea87a71f7213b43e987c10306081c1ae870b0db20afc50888a7115634144d188b90dce0a8c24082fb03ba2ecc1ea8489077a0f4c62f8c611eca054c54c4105937e0454074c37501cb34144d140e3911a037c0008d271a06236442640df8aca39f416040b3937e29041ae870b142202cc06f8a77180a31dc82b8ce881bf29044df835d0196268c0808c15189a054c37f8c831529032e19480dc818f2844520862f06d23ec44d180b30976257c799810100df026419c80248097004c01f8a11111a08dc01c84c10ae6290432d88a711561cd429d84a50ac241bc411880f00de18bc15783691f62012c4d180b31a9245844af86e7020213f460d8c2707b606040c181be80df14ec0098237098222342b9806f148100fe009888d046e00e426085731482196c2ca859b143e027c2b08059104a1d3c3fe885f1e961fdc01f806f937e05140fa84d906de02ba01fc6d90b2a287c38682af1f6213fc4af90cd001500e60098a410cb61cd411b860d00721f9c306851f111a290401f804b9422290450f8067094a158429f8dd30e9e268c42f862f1e961fda01fc10b05a61834765874b1e3a3c0c86c82c10aca2e1201cc013046e183428f888d148226fc1ae803914220b4c085803f134634443e9880f08ce33dc704874b1e3a027c0088edf0b1e036c5fd403f802608dc3068a41111a00e416983f7142226fc1ae803f0652012c44e895f036a19ec1058f6b0faa1f5c3a7806f0ac2159467b8f1d058101be32d8701046e375c837883319ee0ff4765404b846e14dc306403f802608dc520888d0c1a00e41698a11137e1fdc29b865b007e215c3448f4b0582158478e8cf6807f0a7400982370c1a0fdc1ae881f1c0a3dac0f7833f09da02bc31f8293113a22f443e8cf7018e233c765403980261cd43f340139d7a04dc3988737007e288470487311d7a1cdc01c898100260bac09b803f144203ec5098101026601bc025851d06fe0502025c04b00721cc475e8737007e288400982eb026e032c58180cf8826130479a40cb8e623af439b803f1442223403780130072260419082eb026e03ec5098101019601dc7ff8b2c80df004c17581370e623af439b803f144203ec099803913020c845098101011e01bc44680cb000e01dc7ff8c2b18821a6413088b68197004c3988ebd0e6e00e44c0832105d604dc01f8a2101f6284c08080cb01c63a4406f8c128197004c17581370e623af439b803f144203ec50981010072012c4468097047201ec10d83870da101ee1a580dd00f63eb4885807701e6112204bc36b0c11012e3988ebd0e6e00e44c0801305d604dc01f8a2101f6284c08089c106ea0d0c3df8de70276240a01cc0130e621cdc75e82eb026e00fc51080fb1426040438586d900962704704856911720dd404f88c70266061c44680cb00720a9c0be820b0f1225843fe869b1c5a278201cc36f0db20404457806f0132025c1468797147200e428f8f57042e42ac8368b8c8073188436585e706ea040435880390f0e1f4c0bc8f9d02fe05541cb8c6b206631c201cc4a70952188432c86cb10561f042f88fab031e076401c40cb8e621cdc4e083750546040437089371232081c1a082a70fa61f0440782fb0dfa13e427d86ab08a60732025c0130e621cdc75e82eb026e00fc51080fb142604041b48fb1111a02cc28e837f009624dc704809f00de04cc7dc866b0f51012e0d88fe71472188438986bb055e38242b4806f1bea009459a8b2f02aa057476d902f00a22c9c53188bb041e439a01fc7310e6e3af402589c1007e3dbc067407d821e183201fc7311d7a1cdc02589c1019e21643988ebd0e6e012c4e080cf1f62147449b828101ca0da4157853b002604dc0338a1301660404252803f13fa22340c880e9000e01f4065800b0a3e374c0aa815d152103a66018c35098230cc0aa815d182203d454940e58e623af439b804b1382033c42c87310e6e3af402589c1019e004c7d883690a3a0dfc50980b320f1033e39887371d7a004c4c0888d01ca033c02589c1026e14b4074835109ea0414087c00702dd0416306800b0fda15cc2cd84850a3a01bc04f85fd0ff2200473f878d125a05540bd40e98e621cdc75e80131302223407280cf026e14b4190829b00962704074860d0b36027c082836b126e3f44094818d147104163988ebd026e) (ReplayFast.packedGroup 6 0x381c2488e450ffe02bc3fb8867011e02643e0895d01960a344d089851c5100fe00680130e5a00e450785910dc60b04446802d143a19dc11b807b0db200fc4de81471c0e02bc258874b0ad2004415980db0dae18ca01fc00d00261cb4016803f143901ee00680130e5a22340168a1d0cee1fdc24889bd007f08dc70d84828073004c006872d058222340168a1d046e05dc07d402d801a1cb433b8013046e157c2c580b1104a1d3c3fe886b04be00b42fc8a0f007a027c24380130bfa2b0c7da895c80670e0c4d0802d86fa0e144de81c512b900360098a410cb61cd411b888d007205fc003802d00661fdc34e83631e96215c42f881f0f0200340b0807500f600fc50f880901260164508810d0fce02742b782c100f202bc1b580b8813b166c1618270807f00cc0098039111a00b4520865b0fee3d2c00690f310ba1fd477380770d3a001c11b8e090ad2027c03883a507da0b0414a8f1d146e174401f407b8066004c01c888d005a290432d87f71e960d8c00688571c0a01dc4df81451a22431c0ca84ec801b004c01682370072001c520800d19ee1d2c2b485d104a50036009888d005a290432d80330fee3d2c42f878110ae207c1b1869d046e00e40bf8735012601640af8161142204342cd87e7001a26fc03d89a3008a15bc1608079015e01f61b5807c80f7004c00689bf006622340168a410cb61fdc7a583630d3a024c508885d0f42071c8018883015e257c4428a36801b004c39a8a410cb6223411b803900661a743fb8363012628440bf802d1e96217c3c0815f0fce215c40f8059021a166c0b0807501da381403b81890316001c19b81ef218e45ac68880af09da080400680a101d61a34039912304ea414c15d81c3078100ce0168013046e00e40bf888d1482196c019807b1346027450f80b3137e0d741ba82a31f6642dc3eb8eb70e9e1e0443081610e2e011434f856f1f9a0b02059c03305fd0276009807b134600cc01682370072012c5088569122901ee0098a4107a226fc03d8cfb09d901ee009823700722234520835d00661b6401681890cb61c0433d8f6b04160de475b8ef91bae190436783fd146e21d40358a1f11220b02019c02d002608dc01c817f111a2904019895f212601ec04f8099013a012c5088a3d0b1e02cc08089a307a226fc061c35d201502ce59984c11661027604c8a41143e051402c84c7054a20a44d1878d06fe05ea03dc0130066257c016803902fe01ec0a28acf054a268c1bf8ce3143e28440338f9280f7382411b4033802608dc5208fb1028a00cc704810c8067004c11b8fb1028a012c508858f0065012e13580fa806708dc01c818b08963c8c0168189000e00cc0e185d11ac61a546e8877504e500ce11b80390316112c7918fb1028a06240038033158a09cc06b8f4c8067112c009888d14823ec44df835d046e00e40a29019005a001c26085cf0b2a345c5088a3d19c200cc1b78d068067004c11b80391f62406422581450b2a001c01684c11a2e33844df825702fe02bc072837505b500b600982370072001c4468a410ab2158438a856519ee0b0406f8e0909623c740e0809f0ae617442e780330fee1b64271802d09da316c8508f2a805b004c003817f201602644df8369005900ce0098a41111a158467b80df046e00e40c484b10ab215941608f1d0b9e09ec1d285d10ae62f1414a8a371c12027c0e084110e1e1c540c5800702fe196c15f807721e600fc41b87a3009602bc0798885088a2a1c2768eef0065012e716895f0b92026406189be807f17cc2f7819b0d262f1a01cc013111a290432d88a7115608dc01c8573007e284402587f70d3a0d8c0498cf70b2e027c03d86790302060c059856502a6053c06f82c1102228dc2f3809d137e0a7413680af01a61ee416782cd03c60674716895f036a082c04c82a71bc6351c19280ff0806101c3a240d38fa63dac71684ec813b004c1608811146e027c33c869d0fee229c45580d30fda02bc0d1809d0c7e038c3cf87fb045e09fc34a8699072a116c0ef88770c56315a071c1a310561ee42d782d1059e1894311829b1c4102760d180131482196c3dd829b0139034e2f38013013e290438088ab12be3ccc04c80c3015e22143ce88f90f3e100c3128623105635046f040c394220dac0e3913d134502ce00982370072290432d888d007e2844025869d0fee0d8c0498cf70b2e01ec260871710ba1fd405988571c0a004c11b80391482196c446803f1422012c34e87f706c6024c67b8597098226fc0c38d111ed6341427640b3802608dc2cb809f1482030c4af8099018e02cc5a240c79e660002061c013046e165c04f87ed1e6a02bc09f854d1cea0b0405980f1014a3c942df85e51a2e410c72c40b39bfa340c0ef8c0917d605ac26e40938ac23cbc837407b802602cc4df888d1482012c3fb8363007e08dc01c84c10e6a027c2d980c3018e1fb479a80af027e038c069809302e203a484c8105038a01ea082c5b31e6a04fc09e821b0fee229c4558a41070e3f2c34389a31d223c343028a611826073c2b28e33212a048c18f80230582015c60c83ad1022134c76783e707c23172074c013046e00e4260803f009602cc4df85b3018e2904071821b0da1038e79a854d027e04f407880a51e4a179472c83931e6e442c7898f2c81a71fdc5208b550aca0b044088a370346))) (q (q (ReplayFast.packedGroup 6 0x12144bc8045133a1bcc73b82b5062a3d9408b8e2f11ed011636e83830ee61ffc4338165093100a62ce859b0b2a15cc006809f000a286451f84050dba00a47d8851d006b069413e817f090a002a014ca3f0cfa1b744dc810712360d4406540038a0a000c2d090b50c6e398c0068a57000a0ca40b94003800616742ca8027801a3fa2001c0030a0a13042ca80290a0a130428684e30db2166c001901b0a1e00d45f885951b9613ac2da85d100ee001c6698b45174233346508c97024e02d401381e7189500d62ca80031b96141407e859d0b3613042b98561006a05fc74c800d008a28fc01d812e808b032454f8a3f06fa26e201dc4050e421e143c68e7f10da15143538586806b16540018505098200a600584e1086e0132001c50f0a0a1444286859d0b2a3bfc260857309d616d40148607109a29ec0a28acf0cea2fac01a8ab3023a000c2b0803b130e053c0a98a8880071b1c27589690dfa0f6c294881b10261f343f4800305da0bcc1e185e909563d1415c400380060c9454781e30fca2f04563814b19bd00d62608029109a14147a0800b09821654270804d07e2127443e40298a0a130401480770db23e0a014c0290ba2143c28284c109d62c3400385b5006a158401d8b9f02b22aaa01dc6fd0092206c3f1800d0e8100d60008ccd17e2334c64b8aad1742299448586fd03ce01143e740298256001c2e8850f0a0a14342cd84c10b2a13ac0a281c10fa2305c175900700ee062c0e381eb213600ec00685b50abe001403180290df21bf40738eef09c100a60148ae102b22f4a014ca6b005201b422f8a7315122b4c57e8035089e047c0f3848a80db05645e48be9177e2c7c0f382290211018e03186fd17e60564580406380da2b7a01dc00d0ba200ec6ae8dc71b662e046bf8a4d04ba2eaa01dcd0917e200a40bf8a6b121601ec6c08d1f1ac22e0c6da8b07007608a4031407b8b6a312c01d812117a90136270877100362024280884c807f1b5401f4043959e050c070804280971fc4498403f817a0ebc126403d9d7e3f1201cc4bd0182153a019c00d11ae23bc47d81131ccd00b62cc9036801b3af4006401386fa160a006c00d0e5a004c11b803313f23824009803d015e0034396803313f200e4446802d0cee08dc02589bd054a1fdc1af804d141e00fc4ae83850e2221a43d088851d3a2712026c013001a1cb411b802d00663f944fc404ba02e3f94507403d802608dc016800d0e5a00cc4fc8493081a00e44468677038e26f41be804b143a431401e895d141e249424882490ab21fdc1a8871b1a1e346c10485c5035213543bb82168097124c5e2856b0aa6202c2cb814908ee0eac2ed40338072004c016800d0e5a08dc0198a0f178a287402581c7137a0df408890c512b9012e009800d0e5a00b411b8033141e2f1450e8593007202bc32f803f12ba0e1414082030ea21aac31e403f911a33ec7e58103137a05141b8837d194d00ce006801300721cb401f89bd038e02bc019838506b61c4201fc00d0dc6004c4468593007219dc7038491015e1fdc1b780ca80730034009888d0cee1cb44d08039141e3dcc4328e7f10ce203c2c8802d046e07940bf803f013e012c7ec8a1c8097004c11b8735001a19dc396802d111a00e44d08a0f1ee621ac3c58383020216440be81e502fe06040c18867101e00fc04f804b038602644ae808f10ca379c38586871c5a0c640578df7137a033c06a860502a62a5a025c9a1141e3dcc433880f0f8204042c883830dca108444f88a30016147c7cb84671d1213ec50e86af077a113c2b58eb105f631940ee804d0acd00fe4d0880b09262874005851f08cd00e600680130e5a26841c186e5005a108433b823709d62f1450e858b0e3e21a44328ee70ffa379c7948a351fca027c202803f090a1ffc2fe8459011e257401c87f7027626f404b80af07ae378201fc00d0cee004c396802d046e2f1450e858b13420e0c372871f10ca3ca451a870310d23f9404f8405218208042b787350fce21ac3c58de7001605fc003817902f6069407e808f12ba00e43fb813b137a025c46d827901ea40f201cc00d0e5a004c01c8fb1137900e600683830cee1b94009872d005a08dc5e28a1d0b161c7c4328de70e6a0a8c6e48f0f120202bc1a8895d051a1f9c2b78216805b004c006872d007226f401682c10cee08dc446803f015e0dc42a19017143a012c507403f802600343968039137a08dc160865d005a0d4401f837d0cee0dbc3fb84910276283c3eb8eb70e9e21b4058825f0e3e2874352833d218a027c06c895c8073004c006872d046e00e401fc58b03a2382450e4039802600b444682c106d602bc03c836906a21974006872d0e6a08dc01c8a0f073a28742ae8401025202c44fc882510521fd43c1842d02c212140bf91290fce022a01cc013005a2234160836b015e01e41b487f7001a1cb433b823709d600e48b8886910ca1fd43d08e7f1f7602c44ae8a1d007e027c73a8fcb0ab2268400f8b0b1ae100fe346859708fe2bda01cc00d00261cb41c18385134200ce7e5895c805b004c160800d0e5a08dc446802d143a00e450786e30b2200fc2608597013e121c1ff807b137a12ec04e80330b221b8c39680130ffe023c04c895d038a1a1c04b80dd1cda01dc2dd409d9f620f444ae8301150501ee00685910dc61cb433b801306fa) (ReplayFast.packedGroup 6 0x267437890db0056267437880491372004c4ac8a0b0dc625e442188fa8093004c4ac83850056267415a84e906260c6c0028e8d0712340c47d88a500121cca009c02b133a282c0278979009228fc009805d13720df4862892f22da27d402fce090e7101760158fcb1339004e5058049147e013c4bc802b133a28640098fcb1371002e47d892f14321294371859100423f142fc88231052203c3c18fa513b244ac03c848502c205fc0b382b10015008647d8a190abe3e944ec401b8d46006c01086b711523b4a027c02b19f62672026c8fb06de37dc497404980563fc44ce402b8cc60e0c5058719000a01244bc86db0f82219c2c689f50e723824015404980920bac0028fb122910126505895911f60124015ca1911f600ac4ac8383141616441bb89b91f6225e4054800480570e0c50c8a0b094a1644373885b13ea1c6433f802b124a079428f855b0abe05fc79889d8809316443738ff310d61e2c33f8383020207940be818501322894023ce0913e900ae51f8a0b0cfe1294744401196fe3932000c00d0a6a1cfc008852d0c3200040c585cf0baa00ac0238ebd009233b405b8a3d1d42072c08a40498aae051452d8cbf20ae3a847078114808f14b400086190baa01c42618ebd008b10cc6f88044802314b475e888d000e011c0c58011056a0c14008802b000210bc00380471d7a0cdc0c585cf0baa176409c804f147a0c4406b909b150e01740028ad515ca1bec6908bff00be2c3a008c0010b9e17542ec800700563ffc008804d016e2b940248ac51cce0bc46378a9d02b22e4a024c5d50b9e0004008804d0272001c0c58049009e0d1475e83fb1fbe3d7c84980870a39017654380c4809b3af419b804c809f3af419b8ced009b00340624011800e011c75e870d0316173c2ea85d901e6446482b8f670046087c00b801104663ffc2e7844c80930374015cbdf03163af40158062808b2204022404786d6055a022ca0d0b1e27da01ec08300b500de36a83b70b82105c26f4033809a3ccc28d40018002014c098818b0a71000601b85d509aa17640198001098a173c006844111d223741c085850b1e23bc6f888e28067000401b84c50baa173c31c8551001a223447490371aa600ca01bc00111e900d601b8a150b022812000ca090002037403b802b8a6a0222008c5bd0bbd000601a84c5026216ac51d80071a0602442da85cf00221544000803d09aa14d402d800d03ae01140338ca3199e32646078cc7014e046405f802b0845011678d8f0b1ff900f668185ab0b9e02440088061012216ac2e780110899000604885ab0b9e00440008c0a806b0b5c03b402f80a2389a004c56900da009c2b782c1111a00340028559005e28fc2c580b110521e0c75b800906a23c3c4dc836b125e01e40b0817f009200f2004c00d005e01b451f80050dba15a4013858b111a15bc16080b10e9e21ac7f989590982023c03d80491f62062400480dc805f01b444685690ade0b0400680050982156444386c90cce011c04780490a5a00d4733802f008a01f423889ba808b4004498836500f22b6437e8aea805f15a42b780490316062429684c100ee0cc4027805d05fe00bc28a804514d23142027c14513763a847cc4035806a0372023c56f00da0b04333800d000a1b24443888d0ad2009c0e184c10ab20d44308871700ce162442b885f009214b404f881f1c0a1e040bf80070712058403a807912620dac0a289bb1bbe3ecc43884ed133e0804346912300e6011c00e827520a60f0201ec3510ad215bc26085590116042c28f84d1147e286450586dd01361294411803d101e26e427c836b009e24bc2a3807902ce2afa047c06d0ad2019c446856f098201ec04781c71d1a0a947478ea3044203747ed80771519023e260856900da019c03d856f058222340068e67012e001c7ff808f02de313c800810112422bba04bce670ab2022c21c851f1432374c505408f8ad201b4260806700f6386c446800d000e062c0b78f8d055e3ec48b0851d1f7a021a03dc88d001a00140a28cb314b6040c0a685d5025a0ca417a406d89823d62031c0771119013610d8f708047142c10f834f0a36106c20e82bd004501262b8852d0115004606d90f306d20042022d0e31c5e036c6a14035865201da014ce6314b1000e024859b006a130401480450ac2031c00186048093011401a80290b3a166c260817f0b9e06242b080c7001a027c44384ed080a016404c8dbf104a291c4dd85fb05aa24c2022c5950b3a058c0144035805216742cd84c10b2a00d402480450ac2058a024c0290b3a16540b18049098200a400185611815012601a85d10052167426085950ae6051410d8189000e3ec4004827921420034002816301ba1934364830d05de11143088bb0808b070400040358052000c2ce859b09821654006809f000a058c44380590d9215843a7885f111224c43f681450002349a014c52d0b3a166c01480350b2a003404f80050206286451f89b90cfa1b7448d40358b2a00d40068a18806b00a4001859d0b361304006809f12f228fc202803500ee03741b580450de63f82022c0771cce40e41c18c9f1aee03d48798ada806b00342b9859d0b36027c51f80050dba00d44ac821b005225e400184c100161fb4022804d1cce40e41c18c7900923392026c6f31cee0ad418a80499eca045c7178a60808b)) (q (ReplayFast.packedGroup 6 0x6c15d40058022276c0098a0d0a5a000c0028b21001202ea002c011002628342968003001e0004003800500121b242ed8f530e2e121419d40138002003c00380930d920012007c011000e199c330800b93b6002c519400197be005400c800105d6001c2588569003a45e430c8887141a0404007801f00422ec2007c01d22f2000400c8007110e28340808619066e03bc7048569000a1b841758e7d0016003c7488a33002624c41b2802306d225ec14d903914ba1b4c41a87b70c3e1be41d287bd0fde13ec8a782fd0776190c1314023813e3ce428e8df52119004e04f870b00260dac28e8df500dd00862b2802506d637ac0258a9a803b38242b484b100020014370801905d6001c75e8ea1008a00740808887013e26ec151861906ba3ecc3e987d70f82203c3c5834305f605f44bd831d0dfa037427d84f906de115c22986ab126219a461c401d800a006400089ad041a283200ccebd004e000417580fb17bd000600080151cce427400c401b8de6375428b40199cce09ac1ce87388003000400acebd004d00067338bdf000e221c6778001005a256c70485690a0640d400a8e43206231541f78d030741000612b802d000e15a4704801113ee026400c83d1038e0ad4019802311fa04f400e802100023a8c0258a750aca276a000c02d002e15a414a891f00362d5c5948167169600041c490f311422f2a010c1df216a42242f1401d91fa001c5bc856517620a5448f8b59003706ec02a8fc70fb900660168e09002227dc3408099141a226c44b85690962011412b8007000a1b2438587011376251c10580190faa1f4c3eb87a70f16404413481db11fa030c1ae8ba5030605f45d880ff052a28cc4d485e71066100c203907512f60a741488a030512067485340199376001c7b58618802f001c7e188fc802b4314682850303a634ec343801a8027071c1b583b88023221c003400b802a002c00980bd0356105c34b400b802a004400580bd1e2a07e41db80170ade11d42708537102e2bc200bc0170016004401040179d3a103400880bd1e2a07e400c8685002d006600588111d3a103400a80bd0cda1b540d5801900ae1a147388619003a02b420c823b111640ec423401d8d7e1b045a94019817a06ac74e8f1503f20edc33688ad092a222c040907a802f2df40c94015802a3a745ef401581da00440058f150daa204400c802b00ae0fec1f780370ade00d400a8e33002e00740178ebd0b5100be35c80531d2e02940a8402b817a00640d58f1503f20edc36a8bdf0ade105c26f8135007a12fa00cc00b00220064010c7390dd21a0c01f40198022002c2b780bd1e2a07e41db80190f4a04d46f640198ade02f478a81f9036600641db803f15e2180c24e8084803b036c72787090b52296a00ac0bd03560edc1d18b9711e1004600880138ade2f7a008c0bd035a3c540fc83b70cda004434b84e10d7e12d423083fb081e3c9c22380cd00ca016c29b8e371c71004605e81ad1e2a07e436a80f701f2103c035808c80173ca45ef400797be002c00880070bea004400382ad000a004c00a8a19001626e45178329147e1b741be8cfb12b219fc7f987d91236219442d83511cfe27d47e2859b00561564306882f0bb6062402880d0800f002c296800b12f2001400886f30026005447d80030c1a007445a8077000e062c0c4882f025a0514567804313a60ad40e38cfd00d20c4c49785631592028c3ba8eef00f2256422189d880232674009800b000a3af451f81070042166c1c1802b0c1a01f40c58189125e00444178d79025a40e43e889790a2a40541b4802e8023062c00380630712356c0088d9704562bda015c52d0015008600589f50a5a3af451f899d0706004c00a8a1911f6000c306817f0b7203f401d4013802a286400585890b16004a00ac00b002a00845128a2f147e164c0234021802a002c2bf857d0027004c51f4015802a002c2ca8bde802b0054010802b0015008601089f5002a28fc0188959007226e4123813f015500e60188959001609ac4bc8015147e0a7448086dd000900c6005826b12f2005451f802113ea4314497803113720df41d489d9178a1ce2018c0390ad2005439c402b81f61ce2010c05f002b002c37585a31e32256400a8e6706fe16947348030802b427400540138b4e27d2005c02b133a282c0098959009206f475e8a3f0dc619fc1c285910e3e21a43d3800b002a27d404c884f04d226e41008e76802b23ec00989591d7a28fc33f8a0b0b221b8c1c2871f10ca379c73f88691dce0104512802b133a00544bc83d1137237dc72e87d9009a24bc3508d1b0b8a066c5188e091432046c7e68fc50c6227642ac85f3074a1c6a00ac00b11f6004c4ac8ebd147e19fc50585910dc60e1438f88651cfe010451280490056267415f88431372071c10f909b002a165c1234015925e0afc50c84a51f8a008464381a31461002e47d801312b23af451f867f1416164437183850e3e219473f88690f4e1e847738867008228943818049037a00ac4ce888f1126013c4dc81c707a224bc84d8f8d000a25e410186cd04ca09a404c809513ea382450c8015094a02c484782b90016276431d8a310926212c0d185af046a0a8414f8d190c4e1d1c03f404f8026256475e8a3f141616443718041144a01240de8337109e051404c80468093198c50585910056) (ReplayFast.packedGroup 2 0xd1d7a001c00080050006158447f4005800e0014004835d11fd00161a8800711fe0d9400280111eda005a004c0111375001600889308007004447e80070e76004400080070026283400184211fca002c4fb848d1cc20162001c011002628342968003000a00240ea84af0052))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24980 : (runProg 6 (evenMask 217) (s24980,get4 s24980 0) p24980).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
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
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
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
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5961 := (m.poolC false [5, 10] [48] 0 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6085 := (m.poolC false [6, 45] [48] 0 0 (by decide))
  have Z6201 := (m.poolC false [10, 33] [48] 0 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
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
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h13 h15 h64 h78 h79 h95 h96 h106 h115 h120 h124 h126
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u51 := (R u115 Z2613 115)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u113 := (R u121 (R u117 (R u115 Z2544 115) 117) 121)
  have good : Claims4 f s24980 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3688,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1023,(R Z5794 u126 126),Z1023,Z1023⟩,⟨(R u53 Z1879 53),(R Z7173 u13 13),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R Z2608 u113 113)⟩,⟨⟨Z264,(R Z4538 u120 120),Z264,Z264⟩,⟨Z1186,Z6738,Z1186,Z1186⟩,⟨Z2028,(R Z7304 u13 13),Z2028,Z2028⟩,(R u53 Z2822 53)⟩,⟨⟨(R u15 Z512 15),(R (R Z4902 u78 78) u124 124),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1367,Z6869,Z1367,Z1367⟩,⟨Z2220,Z7484,Z2220,Z2220⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u15 Z759 15),(R Z5417 u126 126),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1571,Z7023,Z1571,Z1571⟩,⟨Z2412,Z7723,Z2412,Z2412⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3735,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1069 117),(R Z5837 u126 126),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1924,Z7212,Z1924,Z1924⟩,Z2677⟩,⟨⟨Z323,(R (R Z4722 u124 124) u126 126),Z323,Z323⟩,⟨(R u57 Z1245 57),(R Z6767 u13 13),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2081 u120 120),(R Z7349 u13 13),(R Z2081 u120 120),(R Z2081 u120 120)⟩,(R u57 Z2918 57)⟩,⟨⟨(R u4 Z561 4),(R Z5161 u120 120),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1398,Z6897,Z1398,Z1398⟩,⟨(R Z2263 u42 42),Z7564,(R Z2263 u42 42),(R Z2263 u42 42)⟩,(R Z3258 u128 128)⟩,⟨⟨Z879,(R (R Z5506 u124 124) u126 126),Z879,Z879⟩,⟨(R u65 Z1700 65),(R Z7064 u13 13),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2438,Z7756,Z2438,Z2438⟩,Z3531⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3829,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1115,(R (R Z5872 u124 124) u126 126),Z1115,Z1115⟩,⟨Z1972,Z7245,Z1972,Z1972⟩,(R u53 Z2736 53)⟩,⟨⟨(R u68 Z361 68),(R Z4769 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1296,Z6791,Z1296,Z1296⟩,⟨(R u106 Z2163 106),(R (R Z7368 u13 13) u95 95),(R u106 Z2163 106),(R u106 Z2163 106)⟩,(R u121 Z2941 121)⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z5219 u124 124),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R Z1473 u13 13),(R Z6926 u13 13),(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨(R Z2319 u13 13),Z7639,(R Z2319 u13 13),(R Z2319 u13 13)⟩,(R u64 (R Z3290 u32 32) 64)⟩,⟨⟨Z938,(R Z5586 u126 126),Z938,Z938⟩,⟨(R Z1788 u51 51),Z7091,(R Z1788 u51 51),(R Z1788 u51 51)⟩,⟨Z2472,Z7819,Z2472,Z2472⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3879,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1146,Z6713,Z1146,Z1146⟩,⟨Z2004,Z7274,Z2004,Z2004⟩,(R u53 Z2758 53)⟩,⟨⟨(R u65 Z424 65),(R (R Z4847 u78 78) u126 126),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1336,Z6834,Z1336,Z1336⟩,⟨(R u106 Z2184 106),Z7424,(R u106 Z2184 106),(R u106 Z2184 106)⟩,(R u57 Z3003 57)⟩,⟨⟨(R Z676 u13 13),(R Z5312 u126 126),(R Z676 u13 13),(R Z676 u13 13)⟩,⟨Z1518,Z6972,Z1518,Z1518⟩,⟨Z2358,Z7678,Z2358,Z2358⟩,Z3373⟩,⟨⟨(R u4 Z982 4),(R Z5707 u126 126),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1833 4),Z7133,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R Z2504 u128 128),Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3696,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u53 Z1033 53),(R (R Z5811 u120 120) u124 124),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u53 Z1888 53),(R Z7182 u13 13),(R u53 Z1888 53),(R u53 Z1888 53)⟩,(R u115 Z2646 115)⟩,⟨⟨Z277,(R (R Z4710 u120 120) u124 124),Z277,Z277⟩,⟨(R Z1208 u32 32),Z6743,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2036,(R Z7316 u13 13),Z2036,Z2036⟩,(R u117 Z2846 117)⟩,⟨⟨(R Z540 u79 79),(R Z5084 u120 120),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1376,Z6875,Z1376,Z1376⟩,⟨Z2224,Z7508,Z2224,Z2224⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u96 Z803 96),(R Z5452 u126 126),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u96 Z1644 96),Z7043,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u15 Z2416 15),Z7728,(R u15 Z2416 15),(R u15 Z2416 15)⟩,Z3464⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3741,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1088,(R (R Z5850 u124 124) u126 126),Z1088,Z1088⟩,⟨Z1942,Z7224,Z1942,Z1942⟩,(R u115 Z2695 115)⟩,⟨⟨(R Z332 u79 79),(R Z4726 u124 124),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R u57 Z1253 57),(R Z6773 u13 13),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u57 Z2099 57),(R Z7354 u13 13),(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u57 Z2922 57)⟩,⟨⟨(R u68 Z574 68),(R Z5180 u124 124),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 Z1421 96),Z6903,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2267,Z7582,Z2267,Z2267⟩,(R Z3263 u95 95)⟩,⟨⟨Z895,(R Z5538 u120 120),Z895,Z895⟩,⟨(R Z1736 u42 42),Z7072,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2448,Z7761,Z2448,Z2448⟩,Z3542⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3835,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1121,Z6201,Z1121,Z1121⟩,⟨Z1976,Z7251,Z1976,Z1976⟩,(R u117 Z2741 117)⟩,⟨⟨(R u68 Z371 68),(R Z4785 u78 78),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1305,Z6803,Z1305,Z1305⟩,⟨(R u106 Z2169 106),(R Z7379 u13 13),(R u106 Z2169 106),(R u106 Z2169 106)⟩,(R u57 Z2947 57)⟩,⟨⟨(R Z650 u78 78),(R Z5232 u124 124),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R Z1496 u95 95),(R Z6930 u13 13),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2325,Z7645,Z2325,Z2325⟩,Z3325⟩,⟨⟨Z944,Z5662,Z944,Z944⟩,⟨(R u115 Z1797 115),Z7113,(R u115 Z1797 115),(R u115 Z1797 115)⟩,⟨Z2482,Z7837,Z2482,Z2482⟩,Z3583⟩⟩,⟨⟨⟨(R u65 Z212 65),Z3884,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1155,Z6717,Z1155,Z1155⟩,⟨Z2010,Z7281,Z2010,Z2010⟩,(R u53 Z2762 53)⟩,⟨⟨(R u65 Z431 65),(R (R Z4872 u78 78) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1340,(R Z6839 u95 95),Z1340,Z1340⟩,⟨(R u106 Z2188 106),Z7440,(R u106 Z2188 106),(R u106 Z2188 106)⟩,(R u121 (R u115 Z3036 115) 121)⟩,⟨⟨(R u15 Z712 15),(R Z5338 u126 126),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u96 Z1527 96),Z6989,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u106 Z2375 106),(R Z7688 u95 95),(R u106 Z2375 106),(R u106 Z2375 106)⟩,Z3382⟩,⟨⟨(R u4 Z989 4),Z5724,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1848 68),(R Z7140 u95 95),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u57 (R u53 Z2524 53) 57),Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3722,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1053 117),(R Z5815 u124 124),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1905 117),Z7190,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u115 Z2658 115)⟩,⟨⟨(R u15 Z289 15),(R (R Z4714 u120 120) u126 126),(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R u96 Z1213 96),Z6749,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2056,(R Z7333 u13 13),Z2056,Z2056⟩,(R u64 Z2874 64)⟩,⟨⟨(R Z545 u79 79),(R Z5100 u126 126),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R Z1388 u95 95),Z6884,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2234,Z7518,Z2234,Z2234⟩,(R u64 Z3171 64)⟩,⟨⟨(R u65 Z840 65),(R Z5478 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),Z7049,(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨(R u15 Z2420 15),(R Z7735 u95 95),(R u15 Z2420 15),(R u15 Z2420 15)⟩,Z3471⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3775,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1098,(R (R Z5858 u120 120) u126 126),Z1098,Z1098⟩,⟨Z1954,Z7232,Z1954,Z1954⟩,(R u53 Z2724 53)⟩,⟨⟨(R u4 Z339 4),(R Z4730 u126 126),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1270 121),(R Z6777 u13 13),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z7358 u13 13),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u68 Z583 68),(R Z5189 u120 120),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 Z1431 96),Z6913,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u106 Z2272 106),Z7593,(R u106 Z2272 106),(R u106 Z2272 106)⟩,(R u64 Z3269 64)⟩,⟨⟨Z908,(R Z5564 u126 126),Z908,Z908⟩,⟨(R u106 Z1749 106),Z7077,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R Z2452 u79 79),(R Z7772 u95 95),(R Z2452 u79 79),(R Z2452 u79 79)⟩,Z3547⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3861,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1126,(R Z6252 u13 13),Z1126,Z1126⟩,⟨Z1986,(R Z7259 u95 95),Z1986,Z1986⟩,(R u117 Z2749 117)⟩,⟨⟨(R u68 Z378 68),(R Z4799 u78 78),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1314,Z6823,Z1314,Z1314⟩,⟨(R u106 Z2175 106),(R Z7386 u13 13),(R u106 Z2175 106),(R u106 Z2175 106)⟩,(R u57 Z2953 57)⟩,⟨⟨Z666,(R Z5266 u126 126),Z666,Z666⟩,⟨Z1500,(R Z6937 u95 95),Z1500,Z1500⟩,⟨Z2344,Z7649,Z2344,Z2344⟩,Z3339⟩,⟨⟨(R u115 Z958 115),Z5679,(R u115 Z958 115),(R u115 Z958 115)⟩,⟨(R u115 Z1808 115),Z7122,(R u115 Z1808 115),(R u115 Z1808 115)⟩,⟨Z2489,Z7849,Z2489,Z2489⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z219 65),Z3891,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1174,Z6725,Z1174,Z1174⟩,⟨Z2018,Z7288,Z2018,Z2018⟩,(R u117 Z2789 117)⟩,⟨⟨Z461,(R (R Z4880 u78 78) u124 124),Z461,Z461⟩,⟨Z1347,Z6846,Z1347,Z1347⟩,⟨Z2198,Z7451,Z2198,Z2198⟩,(R u121 (R u115 Z3040 115) 121)⟩,⟨⟨(R u15 Z722 15),(R Z5371 u126 126),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R (R Z1551 u78 78) u126 126),Z6997,(R (R Z1551 u78 78) u126 126),(R (R Z1551 u78 78) u126 126)⟩,⟨(R (R Z2398 u78 78) u126 126),Z7695,(R (R Z2398 u78 78) u126 126),(R (R Z2398 u78 78) u126 126)⟩,Z3417⟩,⟨⟨(R u68 Z1004 68),(R Z5734 u120 120),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1857 68),Z7154,(R u68 Z1857 68),(R u68 Z1857 68)⟩,Z2582,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3729,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1062 117),(R (R Z5833 u120 120) u126 126),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1913 117),Z7197,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u115 (R Z2662 u113 113) 115)⟩,⟨⟨(R u15 Z301 15),(R Z4718 u120 120),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R Z1231 u120 120),Z6757,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2065,(R Z7340 u13 13),Z2065,Z2065⟩,(R u64 Z2879 64)⟩,⟨⟨(R u4 Z554 4),Z5114,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1392 u95 95),Z6891,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2239,(R Z7533 u95 95),Z2239,Z2239⟩,Z3211⟩,⟨⟨(R Z859 u113 113),(R Z5497 u126 126),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u1 Z1663 1),(R Z7058 u13 13),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2430,(R Z7739 u95 95),Z2430,Z2430⟩,Z3498⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3801,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1103,(R Z5862 u126 126),Z1103,Z1103⟩,⟨Z1965,Z7238,Z1965,Z1965⟩,(R u53 Z2729 53)⟩,⟨⟨(R u4 Z346 4),(R Z4754 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1277 121),Z6786,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2123 121),(R (R Z7364 u13 13) u95 95),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2935 121)⟩,⟨⟨(R u68 Z590 68),Z5194,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1469,(R Z6920 u13 13),Z1469,Z1469⟩,⟨(R Z2293 u124 124),Z7625,(R Z2293 u124 124),(R Z2293 u124 124)⟩,(R u64 Z3276 64)⟩,⟨⟨Z915,(R (R Z5582 u120 120) u126 126),Z915,Z915⟩,⟨Z1761,(R Z7086 u95 95),Z1761,Z1761⟩,⟨(R u64 Z2460 64),(R Z7791 u95 95),(R u64 Z2460 64),(R u64 Z2460 64)⟩,Z3566⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3874,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1134,(R Z6280 u13 13),Z1134,Z1134⟩,⟨Z1998,Z7268,Z1998,Z1998⟩,(R u53 Z2754 53)⟩,⟨⟨(R u65 Z415 65),(R (R Z4824 u78 78) u126 126),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1328,Z6829,Z1328,Z1328⟩,⟨(R u106 Z2179 106),(R Z7393 u13 13),(R u106 Z2179 106),(R u106 Z2179 106)⟩,(R u121 (R u106 Z2982 106) 121)⟩,⟨⟨Z670,(R (R Z5308 u120 120) u126 126),Z670,Z670⟩,⟨Z1508,(R Z6950 u95 95),Z1508,Z1508⟩,⟨Z2348,(R Z7656 u95 95),Z2348,Z2348⟩,Z3353⟩,⟨⟨(R u4 Z973 4),(R (R Z5703 u120 120) u126 126),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1825 4),Z7126,(R u4 Z1825 4),(R u4 Z1825 4)⟩,Z2498,Z3596⟩⟩,⟨⟨⟨Z248,(R Z4175 u120 120),Z248,Z248⟩,⟨(R Z1179 u95 95),(R Z6732 u13 13),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2024,(R (R Z7298 u13 13) u95 95),Z2024,Z2024⟩,(R u53 Z2809 53)⟩,⟨⟨(R u106 Z482 106),(R (R (R Z4898 u78 78) u120 120) u124 124),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1363,(R Z6854 u95 95),Z1363,Z1363⟩,⟨Z2212,(R Z7459 u95 95),Z2212,Z2212⟩,(R u64 Z3069 64)⟩,⟨⟨(R u15 (R Z728 u13 13) 15),(R (R Z5413 u120 120) u126 126),(R u15 (R Z728 u13 13) 15),(R u15 (R Z728 u13 13) 15)⟩,⟨(R u15 Z1567 15),(R Z7005 u95 95),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2406,(R Z7702 u95 95),Z2406,Z2406⟩,Z3424⟩,⟨⟨(R u68 Z1012 68),(R (R Z5750 u124 124) u126 126),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1863 68),Z7164,(R u68 Z1863 68),(R u68 Z1863 68)⟩,Z2600,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3690,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u53 Z1027 53),Z5795,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u53 Z1883 53),(R Z7176 u13 13),(R u53 Z1883 53),(R u53 Z1883 53)⟩,(R Z2610 u113 113)⟩,⟨⟨Z270,(R Z4540 u120 120),Z270,Z270⟩,⟨(R Z1203 u32 32),(R Z6739 u95 95),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2029,(R Z7305 u13 13),Z2029,Z2029⟩,(R u117 (R u115 Z2843 115) 117)⟩,⟨⟨Z517,(R (R Z4903 u78 78) u126 126),Z517,Z517⟩,⟨Z1369,Z6871,Z1369,Z1369⟩,⟨Z2221,Z7491,Z2221,Z2221⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u15 Z760 15),(R Z5428 u124 124),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u15 Z1572 15),Z7027,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2413,Z7724,Z2413,Z2413⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3737,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1070,(R (R Z5847 u120 120) u124 124),Z1070,Z1070⟩,⟨Z1935,Z7217,Z1935,Z1935⟩,Z2678⟩,⟨⟨(R Z328 u79 79),(R (R Z4723 u124 124) u126 126),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u57 Z1248 57),(R Z6768 u13 13),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2082 u120 120),(R Z7350 u13 13),(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u57 Z2919 57)⟩,⟨⟨(R u4 Z563 4),Z5164,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1415 u32 32),Z6898,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2264 u42 42),Z7568,(R Z2264 u42 42),(R Z2264 u42 42)⟩,(R (R Z3259 u95 95) u128 128)⟩,⟨⟨Z882,(R Z5507 u124 124),Z882,Z882⟩,⟨(R Z1706 u113 113),(R Z7065 u13 13),(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨Z2439,Z7757,Z2439,Z2439⟩,Z3534⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3830,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1116,Z5961,Z1116,Z1116⟩,⟨Z1973,Z7246,Z1973,Z1973⟩,(R u117 Z2737 117)⟩,⟨⟨(R u68 Z365 68),(R (R Z4780 u78 78) u120 120),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1299,Z6796,Z1299,Z1299⟩,⟨(R u106 Z2164 106),(R Z7371 u13 13),(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R u121 Z2944 121)⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R Z5220 u126 126),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1479,(R Z6927 u13 13),Z1479,Z1479⟩,⟨(R Z2320 u13 13),Z7640,(R Z2320 u13 13),(R Z2320 u13 13)⟩,Z3317⟩,⟨⟨(R Z940 u51 51),Z5654,(R Z940 u51 51),(R Z940 u51 51)⟩,⟨(R Z1789 u51 51),(R Z7098 u95 95),(R Z1789 u51 51),(R Z1789 u51 51)⟩,⟨(R u64 Z2473 64),Z7823,(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3881,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1148,Z6714,Z1148,Z1148⟩,⟨Z2007,Z7275,Z2007,Z2007⟩,(R u53 Z2759 53)⟩,⟨⟨(R u65 Z427 65),(R (R Z4855 u78 78) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1337,Z6835,Z1337,Z1337⟩,⟨(R u106 Z2185 106),(R Z7425 u95 95),(R u106 Z2185 106),(R u106 Z2185 106)⟩,(R u57 Z3011 57)⟩,⟨⟨(R Z677 u13 13),Z5326,(R Z677 u13 13),(R Z677 u13 13)⟩,⟨Z1519,(R Z6973 u95 95),Z1519,Z1519⟩,⟨Z2364,Z7682,Z2364,Z2364⟩,Z3375⟩,⟨⟨(R u4 Z984 4),Z5717,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1836 4),Z7134,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R Z2505 u128 128),Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3716,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u53 Z1038 53),(R (R Z5812 u120 120) u126 126),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u53 Z1891 53),(R Z7183 u13 13),(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R u115 Z2647 115)⟩,⟨⟨(R Z279 u78 78),(R (R Z4711 u120 120) u124 124),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1209,Z6744,Z1209,Z1209⟩,⟨Z2052,(R (R Z7323 u13 13) u95 95),Z2052,Z2052⟩,(R u117 Z2847 117)⟩,⟨⟨(R Z541 u79 79),(R Z5086 u126 126),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1377,Z6878,Z1377,Z1377⟩,⟨Z2225,Z7509,Z2225,Z2225⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u96 Z804 96),Z5453,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u96 Z1646 96),(R Z7044 u95 95),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u15 Z2417 15),Z7730,(R u15 Z2417 15),(R u15 Z2417 15)⟩,Z3465⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3749,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1090,(R Z5851 u124 124),Z1090,Z1090⟩,⟨Z1945,Z7227,Z1945,Z1945⟩,(R (R Z2718 u120 120) u124 124)⟩,⟨⟨(R Z333 u79 79),(R Z4727 u124 124),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R u57 Z1254 57),(R Z6774 u13 13),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u57 Z2100 57),(R Z7355 u13 13),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u57 Z2926 57)⟩,⟨⟨(R u68 Z577 68),(R Z5181 u126 126),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1422,Z6905,Z1422,Z1422⟩,⟨(R Z2268 u42 42),Z7584,(R Z2268 u42 42),(R Z2268 u42 42)⟩,(R u64 Z3265 64)⟩,⟨⟨Z897,(R Z5540 u126 126),Z897,Z897⟩,⟨(R Z1738 u42 42),(R Z7073 u95 95),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R Z2449 u79 79),Z7763,(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3543⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3837,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1123,Z6220,Z1123,Z1123⟩,⟨Z1977,Z7252,Z1977,Z1977⟩,(R u117 Z2743 117)⟩,⟨⟨(R u68 Z372 68),(R (R Z4795 u78 78) u120 120),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1310,Z6808,Z1310,Z1310⟩,⟨(R u106 Z2171 106),(R Z7383 u13 13),(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R u57 Z2948 57)⟩,⟨⟨Z663,(R Z5233 u126 126),Z663,Z663⟩,⟨(R Z1497 u95 95),Z6932,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2334,Z7646,Z2334,Z2334⟩,Z3327⟩,⟨⟨Z948,(R Z5676 u120 120),Z948,Z948⟩,⟨(R u115 Z1799 115),Z7115,(R u115 Z1799 115),(R u115 Z1799 115)⟩,⟨Z2484,Z7838,Z2484,Z2484⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z213 65),Z3885,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1158,Z6719,Z1158,Z1158⟩,⟨Z2012,Z7283,Z2012,Z2012⟩,(R u53 Z2763 53)⟩,⟨⟨Z436,(R (R Z4873 u78 78) u124 124),Z436,Z436⟩,⟨Z1341,Z6843,Z1341,Z1341⟩,⟨Z2189,(R Z7444 u95 95),Z2189,Z2189⟩,(R u121 Z3037 121)⟩,⟨⟨(R u15 Z713 15),Z5339,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u96 Z1528 96),(R Z6992 u95 95),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2376,Z7691,Z2376,Z2376⟩,Z3385⟩,⟨⟨(R u4 Z990 4),(R Z5728 u120 120),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1851 68),(R Z7141 u95 95),(R u68 Z1851 68),(R u68 Z1851 68)⟩,Z2560,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3725,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1056 117),(R Z5816 u126 126),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1907 117),Z7191,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u115 Z2659 115)⟩,⟨⟨(R u15 Z290 15),(R (R Z4715 u120 120) u126 126),(R u15 Z290 15),(R u15 Z290 15)⟩,⟨(R u96 Z1216 96),Z6752,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2058,(R (R Z7334 u13 13) u95 95),Z2058,Z2058⟩,(R u64 Z2876 64)⟩,⟨⟨Z546,(R Z5111 u120 120),Z546,Z546⟩,⟨(R Z1389 u95 95),(R Z6885 u13 13),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2236,(R Z7522 u95 95),Z2236,Z2236⟩,(R u64 Z3172 64)⟩,⟨⟨(R u65 Z843 65),(R Z5479 u126 126),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),Z7050,(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨(R u15 Z2421 15),(R Z7736 u95 95),(R u15 Z2421 15),(R u15 Z2421 15)⟩,Z3489⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3778,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1100,(R Z5859 u120 120),Z1100,Z1100⟩,⟨Z1961,Z7234,Z1961,Z1961⟩,(R u53 Z2725 53)⟩,⟨⟨(R u4 Z340 4),(R Z4731 u126 126),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1271 121),Z6782,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z7359 u13 13),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u68 Z586 68),(R (R Z5190 u124 124) u126 126),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 Z1432 96),Z6914,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2275,(R Z7599 u95 95),Z2275,Z2275⟩,(R u64 Z3270 64)⟩,⟨⟨Z911,(R Z5568 u120 120),Z911,Z911⟩,⟨Z1750,Z7078,Z1750,Z1750⟩,⟨(R Z2453 u79 79),(R Z7783 u95 95),(R Z2453 u79 79),(R Z2453 u79 79)⟩,Z3548⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3866,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1127,(R (R Z6260 u13 13) u95 95),Z1127,Z1127⟩,⟨Z1990,(R Z7261 u95 95),Z1990,Z1990⟩,(R u117 Z2750 117)⟩,⟨⟨(R u68 Z379 68),(R Z4812 u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1316,Z6824,Z1316,Z1316⟩,⟨(R u106 Z2176 106),(R Z7388 u13 13),(R u106 Z2176 106),(R u106 Z2176 106)⟩,(R u57 Z2955 57)⟩,⟨⟨Z667,Z5267,Z667,Z667⟩,⟨Z1505,Z6940,Z1505,Z1505⟩,⟨Z2345,Z7650,Z2345,Z2345⟩,Z3341⟩,⟨⟨(R u115 Z961 115),(R Z5684 u124 124),(R u115 Z961 115),(R u115 Z961 115)⟩,⟨Z1813,Z7123,Z1813,Z1813⟩,Z2491,Z3593⟩⟩,⟨⟨⟨Z225,(R (R Z4035 u78 78) u120 120),Z225,Z225⟩,⟨(R Z1176 u95 95),Z6726,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2021,Z7290,Z2021,Z2021⟩,(R (R Z2805 u120 120) u126 126)⟩,⟨⟨(R Z462 u42 42),(R (R Z4881 u78 78) u126 126),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1348,(R Z6850 u95 95),Z1348,Z1348⟩,⟨Z2204,(R Z7455 u95 95),Z2204,Z2204⟩,(R u121 Z3041 121)⟩,⟨⟨(R u15 Z723 15),(R Z5395 u126 126),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1564,Z6998,Z1564,Z1564⟩,⟨Z2401,(R Z7699 u95 95),Z2401,Z2401⟩,Z3418⟩,⟨⟨(R u68 Z1006 68),(R (R Z5747 u120 120) u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1859 68),Z7158,(R u68 Z1859 68),(R u68 Z1859 68)⟩,Z2585,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3730,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1064 117),(R Z5834 u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1914 117),Z7198,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u115 (R Z2663 u113 113) 115)⟩,⟨⟨Z304,(R Z4719 u120 120),Z304,Z304⟩,⟨(R u57 Z1239 57),Z6760,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2067,(R Z7341 u13 13),Z2067,Z2067⟩,Z2882⟩,⟨⟨(R u4 Z555 4),(R Z5134 u120 120),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1393 u95 95),(R Z6892 u95 95),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2240,(R Z7535 u95 95),Z2240,Z2240⟩,(R u64 Z3216 64)⟩,⟨⟨Z864,(R (R Z5503 u120 120) u124 124),Z864,Z864⟩,⟨(R u65 Z1689 65),(R (R Z7059 u13 13) u95 95),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2432,Z7749,Z2432,Z2432⟩,Z3505⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3806,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1107,(R (R (R Z5869 u120 120) u124 124) u126 126),Z1107,Z1107⟩,⟨Z1966,(R Z7239 u95 95),Z1966,Z1966⟩,(R u53 Z2731 53)⟩,⟨⟨(R u4 Z347 4),(R (R Z4764 u78 78) u120 120),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1279 121),Z6788,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2125 121),(R (R Z7365 u13 13) u95 95),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2937 121)⟩,⟨⟨(R u68 Z592 68),(R Z5204 u120 120),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1470 u13 13),(R Z6921 u13 13),(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨Z2295,Z7633,Z2295,Z2295⟩,(R u64 Z3278 64)⟩,⟨⟨Z916,(R Z5583 u120 120),Z916,Z916⟩,⟨Z1765,Z7087,Z1765,Z1765⟩,⟨Z2465,(R Z7792 u95 95),Z2465,Z2465⟩,Z3568⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3875,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1135,(R Z6284 u13 13),Z1135,Z1135⟩,⟨Z2001,Z7269,Z2001,Z2001⟩,(R u53 Z2755 53)⟩,⟨⟨(R u65 Z418 65),(R Z4825 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1329,(R Z6830 u95 95),Z1329,Z1329⟩,⟨(R u106 Z2180 106),(R Z7395 u13 13),(R u106 Z2180 106),(R u106 Z2180 106)⟩,Z2999⟩,⟨⟨Z671,(R Z5309 u120 120),Z671,Z671⟩,⟨Z1509,Z6956,Z1509,Z1509⟩,⟨Z2352,(R Z7657 u95 95),Z2352,Z2352⟩,Z3355⟩,⟨⟨(R u4 Z976 4),(R Z5704 u120 120),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1827 4),(R Z7128 u95 95),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R Z2501 u128 128),Z3603⟩⟩,⟨⟨⟨Z249,(R Z4239 u120 120),Z249,Z249⟩,⟨(R Z1180 u95 95),Z6733,(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2025,(R Z7301 u13 13),Z2025,Z2025⟩,(R u53 Z2810 53)⟩,⟨⟨(R Z487 u78 78),(R (R (R Z4899 u78 78) u120 120) u126 126),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1364,Z6860,Z1364,Z1364⟩,⟨Z2214,Z7470,Z2214,Z2214⟩,(R u64 Z3070 64)⟩,⟨⟨(R u15 (R Z729 u13 13) 15),(R Z5414 u120 120),(R u15 (R Z729 u13 13) 15),(R u15 (R Z729 u13 13) 15)⟩,⟨Z1568,(R Z7006 u95 95),Z1568,Z1568⟩,⟨(R u15 Z2408 15),(R Z7703 u95 95),(R u15 Z2408 15),(R u15 Z2408 15)⟩,Z3427⟩,⟨⟨(R u68 Z1013 68),(R Z5751 u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1864 68),Z7167,(R u68 Z1864 68),(R u68 Z1864 68)⟩,Z2601,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3691,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u53 Z1030 53),(R Z5798 u120 120),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u53 Z1885 53),(R Z7178 u13 13),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R Z2611 u113 113)⟩,⟨⟨(R Z275 u78 78),(R Z4679 u120 120),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R Z1206 u32 32),Z6740,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2030,(R Z7310 u13 13),Z2030,Z2030⟩,(R u117 (R u115 Z2844 115) 117)⟩,⟨⟨Z529,(R Z5069 u120 120),Z529,Z529⟩,⟨Z1370,Z6872,Z1370,Z1370⟩,⟨Z2222,Z7502,Z2222,Z2222⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u15 Z762 15),(R Z5429 u126 126),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u15 Z1573 15),Z7031,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u15 Z2414 15),Z7725,(R u15 Z2414 15),(R u15 Z2414 15)⟩,Z3462⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3738,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1076,(R (R Z5848 u120 120) u126 126),Z1076,Z1076⟩,⟨Z1937,Z7221,Z1937,Z1937⟩,Z2679⟩,⟨⟨(R Z329 u79 79),(R (R Z4724 u124 124) u126 126),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u57 Z1250 57),(R Z6769 u13 13),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u57 Z2095 57),(R Z7351 u13 13),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z2920 57)⟩,⟨⟨(R u4 Z564 4),(R Z5170 u126 126),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1419 u32 32),(R Z6901 u13 13),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R Z2265 u42 42),Z7575,(R Z2265 u42 42),(R Z2265 u42 42)⟩,(R (R Z3260 u95 95) u128 128)⟩,⟨⟨Z885,(R Z5508 u126 126),Z885,Z885⟩,⟨Z1712,(R Z7066 u13 13),Z1712,Z1712⟩,⟨Z2441,Z7759,Z2441,Z2441⟩,Z3538⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3831,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1119,(R Z6040 u13 13),Z1119,Z1119⟩,⟨Z1974,(R Z7248 u95 95),Z1974,Z1974⟩,(R u117 Z2739 117)⟩,⟨⟨(R u68 Z366 68),(R (R Z4781 u78 78) u124 124),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1300,(R Z6797 u95 95),Z1300,Z1300⟩,⟨(R u106 Z2166 106),(R Z7373 u13 13),(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R u121 (R Z2945 u113 113) 121)⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z5221,(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨Z1481,(R Z6928 u13 13),Z1481,Z1481⟩,⟨(R Z2321 u13 13),(R Z7643 u95 95),(R Z2321 u13 13),(R Z2321 u13 13)⟩,Z3319⟩,⟨⟨(R Z941 u51 51),(R Z5659 u120 120),(R Z941 u51 51),(R Z941 u51 51)⟩,⟨(R Z1790 u51 51),Z7108,(R Z1790 u51 51),(R Z1790 u51 51)⟩,⟨(R u64 Z2474 64),Z7827,(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3882,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1151,(R Z6715 u13 13),Z1151,Z1151⟩,⟨Z2008,Z7279,Z2008,Z2008⟩,(R u53 Z2760 53)⟩,⟨⟨(R u65 Z428 65),(R (R Z4856 u78 78) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1338,Z6836,Z1338,Z1338⟩,⟨(R u106 Z2186 106),(R Z7435 u95 95),(R u106 Z2186 106),(R u106 Z2186 106)⟩,(R u57 Z3012 57)⟩,⟨⟨(R u15 Z710 15),Z5329,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1520,Z6979,Z1520,Z1520⟩,⟨Z2368,Z7683,Z2368,Z2368⟩,Z3376⟩,⟨⟨(R u4 Z986 4),(R Z5721 u120 120),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1837 4),Z7135,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R Z2506 u128 128),Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3718,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u53 Z1041 53),(R Z5813 u120 120),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u117 Z1900 117),(R Z7184 u13 13),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u115 Z2648 115)⟩,⟨⟨(R Z280 u78 78),(R (R Z4712 u120 120) u124 124),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u96 Z1210 96),Z6745,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2053,(R Z7328 u13 13),Z2053,Z2053⟩,(R u117 Z2848 117)⟩,⟨⟨Z543,Z5087,Z543,Z543⟩,⟨Z1381,Z6879,Z1381,Z1381⟩,⟨Z2228,(R Z7513 u95 95),Z2228,Z2228⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z5462 u126 126),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u96 Z1649 96),Z7047,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2418,(R Z7733 u95 95),Z2418,Z2418⟩,Z3467⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3756,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1093,(R Z5852 u126 126),Z1093,Z1093⟩,⟨Z1948,Z7228,Z1948,Z1948⟩,(R u53 Z2721 53)⟩,⟨⟨Z334,(R Z4728 u124 124),Z334,Z334⟩,⟨(R u121 Z1265 121),(R Z6775 u13 13),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2102 57),(R Z7356 u13 13),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u57 Z2927 57)⟩,⟨⟨(R u68 Z580 68),(R (R Z5187 u120 120) u124 124),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 Z1425 96),Z6906,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R u106 Z2269 106),Z7586,(R u106 Z2269 106),(R u106 Z2269 106)⟩,(R u64 Z3266 64)⟩,⟨⟨Z899,(R Z5555 u120 120),Z899,Z899⟩,⟨(R u106 Z1743 106),Z7075,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R Z2450 u79 79),Z7764,(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3545⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3840,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1124,Z6224,Z1124,Z1124⟩,⟨Z1982,Z7253,Z1982,Z1982⟩,(R u117 Z2744 117)⟩,⟨⟨(R u68 Z373 68),(R (R Z4797 u78 78) u126 126),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1311,Z6818,Z1311,Z1311⟩,⟨(R u106 Z2173 106),(R Z7384 u13 13),(R u106 Z2173 106),(R u106 Z2173 106)⟩,(R u57 Z2950 57)⟩,⟨⟨Z664,Z5234,Z664,Z664⟩,⟨Z1498,Z6934,Z1498,Z1498⟩,⟨Z2336,Z7647,Z2336,Z2336⟩,Z3331⟩,⟨⟨Z954,(R Z5677 u124 124),Z954,Z954⟩,⟨Z1802,Z7116,Z1802,Z1802⟩,⟨Z2485,Z7840,Z2485,Z2485⟩,Z3586⟩⟩,⟨⟨⟨(R u65 Z214 65),Z3886,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1161,Z6721,Z1161,Z1161⟩,⟨Z2013,Z7285,Z2013,Z2013⟩,(R u117 Z2785 117)⟩,⟨⟨Z440,(R (R Z4874 u78 78) u126 126),Z440,Z440⟩,⟨Z1342,Z6844,Z1342,Z1342⟩,⟨Z2194,Z7449,Z2194,Z2194⟩,(R u121 Z3038 121)⟩,⟨⟨(R u15 Z714 15),Z5362,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z1531,Z6995,Z1531,Z1531⟩,⟨(R u106 Z2379 106),Z7692,(R u106 Z2379 106),(R u106 Z2379 106)⟩,Z3412⟩,⟨⟨(R u68 Z999 68),(R Z5730 u126 126),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1853 68),(R Z7142 u95 95),(R u68 Z1853 68),(R u68 Z1853 68)⟩,Z2576,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3726,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1058 117),(R Z5819 u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1909 117),Z7192,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u115 (R Z2660 u113 113) 115)⟩,⟨⟨(R u15 Z295 15),(R (R Z4716 u120 120) u126 126),(R u15 Z295 15),(R u15 Z295 15)⟩,⟨(R u96 Z1219 96),Z6754,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2060,(R Z7337 u13 13),Z2060,Z2060⟩,(R u64 Z2877 64)⟩,⟨⟨(R u4 Z548 4),(R Z5112 u124 124),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1390 u95 95),Z6886,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2237,Z7525,Z2237,Z2237⟩,(R u64 Z3174 64)⟩,⟨⟨(R u65 Z845 65),(R Z5486 u126 126),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),(R Z7053 u13 13),(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨Z2428,(R Z7737 u95 95),Z2428,Z2428⟩,Z3491⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3780,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1101,(R (R Z5860 u124 124) u126 126),Z1101,Z1101⟩,⟨Z1962,Z7235,Z1962,Z1962⟩,(R u53 Z2726 53)⟩,⟨⟨(R u4 Z341 4),(R Z4732 u126 126),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 Z1274 121),Z6783,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z7360 u13 13),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u68 Z587 68),(R Z5191 u124 124),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1444 u124 124),Z6915,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨(R u106 Z2279 106),(R Z7601 u95 95),(R u106 Z2279 106),(R u106 Z2279 106)⟩,(R u64 Z3272 64)⟩,⟨⟨Z913,(R Z5575 u126 126),Z913,Z913⟩,⟨(R u106 Z1752 106),Z7079,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2454,(R Z7787 u95 95),Z2454,Z2454⟩,Z3550⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3868,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1128,(R Z6272 u13 13),Z1128,Z1128⟩,⟨Z1995,(R Z7262 u95 95),Z1995,Z1995⟩,(R u117 Z2751 117)⟩,⟨⟨Z387,(R (R Z4822 u78 78) u120 120),Z387,Z387⟩,⟨Z1322,Z6826,Z1322,Z1322⟩,⟨(R u106 Z2177 106),(R Z7389 u13 13),(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R u121 (R u106 Z2980 106) 121)⟩,⟨⟨Z668,(R Z5290 u126 126),Z668,Z668⟩,⟨Z1506,Z6942,Z1506,Z1506⟩,⟨Z2346,(R Z7653 u95 95),Z2346,Z2346⟩,Z3351⟩,⟨⟨Z964,Z5686,Z964,Z964⟩,⟨Z1818,Z7124,Z1818,Z1818⟩,Z2493,Z3594⟩⟩,⟨⟨⟨Z228,Z4143,Z228,Z228⟩,⟨(R Z1177 u95 95),Z6727,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2022,(R Z7296 u13 13),Z2022,Z2022⟩,Z2806⟩,⟨⟨(R Z464 u42 42),(R (R Z4885 u78 78) u120 120),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1349,(R Z6852 u95 95),Z1349,Z1349⟩,⟨Z2207,(R Z7457 u95 95),Z2207,Z2207⟩,(R u64 Z3058 64)⟩,⟨⟨(R u15 Z724 15),Z5396,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u15 Z1565 15),Z6999,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2402,(R Z7700 u95 95),Z2402,Z2402⟩,Z3420⟩,⟨⟨(R u68 Z1008 68),(R (R Z5748 u120 120) u126 126),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1860 68),Z7161,(R u68 Z1860 68),(R u68 Z1860 68)⟩,Z2598,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3732,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1065 117),(R (R Z5835 u124 124) u126 126),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1917 117),Z7205,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u115 (R Z2665 u113 113) 115)⟩,⟨⟨Z310,(R Z4720 u120 120),Z310,Z310⟩,⟨(R u57 Z1242 57),Z6761,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2071,(R Z7343 u13 13),Z2071,Z2071⟩,(R u57 Z2916 57)⟩,⟨⟨(R u4 Z557 4),(R Z5136 u126 126),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1394,Z6895,Z1394,Z1394⟩,⟨Z2241,(R Z7536 u95 95),Z2241,Z2241⟩,(R u64 Z3221 64)⟩,⟨⟨Z873,(R (R Z5504 u120 120) u126 126),Z873,Z873⟩,⟨(R u65 Z1692 65),(R Z7062 u13 13),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2433,Z7750,Z2433,Z2433⟩,Z3527⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3809,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1108,(R (R Z5870 u120 120) u124 124),Z1108,Z1108⟩,⟨Z1968,Z7242,Z1968,Z1968⟩,(R u53 Z2732 53)⟩,⟨⟨(R u4 Z352 4),(R (R Z4766 u78 78) u126 126),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 Z1280 121),Z6789,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2126 121),(R (R Z7366 u13 13) u95 95),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z2938 121)⟩,⟨⟨Z644,(R Z5206 u126 126),Z644,Z644⟩,⟨(R Z1471 u13 13),(R Z6922 u13 13),(R Z1471 u13 13),(R Z1471 u13 13)⟩,⟨Z2316,(R Z7634 u95 95),Z2316,Z2316⟩,(R u64 Z3281 64)⟩,⟨⟨Z917,(R (R Z5584 u124 124) u126 126),Z917,Z917⟩,⟨Z1770,Z7089,Z1770,Z1770⟩,⟨(R u64 Z2470 64),Z7805,(R u64 Z2470 64),(R u64 Z2470 64)⟩,Z3572⟩⟩,⟨⟨⟨Z175,Z3877,Z175,Z175⟩,⟨Z1137,Z6456,Z1137,Z1137⟩,⟨Z2002,Z7270,Z2002,Z2002⟩,(R u53 Z2756 53)⟩,⟨⟨(R u65 Z421 65),(R (R Z4845 u78 78) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1331,Z6831,Z1331,Z1331⟩,⟨(R u106 Z2182 106),(R Z7402 u95 95),(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R u57 Z3000 57)⟩,⟨⟨Z672,(R (R Z5310 u124 124) u126 126),Z672,Z672⟩,⟨Z1510,Z6961,Z1510,Z1510⟩,⟨Z2356,Z7674,Z2356,Z2356⟩,Z3357⟩,⟨⟨(R u4 Z978 4),(R (R Z5705 u124 124) u126 126),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1828 4),Z7131,(R u4 Z1828 4),(R u4 Z1828 4)⟩,Z2502,Z3613⟩⟩,⟨⟨⟨Z250,(R Z4407 u120 120),Z250,Z250⟩,⟨(R Z1181 u95 95),Z6734,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2026,(R Z7302 u13 13),Z2026,Z2026⟩,(R u53 Z2820 53)⟩,⟨⟨Z493,(R (R Z4900 u78 78) u120 120),Z493,Z493⟩,⟨Z1365,Z6864,Z1365,Z1365⟩,⟨Z2215,Z7479,Z2215,Z2215⟩,(R u64 Z3071 64)⟩,⟨⟨(R u15 (R Z731 u13 13) 15),(R (R Z5415 u124 124) u126 126),(R u15 (R Z731 u13 13) 15),(R u15 (R Z731 u13 13) 15)⟩,⟨(R u15 Z1569 15),Z7012,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u15 Z2410 15),Z7706,(R u15 Z2410 15),(R u15 Z2410 15)⟩,Z3428⟩,⟨⟨(R u68 Z1015 68),(R Z5752 u126 126),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1871,Z7168,Z1871,Z1871⟩,Z2602,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3694,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u53 Z1032 53),(R Z5805 u126 126),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u53 Z1887 53),(R (R Z7179 u13 13) u95 95),(R u53 Z1887 53),(R u53 Z1887 53)⟩,(R u115 Z2645 115)⟩,⟨⟨(R Z276 u78 78),(R (R Z4709 u120 120) u124 124),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R Z1207 u32 32),Z6741,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2033,(R (R Z7311 u13 13) u95 95),Z2033,Z2033⟩,(R u117 (R u115 Z2845 115) 117)⟩,⟨⟨Z535,Z5074,Z535,Z535⟩,⟨Z1375,Z6874,Z1375,Z1375⟩,⟨Z2223,Z7506,Z2223,Z2223⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R Z784 u32 32),Z5430,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u96 Z1643 96),Z7038,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2415,Z7727,Z2415,Z2415⟩,Z3463⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3739,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1087,(R Z5849 u120 120),Z1087,Z1087⟩,⟨Z1939,Z7223,Z1939,Z1939⟩,Z2680⟩,⟨⟨Z330,(R Z4725 u124 124),Z330,Z330⟩,⟨(R u57 Z1251 57),(R (R Z6770 u13 13) u95 95),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u57 Z2097 57),(R (R Z7353 u13 13) u95 95),(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u57 Z2921 57)⟩,⟨⟨(R u4 Z566 4),(R Z5179 u120 120),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1420 u32 32),Z6902,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R Z2266 u42 42),Z7578,(R Z2266 u42 42),(R Z2266 u42 42)⟩,(R (R Z3261 u95 95) u128 128)⟩,⟨⟨Z890,(R Z5530 u126 126),Z890,Z890⟩,⟨(R Z1734 u42 42),Z7071,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2444,Z7760,Z2444,Z2444⟩,Z3540⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3833,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1120,Z6085,Z1120,Z1120⟩,⟨Z1975,Z7250,Z1975,Z1975⟩,(R u117 Z2740 117)⟩,⟨⟨(R u68 Z367 68),(R (R Z4782 u78 78) u126 126),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1302,Z6802,Z1302,Z1302⟩,⟨(R u106 Z2167 106),(R Z7374 u13 13),(R u106 Z2167 106),(R u106 Z2167 106)⟩,Z2946⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R Z5231 u120 120),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R Z1495 u95 95),(R Z6929 u13 13),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2322,Z7644,Z2322,Z2322⟩,Z3321⟩,⟨⟨(R Z942 u51 51),(R Z5661 u126 126),(R Z942 u51 51),(R Z942 u51 51)⟩,⟨Z1796,Z7112,Z1796,Z1796⟩,⟨Z2481,Z7833,Z2481,Z2481⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3883,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1153,Z6716,Z1153,Z1153⟩,⟨Z2009,Z7280,Z2009,Z2009⟩,(R u53 Z2761 53)⟩,⟨⟨(R u65 Z430 65),(R (R Z4857 u78 78) u126 126),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1339,Z6837,Z1339,Z1339⟩,⟨(R u106 Z2187 106),Z7439,(R u106 Z2187 106),(R u106 Z2187 106)⟩,(R u57 Z3015 57)⟩,⟨⟨(R u15 Z711 15),(R Z5336 u120 120),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R Z1521 u32 32),(R Z6983 u95 95),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R Z2369 u42 42),Z7685,(R Z2369 u42 42),(R Z2369 u42 42)⟩,Z3378⟩,⟨⟨(R u4 Z987 4),(R Z5723 u126 126),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1838 4),(R Z7139 u95 95),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u57 (R u53 Z2512 53) 57),Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3719,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u53 Z1043 53),(R (R Z5814 u124 124) u126 126),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 Z1903 117),(R Z7185 u13 13),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u115 Z2649 115)⟩,⟨⟨Z281,(R (R Z4713 u120 120) u126 126),Z281,Z281⟩,⟨Z1211,Z6746,Z1211,Z1211⟩,⟨Z2055,(R Z7330 u13 13),Z2055,Z2055⟩,Z2869⟩,⟨⟨(R Z544 u79 79),Z5088,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1387,Z6881,Z1387,Z1387⟩,⟨Z2233,Z7516,Z2233,Z2233⟩,(R u64 Z3170 64)⟩,⟨⟨(R u1 Z814 1),Z5463,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),Z7048,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨(R u15 Z2419 15),(R Z7734 u95 95),(R u15 Z2419 15),(R u15 Z2419 15)⟩,Z3470⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3763,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1097,(R (R Z5857 u120 120) u124 124),Z1097,Z1097⟩,⟨Z1949,(R Z7229 u95 95),Z1949,Z1949⟩,(R u53 Z2722 53)⟩,⟨⟨(R u4 Z335 4),(R Z4729 u126 126),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1268 121),(R Z6776 u13 13),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z7357 u13 13),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,(R u57 Z2928 57)⟩,⟨⟨(R u68 Z581 68),(R (R Z5188 u120 120) u126 126),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1426 96),Z6907,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u106 Z2270 106),(R Z7588 u95 95),(R u106 Z2270 106),(R u106 Z2270 106)⟩,(R u64 Z3267 64)⟩,⟨⟨Z901,(R Z5557 u126 126),Z901,Z901⟩,⟨Z1744,Z7076,Z1744,Z1744⟩,⟨(R Z2451 u79 79),Z7766,(R Z2451 u79 79),(R Z2451 u79 79)⟩,Z3546⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3854,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1125,(R Z6236 u13 13),Z1125,Z1125⟩,⟨Z1984,Z7254,Z1984,Z1984⟩,(R u117 Z2745 117)⟩,⟨⟨(R u68 Z377 68),(R Z4798 u78 78),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1313,Z6819,Z1313,Z1313⟩,⟨(R u106 Z2174 106),(R Z7385 u13 13),(R u106 Z2174 106),(R u106 Z2174 106)⟩,(R u57 Z2951 57)⟩,⟨⟨Z665,(R Z5264 u120 120),Z665,Z665⟩,⟨(R Z1499 u95 95),Z6936,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2342,Z7648,Z2342,Z2342⟩,Z3337⟩,⟨⟨(R u115 Z956 115),(R Z5678 u126 126),(R u115 Z956 115),(R u115 Z956 115)⟩,⟨(R u115 Z1805 115),(R Z7119 u95 95),(R u115 Z1805 115),(R u115 Z1805 115)⟩,⟨Z2487,Z7846,Z2487,Z2487⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z218 65),Z3889,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1167,(R Z6722 u95 95),Z1167,Z1167⟩,⟨Z2016,Z7287,Z2016,Z2016⟩,(R u117 Z2786 117)⟩,⟨⟨Z446,(R (R Z4879 u78 78) u120 120),Z446,Z446⟩,⟨Z1346,Z6845,Z1346,Z1346⟩,⟨Z2196,Z7450,Z2196,Z2196⟩,(R u121 (R u115 Z3039 115) 121)⟩,⟨⟨(R u15 Z715 15),(R Z5369 u120 120),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u96 Z1537 96),Z6996,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u106 Z2385 106),Z7693,(R u106 Z2385 106),(R u106 Z2385 106)⟩,Z3413⟩,⟨⟨(R u68 Z1002 68),Z5731,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1854 68),(R Z7143 u95 95),(R u68 Z1854 68),(R u68 Z1854 68)⟩,Z2581,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3727,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1059 117),(R (R Z5832 u120 120) u124 124),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1911 117),Z7196,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u115 (R Z2661 u113 113) 115)⟩,⟨⟨(R u15 Z296 15),(R Z4717 u120 120),(R u15 Z296 15),(R u15 Z296 15)⟩,⟨(R u96 Z1222 96),(R Z6755 u95 95),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2061,(R Z7339 u13 13),Z2061,Z2061⟩,Z2878⟩,⟨⟨(R u4 Z551 4),(R Z5113 u126 126),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1391,Z6888,Z1391,Z1391⟩,⟨Z2238,Z7529,Z2238,Z2238⟩,Z3183⟩,⟨⟨(R u65 Z849 65),(R Z5492 u126 126),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z7057 u13 13),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2429,(R Z7738 u95 95),Z2429,Z2429⟩,Z3493⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3783,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1102,(R Z5861 u124 124),Z1102,Z1102⟩,⟨Z1963,Z7236,Z1963,Z1963⟩,(R u53 Z2728 53)⟩,⟨⟨(R u4 Z345 4),(R Z4752 u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1276 121),(R Z6784 u95 95),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2121 121),(R (R Z7362 u13 13) u95 95),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u68 Z589 68),(R Z5192 u126 126),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1447,(R Z6917 u13 13),Z1447,Z1447⟩,⟨(R u106 Z2281 106),(R Z7602 u95 95),(R u106 Z2281 106),(R u106 Z2281 106)⟩,(R u64 Z3275 64)⟩,⟨⟨Z914,(R (R Z5581 u120 120) u124 124),Z914,Z914⟩,⟨(R u106 Z1755 106),Z7080,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2459,(R Z7789 u95 95),Z2459,Z2459⟩,Z3563⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3873,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1129,(R Z6276 u13 13),Z1129,Z1129⟩,⟨Z1996,(R Z7263 u95 95),Z1996,Z1996⟩,(R u117 (R Z2752 u113 113) 117)⟩,⟨⟨(R u1 Z389 1),(R (R Z4823 u78 78) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1326,Z6827,Z1326,Z1326⟩,⟨(R u106 Z2178 106),(R Z7392 u13 13),(R u106 Z2178 106),(R u106 Z2178 106)⟩,(R u121 Z2981 121)⟩,⟨⟨Z669,(R (R Z5307 u120 120) u124 124),Z669,Z669⟩,⟨Z1507,Z6949,Z1507,Z1507⟩,⟨Z2347,(R Z7654 u95 95),Z2347,Z2347⟩,Z3352⟩,⟨⟨Z970,(R (R Z5702 u120 120) u124 124),Z970,Z970⟩,⟨(R u4 Z1822 4),Z7125,(R u4 Z1822 4),(R u4 Z1822 4)⟩,Z2495,Z3595⟩⟩,⟨⟨⟨Z242,Z4167,Z242,Z242⟩,⟨Z1178,Z6731,Z1178,Z1178⟩,⟨Z2023,(R Z7297 u13 13),Z2023,Z2023⟩,(R u53 Z2808 53)⟩,⟨⟨(R u106 Z476 106),(R (R Z4887 u78 78) u126 126),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1358,(R Z6853 u95 95),Z1358,Z1358⟩,⟨Z2210,(R Z7458 u95 95),Z2210,Z2210⟩,(R u64 Z3064 64)⟩,⟨⟨(R u15 Z725 15),(R (R Z5412 u120 120) u124 124),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨Z1566,(R Z7003 u95 95),Z1566,Z1566⟩,⟨Z2403,(R Z7701 u95 95),Z2403,Z2403⟩,Z3422⟩,⟨⟨(R u68 Z1010 68),(R Z5749 u120 120),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1862 68),Z7163,(R u68 Z1862 68),(R u68 Z1862 68)⟩,Z2599,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3733,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1067 117),(R Z5836 u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1919,Z7211,Z1919,Z1919⟩,Z2666⟩,⟨⟨Z317,(R (R Z4721 u124 124) u126 126),Z317,Z317⟩,⟨(R u57 Z1244 57),(R Z6764 u13 13),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2079 u120 120),(R (R Z7344 u13 13) u95 95),(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R u57 Z2917 57)⟩,⟨⟨(R u4 Z560 4),(R Z5144 u120 120),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1396,Z6896,Z1396,Z1396⟩,⟨Z2242,Z7557,Z2242,Z2242⟩,Z3237⟩,⟨⟨Z875,(R Z5505 u120 120),Z875,Z875⟩,⟨(R u65 Z1698 65),(R Z7063 u13 13),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2435,Z7751,Z2435,Z2435⟩,Z3530⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3823,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1114,(R (R Z5871 u120 120) u126 126),Z1114,Z1114⟩,⟨Z1971,Z7244,Z1971,Z1971⟩,(R u53 Z2735 53)⟩,⟨⟨(R u4 Z353 4),(R Z4767 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1288,Z6790,Z1288,Z1288⟩,⟨(R u121 Z2128 121),(R (R Z7367 u13 13) u95 95),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z2940 121)⟩,⟨⟨Z645,Z5208,Z645,Z645⟩,⟨(R Z1472 u13 13),(R (R Z6923 u13 13) u95 95),(R Z1472 u13 13),(R Z1472 u13 13)⟩,⟨(R Z2318 u13 13),Z7637,(R Z2318 u13 13),(R Z2318 u13 13)⟩,(R u64 (R Z3287 u32 32) 64)⟩,⟨⟨Z922,(R Z5585 u124 124),Z922,Z922⟩,⟨Z1787,Z7090,Z1787,Z1787⟩,⟨(R u64 Z2471 64),Z7812,(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3878,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1141,(R Z6536 u95 95),Z1141,Z1141⟩,⟨Z2003,Z7272,Z2003,Z2003⟩,(R u53 Z2757 53)⟩,⟨⟨(R u65 Z422 65),(R (R Z4846 u78 78) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1335,Z6833,Z1335,Z1335⟩,⟨(R u106 Z2183 106),Z7407,(R u106 Z2183 106),(R u106 Z2183 106)⟩,(R u57 Z3002 57)⟩,⟨⟨(R Z675 u13 13),(R Z5311 u124 124),(R Z675 u13 13),(R Z675 u13 13)⟩,⟨Z1517,Z6968,Z1517,Z1517⟩,⟨Z2357,Z7675,Z2357,Z2357⟩,Z3359⟩,⟨⟨(R u4 Z980 4),(R Z5706 u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1831 4),Z7132,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R Z2503 u128 128),Z3620⟩⟩,⟨⟨⟨Z251,(R Z4499 u120 120),Z251,Z251⟩,⟨Z1182,Z6737,Z1182,Z1182⟩,⟨Z2027,(R Z7303 u13 13),Z2027,Z2027⟩,(R u53 Z2821 53)⟩,⟨⟨(R u15 Z506 15),(R (R (R Z4901 u78 78) u124 124) u126 126),(R u15 Z506 15),(R u15 Z506 15)⟩,⟨Z1366,Z6865,Z1366,Z1366⟩,⟨Z2216,Z7483,Z2216,Z2216⟩,Z3072⟩,⟨⟨Z758,(R Z5416 u124 124),Z758,Z758⟩,⟨(R u15 Z1570 15),Z7018,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R u15 Z2411 15),Z7719,(R u15 Z2411 15),(R u15 Z2411 15)⟩,Z3430⟩,⟨⟨(R u68 Z1016 68),(R Z5792 u120 120),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u53 Z1874 53),Z7170,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R Z2607 u113 113),Z3686⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24980 ok24980)
